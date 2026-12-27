"""Decide what to do with a pull request, given what's known about it.

This has no side effects, so that it can be tested: act.py gathers the facts
and carries out the decision.
"""

import datetime
from dataclasses import dataclass, field
from typing import Any, Mapping

from .rules import listing

# How long to wait for a contributor to answer before closing
PATIENCE = datetime.timedelta(days=14)
# How many times to ask about the same version of a pull request before
# leaving the conversation to the maintainer
MAX_ASKS = 3


@dataclass
class Decision:
    # check, review, merge, wait, ask, hold, close or none
    action: str
    # For ask and close, what to tell the contributor. For hold, what the
    # maintainer has to decide. For the others, only for the log.
    text: str = ""
    # For merge, something the contributor should know
    comment: str = ""
    # Whether it comes from Claude's review, rather than only from programs
    reviewed: bool = False


@dataclass
class Conversation:
    """What has been said on a pull request since its last push."""
    asked: datetime.datetime | None = None    # when the pipeline last asked for something
    asks: int = 0
    replied: datetime.datetime | None = None  # when its author last commented
    held: bool = False                        # waiting for the maintainer
    holds: list[datetime.datetime] = field(default_factory=list)  # when the maintainer was told why
    reviewed: datetime.datetime | None = None
    approved: datetime.datetime | None = None  # when the maintainer approved this version


def decide(
    checks: Mapping[str, Any] | None,
    verdict: Mapping[str, Any] | None,
    conversation: Conversation,
    waiting_for: list[int],
    now: datetime.datetime,
) -> Decision:
    if conversation.held and not conversation.approved:
        return Decision("none", "waiting for the maintainer")
    if checks is None or (conversation.approved and not checks["approved"]):
        return Decision("check")
    reasons = "\n\n".join(p["text"] for p in checks["problems"] if p["action"] == checks["outcome"])
    replied = conversation.replied is not None and conversation.asked is not None \
        and conversation.replied > conversation.asked

    if checks["outcome"] == "hold":
        if checks["attested"]:
            reasons += (f"\n\nIt also has attested certificates ({listing(checks['attested'])}), whose evidence hasn't been "
                        "checked here.")
        return Decision("hold", reasons)
    if checks["outcome"] == "close":
        return Decision("close", reasons)
    if checks["outcome"] == "ask":
        if replied:
            return Decision("hold", "The contributor replied instead of pushing a fix for this:\n\n" + reasons)
        return ask(reasons, conversation, now)
    if not checks["kinds"]:
        return Decision("hold", "It only removes files.")

    # Review again if the contributor has answered the last one
    if verdict is None or (replied and conversation.reviewed is not None
                           and conversation.replied > conversation.reviewed):
        if conversation.asks >= MAX_ASKS:
            return Decision("hold", "The conversation has gone on for a while without settling.")
        return Decision("review")
    if verdict["decision"] == "hold" and not settled(conversation):
        return hold_reviewed(checks, verdict, conversation)
    if verdict["decision"] == "ask":
        return ask(verdict["comment"] or verdict["summary"], conversation, now, reviewed=True)
    if checks["attested"] and not conversation.approved:
        return hold_reviewed(checks, verdict, conversation)
    if waiting_for:
        return Decision("wait", "for " + ", ".join(f"#{n}" for n in waiting_for) + ", pushed earlier for the same bound")
    return Decision("merge", verdict["summary"], verdict["comment"] if verdict["decision"] == "merge" else "",
                    reviewed=True)


def settled(conversation: Conversation) -> bool:
    """Whether the maintainer approved the pull request knowing what the
    latest review said, and not before."""
    reviewed, approved = conversation.reviewed, conversation.approved
    return reviewed is not None and approved is not None and any(reviewed <= t < approved for t in conversation.holds)


def hold_reviewed(checks: Mapping[str, Any], verdict: Mapping[str, Any], conversation: Conversation) -> Decision:
    """Leave a pull request to the maintainer, with what the review found."""
    parts = [verdict["maintainer_note"] or verdict["summary"]]
    if checks["attested"]:
        parts.insert(0, f"It has attested certificates ({listing(checks['attested'])}), which a maintainer has to accept: "
                        "their evidence hasn't been checked here. This is what Claude found from reading them, without "
                        "running anything:")
        if verdict["decision"] == "hold":
            parts.insert(1, "**Claude didn't find it ready to accept as it is.**")
    if conversation.approved:
        parts.append("The `approved` label was added before this review, so it's been taken off and nothing has been "
                     "merged. To accept the pull request anyway, add it again.")
    return Decision("hold", "\n\n".join(parts), reviewed=True)


def ask(text: str, conversation: Conversation, now: datetime.datetime, reviewed: bool = False) -> Decision:
    """Ask the contributor for something, once, and close the pull request if
    they don't answer."""
    latest = conversation.asked
    if latest is None or (conversation.replied is not None and conversation.replied > latest):
        if conversation.asks >= MAX_ASKS:
            return Decision("hold", "The conversation has gone on for a while without settling.")
        return Decision("ask", text, reviewed=reviewed)
    if now - latest > PATIENCE:
        return Decision("close", "We haven't heard back about this in two weeks, so we're closing it for now. You're "
                                 "welcome to reopen it, or to open a new one, once it's ready.")
    return Decision("none", "waiting for the contributor")
