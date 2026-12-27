# How pull requests are handled

Contributors' pull requests are checked, reviewed and merged automatically where possible, with the help of AI. The history is all in git, so anything merged by mistake can be corrected or removed later: if something looks wrong, open an [issue](https://github.com/daniel-munro/leaps-in-bounds/issues) or a pull request.

## For contributors

1. **Checks.** Once the site's `build` check has run on your pull request, or within about an hour, programs check what it changes, then verify its evidence with the checkers on `main`. This can take from minutes to hours.
2. **Review.** Claude reads the change and any sources it cites, and decides whether to merge it, ask you for something, or leave it to the maintainer. It reviews attested certificates too, but only the maintainer can accept those.
3. **Merging.** If all is well, it's merged. The site shows a certificate once its verification is recorded, usually within the hour.

**What's handled automatically:** new certificates for constants the site already covers, bounds from the literature that meet the [rules on sources](../literature/README.md#which-sources-count), and notes on methods.

**What waits for the maintainer:** attested certificates, changes to someone else's evidence, new families or a wider range of constants, changes to the checkers or the site, sources that couldn't be read or are in doubt, and unusually large pull requests. For new families, start a [Discussion](https://github.com/daniel-munro/leaps-in-bounds/discussions) first.

**If you're asked for something,** push a fix to the same pull request, or reply if you disagree. A pull request with no answer for 14 days is closed, and you can reopen it. One that's only for constants outside the site's range is closed straight away.

**Credit** goes by when a certificate was pushed. If several open pull requests have certificates for the same bound, they're merged in the order those were pushed, so each that was a record when it was pushed gets its place in the history. If you push more than one record for a bound with nobody else's in between, only the best is kept. Pushing something else or merging `main` doesn't change a certificate's place, but replacing the certificate or force-pushing does.

## For the maintainer

**Turning it on and off.** The repository variable `AUTOMERGE` (Settings → Secrets and variables → Actions → Variables) lists the kinds of change to act on: any of `witness`, `generator`, `lean` and `literature`. A pull request is acted on only if everything in it is a listed kind, or notes. If the variable is empty or missing, everything is in **test mode**: pull requests are checked and reviewed, but the result only appears in the summary of each *Handle pull requests* run, and nothing is commented on, merged or closed. To stop it altogether, disable the two workflows in the Actions tab.

**When it needs you,** it adds the label `needs maintainer` and mentions you in a comment that says what to decide. Then either:
- add the label **`approved`**, which accepts that version of the pull request. It's merged if its evidence passes. This settles attested certificates, changes to existing evidence, size, and anything the reviewer had raised when you added it. If a review after that finds something for you to decide, the label is taken off and you're told why; add it again to accept the pull request anyway. It never covers changes to families, checkers or the site;
- or handle it yourself, by hand or with the `review-pr` skill. To hand it back, remove the `needs maintainer` label.

**Attested certificates** are reviewed by Claude before you're mentioned, and the comment says what it found: what the contributor says was run and by whom, what the linked files support, and what's missing. It only reads, so this isn't a verification. They're never merged without `approved`.

**Setup** it depends on:
- the secret `CLAUDE_CODE_OAUTH_TOKEN`, from running `claude setup-token` with the subscription to use. It lasts a year. When the plan's usage runs out, reviews wait for the next hourly run. The variable `REVIEW_MODEL` can name another model than `sonnet`;
- the secret `RECORD_TOKEN`, for opening the pull requests that record verifications, whose builds GitHub would otherwise hold for approval. It's a fine-grained personal access token for this repository only, with *Pull requests: Read and write* and no other access added, so it can't push or merge. When it expires, certificates are still merged but not recorded, and the workflow fails, until it's replaced.

**After adding a workflow,** GitHub seems not to let the pipeline merge branches made before it. Those that pass their checks and review are labelled `needs maintainer`, for you to merge by hand. Their verification is still recorded on the pipeline's next run.

### The parts

| Workflow | What it does | What it can change |
| --- | --- | --- |
| [`verify-pr.yml`](workflows/verify-pr.yml) | Finds when a version was pushed, applies the [rules](../scripts/pipeline/rules.py), and verifies the evidence | Commit statuses |
| [`handle-prs.yml`](workflows/handle-prs.yml), `plan` | Finds what's ready to review | Nothing |
| `handle-prs.yml`, `sources` | [Downloads](../scripts/pipeline/sources.py) the sources that pull requests cite, from any site, as text | Nothing: it has no secrets and a read-only token |
| `handle-prs.yml`, `review` | Runs Claude with the [reviewer's instructions](../scripts/pipeline/review.md) | Nothing: it has no GitHub token |
| `handle-prs.yml`, `act` | [Decides](../scripts/pipeline/decide.py) what to do and [does it](../scripts/pipeline/act.py), then records verifications in `verified.yml` | Everything on this repository, except its rules and settings |
| [`weekly-summary.yml`](workflows/weekly-summary.yml) | Posts a summary for the maintainer | Issues |

`handle-prs.yml` starts `verify-pr.yml` for each new version of a pull request. It runs whenever the `Site` workflow finishes on a pull request, after each check, and hourly. The hourly run picks up what the others miss: a version with no build because it conflicts with `main`, a build waiting for approval, a label, or a reply. To avoid the wait, run it from the Actions tab.

Neither uses the `pull_request_target` trigger, which GitHub blocks by default on public repositories.

### Why it's safe to run on strangers' pull requests

- **Nothing from a pull request decides how it's handled.** The workflows and scripts are always those on `main`, and a pull request that changes them is left to the maintainer.
- **Submitted code runs only in a sandbox** ([`sandbox.py`](../scripts/certificates/sandbox.py)), with no network and nowhere to write but its own directories, in a job with no secrets and a read-only token. After Lean proofs are compiled, the compiled statements they were checked against are put back from a copy made before.
- **Claude can't act.** It can read the repository and the sources that the pull request cites, and it returns a verdict. Those sources can be on any site, but a separate job with no secrets downloads them first, only as text or pictures. Claude itself can open pages only on a [fixed list of sites](../scripts/pipeline/review.py), so that nothing it reads can get it to send something to a stranger's site. A certificate is merged only if its evidence passed, or it's attested and the maintainer approved it, whatever the verdict says, and the evidence is compared again with what was checked just before merging. The part that does rest on Claude's judgement is text: literature bounds, notes and descriptions.
- **The branch rules apply** to the workflows like anyone else: the `build` check has to pass, and `main` can't be force-pushed.
