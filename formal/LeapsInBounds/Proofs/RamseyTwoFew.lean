import LeapsInBounds.Proofs.RamseyThreeTable
import LeapsInBounds.Proofs.RamseyThreeReps
import LeapsInBounds.Proofs.RamseyTwoReps

/-!
# The two-color bounds that three-color cells up to `R(5, 5, 5)` need

The certificates for `R(4, 5) ≤ 28` and `R(5, 5) ≤ 51` are those of `RamseySixLowChecks*`, without the
rest of that table (generated).
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

set_option maxRecDepth 100000

lemma good_cons2 {e : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)} (h : ∀ e ∈ l, Good2 e) (g : Good2 e) :
    ∀ e' ∈ e :: l, Good2 e' := fun _ he => (List.mem_cons.1 he).elim (· ▸ g) (h _)

def twoFew0 : List (ℕ × ℕ × ℕ) := [(4, 4, 18), (3, 5, 14), (3, 4, 9), (3, 3, 6)]

lemma twoFew0_good : ∀ e ∈ twoFew0, Good2 e := by
  have h : ∀ e ∈ ([] : List (ℕ × ℕ × ℕ)), Good2 e := by simp
  replace h := good_cons2 h (recOk_good h (e := (3, 3, 6)) (by decide +kernel))
  replace h := good_cons2 h (recOk_good h (e := (3, 4, 9)) (by decide +kernel))
  replace h := good_cons2 h (recOk_good h (e := (3, 5, 14)) (by decide +kernel))
  exact good_cons2 h (recOk_good h (e := (4, 4, 18)) (by decide +kernel))

/-- `R(4, 5) ≤ 28`. -/
theorem few_45 : Bound ![4, 5] 28 :=
  two_good (mask := 15068199941136449536) (l := unpack 16 (b64% "aD0d_Jo9-CxXI2OhhMMkhP3MkhhM85mTNjOe0xDPGD-3Cjqjfkm0IRbkmEl0IRbkmEpCO_KyN8sew-brNrUF5eVbowRI3raDFO
aiOuET5s6yqLxckxQGDvAkxQGDvAaKHAI8__HA--sCYKAThkJAThEYkAzoBAThEYkAzoBkMxoBGNwbgfMAAbMbM2_aMAAAA_6a
MAAAA_61_96-6lDAAAAAAAAAAAiqVqWAAAAQq2oaBAg93_CcPDHuouXAsouWAMwMwwMij1e0ei3e8eCUHJywGkU3lShIvQKFi8
CGsC6Ss_0RtbDkG1uNQaXPYwIFpEC2FAoKaPEM9i2SqkNmbux6BK0s4yFcJawLqdAAjIqtBiHZi3iIF_AC2DvKKlj5EICJY-v5
zgf1AZKZPIZYsMCg425y0JuguMdiDE2wm4MhNsR-__JA-mimTsgil8xJBBwsM2kV0YBhymomlZ0C5dIczgborfP-coWlraAOBB
DpI4bkwewOrcXjbX2mtYHIxqHG6cK8hIgwQ0pECQ5RVDm8jmZLMSovZonfk2M7BAg53Q_GAAAeQRBCiV1u-dwPsGKw0uKAEZSP
sMRu0DLz8__fA8dIvcdlrrQEkrrQEEhNX9krrIsNiAX9MiAW9wqHWU-eWYoWE5owIX5owIXf6Q3omNi4GZATEBZATEBdh194xw
bKqHBavUZ0_uUrhGE-KRSOApFzRPKWVYbu0Pmpdm2q1MJFmAHBUMwkUHBgJQxAc6YP7-c2NSKuXC9AilCIJyQl7bNPyonEVolb
Mjie5j19gvUDaD2B_E80cZBY6UP2Di6pyV89kyV89kHMNbGWjxNHAA6__nA4TOo3EInKVjInKVjQAMZuInKVjQAMZuQAMZu4or
8p_5GwoWIJxmpRSsZaqq5DAJxmppqmPAqq5DASRdNAAAACXJpDuSSn2DOugrk0p9gjLtHdcZNAAAAAAAAYtEosqGEQZL9JzqxA
UAAc_9fAnTkTRORtSkTUrQtyY0R3Gd7uyR3ur8uyfhaOnzKnxtjyZc7IbHAAUAsAIoTKAC6kQnYNAAaZ5mNldbmAABADA8d7Ps
3dARCA8-AQPCuPA0jg8EA9I4KBQPi___NAC1lk5ZoTEargNRIuCGzl4Ta7W6MixaJQWeql8YRIml36HUmQoeKWOAYec5Af559P
UnoitjzMqOQo-Y5Ap6jPJ09AQQoYgVTWRM1BAAEWL-mvFz5ycH0hRmm5NCbPeOobtnU4DlowQHqTBvvYUa4RMFDKLuj8xe8EhU
fDLQpYGSQaTZPqEKT-wJFTJstOrUXmcCSsUWEgBqJ-EIRAm6E8xnIJhM1JPPITdaKVXxmgS1VsBSSA0jk6U9co74d6dx___LA-
QPepfG9T8TEC8sCiVgVtICcpCGVAbtAYT0Wf2aW3eP_TQW0PApGnYkA4wn153jYkY4wk1h4jXKCIs0Z7emAhTCmrE7WX1ZCQk4
ygMX15CQg4CgMh-OvwNY0t2DB9Qgi3EniSKhkSg9UxpIjSwoESPVaSxeAAAAAAAAAAKcQ7lavU36HcI7lZvM36BAWVCxM0___Z
wrhBwEYQF_fBV8_FBUITQF_fRAFyEBUIz2SXTEgHAjeUaX7c2ipF2o1OntYahN6V7yxmKOLwCkKfXBSgEo3VgEIBaNYNJAQAgA
8AAmGmTMna9KoV6s05ZvV6inbfEsbUUhor2h4JpE9sm1Sm1SWyGGYdAEbT9cIxGUPHyqN1zhkKR9cIrCUPHyqE1zhMcQ9cIp2U
PHywE1zhELQ9cIDDUPHSqB1zhsiDiZIDZgYGC"))
    (U2_good twoFew0_good) (by decide +kernel)

def twoFew1 : List (ℕ × ℕ × ℕ) := (4, 5, 28) :: twoFew0

lemma twoFew1_good : ∀ e ∈ twoFew1, Good2 e := good_cons2 twoFew0_good few_45

/-- `R(5, 5) ≤ 51`. -/
theorem few_55 : Bound ![5, 5] 51 :=
  two_good (mask := 15068199941136449537) (l := unpack 16 (b64% "LEw__J4BTHh0RIIYSHhggJIYsqk0RIIYCCGrKJIYsqErKhbXdQO_t7faLpu_ptkcLpJrp7faLJ3SayacLpJrBXQbQAA4Uax-Mq
0q9ZcfGiXiKtafG3nh4lu-sDvcBBAAAAAAAmjT4zC-s4ZQ6489sePrdGUAgtGmCZEDlMFyIw__nAYEJphSaQJNybpSwDbBgtAw
AgKBPsFA2CADAqtZOGaGDN50lHUQjfHk2mSSvQOZFHIbH4oAkTWxBy2BOKI_L72qr7yBF4k0Xkh6sUCUPp9XotFBCA1Ta_FabR
gA6ujAHh5EAIAgAAAAAxXgLBukQo_e_t83yBhAAC__fCgwS5pZiamI3NpZiaRmWkBGiamoWkpFZghI3NBGighIVF99AAQNOkK9
Z9asVIoEBVmUbsVIoEBVmURrHq-YUtDCAALyIJeh0HycRzO5sTYsCNX0sTO7EGrc0HrYFDCAAAAAAAAAAuOIcYBHWcBTrD-GWv
h1WwAAA___GAjqVXUhYkIhDN8IS4QD7dsncCTUVuGlHQ64K5BkNuSSXq-58kuYksPBrIHP7CjIHR7CKuFNWLU4WqTHpoBXvHho
BXvH_hBuHEEqDwkp8tiBr2vCUEGDQ4AmBArQs24NUOMZDahA9AAxNOIE3zoZQYkAtAQgA8BASE5ZBMvks2oduG9DcVEZqeQbfn
FkZ8LQeG25a1eeAyAXBdjJwq0MFymyXrAotn7tKTb5O1xm2-dqjNPa7ogX202RBvI___HAhWzc-Xk_FN4BQ7D1G7bzMSA0-7bD
UbMjEk93WH31xzm-TKQWYYi4XcgP4Uid42YIyDglr88a4BHgbOwiicIT2-uch04gCURSVoIUYUTwEMdRcCywnEJMlZB7qRYclr
47d1g6vEPowDKg2TvS8CH0ex2p0rE0exLcsdKBNK7ZxuZW_vIVNgRVrLkcjPbg0tnvy6kInseejRqblM3ZBjWA3K7ye_G2Ck_g
9rQxmVyLgCrCyJ6Kc8ILyqSVAAm___CgQ7imVwYFscWhVwyZFirZ03YFMirJnVG9tcWZ03K9tmB8BBAA8ZwSTgrLLNBuu8tE-v
LEt6tk36CdJerL0l45OdQAAgNUwNCySLErqWq5CRxQ0fD6CxapIZvxSbVObNAAAAAA06HAgrfAAAAAAAAw1PAgX_sHAAMmex0B
AwzQVJYpg9Gs0QNFcKB7GMAA9__jAUaIX0IGAxZAAPAxZAAPssHgpAAxZAAPssHgpA0sHgpAMzhMB1-k8aFQcBuXCMWDuXCMWD
KSIhOEuXCMWDKSIhOEKSIhOEF7lOIh2s5AEBFTPsIGtbiePqjHLiR7mg3j64xurvWcN4JDKrFQTgaCVLJ8xizHAEP1SCfsw8BA
xT1XygHDAUJEMAICgaDB4IUcOZXluPp_RbwfzWr2uFgCKxRiF8OND_GSKnNII8ST5-hgw7PNES4TDhEC7unLtHZcK5-zggRWe4
NhlHeTSyMalxkCAkCV87Ch___FAjNSNhKgQFIIPIUBCyDB5hqEyXDkXtorWOLA6qlzCwZBgYV9iwbO4QSR6QrAUkO0KAtaDNFx
6SAsDurY8fB7KG_XQ3rxF1RgFKDvEigBIlg0tNCmAyaiTqw3FB_-pWDOzNxsmWUBgujP2xHnvBWOBkPAyHQOMiMmZQgMIQ_cha
KyiUrh5Lw8FoofQlMO5EncCqEgG1_8Nd-m2cGCAtd72VXa73truw___EAlshAoHLksHYRBksHYRB33JRmIQiEzVBCcFiFLCcFi
FLhygJ7pvIDio4agOE-rBoDh_aQL_YHi58RYOhWxB9cgVcQPHsmYcPAAAAggTxTAhTtTAAAAAAAAAAAjTix_iTex_2DAAAAgyy
4KYyy1KAAAAAAAAAAw23AAo23FA1kSfZZaK1hZ2EUqDzspvUaE6Slp0I0F___nAYc_ZAabAtNOmp-4k0IQaEA2G6jTSjApRAYb
oFkC8MAeG4RvHsGbQxLT8icPGbB6MQODcFuxWgODkzAXhLt2aS-mknBBAAAAAAAAAAAAholIaJZt8_PGaphWKWLXPAAAAAAAAA
AAAUOUzhCAAAAYO0yhCA87_fF4g1UJvxU9T8GT1PZ9TojDvxU9TW_E64Y9TojTuq2gAAwqMWOcWZEd4MHO6BlVGRHOzhjeQZOc
zDKrBAAAQzYAAqxUjBAAAgaM1YAAqGvgAAAAAAAATnXxhVcYktI15ZcYGH2YLqaCAAAQAAAweV_qAACAwXdwKBghbifXIpCE_u
QWNI-dhELR87CB"))
    (U2_good twoFew1_good) (by decide +kernel)

def twoFew : List (ℕ × ℕ × ℕ) := (5, 5, 51) :: twoFew1

lemma twoFew_good : ∀ e ∈ twoFew, Good2 e := good_cons2 twoFew1_good few_55

end LeapsInBounds.Proofs.RamseyPoints
