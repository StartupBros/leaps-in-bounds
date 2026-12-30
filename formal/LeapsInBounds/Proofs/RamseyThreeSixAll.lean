import LeapsInBounds.Proofs.RamseyThreeSixPack
import LeapsInBounds.Proofs.RamseyThreeSixCov1
import LeapsInBounds.Proofs.RamseyThreeSixCov2
import LeapsInBounds.Proofs.RamseyThreeSixCov3
import LeapsInBounds.Proofs.RamseyThreeSixCov4

/-! All colorings of six points are covered. -/

namespace LeapsInBounds.Proofs.RamseyPoints

theorem covOk_all : ∀ a < 792, covOk a = true := fun a ha =>
  allFrom_iff.1 (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append (allFrom_append covOk0 covOk33) covOk66) covOk99) covOk132) covOk165) covOk198) covOk231) covOk264) covOk297) covOk330) covOk363) covOk396) covOk429) covOk462) covOk495) covOk528) covOk561) covOk594) covOk627) covOk660) covOk693) covOk726) covOk759) a (Nat.zero_le _) (by omega)

end LeapsInBounds.Proofs.RamseyPoints
