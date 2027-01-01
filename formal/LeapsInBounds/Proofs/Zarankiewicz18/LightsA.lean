import LeapsInBounds.Proofs.Zarankiewicz18.Eleven

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! Completions of the prefixes 0 to 63 of width 11. -/
set_option maxRecDepth 100000
namespace Karp.K11
theorem lightsA : upto (fun f => light S 11 330 (330+1) (2^(330+1)) fd 112 lf p6 [p5,p4,p3,p2,p1,p0]
    (fld 160 A112.front f)) 64 0 = true := by decide +kernel
end Karp.K11
end LeapsInBounds.Proofs.Zarankiewicz18
