import LeapsInBounds.Proofs.Zarankiewicz18.LightsA

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! Completions of the prefixes 64 to 163 of width 11.
Imports the previous part so that they build one at a time, to limit memory. -/
set_option maxRecDepth 100000
namespace Karp.K11
theorem lightsB : upto (fun f => light S 11 330 (330+1) (2^(330+1)) fd 112 lf p6 [p5,p4,p3,p2,p1,p0]
    (fld 160 A112.front f)) 100 64 = true := by decide +kernel
end Karp.K11
end LeapsInBounds.Proofs.Zarankiewicz18
