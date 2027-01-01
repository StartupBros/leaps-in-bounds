import LeapsInBounds.Proofs.Zarankiewicz18.LightsB

namespace LeapsInBounds.Proofs.Zarankiewicz18
/-! Completions of the prefixes 164 to 349 of width 11.
Imports the previous part so that they build one at a time, to limit memory. -/
set_option maxRecDepth 100000
namespace Karp.K11
theorem lightsC : upto (fun f => light S 11 330 (330+1) (2^(330+1)) fd 112 lf p6 [p5,p4,p3,p2,p1,p0]
    (fld 160 A112.front f)) 186 164 = true := by decide +kernel
end Karp.K11
end LeapsInBounds.Proofs.Zarankiewicz18
