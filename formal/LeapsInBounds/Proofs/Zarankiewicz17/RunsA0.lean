import LeapsInBounds.Proofs.Zarankiewicz17.SixFacts
import LeapsInBounds.Proofs.Zarankiewicz17.Six106

namespace LeapsInBounds.Proofs.Zarankiewicz17
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K11
theorem r0 : runT 160 A106.front (six go) A106.t0 0 = true := by decide +kernel
theorem r1 : runT 160 A106.front (six go) A106.t1 64 = true := by decide +kernel
theorem r2 : runT 160 A106.front (six go) A106.t2 171 = true := by decide +kernel
theorem r3 : runT 160 A106.front (six go) A106.t3 254 = true := by decide +kernel
theorem up0 : Part 160 A106.front (Fine six go) 0 64 := Part.step Part.nil r0 (by decide +kernel)
theorem up1 : Part 160 A106.front (Fine six go) 0 171 := Part.step up0 r1 (by decide +kernel)
theorem up2 : Part 160 A106.front (Fine six go) 0 254 := Part.step up1 r2 (by decide +kernel)
theorem up3 : Part 160 A106.front (Fine six go) 0 350 := Part.step up2 r3 (by decide +kernel)
end Karp.K11
end LeapsInBounds.Proofs.Zarankiewicz17
