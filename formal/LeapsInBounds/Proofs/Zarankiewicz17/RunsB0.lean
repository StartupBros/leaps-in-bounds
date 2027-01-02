import LeapsInBounds.Proofs.Zarankiewicz17.SixFacts
import LeapsInBounds.Proofs.Zarankiewicz17.Six99

namespace LeapsInBounds.Proofs.Zarankiewicz17
set_option maxRecDepth 1000000
set_option Elab.async false
namespace Karp.K10
theorem r0 : runT 160 B99.front (six go) B99.t0 0 = true := by decide +kernel
theorem r1 : runT 160 B99.front (six go) B99.t1 28 = true := by decide +kernel
theorem s2_1 : upto (fun i => go (fld 160 B99.L2 i)) 141 0 = true := by decide +kernel
theorem s2_2 : upto (fun i => go (fld 160 B99.L2 i)) 42 141 = true := by decide +kernel
theorem r2 : runT 160 B99.front (six (skipG go B99.L2 183 B99.T2 B99.P2)) B99.t2 36 = true := by decide +kernel
theorem s3_1 : upto (fun i => go (fld 160 B99.L3 i)) 1 0 = true := by decide +kernel
theorem s3_2 : upto (fun i => go (fld 160 B99.L3 i)) 8 1 = true := by decide +kernel
theorem s3_3 : upto (fun i => go (fld 160 B99.L3 i)) 6 9 = true := by decide +kernel
theorem r3 : runT 160 B99.front (six (skipG go B99.L3 15 B99.T3 B99.P3)) B99.t3 37 = true := by decide +kernel
theorem r4 : runT 160 B99.front (six go) B99.t4 38 = true := by decide +kernel
theorem s5_1 : upto (fun i => go (fld 160 B99.L5 i)) 169 0 = true := by decide +kernel
theorem s5_2 : upto (fun i => go (fld 160 B99.L5 i)) 207 169 = true := by decide +kernel
theorem s5_3 : upto (fun i => go (fld 160 B99.L5 i)) 68 376 = true := by decide +kernel
theorem r5 : runT 160 B99.front (six (skipG go B99.L5 444 B99.T5 B99.P5)) B99.t5 41 = true := by decide +kernel
theorem r6 : runT 160 B99.front (six go) B99.t6 42 = true := by decide +kernel
theorem s7_1 : upto (fun i => go (fld 160 B99.L7 i)) 317 0 = true := by decide +kernel
theorem r7 : runT 160 B99.front (six (skipG go B99.L7 317 B99.T7 B99.P7)) B99.t7 51 = true := by decide +kernel
theorem r8 : runT 160 B99.front (six go) B99.t8 52 = true := by decide +kernel
theorem up0 : Part 160 B99.front (Fine six go) 0 28 := Part.step Part.nil r0 (by decide +kernel)
theorem up1 : Part 160 B99.front (Fine six go) 0 36 := Part.step up0 r1 (by decide +kernel)
theorem up2 : Part 160 B99.front (Fine six go) 0 37 := Part.split up1 ((Goes.nil.step s2_1).step s2_2) r2 (by decide +kernel)
theorem up3 : Part 160 B99.front (Fine six go) 0 38 := Part.split up2 (((Goes.nil.step s3_1).step s3_2).step s3_3) r3 (by decide +kernel)
theorem up4 : Part 160 B99.front (Fine six go) 0 41 := Part.step up3 r4 (by decide +kernel)
theorem up5 : Part 160 B99.front (Fine six go) 0 42 := Part.split up4 (((Goes.nil.step s5_1).step s5_2).step s5_3) r5 (by decide +kernel)
theorem up6 : Part 160 B99.front (Fine six go) 0 51 := Part.step up5 r6 (by decide +kernel)
theorem up7 : Part 160 B99.front (Fine six go) 0 52 := Part.split up6 (Goes.nil.step s7_1) r7 (by decide +kernel)
theorem up8 : Part 160 B99.front (Fine six go) 0 54 := Part.step up7 r8 (by decide +kernel)
end Karp.K10
end LeapsInBounds.Proofs.Zarankiewicz17
