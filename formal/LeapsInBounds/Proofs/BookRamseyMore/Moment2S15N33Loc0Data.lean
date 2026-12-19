module

public import LeapsInBounds.Proofs.BookRamseyMore.Prefixes
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L6

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowM2S15N33Loc0 : List (Cap × ℕ) := [
  (⟨2, 3, 1⟩, 0x80007e5781a980008000765289ae80008000765289ae8000800074488bb88000),
  (⟨2, 3, 8964⟩, 0x800e81c881c88bb88845843484347a0d8845843484347a0d889f80bf80bf7948),
  (⟨2, 3, 5870⟩, 0x7b92807580758bb87d5b87b787b779ec7d5b87b787b779ec76a5776e776e8529),
  (⟨2, 3, 13030⟩, 0x7f61810e810e822b7d157fff7fff833c7d157fff7fff833c74487a687a688368),
  (⟨2, 3, 14683⟩, 0x800078a08760800080008bb87448800080008bb8744880008000872a78d68000)]

def chunkM2S15N33Loc0 : ℕ → Packet :=
  thirdLine 4 E2_5 E2_6 (E2_4[0]?.getD []) (localSum 33 4 1 14 (get S2_4 0) rowM2S15N33Loc0)

end LeapsInBounds.Proofs.BookRamseyMore.Flags
