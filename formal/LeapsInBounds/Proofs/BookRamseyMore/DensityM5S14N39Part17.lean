module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas5L6
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def wM5S14N39_23 : List (ℕ × ℕ) := [
    (326447, 0x87d084e484e4831e84e4831e806e810f84e4806e831e810f806e7ee17ee17f6284e4806e806e7ee1831e810f7ee17f62831e7ee1810f7f62810f7f627f627d86)]

def wM5S14N39_24 : List (ℕ × ℕ) := [
    (145564, 0x800082a782a78296786d7830783079aa800086c27b1280417f76803d7f817eef80007b1286c280417f767f81803d7eef8000829f829f830a7f0b813681367dff),
    (3217389, 0x800083047cfc8000800081cb7e358000783081f87fd881987fc97f307f48811187d080287e087e68803780b880d07eef80007f0a80f68000800080e37f1d8000),
    (51687, 0x80007f567f567e28870382f182f1852e78307af5816481c97efb81767e577d81783081647af581c97efb7e5781767d817bf8825e825e7e95817e807280728147),
    (427555, 0x8000797b8685800080007b6f84918000783081a4804d7fc47e0685547e997e3e87d07fb37e5c803c81fa81677aac81c2800085bc7a44800080007ce6831a8000),
    (868733, 0x80007f7a7f7a80267a2b7a2a7a2a7bd485f882ad8187804980f07e107e3b7ec485f8818782ad804980f07e3b7e107ec487d0839083908062857c80de80de7f1f),
    (164854, 0x84957eed7eed7f5e87d0818b818b81477ead7b1c81b9821d7f2d80057f457fda7ead81b97b1c821d7f2d7f4580057fda807c80cf80cf7cb080118036803680bb),
    (1576737, 0x800078bd874380008000794486bc8000857580837ec8804a7cd38308801f80b87a8b81387f7d7fb6832d7fe17cf87f48800087d07830800080007f5b80a58000),
    (2792087, 0x78307f1e7f1e7f1481ed800c800c807b7f397ec77fbd7fc0819c7f6980e6811c7f397fbd7ec77fc0819c80e67f69811c7e0d7f207f207fb281a57f817f817fe0),
    (196665, 0x8000793f86c1800080007e70819080007e0e783084df7fee7adb7c117eef7efd81f27b2187d080128525811183ef8103800079af8651800080007cdc83248000)]

def raw_packetM5S14N39_17 : Packet := (plus (sqBlock 39 5 E5_6 (E5_5[23]?.getD []) wM5S14N39_23) (sqBlock 39 5 E5_6 (E5_5[24]?.getD []) wM5S14N39_24))

def packetM5S14N39_17 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_17))

theorem negM5S14N39_17 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_17 := by
  have eq : raw_packetM5S14N39_17 = packetM5S14N39_17 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (squares_ok h V5_5 V5_6 (i:=23) (by decide) (by decide) wM5S14N39_23)
    (squares_ok h V5_5 V5_6 (i:=24) (by decide) (by decide) wM5S14N39_24))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
