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

def capM5S14N39_32 : List Cap := [⟨4, 5, 1216749621083⟩, ⟨1, 5, 3817077202152⟩, ⟨1, 4, 2264914506424⟩, ⟨0, 1, 14357897687452⟩]

def capM5S14N39_33 : List Cap := [⟨3, 4, 1580897443332⟩]

def capM5S14N39_34 : List Cap := [⟨4, 5, 17530720141⟩, ⟨0, 1, 538541666⟩]

def capM5S14N39_35 : List Cap := [⟨1, 5, 1415124045616⟩]

def capM5S14N39_36 : List Cap := [⟨4, 5, 950020835557⟩]

def capM5S14N39_37 : List Cap := [⟨4, 5, 6290200759750⟩, ⟨3, 5, 75240680735⟩, ⟨2, 3, 483868110629⟩, ⟨1, 3, 3139444516215⟩, ⟨1, 2, 15303455248⟩, ⟨0, 1, 522994470872⟩]

def capM5S14N39_38 : List Cap := [⟨3, 4, 3037121077924⟩, ⟨2, 5, 1499016809737⟩, ⟨1, 2, 3553433531735⟩]

def capM5S14N39_39 : List Cap := [⟨4, 5, 3498369039060⟩, ⟨3, 4, 10869878932398⟩, ⟨1, 2, 11640044885896⟩, ⟨0, 5, 3881424447994⟩, ⟨0, 4, 259775858634⟩, ⟨0, 2, 1004804474442⟩]

def capM5S14N39_40 : List Cap := [⟨2, 4, 8320130133201⟩, ⟨1, 2, 181568988677⟩]

def capM5S14N39_41 : List Cap := [⟨4, 5, 3098141527291⟩, ⟨3, 4, 2350565181691⟩, ⟨2, 3, 4443762399804⟩, ⟨1, 2, 22075173056379⟩, ⟨0, 5, 591913228722⟩, ⟨0, 4, 4281629260072⟩, ⟨0, 3, 1957052470343⟩, ⟨0, 2, 163061520840⟩]

def capM5S14N39_42 : List Cap := [⟨4, 5, 1874316879187⟩, ⟨3, 4, 10888399994223⟩, ⟨1, 2, 6837064751730⟩]

def capM5S14N39_43 : List Cap := [⟨3, 4, 84526425189⟩, ⟨2, 4, 162691119394⟩]

def capM5S14N39_44 : List Cap := [⟨4, 5, 967589786063⟩, ⟨3, 4, 7115184032926⟩, ⟨2, 4, 368095935039⟩]

def capM5S14N39_45 : List Cap := [⟨4, 5, 2309353780207⟩, ⟨2, 3, 1735120975156⟩, ⟨1, 2, 1053219115255⟩]

def capM5S14N39_46 : List Cap := [⟨3, 5, 2641159223599⟩, ⟨1, 5, 9459016044189⟩]

def capM5S14N39_47 : List Cap := [⟨3, 4, 1813820808053⟩, ⟨2, 5, 3423821476381⟩, ⟨1, 4, 1862646614431⟩, ⟨0, 5, 340683949221⟩, ⟨0, 4, 2557290717362⟩, ⟨0, 1, 1771366283756⟩]

def capM5S14N39_48 : List Cap := [⟨4, 5, 3904809403305⟩]

def capM5S14N39_49 : List Cap := [⟨4, 5, 7641816931153⟩, ⟨3, 4, 267179031553⟩, ⟨2, 3, 19630021388789⟩, ⟨0, 1, 6716050117464⟩]

def capM5S14N39_50 : List Cap := [⟨4, 5, 5083559347821⟩, ⟨3, 5, 558668353505⟩, ⟨2, 3, 9107223422870⟩, ⟨1, 5, 282548444172⟩, ⟨0, 5, 893898182407⟩, ⟨0, 1, 5566093141702⟩]

def capM5S14N39_51 : List Cap := [⟨4, 5, 5648814460661⟩, ⟨2, 3, 8909320482474⟩, ⟨1, 3, 4370460903108⟩]

def capM5S14N39_52 : List Cap := [⟨3, 4, 27946965871155⟩, ⟨2, 5, 732757919050⟩, ⟨2, 4, 484978491345⟩, ⟨1, 3, 868761941135⟩, ⟨0, 5, 4086710661599⟩, ⟨0, 4, 5160390365585⟩, ⟨0, 2, 8450775729335⟩, ⟨0, 1, 1289851211097⟩]

def capM5S14N39_53 : List Cap := [⟨4, 5, 7466706921457⟩, ⟨2, 3, 13905886829961⟩, ⟨1, 4, 9253667318756⟩, ⟨1, 3, 33046031289015⟩, ⟨0, 5, 10941438389729⟩, ⟨0, 4, 14151414478850⟩, ⟨0, 1, 12448193092313⟩]

def capM5S14N39_54 : List Cap := [⟨4, 5, 3898561223990⟩, ⟨2, 3, 9148650200680⟩, ⟨1, 3, 710435282290⟩, ⟨0, 3, 6921364184680⟩]

def capM5S14N39_55 : List Cap := [⟨4, 5, 2091689922201⟩, ⟨2, 3, 10047251722169⟩, ⟨1, 5, 4942652096575⟩, ⟨0, 5, 2257853006534⟩]

def capM5S14N39_56 : List Cap := [⟨4, 5, 2167806892202⟩, ⟨2, 3, 10963645103325⟩, ⟨1, 5, 6089654353605⟩]

def capM5S14N39_57 : List Cap := [⟨2, 3, 174437758214⟩]

def capM5S14N39_58 : List Cap := [⟨3, 4, 408130943890⟩, ⟨1, 2, 2812454845217⟩, ⟨0, 2, 1605920993247⟩]

def capM5S14N39_59 : List Cap := [⟨2, 3, 199454092164⟩, ⟨1, 5, 1299065625476⟩, ⟨1, 3, 2444021024765⟩, ⟨1, 2, 1084366927660⟩]

def capM5S14N39_60 : List Cap := [⟨1, 4, 118318266436⟩, ⟨1, 3, 10994719370911⟩, ⟨1, 2, 3815250719355⟩, ⟨0, 1, 3006427771345⟩]

def capM5S14N39_61 : List Cap := [⟨3, 4, 1085996413581⟩, ⟨2, 4, 1657962733172⟩, ⟨1, 4, 3151936427293⟩, ⟨0, 5, 914331740234⟩, ⟨0, 2, 2966014550604⟩]

def capM5S14N39_62 : List Cap := [⟨2, 5, 2339566969168⟩]

def capM5S14N39_63 : List Cap := [⟨4, 5, 7160079018776⟩, ⟨3, 4, 266940880100⟩, ⟨2, 3, 59436114444883⟩, ⟨0, 4, 23924082755952⟩, ⟨0, 3, 22567821421098⟩]

def raw_packetM5S14N39_1 : Packet := (plus (plus (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 32) (E5_6[32]?.getD []) capM5S14N39_32) (pageBlock 39 6 4 13 (get S5_6 33) (E5_6[33]?.getD []) capM5S14N39_33)) (plus (pageBlock 39 6 4 13 (get S5_6 34) (E5_6[34]?.getD []) capM5S14N39_34) (pageBlock 39 6 4 13 (get S5_6 35) (E5_6[35]?.getD []) capM5S14N39_35))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 36) (E5_6[36]?.getD []) capM5S14N39_36) (pageBlock 39 6 4 13 (get S5_6 37) (E5_6[37]?.getD []) capM5S14N39_37)) (plus (pageBlock 39 6 4 13 (get S5_6 38) (E5_6[38]?.getD []) capM5S14N39_38) (pageBlock 39 6 4 13 (get S5_6 39) (E5_6[39]?.getD []) capM5S14N39_39)))) (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 40) (E5_6[40]?.getD []) capM5S14N39_40) (pageBlock 39 6 4 13 (get S5_6 41) (E5_6[41]?.getD []) capM5S14N39_41)) (plus (pageBlock 39 6 4 13 (get S5_6 42) (E5_6[42]?.getD []) capM5S14N39_42) (pageBlock 39 6 4 13 (get S5_6 43) (E5_6[43]?.getD []) capM5S14N39_43))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 44) (E5_6[44]?.getD []) capM5S14N39_44) (pageBlock 39 6 4 13 (get S5_6 45) (E5_6[45]?.getD []) capM5S14N39_45)) (plus (pageBlock 39 6 4 13 (get S5_6 46) (E5_6[46]?.getD []) capM5S14N39_46) (pageBlock 39 6 4 13 (get S5_6 47) (E5_6[47]?.getD []) capM5S14N39_47))))) (plus (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 48) (E5_6[48]?.getD []) capM5S14N39_48) (pageBlock 39 6 4 13 (get S5_6 49) (E5_6[49]?.getD []) capM5S14N39_49)) (plus (pageBlock 39 6 4 13 (get S5_6 50) (E5_6[50]?.getD []) capM5S14N39_50) (pageBlock 39 6 4 13 (get S5_6 51) (E5_6[51]?.getD []) capM5S14N39_51))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 52) (E5_6[52]?.getD []) capM5S14N39_52) (pageBlock 39 6 4 13 (get S5_6 53) (E5_6[53]?.getD []) capM5S14N39_53)) (plus (pageBlock 39 6 4 13 (get S5_6 54) (E5_6[54]?.getD []) capM5S14N39_54) (pageBlock 39 6 4 13 (get S5_6 55) (E5_6[55]?.getD []) capM5S14N39_55)))) (plus (plus (plus (pageBlock 39 6 4 13 (get S5_6 56) (E5_6[56]?.getD []) capM5S14N39_56) (pageBlock 39 6 4 13 (get S5_6 57) (E5_6[57]?.getD []) capM5S14N39_57)) (plus (pageBlock 39 6 4 13 (get S5_6 58) (E5_6[58]?.getD []) capM5S14N39_58) (pageBlock 39 6 4 13 (get S5_6 59) (E5_6[59]?.getD []) capM5S14N39_59))) (plus (plus (pageBlock 39 6 4 13 (get S5_6 60) (E5_6[60]?.getD []) capM5S14N39_60) (pageBlock 39 6 4 13 (get S5_6 61) (E5_6[61]?.getD []) capM5S14N39_61)) (plus (pageBlock 39 6 4 13 (get S5_6 62) (E5_6[62]?.getD []) capM5S14N39_62) (pageBlock 39 6 4 13 (get S5_6 63) (E5_6[63]?.getD []) capM5S14N39_63))))))

def packetM5S14N39_1 : Packet := fromPair (eval% toPair (raw_packetM5S14N39_1))

theorem negM5S14N39_1 {A : Mat 39} (h : Avoiding 4 13 A) :
    Nonpos (freq A 7 S5_7) packetM5S14N39_1 := by
  have eq : raw_packetM5S14N39_1 = packetM5S14N39_1 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=32) (by decide) (l:=capM5S14N39_32) (by decide))
    (pages_ok h V5_6 (i:=33) (by decide) (l:=capM5S14N39_33) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=34) (by decide) (l:=capM5S14N39_34) (by decide))
    (pages_ok h V5_6 (i:=35) (by decide) (l:=capM5S14N39_35) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=36) (by decide) (l:=capM5S14N39_36) (by decide))
    (pages_ok h V5_6 (i:=37) (by decide) (l:=capM5S14N39_37) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=38) (by decide) (l:=capM5S14N39_38) (by decide))
    (pages_ok h V5_6 (i:=39) (by decide) (l:=capM5S14N39_39) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=40) (by decide) (l:=capM5S14N39_40) (by decide))
    (pages_ok h V5_6 (i:=41) (by decide) (l:=capM5S14N39_41) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=42) (by decide) (l:=capM5S14N39_42) (by decide))
    (pages_ok h V5_6 (i:=43) (by decide) (l:=capM5S14N39_43) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=44) (by decide) (l:=capM5S14N39_44) (by decide))
    (pages_ok h V5_6 (i:=45) (by decide) (l:=capM5S14N39_45) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=46) (by decide) (l:=capM5S14N39_46) (by decide))
    (pages_ok h V5_6 (i:=47) (by decide) (l:=capM5S14N39_47) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=48) (by decide) (l:=capM5S14N39_48) (by decide))
    (pages_ok h V5_6 (i:=49) (by decide) (l:=capM5S14N39_49) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=50) (by decide) (l:=capM5S14N39_50) (by decide))
    (pages_ok h V5_6 (i:=51) (by decide) (l:=capM5S14N39_51) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=52) (by decide) (l:=capM5S14N39_52) (by decide))
    (pages_ok h V5_6 (i:=53) (by decide) (l:=capM5S14N39_53) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=54) (by decide) (l:=capM5S14N39_54) (by decide))
    (pages_ok h V5_6 (i:=55) (by decide) (l:=capM5S14N39_55) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=56) (by decide) (l:=capM5S14N39_56) (by decide))
    (pages_ok h V5_6 (i:=57) (by decide) (l:=capM5S14N39_57) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=58) (by decide) (l:=capM5S14N39_58) (by decide))
    (pages_ok h V5_6 (i:=59) (by decide) (l:=capM5S14N39_59) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V5_6 (i:=60) (by decide) (l:=capM5S14N39_60) (by decide))
    (pages_ok h V5_6 (i:=61) (by decide) (l:=capM5S14N39_61) (by decide)))
    (Nonpos.plus (pages_ok h V5_6 (i:=62) (by decide) (l:=capM5S14N39_62) (by decide))
    (pages_ok h V5_6 (i:=63) (by decide) (l:=capM5S14N39_63) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
