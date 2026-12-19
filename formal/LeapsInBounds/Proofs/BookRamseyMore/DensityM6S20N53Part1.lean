module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas6L6
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def capM6S20N53_32 : List Cap := [⟨4, 5, 3186307522248⟩, ⟨3, 4, 1417685067027⟩, ⟨1, 4, 12765935873138⟩, ⟨0, 1, 631025994280⟩]

def capM6S20N53_33 : List Cap := [⟨3, 4, 495266449527⟩, ⟨0, 5, 1067634476826⟩, ⟨0, 1, 2169762093844⟩]

def capM6S20N53_34 : List Cap := [⟨4, 5, 45098566546⟩]

def capM6S20N53_35 : List Cap := [⟨4, 5, 100536170322⟩, ⟨1, 5, 325456006312⟩]

def capM6S20N53_36 : List Cap := [⟨4, 5, 169118967863⟩]

def capM6S20N53_37 : List Cap := [⟨4, 5, 5480601640436⟩, ⟨3, 5, 484789748079⟩, ⟨1, 2, 433598930714⟩, ⟨0, 1, 533558082958⟩]

def capM6S20N53_38 : List Cap := [⟨3, 4, 847475728869⟩, ⟨2, 5, 123731234825⟩, ⟨1, 2, 384322016827⟩]

def capM6S20N53_39 : List Cap := [⟨2, 4, 165242038116⟩, ⟨0, 5, 2290981758454⟩, ⟨0, 2, 1568375442668⟩]

def capM6S20N53_40 : List Cap := [⟨2, 4, 9356550165368⟩, ⟨1, 2, 151347584649⟩]

def capM6S20N53_41 : List Cap := [⟨4, 5, 2675141995852⟩, ⟨3, 4, 4267539861286⟩, ⟨2, 3, 2100004732910⟩, ⟨1, 2, 5063777493363⟩]

def capM6S20N53_42 : List Cap := [⟨3, 5, 477751298863⟩, ⟨3, 4, 4369250801089⟩, ⟨2, 3, 2408327551834⟩, ⟨1, 2, 12877100120969⟩, ⟨0, 5, 1459609649866⟩, ⟨0, 4, 2209881187337⟩]

def capM6S20N53_43 : List Cap := [⟨0, 5, 1127334238132⟩, ⟨0, 4, 6737457506605⟩]

def capM6S20N53_44 : List Cap := [⟨3, 4, 9716504004115⟩, ⟨2, 4, 621041837722⟩, ⟨0, 5, 323897105685⟩]

def capM6S20N53_45 : List Cap := [⟨4, 5, 2265497910791⟩, ⟨2, 3, 5375557833126⟩, ⟨1, 2, 2483954103370⟩]

def capM6S20N53_46 : List Cap := [⟨3, 5, 524761999620⟩, ⟨1, 5, 5479081353923⟩, ⟨1, 2, 1121130595301⟩, ⟨0, 1, 232753168952⟩]

def capM6S20N53_47 : List Cap := [⟨3, 4, 2010136853827⟩, ⟨2, 5, 6179832719356⟩, ⟨1, 4, 9926477960834⟩, ⟨0, 4, 2797777127702⟩, ⟨0, 1, 3030649306738⟩]

def capM6S20N53_48 : List Cap := [⟨2, 3, 191078831506⟩, ⟨0, 5, 1491124746319⟩]

def capM6S20N53_49 : List Cap := [⟨3, 4, 5162393651295⟩, ⟨2, 3, 11728072523739⟩, ⟨0, 3, 6906589565817⟩]

def capM6S20N53_50 : List Cap := [⟨4, 5, 8149277099291⟩, ⟨3, 5, 1259045644228⟩, ⟨2, 3, 9809930105726⟩, ⟨1, 5, 13124028656304⟩, ⟨0, 5, 8647583259124⟩, ⟨0, 3, 2592151149879⟩, ⟨0, 1, 6046329110232⟩]

def capM6S20N53_51 : List Cap := [⟨4, 5, 3049258302964⟩, ⟨0, 1, 250417596025⟩]

def capM6S20N53_52 : List Cap := [⟨3, 4, 20478420740993⟩, ⟨2, 5, 2030203738904⟩, ⟨1, 5, 7907551206568⟩, ⟨1, 3, 2625995402876⟩, ⟨1, 2, 4903830100408⟩, ⟨0, 5, 3483455311796⟩, ⟨0, 2, 6470065337771⟩, ⟨0, 1, 899257566472⟩]

def capM6S20N53_53 : List Cap := [⟨4, 5, 6373006355068⟩, ⟨2, 3, 13374768119182⟩, ⟨1, 4, 3367333994900⟩, ⟨1, 3, 30574145948080⟩, ⟨0, 5, 9012995232187⟩, ⟨0, 3, 19016139181002⟩]

def capM6S20N53_54 : List Cap := [⟨4, 5, 3116277026364⟩, ⟨2, 3, 6748027590546⟩, ⟨0, 3, 3396351339763⟩, ⟨0, 1, 6454317053314⟩]

def capM6S20N53_55 : List Cap := [⟨3, 4, 177786129348⟩, ⟨2, 3, 10126401870802⟩, ⟨1, 5, 5406089949183⟩, ⟨1, 4, 4729486619552⟩]

def capM6S20N53_56 : List Cap := [⟨2, 3, 1122382027250⟩, ⟨1, 5, 10663059492715⟩, ⟨0, 1, 4458847610572⟩]

def capM6S20N53_57 : List Cap := [⟨2, 3, 1371487882739⟩]

def capM6S20N53_58 : List Cap := [⟨4, 5, 507497357603⟩, ⟨3, 4, 147008465513⟩, ⟨2, 4, 217130180420⟩, ⟨1, 2, 3613491056355⟩, ⟨0, 5, 1145813217687⟩, ⟨0, 2, 2783657267424⟩]

def capM6S20N53_59 : List Cap := [⟨3, 4, 225135588354⟩, ⟨2, 3, 1493893918497⟩, ⟨1, 5, 4962583763049⟩, ⟨1, 4, 490173029454⟩, ⟨1, 2, 1433470855440⟩]

def capM6S20N53_60 : List Cap := [⟨1, 3, 11620085835100⟩, ⟨1, 2, 1096115070807⟩, ⟨0, 1, 62397715976⟩]

def capM6S20N53_61 : List Cap := [⟨2, 4, 2663800346353⟩, ⟨1, 4, 9395678307167⟩, ⟨0, 2, 3919782897654⟩]

def capM6S20N53_62 : List Cap := [⟨2, 5, 3212302590012⟩]

def capM6S20N53_63 : List Cap := [⟨2, 3, 12605352072859⟩, ⟨0, 4, 135790635931⟩, ⟨0, 3, 11941023870135⟩, ⟨0, 2, 5484087093165⟩]

def raw_packetM6S20N53_1 : Packet := (plus (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 32) (E6_6[32]?.getD []) capM6S20N53_32) (pageBlock 53 6 5 19 (get S6_6 33) (E6_6[33]?.getD []) capM6S20N53_33)) (plus (pageBlock 53 6 5 19 (get S6_6 34) (E6_6[34]?.getD []) capM6S20N53_34) (pageBlock 53 6 5 19 (get S6_6 35) (E6_6[35]?.getD []) capM6S20N53_35))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 36) (E6_6[36]?.getD []) capM6S20N53_36) (pageBlock 53 6 5 19 (get S6_6 37) (E6_6[37]?.getD []) capM6S20N53_37)) (plus (pageBlock 53 6 5 19 (get S6_6 38) (E6_6[38]?.getD []) capM6S20N53_38) (pageBlock 53 6 5 19 (get S6_6 39) (E6_6[39]?.getD []) capM6S20N53_39)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 40) (E6_6[40]?.getD []) capM6S20N53_40) (pageBlock 53 6 5 19 (get S6_6 41) (E6_6[41]?.getD []) capM6S20N53_41)) (plus (pageBlock 53 6 5 19 (get S6_6 42) (E6_6[42]?.getD []) capM6S20N53_42) (pageBlock 53 6 5 19 (get S6_6 43) (E6_6[43]?.getD []) capM6S20N53_43))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 44) (E6_6[44]?.getD []) capM6S20N53_44) (pageBlock 53 6 5 19 (get S6_6 45) (E6_6[45]?.getD []) capM6S20N53_45)) (plus (pageBlock 53 6 5 19 (get S6_6 46) (E6_6[46]?.getD []) capM6S20N53_46) (pageBlock 53 6 5 19 (get S6_6 47) (E6_6[47]?.getD []) capM6S20N53_47))))) (plus (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 48) (E6_6[48]?.getD []) capM6S20N53_48) (pageBlock 53 6 5 19 (get S6_6 49) (E6_6[49]?.getD []) capM6S20N53_49)) (plus (pageBlock 53 6 5 19 (get S6_6 50) (E6_6[50]?.getD []) capM6S20N53_50) (pageBlock 53 6 5 19 (get S6_6 51) (E6_6[51]?.getD []) capM6S20N53_51))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 52) (E6_6[52]?.getD []) capM6S20N53_52) (pageBlock 53 6 5 19 (get S6_6 53) (E6_6[53]?.getD []) capM6S20N53_53)) (plus (pageBlock 53 6 5 19 (get S6_6 54) (E6_6[54]?.getD []) capM6S20N53_54) (pageBlock 53 6 5 19 (get S6_6 55) (E6_6[55]?.getD []) capM6S20N53_55)))) (plus (plus (plus (pageBlock 53 6 5 19 (get S6_6 56) (E6_6[56]?.getD []) capM6S20N53_56) (pageBlock 53 6 5 19 (get S6_6 57) (E6_6[57]?.getD []) capM6S20N53_57)) (plus (pageBlock 53 6 5 19 (get S6_6 58) (E6_6[58]?.getD []) capM6S20N53_58) (pageBlock 53 6 5 19 (get S6_6 59) (E6_6[59]?.getD []) capM6S20N53_59))) (plus (plus (pageBlock 53 6 5 19 (get S6_6 60) (E6_6[60]?.getD []) capM6S20N53_60) (pageBlock 53 6 5 19 (get S6_6 61) (E6_6[61]?.getD []) capM6S20N53_61)) (plus (pageBlock 53 6 5 19 (get S6_6 62) (E6_6[62]?.getD []) capM6S20N53_62) (pageBlock 53 6 5 19 (get S6_6 63) (E6_6[63]?.getD []) capM6S20N53_63))))))

def packetM6S20N53_1 : Packet := fromPair (eval% toPair (raw_packetM6S20N53_1))

theorem negM6S20N53_1 {A : Mat 53} (h : Avoiding 5 19 A) :
    Nonpos (freq A 7 S6_7) packetM6S20N53_1 := by
  have eq : raw_packetM6S20N53_1 = packetM6S20N53_1 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=32) (by decide) (l:=capM6S20N53_32) (by decide))
    (pages_ok h V6_6 (i:=33) (by decide) (l:=capM6S20N53_33) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=34) (by decide) (l:=capM6S20N53_34) (by decide))
    (pages_ok h V6_6 (i:=35) (by decide) (l:=capM6S20N53_35) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=36) (by decide) (l:=capM6S20N53_36) (by decide))
    (pages_ok h V6_6 (i:=37) (by decide) (l:=capM6S20N53_37) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=38) (by decide) (l:=capM6S20N53_38) (by decide))
    (pages_ok h V6_6 (i:=39) (by decide) (l:=capM6S20N53_39) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=40) (by decide) (l:=capM6S20N53_40) (by decide))
    (pages_ok h V6_6 (i:=41) (by decide) (l:=capM6S20N53_41) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=42) (by decide) (l:=capM6S20N53_42) (by decide))
    (pages_ok h V6_6 (i:=43) (by decide) (l:=capM6S20N53_43) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=44) (by decide) (l:=capM6S20N53_44) (by decide))
    (pages_ok h V6_6 (i:=45) (by decide) (l:=capM6S20N53_45) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=46) (by decide) (l:=capM6S20N53_46) (by decide))
    (pages_ok h V6_6 (i:=47) (by decide) (l:=capM6S20N53_47) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=48) (by decide) (l:=capM6S20N53_48) (by decide))
    (pages_ok h V6_6 (i:=49) (by decide) (l:=capM6S20N53_49) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=50) (by decide) (l:=capM6S20N53_50) (by decide))
    (pages_ok h V6_6 (i:=51) (by decide) (l:=capM6S20N53_51) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=52) (by decide) (l:=capM6S20N53_52) (by decide))
    (pages_ok h V6_6 (i:=53) (by decide) (l:=capM6S20N53_53) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=54) (by decide) (l:=capM6S20N53_54) (by decide))
    (pages_ok h V6_6 (i:=55) (by decide) (l:=capM6S20N53_55) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=56) (by decide) (l:=capM6S20N53_56) (by decide))
    (pages_ok h V6_6 (i:=57) (by decide) (l:=capM6S20N53_57) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=58) (by decide) (l:=capM6S20N53_58) (by decide))
    (pages_ok h V6_6 (i:=59) (by decide) (l:=capM6S20N53_59) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=60) (by decide) (l:=capM6S20N53_60) (by decide))
    (pages_ok h V6_6 (i:=61) (by decide) (l:=capM6S20N53_61) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=62) (by decide) (l:=capM6S20N53_62) (by decide))
    (pages_ok h V6_6 (i:=63) (by decide) (l:=capM6S20N53_63) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
