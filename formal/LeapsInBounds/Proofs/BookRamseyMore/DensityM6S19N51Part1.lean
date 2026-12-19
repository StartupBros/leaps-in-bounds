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

def capM6S19N51_33 : List Cap := [⟨3, 4, 199291156608⟩, ⟨1, 5, 914546872⟩, ⟨1, 4, 1670317623533⟩, ⟨0, 5, 2485481997004⟩]

def capM6S19N51_34 : List Cap := [⟨4, 5, 20031437085⟩, ⟨0, 1, 11969515130⟩]

def capM6S19N51_35 : List Cap := [⟨4, 5, 748279902715⟩, ⟨1, 5, 350126536705⟩]

def capM6S19N51_36 : List Cap := [⟨4, 5, 592575643983⟩]

def capM6S19N51_37 : List Cap := [⟨4, 5, 3886983539347⟩, ⟨2, 3, 127958485091⟩, ⟨1, 3, 547740894491⟩, ⟨1, 2, 63088469185⟩]

def capM6S19N51_38 : List Cap := [⟨4, 5, 561953451118⟩, ⟨3, 4, 1667863914276⟩, ⟨2, 4, 1329392093871⟩, ⟨1, 2, 6517462645099⟩]

def capM6S19N51_39 : List Cap := [⟨3, 4, 4386713755864⟩, ⟨2, 4, 1622108074556⟩, ⟨0, 5, 2335071580699⟩]

def capM6S19N51_40 : List Cap := [⟨2, 5, 573029259208⟩, ⟨2, 4, 4860386537064⟩, ⟨1, 2, 417748032700⟩, ⟨0, 4, 152530673207⟩]

def capM6S19N51_41 : List Cap := [⟨4, 5, 2129435231541⟩, ⟨3, 4, 2886891090812⟩, ⟨2, 5, 140139958809⟩, ⟨2, 3, 2546884762415⟩, ⟨1, 2, 14914628076558⟩, ⟨0, 5, 1508569273252⟩, ⟨0, 4, 2347155018745⟩]

def capM6S19N51_42 : List Cap := [⟨4, 5, 190991962850⟩, ⟨3, 5, 1182349524161⟩, ⟨3, 4, 4429036159211⟩, ⟨2, 3, 21503614188⟩, ⟨1, 2, 6277525019826⟩, ⟨0, 5, 1127371591317⟩, ⟨0, 4, 2064309326954⟩, ⟨0, 3, 923466464975⟩]

def capM6S19N51_43 : List Cap := [⟨3, 4, 4626566344537⟩, ⟨0, 5, 569363728100⟩, ⟨0, 4, 4596173505132⟩]

def capM6S19N51_44 : List Cap := [⟨3, 4, 2761729973000⟩, ⟨0, 4, 2253009442759⟩]

def capM6S19N51_45 : List Cap := [⟨4, 5, 2050472472883⟩, ⟨1, 2, 725186792692⟩]

def capM6S19N51_46 : List Cap := [⟨1, 5, 4111585126281⟩, ⟨1, 4, 1164219896086⟩, ⟨0, 1, 254795862872⟩]

def capM6S19N51_47 : List Cap := [⟨3, 4, 1293062124394⟩, ⟨2, 5, 1750237725104⟩, ⟨2, 4, 784294241519⟩, ⟨1, 4, 1925885349355⟩, ⟨0, 5, 109300245593⟩, ⟨0, 4, 1840393752008⟩, ⟨0, 1, 2146359598372⟩]

def capM6S19N51_48 : List Cap := [⟨4, 5, 1267012616397⟩, ⟨3, 5, 834180214993⟩, ⟨2, 3, 12440447900953⟩, ⟨0, 3, 797838148453⟩]

def capM6S19N51_49 : List Cap := [⟨4, 5, 979189840927⟩, ⟨3, 5, 1509136192226⟩, ⟨3, 4, 3291650392125⟩, ⟨2, 3, 13329014508325⟩, ⟨1, 5, 1995101894629⟩, ⟨0, 5, 1138683697687⟩, ⟨0, 4, 287995781537⟩, ⟨0, 3, 7487649412534⟩, ⟨0, 1, 3496307483155⟩]

def capM6S19N51_50 : List Cap := [⟨4, 5, 2879946922172⟩, ⟨2, 3, 6216869396857⟩, ⟨1, 5, 3332039761493⟩, ⟨0, 3, 753631105707⟩, ⟨0, 1, 3671097064393⟩]

def capM6S19N51_51 : List Cap := [⟨4, 5, 12392859558168⟩, ⟨3, 5, 8878365536226⟩, ⟨2, 3, 4100557244508⟩, ⟨1, 3, 18212346621412⟩, ⟨0, 1, 6171080626757⟩]

def capM6S19N51_52 : List Cap := [⟨3, 4, 14054253212934⟩, ⟨1, 5, 2112958506336⟩, ⟨1, 4, 1292679066569⟩, ⟨1, 3, 1435533985629⟩, ⟨0, 5, 634277204534⟩, ⟨0, 4, 3084961806877⟩, ⟨0, 2, 4847274985959⟩]

def capM6S19N51_53 : List Cap := [⟨4, 5, 3189614074062⟩, ⟨2, 3, 12034122434207⟩, ⟨1, 4, 2239938713881⟩, ⟨1, 3, 40095743732970⟩, ⟨0, 5, 2711680745737⟩, ⟨0, 3, 11551121052344⟩]

def capM6S19N51_54 : List Cap := [⟨4, 5, 2030677885366⟩, ⟨2, 3, 7594157084020⟩, ⟨1, 3, 373475088133⟩, ⟨0, 3, 8878613900628⟩, ⟨0, 1, 1111755058261⟩]

def capM6S19N51_55 : List Cap := [⟨2, 3, 10401627457801⟩, ⟨1, 5, 1392827737895⟩, ⟨1, 4, 372833261897⟩]

def capM6S19N51_56 : List Cap := [⟨2, 3, 8606923218637⟩, ⟨1, 5, 1302821945305⟩, ⟨0, 1, 330026797830⟩]

def capM6S19N51_57 : List Cap := [⟨3, 4, 175957223760⟩, ⟨2, 3, 883899845565⟩]

def capM6S19N51_58 : List Cap := [⟨2, 5, 667847706897⟩, ⟨2, 4, 1121421691921⟩, ⟨2, 3, 75173071182⟩, ⟨1, 2, 901140633239⟩, ⟨0, 5, 232828422912⟩, ⟨0, 2, 637217790668⟩]

def capM6S19N51_59 : List Cap := [⟨2, 3, 48864231820⟩, ⟨1, 5, 346462868184⟩, ⟨1, 3, 655066783618⟩]

def capM6S19N51_60 : List Cap := [⟨2, 4, 272989869966⟩, ⟨1, 3, 5862553709732⟩, ⟨0, 1, 1726902033542⟩]

def capM6S19N51_61 : List Cap := [⟨3, 4, 33359623323⟩, ⟨1, 4, 4208183915761⟩, ⟨0, 2, 1115731864811⟩]

def capM6S19N51_62 : List Cap := [⟨1, 2, 327563582595⟩]

def capM6S19N51_63 : List Cap := [⟨3, 4, 4452058468361⟩, ⟨2, 5, 662197849735⟩, ⟨2, 4, 2672684785495⟩, ⟨2, 3, 22603999063823⟩, ⟨0, 4, 6626712264109⟩, ⟨0, 3, 16785149536976⟩, ⟨0, 2, 9992090177507⟩]

def capM6S19N51_64 : List Cap := [⟨2, 5, 143720397305⟩, ⟨2, 4, 4939724854361⟩, ⟨2, 3, 1965331031200⟩, ⟨1, 3, 7031742141116⟩, ⟨0, 5, 525679255803⟩]

def raw_packetM6S19N51_1 : Packet := (plus (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 33) (E6_6[33]?.getD []) capM6S19N51_33) (pageBlock 51 6 5 18 (get S6_6 34) (E6_6[34]?.getD []) capM6S19N51_34)) (plus (pageBlock 51 6 5 18 (get S6_6 35) (E6_6[35]?.getD []) capM6S19N51_35) (pageBlock 51 6 5 18 (get S6_6 36) (E6_6[36]?.getD []) capM6S19N51_36))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 37) (E6_6[37]?.getD []) capM6S19N51_37) (pageBlock 51 6 5 18 (get S6_6 38) (E6_6[38]?.getD []) capM6S19N51_38)) (plus (pageBlock 51 6 5 18 (get S6_6 39) (E6_6[39]?.getD []) capM6S19N51_39) (pageBlock 51 6 5 18 (get S6_6 40) (E6_6[40]?.getD []) capM6S19N51_40)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 41) (E6_6[41]?.getD []) capM6S19N51_41) (pageBlock 51 6 5 18 (get S6_6 42) (E6_6[42]?.getD []) capM6S19N51_42)) (plus (pageBlock 51 6 5 18 (get S6_6 43) (E6_6[43]?.getD []) capM6S19N51_43) (pageBlock 51 6 5 18 (get S6_6 44) (E6_6[44]?.getD []) capM6S19N51_44))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 45) (E6_6[45]?.getD []) capM6S19N51_45) (pageBlock 51 6 5 18 (get S6_6 46) (E6_6[46]?.getD []) capM6S19N51_46)) (plus (pageBlock 51 6 5 18 (get S6_6 47) (E6_6[47]?.getD []) capM6S19N51_47) (pageBlock 51 6 5 18 (get S6_6 48) (E6_6[48]?.getD []) capM6S19N51_48))))) (plus (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 49) (E6_6[49]?.getD []) capM6S19N51_49) (pageBlock 51 6 5 18 (get S6_6 50) (E6_6[50]?.getD []) capM6S19N51_50)) (plus (pageBlock 51 6 5 18 (get S6_6 51) (E6_6[51]?.getD []) capM6S19N51_51) (pageBlock 51 6 5 18 (get S6_6 52) (E6_6[52]?.getD []) capM6S19N51_52))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 53) (E6_6[53]?.getD []) capM6S19N51_53) (pageBlock 51 6 5 18 (get S6_6 54) (E6_6[54]?.getD []) capM6S19N51_54)) (plus (pageBlock 51 6 5 18 (get S6_6 55) (E6_6[55]?.getD []) capM6S19N51_55) (pageBlock 51 6 5 18 (get S6_6 56) (E6_6[56]?.getD []) capM6S19N51_56)))) (plus (plus (plus (pageBlock 51 6 5 18 (get S6_6 57) (E6_6[57]?.getD []) capM6S19N51_57) (pageBlock 51 6 5 18 (get S6_6 58) (E6_6[58]?.getD []) capM6S19N51_58)) (plus (pageBlock 51 6 5 18 (get S6_6 59) (E6_6[59]?.getD []) capM6S19N51_59) (pageBlock 51 6 5 18 (get S6_6 60) (E6_6[60]?.getD []) capM6S19N51_60))) (plus (plus (pageBlock 51 6 5 18 (get S6_6 61) (E6_6[61]?.getD []) capM6S19N51_61) (pageBlock 51 6 5 18 (get S6_6 62) (E6_6[62]?.getD []) capM6S19N51_62)) (plus (pageBlock 51 6 5 18 (get S6_6 63) (E6_6[63]?.getD []) capM6S19N51_63) (pageBlock 51 6 5 18 (get S6_6 64) (E6_6[64]?.getD []) capM6S19N51_64))))))

def packetM6S19N51_1 : Packet := fromPair (eval% toPair (raw_packetM6S19N51_1))

theorem negM6S19N51_1 {A : Mat 51} (h : Avoiding 5 18 A) :
    Nonpos (freq A 7 S6_7) packetM6S19N51_1 := by
  have eq : raw_packetM6S19N51_1 = packetM6S19N51_1 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=33) (by decide) (l:=capM6S19N51_33) (by decide))
    (pages_ok h V6_6 (i:=34) (by decide) (l:=capM6S19N51_34) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=35) (by decide) (l:=capM6S19N51_35) (by decide))
    (pages_ok h V6_6 (i:=36) (by decide) (l:=capM6S19N51_36) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=37) (by decide) (l:=capM6S19N51_37) (by decide))
    (pages_ok h V6_6 (i:=38) (by decide) (l:=capM6S19N51_38) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=39) (by decide) (l:=capM6S19N51_39) (by decide))
    (pages_ok h V6_6 (i:=40) (by decide) (l:=capM6S19N51_40) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=41) (by decide) (l:=capM6S19N51_41) (by decide))
    (pages_ok h V6_6 (i:=42) (by decide) (l:=capM6S19N51_42) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=43) (by decide) (l:=capM6S19N51_43) (by decide))
    (pages_ok h V6_6 (i:=44) (by decide) (l:=capM6S19N51_44) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=45) (by decide) (l:=capM6S19N51_45) (by decide))
    (pages_ok h V6_6 (i:=46) (by decide) (l:=capM6S19N51_46) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=47) (by decide) (l:=capM6S19N51_47) (by decide))
    (pages_ok h V6_6 (i:=48) (by decide) (l:=capM6S19N51_48) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=49) (by decide) (l:=capM6S19N51_49) (by decide))
    (pages_ok h V6_6 (i:=50) (by decide) (l:=capM6S19N51_50) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=51) (by decide) (l:=capM6S19N51_51) (by decide))
    (pages_ok h V6_6 (i:=52) (by decide) (l:=capM6S19N51_52) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=53) (by decide) (l:=capM6S19N51_53) (by decide))
    (pages_ok h V6_6 (i:=54) (by decide) (l:=capM6S19N51_54) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=55) (by decide) (l:=capM6S19N51_55) (by decide))
    (pages_ok h V6_6 (i:=56) (by decide) (l:=capM6S19N51_56) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=57) (by decide) (l:=capM6S19N51_57) (by decide))
    (pages_ok h V6_6 (i:=58) (by decide) (l:=capM6S19N51_58) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=59) (by decide) (l:=capM6S19N51_59) (by decide))
    (pages_ok h V6_6 (i:=60) (by decide) (l:=capM6S19N51_60) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V6_6 (i:=61) (by decide) (l:=capM6S19N51_61) (by decide))
    (pages_ok h V6_6 (i:=62) (by decide) (l:=capM6S19N51_62) (by decide)))
    (Nonpos.plus (pages_ok h V6_6 (i:=63) (by decide) (l:=capM6S19N51_63) (by decide))
    (pages_ok h V6_6 (i:=64) (by decide) (l:=capM6S19N51_64) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
