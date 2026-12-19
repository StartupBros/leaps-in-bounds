module

public import LeapsInBounds.Proofs.BookRamseyMore.Blocks
public import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7
public import LeapsInBounds.Proofs.BookRamseyMore.Subtotals
import Mathlib.Tactic.Eval
meta import LeapsInBounds.Proofs.BookRamseyMore.Blocks
meta import LeapsInBounds.Proofs.BookRamseyMore.Atlas2L7
meta import LeapsInBounds.Proofs.BookRamseyMore.Subtotals

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyMore.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

def cap35_191 : List Cap := [⟨2, 5, 12087311019580⟩]

def cap35_192 : List Cap := [⟨2, 5, 285397190457⟩]

def cap35_194 : List Cap := [⟨1, 3, 650784038747⟩, ⟨3, 5, 2636252143968⟩, ⟨5, 6, 1566543017539⟩]

def cap35_195 : List Cap := [⟨1, 6, 1920965890349⟩]

def cap35_197 : List Cap := [⟨4, 5, 548470378271⟩, ⟨2, 6, 1344511014531⟩, ⟨2, 3, 2022343887294⟩, ⟨5, 6, 1757355762883⟩, ⟨1, 4, 3922443924144⟩, ⟨0, 2, 5219896618907⟩, ⟨0, 4, 3374164820554⟩, ⟨2, 4, 7266852125774⟩]

def cap35_198 : List Cap := [⟨0, 5, 1811649221347⟩, ⟨1, 6, 2311745314951⟩, ⟨0, 2, 2638905697131⟩, ⟨2, 6, 14327140136378⟩]

def cap35_199 : List Cap := [⟨2, 6, 1189127036413⟩, ⟨2, 5, 2062667995307⟩, ⟨3, 6, 2119526188716⟩, ⟨0, 1, 7310419598108⟩, ⟨0, 2, 25577028263123⟩]

def cap35_200 : List Cap := [⟨2, 6, 724531787883⟩, ⟨1, 4, 43542414414079⟩]

def cap35_203 : List Cap := [⟨0, 4, 13671503299354⟩]

def cap35_204 : List Cap := [⟨2, 6, 423460698565⟩]

def cap35_205 : List Cap := [⟨1, 5, 192386272030⟩, ⟨0, 1, 1233667848548⟩]

def cap35_206 : List Cap := [⟨3, 5, 82585288344⟩, ⟨1, 5, 248583102039⟩]

def cap35_207 : List Cap := [⟨3, 4, 2175889555554⟩, ⟨2, 3, 1379079551826⟩, ⟨4, 5, 1900352889001⟩, ⟨1, 6, 6005407515230⟩]

def cap35_210 : List Cap := [⟨3, 4, 3868773389330⟩, ⟨1, 2, 6511945089647⟩, ⟨1, 3, 23173829057778⟩]

def cap35_211 : List Cap := [⟨3, 6, 8233603183197⟩, ⟨2, 3, 9987941227090⟩, ⟨0, 1, 19008042109118⟩]

def cap35_212 : List Cap := [⟨3, 6, 67401495484⟩, ⟨5, 6, 6087116274987⟩, ⟨2, 3, 10549034080303⟩, ⟨0, 1, 12558409064406⟩]

def cap35_213 : List Cap := [⟨3, 6, 379637114802⟩, ⟨1, 2, 512560130982⟩]

def cap35_214 : List Cap := [⟨1, 3, 532666862650⟩, ⟨4, 5, 1014501517915⟩, ⟨5, 6, 1185878764016⟩, ⟨3, 5, 2322151429548⟩, ⟨0, 5, 2344964796623⟩, ⟨0, 1, 3335961094541⟩, ⟨1, 6, 3258482875789⟩]

def cap35_215 : List Cap := [⟨2, 6, 299444167828⟩, ⟨2, 4, 534833626904⟩, ⟨1, 4, 3250765733072⟩, ⟨5, 6, 3944447879207⟩]

def cap35_216 : List Cap := [⟨3, 4, 4389081100681⟩, ⟨0, 4, 5010575255927⟩, ⟨2, 3, 23168250920926⟩]

def cap35_217 : List Cap := [⟨0, 4, 629806863482⟩, ⟨1, 2, 748441203063⟩, ⟨2, 4, 2447163795167⟩]

def cap35_218 : List Cap := [⟨4, 5, 435729721353⟩]

def cap35_219 : List Cap := [⟨1, 3, 50339330052⟩, ⟨2, 3, 123925828412⟩, ⟨4, 5, 284592856275⟩, ⟨1, 2, 427675986493⟩]

def cap35_220 : List Cap := [⟨2, 6, 1955291912772⟩]

def cap35_221 : List Cap := [⟨1, 6, 1061229759412⟩, ⟨2, 4, 1309309735181⟩, ⟨1, 3, 1680795410772⟩, ⟨4, 5, 2253384451094⟩, ⟨5, 6, 6873915816944⟩]

def cap35_222 : List Cap := [⟨3, 4, 391186296202⟩, ⟨4, 5, 1012539632901⟩, ⟨2, 6, 7856450402923⟩]

def cap35_223 : List Cap := [⟨3, 6, 61559341302⟩, ⟨1, 5, 203660790725⟩, ⟨0, 3, 365729616183⟩, ⟨0, 1, 7545400775351⟩]

def cap35_224 : List Cap := [⟨4, 6, 34421712926880⟩]

def cap35_225 : List Cap := [⟨2, 3, 2311937080180⟩, ⟨4, 5, 3576549226672⟩, ⟨1, 6, 53121702906984⟩]

def cap35_226 : List Cap := [⟨1, 6, 260226740267⟩, ⟨2, 3, 310937336068⟩]

def cap35_227 : List Cap := [⟨0, 1, 1692165505481⟩, ⟨1, 6, 1734589312730⟩, ⟨1, 4, 3125730214528⟩, ⟨1, 2, 5427108781879⟩, ⟨1, 3, 6409845480638⟩, ⟨4, 5, 3809026859927⟩]

def cap35_228 : List Cap := [⟨1, 5, 426007962785⟩, ⟨0, 1, 1146103170907⟩, ⟨0, 3, 11879123979191⟩]

def raw_packet35_5 : Packet := (plus (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 191) (E2_7[191]?.getD []) cap35_191) (pageBlock 35 7 1 15 (get S2_7 192) (E2_7[192]?.getD []) cap35_192)) (plus (pageBlock 35 7 1 15 (get S2_7 194) (E2_7[194]?.getD []) cap35_194) (pageBlock 35 7 1 15 (get S2_7 195) (E2_7[195]?.getD []) cap35_195))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 197) (E2_7[197]?.getD []) cap35_197) (pageBlock 35 7 1 15 (get S2_7 198) (E2_7[198]?.getD []) cap35_198)) (plus (pageBlock 35 7 1 15 (get S2_7 199) (E2_7[199]?.getD []) cap35_199) (pageBlock 35 7 1 15 (get S2_7 200) (E2_7[200]?.getD []) cap35_200)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 203) (E2_7[203]?.getD []) cap35_203) (pageBlock 35 7 1 15 (get S2_7 204) (E2_7[204]?.getD []) cap35_204)) (plus (pageBlock 35 7 1 15 (get S2_7 205) (E2_7[205]?.getD []) cap35_205) (pageBlock 35 7 1 15 (get S2_7 206) (E2_7[206]?.getD []) cap35_206))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 207) (E2_7[207]?.getD []) cap35_207) (pageBlock 35 7 1 15 (get S2_7 210) (E2_7[210]?.getD []) cap35_210)) (plus (pageBlock 35 7 1 15 (get S2_7 211) (E2_7[211]?.getD []) cap35_211) (pageBlock 35 7 1 15 (get S2_7 212) (E2_7[212]?.getD []) cap35_212))))) (plus (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 213) (E2_7[213]?.getD []) cap35_213) (pageBlock 35 7 1 15 (get S2_7 214) (E2_7[214]?.getD []) cap35_214)) (plus (pageBlock 35 7 1 15 (get S2_7 215) (E2_7[215]?.getD []) cap35_215) (pageBlock 35 7 1 15 (get S2_7 216) (E2_7[216]?.getD []) cap35_216))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 217) (E2_7[217]?.getD []) cap35_217) (pageBlock 35 7 1 15 (get S2_7 218) (E2_7[218]?.getD []) cap35_218)) (plus (pageBlock 35 7 1 15 (get S2_7 219) (E2_7[219]?.getD []) cap35_219) (pageBlock 35 7 1 15 (get S2_7 220) (E2_7[220]?.getD []) cap35_220)))) (plus (plus (plus (pageBlock 35 7 1 15 (get S2_7 221) (E2_7[221]?.getD []) cap35_221) (pageBlock 35 7 1 15 (get S2_7 222) (E2_7[222]?.getD []) cap35_222)) (plus (pageBlock 35 7 1 15 (get S2_7 223) (E2_7[223]?.getD []) cap35_223) (pageBlock 35 7 1 15 (get S2_7 224) (E2_7[224]?.getD []) cap35_224))) (plus (plus (pageBlock 35 7 1 15 (get S2_7 225) (E2_7[225]?.getD []) cap35_225) (pageBlock 35 7 1 15 (get S2_7 226) (E2_7[226]?.getD []) cap35_226)) (plus (pageBlock 35 7 1 15 (get S2_7 227) (E2_7[227]?.getD []) cap35_227) (pageBlock 35 7 1 15 (get S2_7 228) (E2_7[228]?.getD []) cap35_228))))))

def packet35_5 : Packet := fromPair (eval% toPair (raw_packet35_5))

theorem neg35_5 {A : Mat 35} (h : Avoiding 1 15 A) :
    Nonpos (freq A 8 S2_8) packet35_5 := by
  have eq : raw_packet35_5 = packet35_5 := by decide +kernel
  rw [←eq]
  exact (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=191) (by decide) (l:=cap35_191) (by decide))
    (pages_ok h V2_7 (i:=192) (by decide) (l:=cap35_192) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=194) (by decide) (l:=cap35_194) (by decide))
    (pages_ok h V2_7 (i:=195) (by decide) (l:=cap35_195) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=197) (by decide) (l:=cap35_197) (by decide))
    (pages_ok h V2_7 (i:=198) (by decide) (l:=cap35_198) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=199) (by decide) (l:=cap35_199) (by decide))
    (pages_ok h V2_7 (i:=200) (by decide) (l:=cap35_200) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=203) (by decide) (l:=cap35_203) (by decide))
    (pages_ok h V2_7 (i:=204) (by decide) (l:=cap35_204) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=205) (by decide) (l:=cap35_205) (by decide))
    (pages_ok h V2_7 (i:=206) (by decide) (l:=cap35_206) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=207) (by decide) (l:=cap35_207) (by decide))
    (pages_ok h V2_7 (i:=210) (by decide) (l:=cap35_210) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=211) (by decide) (l:=cap35_211) (by decide))
    (pages_ok h V2_7 (i:=212) (by decide) (l:=cap35_212) (by decide))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=213) (by decide) (l:=cap35_213) (by decide))
    (pages_ok h V2_7 (i:=214) (by decide) (l:=cap35_214) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=215) (by decide) (l:=cap35_215) (by decide))
    (pages_ok h V2_7 (i:=216) (by decide) (l:=cap35_216) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=217) (by decide) (l:=cap35_217) (by decide))
    (pages_ok h V2_7 (i:=218) (by decide) (l:=cap35_218) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=219) (by decide) (l:=cap35_219) (by decide))
    (pages_ok h V2_7 (i:=220) (by decide) (l:=cap35_220) (by decide)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=221) (by decide) (l:=cap35_221) (by decide))
    (pages_ok h V2_7 (i:=222) (by decide) (l:=cap35_222) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=223) (by decide) (l:=cap35_223) (by decide))
    (pages_ok h V2_7 (i:=224) (by decide) (l:=cap35_224) (by decide))))
    (Nonpos.plus (Nonpos.plus (pages_ok h V2_7 (i:=225) (by decide) (l:=cap35_225) (by decide))
    (pages_ok h V2_7 (i:=226) (by decide) (l:=cap35_226) (by decide)))
    (Nonpos.plus (pages_ok h V2_7 (i:=227) (by decide) (l:=cap35_227) (by decide))
    (pages_ok h V2_7 (i:=228) (by decide) (l:=cap35_228) (by decide)))))))

end LeapsInBounds.Proofs.BookRamseyMore.Flags
