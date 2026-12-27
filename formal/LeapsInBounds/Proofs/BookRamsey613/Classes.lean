module

public import LeapsInBounds.Proofs.BookRamsey613.Verifier

@[expose] public section

/-! Exact integer multipliers for the five-vertex inequalities. Each pair of
indices is a type size and a labelled graph code. The six bounds in a case
are indexed by the number of vertices of the first colour. As in the
rooted verifier, small distinct salts distinguish the low bits of packed
integers during kernel reduction. -/

namespace LeapsInBounds.Proofs.BookRamsey613
open Flags Tuples

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def itemsW3 : Items
  | 1, 0 =>
    [.lin 630780718 3 (.mindeg 0),.lin 1473094581 4 (.deg 0)]
  | 1, 1 =>
    [.lin 4294967296 2 (.deg 0)]
  | 2, 0 =>
    [.size (-134124420) 6,.lin 172114562 2 (.mindeg 0),.lin 69289670 6 (.mindeg 0),
     .lin 670622 7 (.deg 0),.lin 41040607 8 (.blue 0 1)]
  | 2, 1 =>
    [.size (-25091651) 3,.size 96666638 4,.lin 23024931 6 (.mindeg 0),.lin 69782188 7 (.deg 0),
     .lin 4779726 1 (.blue 0 1)]
  | 2, 2 =>
    [.lin 190515087 6 (.mindeg 0),.lin 172079004 1 (.red 0 1),.lin 80167739 2 (.red 0 1)]
  | 2, 3 =>
    [.lin 111500813 6 (.mindeg 0),.lin 25642291 8 (.deg 1),.lin 33592749 1 (.red 0 1),
     .lin 22199151 2 (.red 0 1)]
  | 2, 5 =>
    [.size 26589317 6,.size 29760604 8,.lin 1396847 5 (.deg 0),.lin 1334691 6 (.mindeg 0),
     .lin 675069 7 (.mindeg 0),.lin 582020 8 (.mindeg 0)]
  | 2, 7 =>
    [.lin 1978867 6 (.mindeg 0)]
  | 3, 0 =>
    [.lin 53208 10 (.mindeg 0),.lin 1586014 12 (.deg 0),.lin 2347194 15 (.deg 0),
     .lin 1163429 16 (.blue 0 1),.sos 1502 [0,0,0,0,0,0,0,0,0,-3,8,-5,-5,8,-3,0]]
  | 3, 1 =>
    [.size (-1193173) 11,.size 1253984 15,.lin 320096 2 (.mindeg 0),.lin 1391869 3 (.mindeg 0),
     .lin 7724904 7 (.deg 0),.lin 573507 8 (.mindeg 0),.lin 1222541 9 (.mindeg 0),
     .lin 5614993 11 (.deg 0),.lin 4730224 12 (.deg 0),.lin 2466514 15 (.deg 0),
     .lin 1618419 16 (.mindeg 0),.lin 3364434 3 (.deg 1),.lin 5022904 4 (.deg 1),
     .lin 1072867 5 (.mindeg 1),.lin 2697827 6 (.deg 1),.lin 3387461 7 (.deg 1),
     .lin 216774 9 (.mindeg 1),.lin 1507271 10 (.mindeg 1),.lin 561300 11 (.mindeg 1),
     .lin 4203877 12 (.deg 1),.lin 75219 13 (.mindeg 1),.lin 4174187 14 (.deg 1),
     .lin 101669 15 (.deg 1),.lin 1975962 16 (.deg 1),.lin 2750351 4 (.blue 0 1),
     .lin 4328075 7 (.blue 0 1),.lin 3013811 9 (.blue 0 1),.lin 4457675 12 (.blue 0 1),
     .lin 1807012 13 (.blue 0 1),.lin 706524 14 (.blue 0 1),.lin 54143 15 (.blue 0 1),
     .lin 147679 10 (.blue 1 2),.sos 3 [-3,1,1,-1,1,-1,16,-13,13,-15,-12,12,-12,12,-3,-2],
     .sos 2929 [11,-4,-4,2,-4,2,-10,7,8,-16,2,-1,2,-1,-7,10]]
  | 3, 2 =>
    [.lin 816970 13 (.mindeg 0),.lin 1723520 12 (.mindeg 2),.lin 6941695 14 (.deg 2),
     .lin 1859135 16 (.mindeg 2),.lin 2448815 9 (.red 0 1),.lin 118595 10 (.red 0 1),
     .lin 2696309 13 (.red 0 1),.lin 535404 14 (.red 0 1),.lin 1095146 14 (.blue 0 2),
     .lin 4925101 15 (.blue 0 2),.sos 412867 [0,0,0,0,0,0,0,0,0,1,-1,0,0,1,-1,0]]
  | 3, 3 =>
    [.size 838499 11,.size (-213291) 15,.size (-3513326) 16,.lin 1077159 2 (.mindeg 0),
     .lin 949155 6 (.deg 0),.lin 1122143 7 (.deg 0),.lin 11168264 8 (.mindeg 0),
     .lin 1874802 9 (.deg 0),.lin 563986 10 (.mindeg 0),.lin 3354870 11 (.deg 0),
     .lin 2173504 12 (.mindeg 0),.lin 912495 13 (.mindeg 0),.lin 2627920 14 (.deg 0),
     .lin 2618748 16 (.mindeg 0),.lin 8335389 7 (.mindeg 1),.lin 5211008 8 (.mindeg 1),
     .lin 3073998 12 (.mindeg 1),.lin 3715314 14 (.deg 1),.lin 111373 15 (.mindeg 1),
     .lin 7146301 16 (.mindeg 1),.lin 6541630 8 (.mindeg 2),.lin 1347223 15 (.deg 2),
     .lin 19149119 3 (.red 0 1),.lin 1106715 6 (.red 0 1),.lin 25990018 7 (.red 0 1),
     .lin 1148420 9 (.red 0 1),.lin 6633442 12 (.red 0 1),.lin 2253889 16 (.red 0 1),
     .lin 3566069 6 (.blue 0 2),.lin 4320849 7 (.blue 0 2),.lin 1939793 10 (.blue 0 2),
     .lin 342767 11 (.blue 0 2),.lin 8709754 14 (.blue 0 2),.lin 200249 7 (.blue 1 2),
     .prod 3188006 (.red 0 1) (.blue 0 2),.prod 3770298 (.blue 0 2) (.blue 1 2),
     .sos 1254 [-6,-3,13,-10,2,-2,-8,11,14,-9,2,-7,-7,6,-16,10],
     .sos 4263 [-1,-2,10,-7,8,0,3,-13,-12,8,3,-2,-16,12,2,2]]
  | 3, 5 =>
    [.size (-3461114) 6,.size 392607 8,.size 266396 13,.size (-643782) 14,.lin 769467 5 (.deg 0),
     .lin 4122485 6 (.deg 0),.lin 9165986 7 (.deg 0),.lin 1461329 8 (.mindeg 0),
     .lin 4885667 9 (.mindeg 0),.lin 1038439 10 (.mindeg 0),.lin 986550 11 (.deg 0),
     .lin 5149000 12 (.deg 0),.lin 2418973 14 (.deg 0),.lin 1398532 15 (.deg 0),
     .lin 161902 16 (.deg 0),.lin 2916493 5 (.deg 2),.lin 7156105 6 (.deg 2),.lin 4467896 8 (.deg 2),
     .lin 1067574 9 (.mindeg 2),.lin 1067574 10 (.mindeg 2),.lin 2365067 14 (.deg 2),
     .lin 3713303 16 (.deg 2),.lin 5896673 2 (.blue 0 1),.lin 1024887 6 (.blue 0 1),
     .prod 5642005 (.blue 0 1) (.blue 0 2)]
  | 3, 7 =>
    [.size (-10024195) 8,.size 83630 12,.size 184257 13,.size (-2294284) 14,.size (-1386249) 16,
     .lin 2642825 6 (.mindeg 0),.lin 7479811 7 (.deg 0),.lin 609049 8 (.deg 0),
     .lin 1878407 10 (.mindeg 0),.lin 1469216 12 (.mindeg 0),.lin 2026302 14 (.deg 0),
     .lin 1215952 16 (.mindeg 0),.lin 43902 5 (.mindeg 2),.lin 1749377 6 (.deg 2),
     .lin 758480 8 (.mindeg 2),.lin 700984 13 (.deg 2),.lin 622059 16 (.deg 2),
     .lin 5871481 2 (.red 0 1),.lin 1250299 6 (.red 0 1),.lin 607117 7 (.blue 0 2),
     .prod 5642005 (.red 0 1) (.blue 0 2),.prod 6271069 (.blue 0 2) (.blue 1 2)]
  | 3, 10 =>
    [.lin 1942998 9 (.deg 0),.lin 8591482 11 (.mindeg 0),.lin 9129 12 (.mindeg 0),
     .lin 1317021 16 (.deg 0),.lin 56628 15 (.mindeg 1),.lin 6367913 16 (.deg 1),
     .lin 1041365 9 (.red 0 1),.lin 9000399 13 (.red 0 1),.lin 163788 15 (.red 0 1),
     .lin 967164 16 (.blue 1 2),.sos 344 [0,0,0,0,0,0,0,0,13,-16,1,13,1,13,-5,-6],
     .sos 7809 [0,0,0,0,0,0,0,0,0,-16,7,-9,7,-9,15,-1],
     .sos 946103 [0,0,0,0,0,0,0,0,0,0,1,1,-1,-1,0,0],
     .sos 575 [0,0,0,0,0,0,0,0,16,3,-10,-2,-10,-2,11,6],
     .sos 5090 [0,0,0,0,0,0,0,0,-6,6,-2,6,-2,6,15,-16]]
  | 3, 11 =>
    [.lin 10538339 8 (.mindeg 0),.lin 93457 9 (.deg 0),.lin 1450890 10 (.mindeg 0),
     .lin 2451934 11 (.mindeg 0),.lin 3970425 12 (.mindeg 0),.lin 541983 15 (.deg 0),
     .lin 6545187 3 (.red 0 1),.lin 13490313 7 (.red 0 1),.lin 917661 10 (.red 0 1),
     .lin 7732897 12 (.red 0 1),.lin 333833 13 (.red 0 1),.lin 145612 15 (.blue 1 2),
     .sos 140 [-1,3,-1,0,-1,0,2,-2,1,-16,12,-9,11,-9,11,-7],
     .sos 1834 [1,-3,1,1,1,1,-7,5,16,-9,0,-2,0,-2,-7,12]]
  | 3, 12 =>
    [.lin 5022780 6 (.mindeg 0),.lin 22313651 8 (.mindeg 0),.lin 9126575 10 (.deg 0),
     .lin 4409863 12 (.mindeg 0),.lin 7213249 14 (.mindeg 0),.lin 8992755 16 (.mindeg 0),
     .lin 8984716 6 (.mindeg 1),.lin 13215618 8 (.mindeg 1),.lin 11678352 14 (.mindeg 1),
     .lin 6927110 16 (.mindeg 1),.lin 239537 2 (.blue 0 1),.lin 629065 8 (.blue 0 1),
     .lin 249668 10 (.blue 0 1),.lin 2150979 12 (.blue 0 1),.lin 2508428 16 (.blue 0 1),
     .prod 14492239 (.blue 0 1) (.red 0 2),.sos 1213 [0,7,0,-10,-7,0,10,0,0,16,0,-12,-16,0,12,0]]
  | 3, 13 =>
    [.size (-1192827) 13,.size 1193672 14,.size (-731489) 15,.lin 3085489 7 (.deg 0),
     .lin 12317110 8 (.mindeg 0),.lin 187181 9 (.deg 0),.lin 4264888 10 (.deg 0),
     .lin 20075 11 (.mindeg 0),.lin 884249 13 (.deg 0),.lin 4107594 14 (.mindeg 0),
     .lin 1536272 15 (.deg 0),.lin 4274854 16 (.mindeg 0),.lin 11385789 8 (.mindeg 1),
     .lin 1532301 13 (.deg 1),.lin 5449812 14 (.mindeg 1),.lin 1686558 15 (.deg 1),
     .lin 4249526 16 (.mindeg 1),.lin 2754660 7 (.mindeg 2),.lin 14471222 8 (.mindeg 2),
     .lin 1067574 13 (.deg 2),.lin 3358510 15 (.mindeg 2),.lin 5337656 16 (.mindeg 2),
     .lin 4975438 2 (.blue 0 1),.lin 941045 3 (.blue 0 1),.lin 2904251 6 (.blue 0 1),
     .lin 1879363 8 (.blue 0 1),.lin 275227 10 (.blue 0 1),.lin 275227 12 (.blue 0 1),
     .lin 854476 15 (.blue 0 1),.lin 854476 16 (.blue 0 1),.prod 7875206 (.blue 0 1) (.red 0 2),
     .prod 225411 (.blue 0 1) (.blue 1 2)]
  | 3, 14 =>
    [.size 576357 15,.size (-8084016) 16,.lin 11539171 8 (.deg 0),.lin 1745208 10 (.deg 0),
     .lin 2889609 14 (.mindeg 0),.lin 14707220 16 (.deg 0),.lin 6397371 8 (.deg 1),
     .lin 820329 15 (.mindeg 1),.lin 6235094 16 (.deg 1),.lin 256438 16 (.mindeg 2),
     .lin 12872610 2 (.red 0 1),.lin 14105012 6 (.red 0 1),.lin 4341982 7 (.blue 1 2),
     .prod 14741907 (.red 0 1) (.red 0 2),.prod 21012977 (.red 0 2) (.blue 1 2)]
  | 3, 15 =>
    [.size (-1566864) 16,.lin 624394 8 (.mindeg 0),.lin 3718851 10 (.deg 0),
     .lin 270006 12 (.mindeg 0),.lin 2716102 13 (.mindeg 0),.lin 626291 15 (.mindeg 0),
     .lin 1433274 16 (.deg 0),.lin 783850 15 (.mindeg 1),.lin 581561 16 (.deg 1),
     .lin 936766 16 (.mindeg 2),.lin 4975438 2 (.red 0 1),.lin 915852 3 (.red 0 1),
     .lin 2879058 6 (.red 0 1),.lin 1628759 8 (.red 0 1),.lin 300419 10 (.red 0 1),
     .lin 300419 12 (.red 0 1),.lin 250604 13 (.red 0 1),.lin 879668 15 (.red 0 1),
     .lin 629065 16 (.red 0 1),.prod 7599409 (.red 0 1) (.red 0 2),
     .prod 10033711 (.red 0 2) (.blue 1 2)]
  | 3, 26 =>
    [.lin 29344445 16 (.deg 0),.lin 704761 16 (.red 0 1),.prod 7204878 (.red 0 1) (.red 0 2),
     .sos 363 [0,0,0,0,0,0,0,0,15,-10,-10,16,-10,16,16,-15]]
  | 3, 27 =>
    [.size 5192350 16,.lin 7028772 8 (.deg 0),.lin 18515560 16 (.deg 0),.lin 614636 15 (.deg 1),
     .lin 22465101 16 (.deg 1),.lin 460052 8 (.red 0 1),.prod 2508428 (.red 0 1) (.red 0 2),
     .prod 18504549 (.red 0 1) (.red 1 2)]
  | 3, 29 =>
    [.size 1963399 14,.lin 625149 13 (.deg 0),.lin 3679011 14 (.mindeg 0),.lin 3532429 15 (.mindeg 0),
     .lin 1221065 14 (.mindeg 2),.lin 982751 16 (.deg 2),.prod 4387791 (.blue 0 1) (.red 0 2)]
  | 3, 31 =>
    [.size (-1973738) 16,.lin 7930558 16 (.deg 0),.lin 2203817 16 (.deg 2),
     .prod 4387791 (.red 0 1) (.red 0 2),.prod 3762642 (.red 0 2) (.red 1 2)]
  | 3, 37 =>
    [.size 230213 10,.size 376796 12]
  | 3, 39 =>
    [.size (-83630) 14,.size (-303504) 16]
  | 3, 63 =>
    [.size 73291 16]
  | _, _ => []

def caseW3 : Case := mkCase ⟨6, 13, 39, 3, 16, 16, 17, 17, false⟩ itemsW3
  [1562532691780320,-3379405646232720,111175644127860,9117175442734320,240960057831894960,1456394453920972800] 3638

def itemsW5 : Items
  | 1, 0 =>
    [.size 10223467053 4]
  | 1, 1 =>
    [.lin 68719476736 2 (.deg 0)]
  | 2, 0 =>
    [.lin 514704539 3 (.mindeg 0),.lin 2497102501 6 (.mindeg 0),.lin 1923572132 7 (.deg 0)]
  | 2, 1 =>
    [.size (-1573231415) 4,.size (-102417245) 5,.size 432386341 6,.size 991730278 7,
     .size (-1210923549) 8,.lin 2405658816 6 (.mindeg 0),.lin 1663506779 7 (.deg 0),
     .lin 19520560 8 (.deg 0),.lin 555949209 4 (.mindeg 1),.lin 162387214 5 (.mindeg 1)]
  | 2, 3 =>
    [.lin 89340626 4 (.deg 0),.lin 490422481 5 (.deg 0),.lin 748724776 6 (.mindeg 0),
     .lin 430082949 7 (.mindeg 0)]
  | 2, 5 =>
    [.size (-313519) 5,.lin 1338987 6 (.mindeg 0),.lin 880053 7 (.mindeg 0),.lin 2181225 8 (.deg 0)]
  | 2, 7 =>
    [.lin 1629473 6 (.mindeg 0)]
  | 3, 0 =>
    [.size (-79174) 9,.size (-25181530) 10,.lin 26603413 4 (.deg 0),.lin 3552497 7 (.deg 0),
     .lin 32465576 8 (.deg 0),.lin 117565524 9 (.mindeg 0),.lin 68973050 11 (.deg 0),
     .lin 187037107 12 (.deg 0),.lin 26001953 16 (.deg 0),.lin 43090158 5 (.blue 0 1),
     .lin 73816274 12 (.blue 0 1),.lin 44682397 13 (.blue 0 1),
     .gap 268129 (-5) [0,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0],
     .sos 12501 [-4,2,2,2,2,2,2,-9,-16,4,4,4,4,4,4,-12]]
  | 3, 1 =>
    [.size (-39906021) 4,.size 477565 9,.size (-22732863) 11,.size 501067 12,.size 1845010 15,
     .size (-348839) 16,.lin 33905561 1 (.mindeg 0),.lin 109203528 2 (.deg 0),
     .lin 119265696 3 (.deg 0),.lin 187411280 4 (.deg 0),.lin 102995395 7 (.deg 0),
     .lin 10300077 8 (.deg 0),.lin 165239317 9 (.mindeg 0),.lin 77897658 11 (.deg 0),
     .lin 159569011 12 (.deg 0),.lin 19500840 15 (.deg 0),.lin 53770789 3 (.deg 1),
     .lin 186416071 4 (.deg 1),.lin 115200644 6 (.deg 1),.lin 160108821 7 (.deg 1),
     .lin 148723676 8 (.deg 1),.lin 165393539 9 (.mindeg 1),.lin 229106319 12 (.deg 1),
     .lin 97649820 13 (.mindeg 1),.lin 41491165 14 (.deg 1),.lin 106818126 15 (.deg 1),
     .lin 133469697 16 (.deg 1),.lin 50068244 1 (.blue 0 1),.lin 164841727 2 (.blue 0 1),
     .lin 80377278 3 (.blue 0 1),.lin 18614889 4 (.blue 0 1),.lin 38896969 5 (.blue 0 1),
     .lin 88919711 6 (.blue 0 1),.lin 65725336 7 (.blue 0 1),.lin 31519548 12 (.blue 0 1),
     .lin 6208896 16 (.blue 0 1),.lin 1198586 4 (.blue 1 2),.prod 95316744 (.blue 0 1) (.blue 0 2),
     .prod 117987575 (.blue 0 1) (.blue 1 2),.sos 1 [0,0,0,0,0,0,-4,4,5,9,-7,-3,-7,-3,16,-3]]
  | 3, 2 =>
    [.size 19612762 13,.lin 57500297 2 (.deg 0),.lin 22794257 4 (.mindeg 0),
     .lin 77465436 6 (.mindeg 0),.lin 181657462 8 (.mindeg 0),.lin 68694922 10 (.deg 0),
     .lin 133666156 12 (.mindeg 0),.lin 8941642 13 (.deg 0),.lin 12759151 14 (.mindeg 0),
     .lin 123854809 16 (.mindeg 0),.lin 8605510 4 (.mindeg 2),.lin 67294986 8 (.mindeg 2),
     .lin 135056317 14 (.deg 2),.lin 56271822 16 (.mindeg 2),.lin 17381794 2 (.red 0 1),
     .lin 59580984 12 (.red 0 1),.lin 4758147 13 (.red 0 1),.lin 20040409 16 (.red 0 1),
     .lin 13799962 4 (.blue 0 2),.lin 11982311 7 (.blue 0 2),.lin 1736755 10 (.blue 0 2),
     .lin 81770169 14 (.blue 0 2),.lin 25645009 15 (.blue 0 2),.lin 58424950 16 (.blue 0 2),
     .prod 165272476 (.red 0 1) (.blue 0 2),.prod 116939680 (.blue 0 2) (.blue 1 2),
     .gap 3940408 (-24) [1,1,1,1,1,1,1,0,0,1,1,1,1,1,0,0],
     .sos 26640418 [0,-1,1,0,0,-1,1,0,0,-1,1,0,0,-1,1,0]]
  | 3, 3 =>
    [.size (-3664007) 7,.size (-8789961) 8,.size (-24456842) 11,.size 14733871 13,.size 16178199 15,
     .lin 14214158 4 (.deg 0),.lin 115976683 6 (.mindeg 0),.lin 18175376 7 (.deg 0),
     .lin 125422736 8 (.mindeg 0),.lin 42747561 9 (.deg 0),.lin 90394931 11 (.deg 0),
     .lin 111774101 12 (.mindeg 0),.lin 17063945 13 (.deg 0),.lin 39039578 14 (.mindeg 0),
     .lin 35114304 15 (.mindeg 0),.lin 109281146 16 (.mindeg 0),.lin 55700849 7 (.mindeg 1),
     .lin 167162491 8 (.mindeg 1),.lin 8728072 13 (.mindeg 1),.lin 61202432 14 (.deg 1),
     .lin 119967995 16 (.mindeg 1),.lin 14528726 7 (.deg 2),.lin 87685064 8 (.mindeg 2),
     .lin 1049137 12 (.mindeg 2),.lin 39184301 15 (.deg 2),.lin 58010217 16 (.mindeg 2),
     .lin 17497163 1 (.red 0 1),.lin 96521350 2 (.red 0 1),.lin 47143663 3 (.red 0 1),
     .lin 16361298 5 (.red 0 1),.lin 14972479 6 (.red 0 1),.lin 34626254 7 (.red 0 1),
     .lin 45060053 12 (.red 0 1),.lin 19748611 16 (.red 0 1),.lin 54307275 2 (.blue 0 2),
     .lin 74039923 4 (.blue 0 2),.lin 110118686 5 (.blue 0 2),.lin 49932101 6 (.blue 0 2),
     .lin 60822203 7 (.blue 0 2),.lin 40801661 14 (.blue 0 2),.lin 15493323 16 (.blue 0 2),
     .prod 168521205 (.red 0 1) (.blue 0 2),.prod 118759390 (.red 0 1) (.blue 1 2),
     .prod 222916779 (.blue 0 2) (.blue 1 2),.sos 64332 [-9,16,-2,-7,9,-12,-3,9,0,0,-1,5,5,-6,3,-2]]
  | 3, 5 =>
    [.size (-4158146) 5,.size 5134190 6,.size 39148064 8,.size (-1525977) 10,.size (-1545171) 12,
     .size 35939081 14,.size 41887569 16,.lin 15279649 6 (.deg 0),.lin 61393349 7 (.deg 0),
     .lin 3730918 8 (.deg 0),.lin 82372623 9 (.mindeg 0),.lin 3960203 10 (.deg 0),
     .lin 13229769 11 (.deg 0),.lin 110067107 12 (.deg 0),.lin 41082743 14 (.deg 0),
     .lin 15094344 15 (.deg 0),.lin 10291011 16 (.deg 0),.lin 22651170 5 (.deg 2),
     .lin 92715826 6 (.deg 2),.lin 44983408 8 (.deg 2),.lin 15427048 9 (.mindeg 2),
     .lin 22104165 10 (.mindeg 2),.lin 48882964 14 (.deg 2),.lin 55301801 16 (.deg 2),
     .lin 58363888 2 (.blue 0 1),.prod 95543721 (.blue 0 1) (.blue 0 2),
     .gap 1496150 (-12) [1,0,1,0,0,1,0,1,1,0,1,0,0,0,0,0],
     .gap 1552 (-12) [1,0,1,1,0,1,0,1,1,0,1,0,0,0,0,0]]
  | 3, 7 =>
    [.size (-6629121) 8,.size 64648 12,.size (-6015484) 14,.lin 31777422 6 (.mindeg 0),
     .lin 83499104 7 (.deg 0),.lin 10689232 10 (.mindeg 0),.lin 2052614 13 (.mindeg 0),
     .lin 39412617 14 (.deg 0),.lin 1893860 15 (.deg 0),.lin 6257508 5 (.mindeg 2),
     .lin 8982891 6 (.deg 2),.lin 19094616 8 (.mindeg 2),.lin 6677117 12 (.deg 2),
     .lin 12756902 13 (.deg 2),.lin 4179512 14 (.deg 2),.lin 60524455 2 (.red 0 1),
     .prod 95543721 (.red 0 1) (.blue 0 2),.prod 106341584 (.blue 0 2) (.blue 1 2)]
  | 3, 10 =>
    [.size (-8700354) 8,.size (-1864900) 15,.size 103034 16,.lin 56574068 4 (.mindeg 0),
     .lin 5295791 7 (.mindeg 0),.lin 42833642 8 (.deg 0),.lin 102258864 9 (.deg 0),
     .lin 84829369 10 (.deg 0),.lin 110622918 11 (.mindeg 0),.lin 189421853 12 (.mindeg 0),
     .lin 90079720 16 (.deg 0),.lin 17895332 8 (.mindeg 1),.lin 3528074 15 (.deg 1),
     .lin 53314118 16 (.mindeg 1),.lin 48591913 2 (.red 0 1),.lin 8213214 3 (.red 0 1),
     .lin 12330505 6 (.red 0 1),.lin 54730401 12 (.red 0 1),.lin 24876632 16 (.red 0 1),
     .lin 1098416 7 (.blue 1 2),.lin 2180982 16 (.blue 1 2),.prod 85019141 (.red 0 1) (.red 0 2),
     .prod 188529144 (.red 0 1) (.blue 1 2),.gap 12552462 (-22) [1,1,1,0,1,0,1,0,1,0,1,0,1,0,1,0]]
  | 3, 11 =>
    [.lin 13001614 2 (.deg 0),.lin 32897899 4 (.mindeg 0),.lin 50687962 9 (.deg 0),
     .lin 62928688 10 (.deg 0),.lin 87936122 11 (.mindeg 0),.lin 145318354 12 (.mindeg 0),
     .lin 5458463 15 (.mindeg 0),.lin 18677741 15 (.deg 1),.lin 93378186 16 (.mindeg 1),
     .lin 37080647 2 (.red 0 1),.lin 66634642 3 (.red 0 1),.lin 15564885 4 (.red 0 1),
     .lin 13458353 6 (.red 0 1),.lin 56839769 12 (.red 0 1),.lin 30274 13 (.red 0 1),
     .lin 31635453 16 (.red 0 1),.lin 3386 16 (.blue 1 2),.prod 64679625 (.red 0 1) (.red 0 2),
     .prod 182892168 (.red 0 1) (.blue 1 2),.gap 11313377 (-5) [0,0,0,0,0,1,0,2,0,0,0,0,0,1,0,1],
     .gap 2782504 (-11) [1,0,1,0,0,0,0,1,1,0,1,0,0,0,0,0],
     .sos 81 [0,-16,9,3,9,3,-9,-1,-9,-3,4,10,4,10,-11,-6]]
  | 3, 12 =>
    [.size 6535028 6,.lin 179108717 8 (.mindeg 0),.lin 120523387 10 (.deg 0),
     .lin 98818536 12 (.mindeg 0),.lin 37427140 14 (.mindeg 0),.lin 78278995 16 (.mindeg 0),
     .lin 5735382 6 (.mindeg 1),.lin 27876351 8 (.mindeg 1),.lin 65365836 14 (.mindeg 1),
     .lin 40752886 16 (.mindeg 1),.lin 20919832 2 (.blue 0 1),.lin 29140180 6 (.blue 0 1),
     .prod 85248132 (.blue 0 1) (.red 0 2),.gap 4948024 (-13) [1,0,0,1,1,0,1,1,1,0,0,0,1,0,0,0],
     .sos 2405584 [0,-1,0,1,1,0,-1,0,0,-1,0,1,1,0,-1,0]]
  | 3, 13 =>
    [.size (-26221234) 7,.size (-18113704) 13,.size (-6015364) 14,.size 14818459 16,
     .lin 101737743 8 (.mindeg 0),.lin 48938680 10 (.deg 0),.lin 14920348 11 (.mindeg 0),
     .lin 31261688 12 (.mindeg 0),.lin 4397974 13 (.deg 0),.lin 35073895 14 (.mindeg 0),
     .lin 334159 15 (.deg 0),.lin 39223120 16 (.mindeg 0),.lin 51227671 8 (.mindeg 1),
     .lin 4552729 13 (.deg 1),.lin 45348473 14 (.mindeg 1),.lin 15330219 15 (.deg 1),
     .lin 76217234 16 (.mindeg 1),.lin 10768266 7 (.mindeg 2),.lin 138106992 8 (.mindeg 2),
     .lin 13929346 13 (.deg 2),.lin 32069249 15 (.mindeg 2),.lin 83844171 16 (.mindeg 2),
     .lin 33280834 2 (.blue 0 1),.lin 58135904 3 (.blue 0 1),.lin 33051458 4 (.blue 0 1),
     .lin 8448820 6 (.blue 0 1),.lin 2348036 7 (.blue 0 1),.lin 10797863 8 (.blue 0 1),
     .lin 1007 9 (.blue 0 1),.lin 10796856 15 (.blue 0 1),.lin 10797863 16 (.blue 0 1),
     .prod 64937883 (.blue 0 1) (.red 0 2),.gap 1007 (-8) [1,1,1,1,0,0,1,0,0,1,0,0,0,1,0,0],
     .gap 1154952 (-10) [0,0,1,1,1,1,0,0,0,0,1,1,0,0,0,0]]
  | 3, 14 =>
    [.size (-10728702) 16,.lin 19478790 6 (.mindeg 0),.lin 5592486 8 (.deg 0),
     .lin 46016412 10 (.deg 0),.lin 53014376 12 (.mindeg 0),.lin 41766438 14 (.mindeg 0),
     .lin 138361821 16 (.deg 0),.lin 6036579 15 (.deg 1),.lin 14820281 16 (.deg 1),
     .lin 14944434 16 (.deg 2),.lin 15926254 2 (.red 0 1),.lin 25145693 6 (.red 0 1),
     .lin 1371361 8 (.red 0 1),.lin 4712401 15 (.red 0 1),.lin 3851422 16 (.red 0 1),
     .prod 85248132 (.red 0 1) (.red 0 2),.prod 191589717 (.red 0 2) (.blue 1 2),
     .gap 1563223 (-12) [1,1,0,0,0,0,1,1,1,1,0,0,0,0,0,0],
     .gap 6941870 (-10) [0,0,1,1,1,1,0,0,0,0,1,1,0,0,0,0],
     .gap 4049256 (-12) [1,1,0,1,0,0,1,1,1,1,0,0,0,0,0,0],
     .sos 17226 [0,12,2,-13,-16,1,13,1,-3,12,-1,-15,-13,2,12,-2]]
  | 3, 15 =>
    [.size 2602395 16,.lin 66641170 8 (.mindeg 0),.lin 48958046 10 (.deg 0),
     .lin 16137160 12 (.mindeg 0),.lin 48624897 13 (.mindeg 0),.lin 22854547 14 (.mindeg 0),
     .lin 18302526 15 (.mindeg 0),.lin 7751947 16 (.deg 0),.lin 39303986 16 (.mindeg 1),
     .lin 35687023 16 (.mindeg 2),.lin 35440111 2 (.red 0 1),.lin 58137728 3 (.red 0 1),
     .lin 33053283 4 (.red 0 1),.lin 8446617 6 (.red 0 1),.lin 191307 7 (.red 0 1),
     .lin 8638018 8 (.red 0 1),.lin 2159561 9 (.red 0 1),.lin 2159466 10 (.red 0 1),
     .lin 8638303 15 (.red 0 1),.lin 8638397 16 (.red 0 1),.lin 342750 15 (.blue 1 2),
     .lin 342750 16 (.blue 1 2),.prod 64936971 (.red 0 1) (.red 0 2),
     .prod 171278460 (.red 0 2) (.blue 1 2),.gap 95 (-29) [0,1,1,0,0,1,1,1,1,1,1,0,1,1,1,0]]
  | 3, 26 =>
    [.size 2643802 16,.lin 99173655 8 (.deg 0),.lin 292675241 16 (.deg 0),
     .prod 76799312 (.red 0 1) (.red 0 2)]
  | 3, 27 =>
    [.lin 5996073 8 (.deg 0),.lin 46501687 16 (.deg 0),.lin 21292945 15 (.mindeg 1),
     .lin 227993606 16 (.deg 1),.lin 1362935 15 (.red 1 2),.lin 2446425 16 (.red 1 2),
     .prod 154728125 (.red 0 1) (.red 1 2),.sos 9465 [-3,7,1,-2,1,-2,15,-16,-7,10,-7,0,-7,0,5,3],
     .sos 17889 [0,0,11,-16,-11,16,0,0,0,0,11,-6,-11,6,0,0]]
  | 3, 29 =>
    [.size 57767 14,.lin 58670 13 (.mindeg 0),.lin 18742182 14 (.mindeg 0),.lin 44723909 16 (.deg 0),
     .lin 8668558 14 (.mindeg 2),.lin 23375479 16 (.deg 2),.lin 997589 14 (.red 0 2)]
  | 3, 31 =>
    [.lin 19900250 14 (.mindeg 0),.lin 43586128 16 (.deg 0),.lin 33048785 16 (.deg 2),
     .lin 856334 8 (.red 0 1),.lin 1269154 16 (.red 0 1),.lin 3115050 14 (.red 0 2),
     .lin 107966 16 (.red 0 2),.prod 61821826 (.red 0 2) (.red 1 2),
     .sos 1102 [10,-1,-1,-11,-16,5,5,10,13,2,2,-9,-14,6,6,2]]
  | 3, 37 =>
    [.size 58670 10,.size (-136706) 16]
  | 3, 39 =>
    [.size (-33499) 12,.size (-225972) 16]
  | 3, 47 =>
    [.size 117340 15]
  | 3, 63 =>
    [.size (-2903) 16]
  | _, _ => []

def caseW5 : Case := mkCase ⟨6, 13, 39, 5, 16, 16, 17, 17, false⟩ itemsW5
  [-103147978583520,9619574677833120,-39760576782492540,25998515129006160,182985880333641060,361713319212264240] 1736

def classes : List Case := [caseW3, caseW5]

theorem classesOk : classes.all (caseOk 5 102 39) = true := by decide +kernel

theorem classesChecked : packedOk 5 102 39 classes reps5 = true := by decide +kernel

private theorem excludeClasses (C : Case) (mem : C ∈ classes)
    (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C := by
  refine excluded_of_packed (by decide) (by decide) moves5 reps5 full5 102 39 shift5
    (by decide) classes (by decide) classesOk 544 1 ?_ (by decide) C mem neg
  intro j hj
  have : j = 0 := by omega
  subst j
  exact classesChecked

theorem exclW3 : Excluded 5 caseW3 :=
  excludeClasses _ (.head _) (by decide +kernel)

theorem exclW5 : Excluded 5 caseW5 :=
  excludeClasses _ (.tail _ (.head _)) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey613
