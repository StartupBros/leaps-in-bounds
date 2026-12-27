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

def itemsD18 : Items
  | 1, 0 =>
    [.size 4294967296 4]
  | 1, 1 =>
    [.sos 204890 [9,-5,-12,16]]
  | 2, 0 =>
    [.size (-155518931) 6,.size 19589669 8,.lin 374328250 0 (.blue 0 1),.lin 34389742 5 (.blue 0 1),
     .lin 83259646 6 (.blue 0 1),.prod 118934755 (.deg 0) (.rootred 0),
     .prod 95468996 (.rootred 0) (.blue 0 1),.sos 2677490 [0,-1,1,0,0,0,0,0]]
  | 2, 1 =>
    [.size 43353590 3,.size (-44243986) 6,.size 3595242 8,.lin 81110538 3 (.rootred 1),
     .lin 46738027 4 (.rootred 1),.lin 14349052 6 (.rootred 1),
     .prod 29201606 (.rootblue 0) (.rootred 1),.prod 209550489 (.deg 1) (.rootred 1),
     .sos 113026 [16,-10,3,-11,9,-5,1,-7]]
  | 2, 2 =>
    [.lin 1606910393 0 (.red 0 1),.lin 26781967 1 (.red 0 1),.lin 6563480 5 (.red 0 1),
     .lin 18721608 8 (.red 0 1),.sos 13814 [-3,-1,-1,8,6,6,6,-16]]
  | 2, 3 =>
    [.prod 109919136 (.deg 1) (.rootred 1),.sos 13909 [-15,4,-2,16,1,5,-2,2],
     .sos 93696 [1,13,-16,-4,-1,-1,-3,-3]]
  | 2, 5 =>
    [.sos 9015 [0,16,-16,0,0,7,-7,0]]
  | 2, 7 =>
    [.lin 13428548 1 (.red 0 1),.lin 5260952 8 (.red 0 1),.sos 2809 [0,16,-16,0,0,5,-5,0]]
  | 3, 0 =>
    [.size 599746 2,.size (-2156697) 4,.size 925310 12,.lin 360260 2 (.rootred 0),
     .lin 1065333 7 (.rootred 0),.lin 1687853 10 (.rootred 0),.lin 2427115 4 (.blue 0 1),
     .lin 57102 5 (.blue 0 1),.lin 136888 12 (.blue 0 1),.prod 168669 (.mindeg 0) (.blue 1 2),
     .prod 694202 (.rootred 0) (.rootred 1)]
  | 3, 1 =>
    [.size (-1935469) 4,.size 2512190 7,.size 469707 8,.size 343213 9,.size (-1528335) 10,
     .size (-1469020) 11,.size (-850485) 12,.size (-470203) 15,.lin 784566 7 (.deg 0),
     .lin 809799 7 (.rootblue 0),.lin 1016310 7 (.rootred 1),.lin 2549964 8 (.rootred 1),
     .lin 4155424 10 (.rootred 1),.lin 41077 11 (.rootred 1),.lin 33881 13 (.rootred 1),
     .lin 3358732 3 (.blue 1 2),.lin 4266832 8 (.blue 1 2),.lin 2302154 10 (.blue 1 2),
     .lin 162346 11 (.blue 1 2),.lin 732145 12 (.blue 1 2),.lin 789999 16 (.blue 1 2),
     .prod 10032 (.deg 0) (.rootblue 0),.prod 454038 (.deg 0) (.rootred 1),
     .prod 260843 (.deg 0) (.blue 1 2),.prod 193547 (.rootblue 0) (.rootred 1),
     .prod 1251954 (.deg 1) (.rootred 1),.prod 28651 (.deg 1) (.blue 0 2),
     .prod 626100 (.mindeg 1) (.blue 1 2),.prod 3092398 (.rootred 1) (.blue 1 2),
     .prod 14387 (.blue 0 1) (.blue 0 2),.sos 43 [0,0,-14,11,14,-11,0,0,0,0,-16,-11,16,11,0,0]]
  | 3, 2 =>
    [.size (-96725) 5,.size 4051046 6,.size 2064404 8,.size (-424251) 13,.size 659986 14,
     .lin 3241989 12 (.rootred 0),.lin 676405 15 (.rootred 0),.lin 37830 8 (.deg 2),
     .lin 3237694 12 (.rootred 2),.lin 532792 14 (.rootred 2),.lin 3819829 2 (.red 0 1),
     .lin 172257 5 (.red 0 1),.lin 964439 9 (.red 0 1),.lin 505922 13 (.red 0 1),
     .lin 1197755 14 (.red 0 1),.lin 587181 2 (.blue 0 2),.lin 254242 5 (.blue 0 2),
     .lin 2251153 7 (.blue 0 2),.lin 2681130 10 (.blue 0 2),.lin 2466489 13 (.blue 0 2),
     .lin 4330779 14 (.blue 0 2),.prod 686124 (.deg 0) (.rootred 0),.prod 233729 (.deg 0) (.blue 1 2),
     .prod 866360 (.deg 2) (.red 0 1),.prod 783499 (.rootred 2) (.red 0 1),
     .sos 969 [16,-6,-6,2,-7,4,4,-7,-6,-1,-1,9,15,-10,-10,7]]
  | 3, 3 =>
    [.size (-14163315) 7,.size 1177201 8,.size (-158919) 11,.size 825802 12,.size 592379 13,
     .size 130822 15,.size 794881 16,.lin 21260892 7 (.rootred 1),.lin 152395 11 (.rootred 1),
     .lin 112977 12 (.rootred 1),.lin 477930 15 (.rootred 1),.lin 20356600 7 (.rootred 2),
     .lin 760046 4 (.red 0 1),.lin 589701 5 (.red 0 1),.lin 38582 12 (.red 0 1),
     .lin 7756 9 (.blue 0 2),.lin 37860 15 (.blue 0 2),.lin 14538512 7 (.blue 1 2),
     .lin 284041 8 (.blue 1 2),.lin 346285 12 (.blue 1 2),.lin 380854 14 (.blue 1 2),
     .lin 455425 15 (.blue 1 2),.prod 36537 (.deg 0) (.rootblue 0),.prod 225692 (.deg 0) (.rootred 1),
     .prod 1487608 (.deg 0) (.blue 1 2),.prod 215414 (.rootblue 0) (.red 0 1),
     .prod 783946 (.rootblue 0) (.blue 1 2),.prod 154623 (.deg 1) (.rootred 1),
     .prod 46330 (.deg 1) (.deg 2),.prod 475163 (.deg 1) (.rootred 2),
     .prod 204992 (.deg 1) (.red 0 1),.prod 1460450 (.rootred 1) (.deg 2),
     .prod 330726 (.deg 2) (.blue 1 2),.prod 1964355 (.rootred 2) (.red 0 1),
     .prod 16278 (.rootred 2) (.blue 0 2),.prod 1588114 (.rootred 2) (.blue 1 2),
     .prod 812611 (.red 0 1) (.blue 0 2),.prod 590021 (.blue 0 2) (.blue 1 2),
     .sos 784 [14,-7,3,2,4,-8,8,-16,-11,3,7,-5,0,-4,1,10],
     .sos 3774 [0,-7,1,-11,12,-13,13,16,6,0,3,-2,1,-3,7,-1],
     .sos 3792 [-6,-5,16,13,-11,-8,5,3,2,1,0,2,1,3,-1,0]]
  | 3, 5 =>
    [.size 301486 5,.size (-406268) 8,.size 27293 9,.size (-259150) 10,.size (-65180) 13,
     .size (-157442) 14,.lin 10980 7 (.rootblue 0),.lin 605380 5 (.rootred 2),
     .lin 3694141 6 (.rootred 2),.lin 117994 10 (.rootred 2),.lin 140358 2 (.blue 0 1),
     .lin 148626 4 (.blue 0 1),.lin 128942 8 (.blue 0 1),.lin 305471 9 (.blue 0 1),
     .lin 776994 12 (.blue 0 1),.lin 145799 13 (.blue 0 1),.lin 80606 16 (.blue 0 1),
     .lin 148268 5 (.blue 0 2),.prod 45347 (.rootblue 0) (.rootblue 1),
     .prod 146385 (.rootblue 0) (.rootred 2),.prod 8792 (.deg 2) (.blue 0 1),
     .prod 247692 (.mindeg 2) (.rootred 2),.prod 59740 (.blue 0 1) (.blue 0 2),
     .prod 16647 (.blue 0 2) (.blue 1 2),.sos 1159 [13,-1,-1,-2,14,-1,-1,-16,-5,2,2,-7,5,0,0,8]]
  | 3, 7 =>
    [.size 984761 8,.size 463991 13,.size 621860 14,.size (-1345545) 16,.lin 1295804 5 (.rootblue 0),
     .lin 4651 8 (.rootblue 0),.lin 4123552 6 (.rootred 2),.lin 359381 8 (.rootred 2),
     .lin 772636 1 (.red 0 1),.lin 21083 4 (.red 0 1),.lin 3300753 5 (.red 0 1),
     .lin 1718824 6 (.red 0 1),.lin 1470608 10 (.red 0 1),.lin 584971 13 (.red 0 1),
     .lin 676374 16 (.red 0 1),.lin 112254 5 (.blue 0 2),.prod 624493 (.deg 0) (.rootblue 1),
     .prod 677749 (.deg 0) (.red 0 1),.prod 79196 (.deg 0) (.blue 1 2),
     .prod 48636 (.rootblue 0) (.deg 2),.prod 246318 (.rootblue 0) (.red 0 1),
     .prod 209458 (.deg 2) (.red 0 1),.prod 72339 (.blue 0 2) (.blue 1 2),
     .sos 1035 [0,-2,2,0,0,16,-16,0,0,5,-5,0,0,5,-5,0]]
  | 3, 10 =>
    [.size (-3507072) 7,.size (-1184347) 15,.size (-7145267) 16,.lin 8835838 7 (.rootred 0),
     .lin 2335632 11 (.rootred 0),.lin 228119 12 (.rootred 0),.lin 5989294 16 (.rootred 0),
     .lin 19663641 16 (.rootred 1),.lin 21250927 7 (.red 0 1),.lin 4040375 10 (.red 0 1),
     .lin 6296116 11 (.red 0 1),.lin 2235083 13 (.red 0 1),.lin 2082338 16 (.red 0 1),
     .lin 22166660 7 (.blue 1 2),.lin 3288189 16 (.blue 1 2),.prod 574574 (.mindeg 0) (.blue 1 2),
     .prod 598925 (.deg 1) (.blue 1 2),.sos 21255 [6,-5,-7,-2,-7,-2,16,0,1,-8,-1,2,-1,2,7,-6]]
  | 3, 11 =>
    [.size 111041 15,.size 4810 16,.lin 99199 16 (.rootred 1),.lin 4308638 8 (.red 0 1),
     .lin 216955 15 (.blue 1 2),.prod 1210428 (.deg 1) (.rootred 1),
     .prod 72962 (.rootred 1) (.rootred 2),.prod 333190 (.rootred 1) (.blue 1 2),
     .prod 424135 (.red 0 1) (.red 0 2),.sos 155 [14,4,6,-13,6,-13,-7,-1,-10,-15,-5,16,-5,16,1,-4],
     .sos 14016 [-4,2,4,5,4,5,-16,-2,-1,-2,-1,-1,-1,-1,2,0]]
  | 3, 12 =>
    [.size 1968149 8,.size 933806 14,.size 1175150 16,.lin 938621 14 (.rootred 0),
     .lin 14365 8 (.rootblue 1),.lin 1513188 16 (.blue 0 1),.lin 1934756 10 (.red 0 2),
     .lin 496691 12 (.red 0 2),.lin 1271808 14 (.red 0 2),.prod 868118 (.deg 0) (.rootred 0),
     .prod 174287 (.deg 0) (.blue 1 2),.prod 224160 (.rootred 0) (.blue 1 2),
     .prod 787327 (.deg 1) (.rootblue 1),.prod 856965 (.mindeg 1) (.red 0 2),
     .prod 196942 (.rootblue 1) (.blue 0 1),.prod 463705 (.blue 0 1) (.red 0 2),
     .prod 1429202 (.blue 0 1) (.blue 1 2)]
  | 3, 13 =>
    [.size (-231659) 7,.size (-320596) 8,.size 305411 14,.size 454074 15,.size 997655 16,
     .lin 520038 8 (.rootred 2),.lin 106343 8 (.blue 0 1),.lin 84830 11 (.blue 0 1),
     .lin 895592 8 (.red 0 2),.lin 198160 11 (.red 0 2),.lin 178075 14 (.red 0 2),
     .prod 108360 (.deg 0) (.deg 2),.prod 129962 (.rootblue 0) (.rootblue 1),
     .prod 54799 (.rootblue 0) (.blue 0 1),.prod 281982 (.rootblue 0) (.blue 1 2),
     .prod 18605 (.deg 1) (.rootblue 1),.prod 17424 (.deg 1) (.blue 0 1),
     .prod 157141 (.rootblue 1) (.rootred 2),.prod 476398 (.deg 2) (.rootred 2),
     .prod 16756 (.rootred 2) (.blue 0 1),.prod 515685 (.blue 0 1) (.red 0 2),
     .prod 73973 (.red 0 2) (.blue 1 2),.sos 121 [-2,4,-4,0,-4,-7,-1,4,14,-4,0,-7,7,-1,-5,-16],
     .sos 241 [-6,-10,12,6,-14,-1,10,2,0,-8,16,-9,-4,-8,11,1],
     .sos 1183 [2,1,-5,-2,6,15,-5,-9,0,3,9,-16,10,-6,0,3],
     .sos 5245 [-16,4,-7,10,-6,12,-5,12,-2,1,-2,0,-1,6,-1,3]]
  | 3, 14 =>
    [.size (-69816) 15,.size (-76304) 16,.lin 1110268 6 (.deg 0),.lin 1100078 16 (.rootred 0),
     .lin 260415 8 (.deg 1),.lin 668201 6 (.red 0 1),.lin 426201 16 (.red 0 2),
     .lin 70883 16 (.blue 1 2),.prod 1919591 (.rootred 0) (.deg 1),
     .prod 125352 (.rootred 0) (.rootblue 1),.prod 1770254 (.rootred 0) (.red 0 1),
     .prod 1108238 (.rootred 0) (.blue 1 2),.prod 3129669 (.deg 1) (.rootred 2),
     .prod 100516 (.deg 1) (.red 0 2),.prod 3857468 (.rootblue 1) (.rootred 2),
     .prod 62837 (.mindeg 2) (.rootred 2),.prod 22719 (.mindeg 2) (.red 0 2),
     .prod 2728014 (.rootred 2) (.red 0 1),.prod 601125 (.red 0 1) (.red 0 2),
     .prod 1292910 (.red 0 1) (.blue 1 2),.prod 527445 (.red 0 2) (.blue 1 2),
     .sos 460 [-5,10,1,6,8,-4,-6,-11,-12,-9,-15,14,-3,16,-4,12],
     .sos 2228 [3,16,-8,-4,-6,8,-13,8,7,11,-7,15,2,-1,-7,-15],
     .sos 5987 [-9,8,-3,16,-16,-5,11,2,6,4,5,-1,-7,4,-9,3]]
  | 3, 15 =>
    [.size 130210 15,.size 472272 16,.lin 99161 12 (.rootblue 0),.lin 11913 15 (.rootblue 1),
     .lin 127774 16 (.rootred 2),.lin 12794 6 (.red 0 1),.lin 1366907 12 (.red 0 1),
     .lin 798710 16 (.red 0 1),.lin 30490 6 (.red 0 2),.lin 1169667 16 (.red 0 2),
     .lin 144397 15 (.blue 1 2),.lin 544627 16 (.blue 1 2),.prod 363669 (.deg 0) (.red 0 1),
     .prod 36556 (.deg 0) (.red 0 2),.prod 24335 (.deg 0) (.blue 1 2),
     .prod 83881 (.rootblue 0) (.deg 1),.prod 201210 (.rootblue 0) (.rootblue 1),
     .prod 486410 (.rootblue 0) (.red 0 1),.prod 175598 (.deg 1) (.rootblue 1),
     .prod 295195 (.deg 1) (.red 0 1),.prod 53492 (.rootblue 1) (.red 0 1),
     .prod 113537 (.rootblue 1) (.red 0 2),.prod 38649 (.rootblue 1) (.blue 1 2),
     .prod 269770 (.deg 2) (.rootred 2),.prod 142208 (.deg 2) (.red 0 1),
     .prod 4544 (.deg 2) (.blue 1 2),.prod 5938 (.rootred 2) (.blue 1 2),
     .prod 862652 (.red 0 1) (.red 0 2),.sos 513 [-12,-14,6,16,-5,1,-3,10,-3,-14,-1,-7,12,0,7,4],
     .sos 2752 [6,-6,-2,-3,2,8,-1,-8,-3,5,1,-16,8,6,-2,-2],
     .sos 5107 [-2,12,-14,8,-1,14,-16,3,0,1,1,1,0,-1,0,3]]
  | 3, 26 =>
    [.lin 505861 4 (.red 0 1),.lin 2237044 12 (.red 0 1)]
  | 3, 27 =>
    [.size (-1354793) 16,.lin 226484 11 (.red 0 1),.prod 299285 (.deg 0) (.red 0 1),
     .prod 612354 (.rootblue 0) (.rootred 1),.prod 108838 (.rootblue 0) (.red 0 1),
     .prod 517121 (.rootblue 0) (.red 1 2),.prod 49220 (.mindeg 1) (.red 0 2),
     .prod 360354 (.mindeg 1) (.red 1 2),.sos 906 [1,-6,4,0,4,0,1,-1,3,-2,5,3,5,3,-16,6],
     .sos 356 [-16,2,4,1,4,1,1,1,0,7,8,-14,8,-14,0,2],
     .sos 728 [0,0,-1,8,1,-8,0,0,0,0,16,-6,-16,6,0,0]]
  | 3, 29 =>
    [.size (-96588) 13,.size 309465 14,.size (-183637) 16,.lin 342700 13 (.rootred 2),
     .lin 284190 4 (.blue 0 1),.lin 45103 10 (.blue 0 1),.lin 15028 13 (.blue 0 1),
     .lin 237427 16 (.blue 0 1),.prod 251251 (.deg 0) (.rootred 2),
     .prod 78903 (.rootblue 0) (.blue 0 1),.prod 97243 (.rootblue 0) (.red 1 2),
     .prod 510150 (.deg 2) (.rootred 2),.prod 14611 (.mindeg 2) (.blue 0 1),
     .prod 81132 (.red 0 2) (.red 1 2),.sos 51 [-14,2,2,15,-16,-8,-8,8,6,-1,-1,-13,10,-6,-6,-9],
     .sos 72 [0,16,-16,0,0,13,-13,0,0,1,-1,0,0,0,0,0],
     .sos 640 [-4,-6,-6,8,-9,16,16,-12,1,4,4,-7,1,-5,-5,11]]
  | 3, 31 =>
    [.lin 26314 16 (.rootblue 0),.lin 3579 16 (.deg 2),.lin 612014 8 (.red 0 1),
     .lin 213635 9 (.red 0 1),.lin 368032 12 (.red 0 1),.prod 73201 (.deg 0) (.red 1 2),
     .prod 95843 (.rootblue 0) (.rootblue 1),.prod 566707 (.rootblue 0) (.red 1 2),
     .prod 302483 (.deg 2) (.rootred 2),.prod 94823 (.deg 2) (.red 0 2),
     .prod 55731 (.red 0 2) (.red 1 2),.sos 4078 [0,4,-4,0,0,4,-4,0,0,-1,1,0,0,2,-2,0],
     .sos 689 [-1,-2,-2,14,-16,4,4,-2,0,2,2,12,-4,-5,-5,-3]]
  | 3, 37 =>
    [.size (-3012) 9,.size 31485 10,.size 23558 12,.size 58566 16,.lin 11164 10 (.blue 0 1),
     .prod 3935 (.blue 0 1) (.blue 0 2),.sos 6 [6,1,1,-8,1,-8,-8,9,10,-8,-8,9,-8,9,9,-16]]
  | 3, 39 =>
    [.size (-656538) 16,.lin 55113 12 (.deg 2),.lin 48847 9 (.red 0 1),.lin 273550 12 (.red 0 1),
     .lin 1647368 16 (.red 0 1),.lin 40180 14 (.blue 0 2),.lin 49214 15 (.blue 0 2),
     .prod 8381 (.rootblue 0) (.blue 1 2),.prod 4040 (.deg 2) (.rootblue 2),
     .prod 39958 (.deg 2) (.red 0 1),.sos 474 [-8,15,15,-2,3,-7,-7,-3,-1,-2,-2,16,-5,1,1,-3],
     .sos 3342 [-16,-3,-3,0,3,2,2,10,1,-1,-1,-1,-2,-1,-1,-1]]
  | 3, 47 =>
    [.size (-1935) 15,.lin 33730 16 (.deg 0),.lin 6990 10 (.rootblue 0),.lin 17322 12 (.rootblue 0),
     .lin 36316 11 (.red 0 1),.lin 1898876 12 (.red 0 1),.lin 24583 14 (.red 0 1),
     .prod 70076 (.rootblue 0) (.rootblue 1),.prod 55646 (.rootblue 0) (.red 0 1),
     .prod 149182 (.deg 1) (.red 0 1),.prod 59755 (.deg 1) (.blue 1 2),
     .prod 13372 (.rootblue 1) (.rootblue 2),.prod 10480 (.rootblue 1) (.blue 1 2),
     .prod 179713 (.red 0 1) (.blue 1 2),.sos 42 [0,0,-3,-16,3,16,0,0,0,0,11,-4,-11,4,0,0],
     .sos 538 [5,0,-16,14,-16,14,-1,4,-5,-5,-2,8,-2,8,1,0]]
  | _, _ => []

def caseD18 : Case := mkCase ⟨6, 13, 38, 18, 7, 18, 7, 18, true⟩ itemsD18
  [696762140400000,2863605707864400,1367140410218640,-41939852641080,-6739242664355880,-9840994838902080] 3709

def itemsD19 : Items
  | 1, 0 =>
    [.size (-16777216) 3,.size 10074913 4]
  | 1, 1 =>
    [.size (-678136) 4]
  | 2, 0 =>
    [.size (-923611) 6,.size (-311540) 8,.lin 56943 0 (.blue 0 1),.lin 158319 4 (.blue 0 1),
     .lin 438803 5 (.blue 0 1),.lin 908458 6 (.blue 0 1),.lin 550485 8 (.blue 0 1)]
  | 2, 1 =>
    [.size 880723 3,.size (-144894) 4,.size (-164346) 5,.size (-90627) 6,.size 110623 7,
     .lin 922420 3 (.deg 0),.lin 274018 3 (.rootblue 0),.prod 561236 (.deg 0) (.rootred 1),
     .prod 356868 (.rootblue 0) (.rootred 1),.prod 1518341 (.deg 1) (.rootred 1)]
  | 2, 2 =>
    [.lin 7147036 0 (.red 0 1),.lin 35453 1 (.red 0 1),.lin 640651 5 (.red 0 1),
     .lin 178729 8 (.red 0 1)]
  | 2, 3 =>
    [.size 55269 7,.prod 904635 (.deg 1) (.rootred 1)]
  | 2, 7 =>
    [.size (-2759) 8]
  | 3, 0 =>
    [.size (-1899) 2,.size (-517) 4,.size 2962 8,.size (-1051) 10,.size 699 12,
     .lin 4021 3 (.rootred 0),.lin 570 7 (.rootred 0),.lin 2622 9 (.rootred 0),
     .lin 295 12 (.blue 0 1),.lin 684 13 (.blue 0 1),.prod 23 (.mindeg 0) (.blue 0 1),
     .prod 303 (.rootred 0) (.blue 1 2)]
  | 3, 1 =>
    [.size 919 3,.size (-8235) 4,.size 595 9,.size (-3502) 10,.size 2159 11,.size (-4240) 12,
     .size (-19) 16,.lin 423 1 (.deg 0),.lin 2724 8 (.deg 0),.lin 184 11 (.deg 0),
     .lin 1653 16 (.deg 0),.lin 1354 7 (.rootblue 0),.lin 2157 16 (.rootblue 0),
     .lin 9629 6 (.rootred 1),.lin 10075 8 (.rootred 1),.lin 140 15 (.rootred 1),
     .lin 571 10 (.blue 0 1),.lin 23 15 (.blue 0 1),.lin 1558 3 (.blue 1 2),.lin 4338 4 (.blue 1 2),
     .lin 16760 7 (.blue 1 2),.lin 15 11 (.blue 1 2),.lin 2142 12 (.blue 1 2),.lin 633 16 (.blue 1 2),
     .prod 1057 (.deg 0) (.rootblue 0),.prod 3977 (.rootblue 0) (.rootred 1),
     .prod 961 (.rootblue 0) (.blue 1 2),.prod 106 (.mindeg 1) (.blue 1 2)]
  | 3, 2 =>
    [.size 849 5,.size 2301 6,.size 8114 12,.size (-4554) 13,.size (-12144) 14,
     .lin 10211 16 (.rootred 0),.lin 11582 13 (.rootred 2),.lin 15237 16 (.rootred 2),
     .lin 3193 2 (.red 0 1),.lin 19007 8 (.red 0 1),.lin 10054 10 (.red 0 1),.lin 3019 12 (.red 0 1),
     .lin 982 16 (.red 0 1),.lin 3170 6 (.blue 0 2),.lin 1709 10 (.blue 0 2),.lin 7914 13 (.blue 0 2),
     .lin 7608 15 (.blue 0 2),.prod 1262 (.deg 0) (.rootred 0),.prod 1240 (.deg 0) (.blue 0 2),
     .prod 1220 (.mindeg 0) (.red 0 1),.prod 5851 (.deg 2) (.blue 0 2),
     .prod 4171 (.rootred 2) (.red 0 1)]
  | 3, 3 =>
    [.size 14757 7,.size 2304 12,.size (-547) 13,.size (-639) 14,.size (-658) 15,.size 3470 16,
     .lin 7729 5 (.deg 0),.lin 6091 7 (.deg 0),.lin 1013 4 (.rootblue 0),.lin 14048 5 (.rootblue 0),
     .lin 25815 7 (.rootblue 0),.lin 306 14 (.rootblue 0),.lin 4555 12 (.rootred 1),
     .lin 2071 16 (.rootred 1),.lin 2320 7 (.rootred 2),.lin 6723 12 (.rootred 2),
     .lin 10165 5 (.red 0 1),.lin 13132 7 (.red 0 1),.lin 295 12 (.red 0 1),.lin 423 2 (.blue 0 2),
     .lin 10115 8 (.blue 0 2),.lin 10631 7 (.blue 1 2),.lin 1835 14 (.blue 1 2),
     .lin 259 15 (.blue 1 2),.prod 8724 (.deg 0) (.rootred 2),.prod 135 (.deg 0) (.red 0 1),
     .prod 356 (.mindeg 0) (.blue 1 2),.prod 2202 (.rootblue 0) (.rootred 1),
     .prod 12148 (.rootblue 0) (.rootred 2),.prod 214 (.rootblue 0) (.blue 0 2),
     .prod 405 (.rootblue 0) (.blue 1 2),.prod 7857 (.rootred 1) (.red 0 1),
     .prod 7145 (.rootred 1) (.blue 0 2),.prod 2606 (.deg 2) (.rootred 2),
     .prod 232 (.mindeg 2) (.blue 1 2),.prod 20206 (.rootred 2) (.red 0 1),
     .prod 3343 (.rootred 2) (.blue 0 2),.prod 528 (.red 0 1) (.blue 0 2),
     .prod 1179 (.red 0 1) (.blue 1 2)]
  | 3, 5 =>
    [.size (-2837) 6,.size 3298 8,.size (-12) 9,.size (-835) 12,.size 126 13,.size (-118) 16,
     .lin 3292 5 (.rootblue 0),.lin 7494 7 (.rootblue 0),.lin 3536 5 (.rootred 2),
     .lin 2328 6 (.rootred 2),.lin 3225 12 (.rootred 2),.lin 216 5 (.blue 0 1),
     .prod 620 (.deg 0) (.rootblue 0),.prod 1280 (.deg 0) (.rootblue 1),
     .prod 994 (.rootblue 0) (.rootblue 1),.prod 577 (.rootblue 0) (.blue 0 1),
     .prod 258 (.rootblue 0) (.blue 0 2),.prod 968 (.rootred 2) (.blue 0 1),
     .prod 368 (.blue 0 1) (.blue 0 2)]
  | 3, 7 =>
    [.size 4136 6,.size 1722 8,.size 216 13,.size 253 16,.lin 5628 7 (.deg 0),.lin 2284 10 (.deg 0),
     .lin 6528 7 (.rootblue 0),.lin 2008 10 (.rootblue 0),.lin 615 12 (.rootblue 0),
     .lin 14086 6 (.rootred 2),.lin 370 8 (.rootred 2),.lin 3875 14 (.rootred 2),
     .lin 955 2 (.red 0 1),.lin 436 5 (.red 0 1),.lin 8637 8 (.red 0 1),.lin 2967 10 (.red 0 1),
     .lin 68 13 (.red 0 1),.lin 548 14 (.red 0 1),.prod 388 (.deg 0) (.blue 1 2),
     .prod 1129 (.rootblue 0) (.blue 0 2),.prod 291 (.deg 2) (.red 0 1),.prod 9 (.deg 2) (.blue 0 2),
     .prod 436 (.red 0 1) (.blue 0 2)]
  | 3, 10 =>
    [.size (-629) 7,.size (-1253) 15,.size (-15389) 16,.lin 15784 8 (.deg 0),.lin 3206 9 (.rootred 0),
     .lin 1341 11 (.rootred 0),.lin 16290 16 (.rootred 0),.lin 98648 16 (.rootred 1),
     .lin 3000 4 (.red 0 1),.lin 10829 9 (.red 0 1),.lin 4872 11 (.red 0 1),.lin 15187 13 (.red 0 1),
     .lin 16167 15 (.red 0 1),.lin 39809 16 (.red 0 1),.lin 2148 15 (.blue 1 2),
     .lin 16977 16 (.blue 1 2),.prod 14866 (.deg 0) (.red 0 1),.prod 6654 (.deg 0) (.blue 1 2),
     .prod 6743 (.deg 1) (.rootred 1)]
  | 3, 11 =>
    [.size (-56) 15,.size 2442 16,.lin 8663 15 (.rootred 1),.lin 7260 4 (.red 0 1),
     .lin 140 9 (.red 0 1),.lin 282 15 (.blue 1 2),.prod 390 (.deg 0) (.red 0 1),
     .prod 7709 (.mindeg 0) (.rootred 1),.prod 17047 (.deg 1) (.rootred 1),
     .prod 1145 (.rootred 1) (.blue 1 2),.prod 2822 (.red 0 1) (.blue 1 2)]
  | 3, 12 =>
    [.size 4179 16,.lin 5894 8 (.deg 0),.lin 3594 14 (.rootred 0),.lin 3503 16 (.rootblue 1),
     .lin 6694 10 (.red 0 2),.prod 8212 (.deg 0) (.rootred 0),.prod 51 (.deg 0) (.blue 1 2),
     .prod 3735 (.deg 1) (.mindeg 1),.prod 1382 (.deg 1) (.blue 0 1),
     .prod 7796 (.mindeg 1) (.rootblue 1),.prod 1162 (.blue 0 1) (.red 0 2)]
  | 3, 13 =>
    [.size (-2140) 7,.size 8407 8,.size (-764) 14,.size 1087 15,.size 1917 16,
     .lin 4308 6 (.rootblue 0),.lin 433 11 (.rootblue 0),.lin 990 16 (.rootblue 0),
     .lin 1970 14 (.deg 1),.lin 1221 13 (.rootred 2),.lin 213 4 (.blue 0 1),.lin 45 7 (.blue 0 1),
     .lin 5691 8 (.blue 0 1),.lin 65 9 (.blue 0 1),.lin 48 10 (.blue 0 1),.lin 2098 6 (.red 0 2),
     .lin 192 11 (.red 0 2),.lin 293 8 (.blue 1 2),.prod 295 (.deg 0) (.deg 1),
     .prod 1292 (.deg 0) (.red 0 2),.prod 329 (.mindeg 0) (.rootred 2),
     .prod 1270 (.rootblue 0) (.deg 1),.prod 528 (.deg 1) (.rootblue 1),
     .prod 12541 (.deg 1) (.rootred 2),.prod 6482 (.deg 1) (.red 0 2),
     .prod 8415 (.rootblue 1) (.rootred 2),.prod 2358 (.rootblue 1) (.red 0 2),
     .prod 2156 (.deg 2) (.rootred 2),.prod 2140 (.rootred 2) (.blue 0 1),
     .prod 2208 (.blue 0 1) (.red 0 2),.prod 845 (.blue 0 1) (.blue 1 2),
     .prod 9 (.red 0 2) (.blue 1 2)]
  | 3, 14 =>
    [.size (-987) 15,.size (-161) 16,.lin 2916 8 (.rootblue 1),.lin 6009 16 (.rootblue 1),
     .lin 1155 11 (.red 0 1),.lin 11815 10 (.red 0 2),.lin 4854 14 (.red 0 2),.lin 528 15 (.red 0 2),
     .prod 744 (.deg 0) (.rootred 0),.prod 3692 (.deg 0) (.red 0 2),.prod 12402 (.rootred 0) (.deg 2),
     .prod 8079 (.rootred 0) (.red 0 1),.prod 11718 (.rootred 0) (.blue 1 2),
     .prod 4787 (.deg 1) (.rootred 2),.prod 9863 (.deg 1) (.red 0 1),
     .prod 10586 (.mindeg 1) (.red 0 2),.prod 3228 (.rootblue 1) (.rootred 2),
     .prod 663 (.rootblue 1) (.red 0 1),.prod 10565 (.deg 2) (.rootred 2),
     .prod 3784 (.mindeg 2) (.red 0 2),.prod 1582 (.rootred 2) (.red 0 1),
     .prod 8138 (.red 0 1) (.blue 1 2),.prod 4804 (.red 0 2) (.blue 1 2)]
  | 3, 15 =>
    [.size 2109 15,.size (-143) 16,.lin 803 6 (.rootblue 0),.lin 2105 12 (.rootblue 0),
     .lin 140 15 (.rootblue 1),.lin 2777 16 (.rootred 2),.lin 3757 7 (.red 0 1),
     .lin 445 14 (.red 0 1),.lin 2092 12 (.red 0 2),.lin 720 16 (.blue 1 2),
     .prod 234 (.deg 0) (.red 0 1),.prod 436 (.deg 0) (.red 0 2),.prod 138 (.deg 0) (.blue 1 2),
     .prod 205 (.rootblue 0) (.deg 2),.prod 1559 (.rootblue 0) (.red 0 1),
     .prod 221 (.rootblue 0) (.blue 1 2),.prod 385 (.rootblue 1) (.deg 2),
     .prod 951 (.rootblue 1) (.rootred 2),.prod 2317 (.rootblue 1) (.red 0 2),
     .prod 1431 (.rootblue 1) (.blue 1 2),.prod 4482 (.deg 2) (.rootred 2),
     .prod 6957 (.red 0 1) (.red 0 2),.prod 2986 (.red 0 1) (.blue 1 2),
     .prod 460 (.red 0 2) (.blue 1 2)]
  | 3, 26 =>
    [.size 1550 16]
  | 3, 27 =>
    [.size 3682 15,.size (-2708) 16,.lin 2063 16 (.rootblue 0),.lin 418 4 (.red 0 1),
     .lin 2309 11 (.red 0 1),.prod 14748 (.mindeg 0) (.rootred 1),.prod 1915 (.mindeg 0) (.red 1 2),
     .prod 1205 (.mindeg 1) (.red 1 2),.prod 973 (.red 0 1) (.red 0 2)]
  | 3, 29 =>
    [.size 996 16,.lin 213 4 (.blue 0 1),.lin 1428 8 (.blue 0 1),.lin 897 12 (.blue 0 1),
     .lin 274 13 (.blue 0 1),.lin 49 16 (.red 0 2),.prod 386 (.deg 0) (.red 0 2),
     .prod 438 (.mindeg 0) (.blue 0 1),.prod 815 (.deg 2) (.rootred 2),
     .prod 1707 (.rootred 2) (.blue 0 1),.prod 3768 (.rootred 2) (.red 0 2)]
  | 3, 31 =>
    [.lin 841 14 (.rootblue 0),.lin 622 4 (.red 0 1),.lin 1656 12 (.red 0 1),.lin 2117 13 (.red 0 1),
     .lin 3030 14 (.red 0 1),.lin 589 14 (.red 0 2),.prod 1405 (.rootblue 0) (.rootred 2),
     .prod 594 (.rootblue 0) (.red 0 1)]
  | 3, 37 =>
    [.size 214 10,.size (-543) 12,.size (-503) 16,.prod 223 (.deg 0) (.blue 1 2)]
  | 3, 39 =>
    [.size (-492) 12,.size 341 13,.size 657 14,.lin 315 12 (.rootblue 0),.lin 322 12 (.deg 2),
     .lin 390 16 (.rootblue 2),.lin 112 10 (.red 0 1),.lin 206 13 (.blue 0 2),
     .prod 157 (.deg 0) (.blue 1 2),.prod 451 (.rootblue 0) (.deg 2),
     .prod 274 (.rootblue 0) (.blue 0 2),.prod 2117 (.deg 2) (.red 0 1),
     .prod 1061 (.rootblue 2) (.red 0 1),.prod 185 (.rootblue 2) (.blue 0 2),
     .prod 1331 (.red 0 1) (.blue 0 2),.prod 154 (.blue 0 2) (.blue 1 2)]
  | 3, 47 =>
    [.size 100 15,.size (-96) 16,.lin 44 16 (.deg 0),.lin 264 10 (.red 0 1),.lin 302 15 (.red 0 1),
     .prod 110 (.deg 0) (.rootblue 0),.prod 1800 (.deg 0) (.blue 1 2),
     .prod 141 (.rootblue 0) (.rootblue 1),.prod 377 (.rootblue 0) (.red 0 1),
     .prod 1251 (.rootblue 0) (.blue 1 2),.prod 1502 (.deg 1) (.rootblue 2),
     .prod 739 (.rootblue 1) (.rootblue 2)]
  | 3, 63 =>
    [.lin 986 12 (.red 0 1),.prod 1168 (.deg 0) (.rootblue 1)]
  | _, _ => []

def caseD19 : Case := mkCase ⟨6, 13, 38, 19, 7, 19, 7, 19, true⟩ itemsD19
  [-2615787638400,-8771091037980,-3730310875080,7985804508360,9196083600,-8327708755200] 710

def itemsD20 : Items
  | 1, 0 =>
    [.size (-5565324) 3,.size 5897556 4,.lin 42037 3 (.rootred 0),
     .prod 16777216 (.deg 0) (.rootred 0)]
  | 2, 0 =>
    [.size 99673 4,.size (-329868) 6,.size (-103007) 8,.lin 1707 2 (.rootred 0),
     .lin 8870 5 (.rootred 0),.lin 52069 8 (.rootred 0),.lin 754766 0 (.blue 0 1),
     .lin 138377 5 (.blue 0 1),.lin 280013 6 (.blue 0 1),.lin 141344 8 (.blue 0 1),
     .prod 7870 (.mindeg 0) (.blue 0 1)]
  | 2, 1 =>
    [.size 268058 3,.size (-3017) 5,.size (-19639) 6,.size 16576 7,.lin 269487 3 (.deg 0),
     .lin 247553 3 (.rootblue 0),.lin 17533 8 (.rootblue 0),.prod 236740 (.deg 0) (.rootred 1),
     .prod 253686 (.rootblue 0) (.rootred 1),.prod 302820 (.deg 1) (.rootred 1)]
  | 2, 2 =>
    [.lin 4956162 0 (.red 0 1),.lin 20277 1 (.red 0 1),.lin 60825 2 (.red 0 1),
     .lin 11572 6 (.red 0 1),.lin 8812 8 (.red 0 1)]
  | 2, 3 =>
    [.size 14316 7,.prod 296760 (.deg 1) (.rootred 1)]
  | 2, 5 =>
    [.lin 878 4 (.blue 0 1)]
  | 2, 7 =>
    [.lin 12710 1 (.red 0 1),.lin 17721 4 (.red 0 1)]
  | 3, 0 =>
    [.size (-146) 2,.size (-159) 16,.lin 36 15 (.rootred 0),.lin 217 10 (.blue 0 1),
     .lin 234 13 (.blue 0 1),.prod 49 (.mindeg 0) (.rootred 0)]
  | 3, 1 =>
    [.size (-385) 4,.size 29 9,.lin 216 1 (.deg 0),.lin 781 8 (.deg 0),.lin 1140 11 (.deg 0),
     .lin 1174 12 (.deg 0),.lin 576 16 (.deg 0),.lin 84 1 (.rootblue 0),.lin 192 8 (.rootblue 0),
     .lin 346 11 (.rootblue 0),.lin 144 12 (.rootblue 0),.lin 379 16 (.rootblue 0),
     .lin 1721 6 (.rootred 1),.lin 305 8 (.rootred 1),.lin 866 15 (.rootred 1),.lin 127 4 (.blue 1 2),
     .lin 173 15 (.blue 1 2),.prod 546 (.deg 0) (.mindeg 1),.prod 12 (.mindeg 0) (.rootred 1),
     .prod 448 (.mindeg 0) (.blue 1 2),.prod 74 (.rootblue 0) (.mindeg 1),
     .prod 263 (.mindeg 1) (.blue 1 2)]
  | 3, 2 =>
    [.size (-309) 12,.size (-1653) 14,.size 774 16,.lin 131 14 (.rootred 0),.lin 2892 16 (.rootred 0),
     .lin 2458 16 (.rootred 2),.lin 1516 2 (.red 0 1),.lin 204 6 (.red 0 1),.lin 66 10 (.red 0 1),
     .lin 151 13 (.red 0 1),.lin 2 16 (.red 0 1),.lin 44 13 (.blue 0 2),.lin 1065 14 (.blue 0 2),
     .prod 49 (.mindeg 2) (.rootred 2)]
  | 3, 3 =>
    [.size 605 7,.size (-2431) 8,.size (-160) 11,.size 132 13,.size 145 14,.size (-626) 15,
     .size (-1318) 16,.lin 2032 5 (.deg 0),.lin 3265 7 (.deg 0),.lin 1101 5 (.rootblue 0),
     .lin 390 14 (.rootblue 0),.lin 654 14 (.rootred 1),.lin 985 15 (.rootred 1),
     .lin 846 7 (.rootred 2),.lin 1630 15 (.rootred 2),.lin 465 5 (.red 0 1),.lin 294 7 (.red 0 1),
     .lin 605 8 (.red 0 1),.lin 275 13 (.red 0 1),.lin 216 2 (.blue 0 2),.lin 322 8 (.blue 1 2),
     .lin 154 11 (.blue 1 2),.lin 12 13 (.blue 1 2),.lin 139 16 (.blue 1 2),
     .prod 185 (.deg 0) (.rootblue 0),.prod 37 (.deg 0) (.rootred 1),.prod 3058 (.deg 0) (.rootred 2),
     .prod 872 (.deg 0) (.red 0 1),.prod 1644 (.rootblue 0) (.rootred 2),
     .prod 362 (.rootblue 0) (.red 0 1),.prod 14 (.rootblue 0) (.blue 1 2),
     .prod 98 (.mindeg 1) (.blue 1 2),.prod 211 (.rootred 1) (.blue 0 2),
     .prod 612 (.deg 2) (.rootred 2),.prod 253 (.mindeg 2) (.blue 1 2),
     .prod 388 (.rootred 2) (.red 0 1)]
  | 3, 5 =>
    [.size 26 5,.size (-355) 8,.size (-60) 9,.lin 1489 7 (.deg 0),.lin 1414 7 (.rootblue 0),
     .lin 123 12 (.rootblue 0),.lin 1 6 (.deg 2),.lin 368 6 (.rootred 2),.lin 53 14 (.rootred 2),
     .lin 45 4 (.blue 0 1),.lin 24 12 (.blue 0 1)]
  | 3, 7 =>
    [.size 85 6,.size (-208) 14,.size (-47) 16,.lin 196 7 (.deg 0),.lin 26 8 (.rootblue 0),
     .lin 163 14 (.rootblue 0),.lin 224 16 (.rootblue 0),.lin 113 8 (.rootred 2),
     .lin 544 8 (.red 0 1),.lin 109 9 (.red 0 1),.lin 13 14 (.red 0 1),.prod 188 (.deg 0) (.blue 1 2),
     .prod 32 (.mindeg 2) (.red 0 1)]
  | 3, 10 =>
    [.size 339 15,.size 3311 16,.lin 226 16 (.deg 0),.lin 115 11 (.rootred 0),
     .lin 1314 16 (.rootred 0),.lin 2854 16 (.rootred 1),.lin 435 12 (.red 0 1),
     .lin 1454 13 (.red 0 1),.lin 185 14 (.red 0 1),.lin 2015 15 (.red 0 1),.lin 1746 15 (.blue 1 2),
     .prod 49 (.deg 0) (.rootred 0),.prod 62 (.mindeg 1) (.red 0 2)]
  | 3, 11 =>
    [.size (-296) 15,.size (-38) 16,.lin 86 8 (.rootblue 0),.lin 260 9 (.rootblue 0),
     .lin 246 16 (.rootblue 0),.lin 1391 15 (.rootred 1),.lin 754 9 (.red 0 1),
     .lin 120 15 (.blue 1 2),.prod 1958 (.mindeg 0) (.rootred 1),.prod 18 (.mindeg 1) (.blue 1 2)]
  | 3, 12 =>
    [.size 149 16,.lin 536 10 (.rootred 0),.lin 134 10 (.red 0 2),.prod 440 (.deg 1) (.mindeg 1),
     .prod 242 (.mindeg 1) (.rootblue 1),.prod 239 (.mindeg 1) (.red 0 2)]
  | 3, 13 =>
    [.size (-242) 8,.size 69 13,.lin 91 11 (.rootblue 0),.lin 198 16 (.rootblue 0),
     .lin 32 14 (.rootblue 1),.lin 593 8 (.rootred 2),.lin 59 3 (.blue 0 1),.lin 62 7 (.blue 0 1),
     .lin 338 8 (.blue 0 1),.lin 146 12 (.blue 0 1),.lin 54 8 (.blue 1 2),
     .prod 210 (.deg 0) (.rootblue 1),.prod 228 (.deg 0) (.red 0 2),
     .prod 123 (.mindeg 0) (.rootred 2),.prod 413 (.rootblue 0) (.deg 1),
     .prod 265 (.rootblue 0) (.rootblue 1),.prod 72 (.deg 1) (.rootblue 1),
     .prod 107 (.deg 1) (.rootred 2),.prod 160 (.deg 1) (.red 0 2),.prod 146 (.mindeg 1) (.blue 0 1),
     .prod 122 (.deg 2) (.blue 0 1),.prod 193 (.blue 0 1) (.red 0 2),
     .prod 130 (.blue 0 1) (.blue 1 2)]
  | 3, 14 =>
    [.size (-226) 15,.size 493 16,.lin 1296 16 (.deg 1),.lin 1843 16 (.rootblue 1),
     .lin 30 11 (.red 0 1),.lin 266 16 (.red 0 1),.lin 1 14 (.red 0 2),.lin 217 15 (.red 0 2),
     .prod 269 (.deg 0) (.rootred 0),.prod 237 (.mindeg 0) (.rootred 2),
     .prod 48 (.rootred 0) (.rootblue 1),.prod 42 (.rootred 0) (.red 0 1),
     .prod 1611 (.deg 1) (.rootred 2),.prod 272 (.mindeg 1) (.red 0 2),
     .prod 1288 (.deg 2) (.rootred 2),.prod 51 (.mindeg 2) (.red 0 2),
     .prod 226 (.red 0 1) (.blue 1 2)]
  | 3, 15 =>
    [.lin 15 12 (.deg 0),.lin 28 14 (.rootblue 0),.lin 33 15 (.rootblue 1),.lin 531 4 (.red 0 1),
     .lin 1983 7 (.red 0 1),.lin 2 10 (.red 0 1),.lin 172 15 (.red 0 1),.lin 129 16 (.blue 1 2),
     .prod 64 (.deg 0) (.rootblue 1),.prod 578 (.deg 0) (.red 0 1),.prod 205 (.deg 0) (.red 0 2),
     .prod 146 (.mindeg 0) (.deg 1),.prod 374 (.rootblue 0) (.deg 2),
     .prod 15 (.rootblue 0) (.rootred 2),.prod 521 (.rootblue 0) (.red 0 1),
     .prod 169 (.rootblue 0) (.blue 1 2),.prod 288 (.deg 1) (.rootred 2),
     .prod 40 (.mindeg 1) (.rootblue 1),.prod 66 (.rootblue 1) (.deg 2),
     .prod 101 (.deg 2) (.rootred 2),.prod 512 (.red 0 1) (.red 0 2),.prod 290 (.red 0 1) (.blue 1 2),
     .prod 22 (.red 0 2) (.blue 1 2)]
  | 3, 29 =>
    [.size 21 14,.size 24 16,.lin 2 14 (.rootred 2),.lin 76 8 (.blue 0 1),.lin 143 10 (.blue 0 1),
     .lin 248 12 (.blue 0 1),.lin 17 13 (.blue 0 1),.prod 70 (.mindeg 0) (.blue 0 1),
     .prod 35 (.rootblue 0) (.red 1 2),.prod 17 (.deg 2) (.blue 0 1)]
  | 3, 31 =>
    [.lin 35 14 (.rootblue 0),.lin 98 9 (.red 0 1),.lin 176 12 (.red 0 1),.lin 81 13 (.red 0 1),
     .lin 628 14 (.red 0 1),.prod 156 (.deg 0) (.rootred 2)]
  | _, _ => []

def caseD20 : Case := mkCase ⟨6, 13, 38, 20, 7, 20, 7, 20, true⟩ itemsD20
  [0,8616397590,340314912990,1202370913350,-3394069339410,-10736098145280] 1807

def itemsD21 : Items
  | 1, 0 =>
    [.size (-3465202) 3,.size 2578674 4,.lin 1289078 1 (.rootred 0),
     .prod 16777216 (.deg 0) (.rootred 0)]
  | 2, 0 =>
    [.size 86193 4,.size (-203748) 6,.size (-57614) 8,.lin 28186 8 (.rootred 0),
     .lin 1121893 0 (.blue 0 1),.lin 4748 4 (.blue 0 1),.lin 20420 5 (.blue 0 1),
     .lin 106761 6 (.blue 0 1),.lin 49780 8 (.blue 0 1),.prod 7972 (.mindeg 0) (.rootred 1),
     .prod 9756 (.mindeg 0) (.blue 0 1)]
  | 2, 1 =>
    [.size 109751 3,.size (-1043) 5,.size (-2970) 6,.size 7314 7,.lin 6440 3 (.deg 0),
     .lin 25449 1 (.rootblue 0),.lin 427 7 (.rootblue 0),.lin 5168 8 (.rootblue 0),
     .prod 50515 (.deg 0) (.rootred 1),.prod 57426 (.rootblue 0) (.rootred 1),
     .prod 83270 (.deg 1) (.rootred 1)]
  | 2, 2 =>
    [.lin 2328715 0 (.red 0 1),.lin 30886 1 (.red 0 1),.lin 87312 2 (.red 0 1),.lin 9263 6 (.red 0 1),
     .lin 5031 8 (.red 0 1)]
  | 2, 3 =>
    [.size 3607 7,.lin 248 5 (.rootblue 0),.prod 2516 (.rootblue 0) (.deg 1),
     .prod 78921 (.deg 1) (.rootred 1)]
  | 2, 5 =>
    [.size 4 5,.lin 2648 4 (.blue 0 1),.lin 14 8 (.blue 0 1)]
  | 2, 7 =>
    [.lin 5 6 (.rootblue 0),.lin 60 1 (.red 0 1),.lin 12391 4 (.red 0 1),.lin 102 5 (.red 0 1)]
  | 3, 0 =>
    [.size (-28) 2,.size (-118) 12,.lin 12 4 (.rootred 0),.lin 113 16 (.rootred 0),
     .lin 112 13 (.blue 0 1),.prod 12 (.mindeg 0) (.rootred 1)]
  | 3, 1 =>
    [.size (-13) 4,.lin 45 2 (.deg 0),.lin 628 4 (.deg 0),.lin 948 11 (.deg 0),.lin 8 16 (.deg 0),
     .lin 34 4 (.rootblue 0),.lin 37 16 (.rootblue 0),.lin 101 4 (.rootred 1),.lin 31 6 (.rootred 1),
     .lin 53 15 (.rootred 1),.lin 115 4 (.blue 1 2),.lin 56 16 (.blue 1 2),
     .prod 97 (.deg 0) (.mindeg 0),.prod 931 (.deg 0) (.mindeg 1),.prod 754 (.mindeg 0) (.blue 1 2),
     .prod 78 (.rootblue 0) (.mindeg 1),.prod 39 (.mindeg 1) (.blue 1 2)]
  | 3, 2 =>
    [.size (-10) 5,.size 120 6,.size (-209) 12,.size (-329) 14,.size 856 16,.lin 21 10 (.rootred 0),
     .lin 34 13 (.rootred 0),.lin 820 16 (.rootred 0),.lin 21 2 (.red 0 1),.lin 31 13 (.red 0 1),
     .lin 92 10 (.blue 0 2),.lin 53 14 (.blue 0 2),.lin 21 15 (.blue 0 2),
     .prod 48 (.deg 0) (.rootred 0),.prod 24 (.mindeg 2) (.rootred 2)]
  | 3, 3 =>
    [.size (-460) 8,.size (-25) 11,.size 49 13,.size 4 14,.size (-545) 16,.lin 984 5 (.deg 0),
     .lin 1892 7 (.deg 0),.lin 181 4 (.rootblue 0),.lin 210 14 (.rootred 1),.lin 4 15 (.rootred 1),
     .lin 8 7 (.rootred 2),.lin 161 1 (.red 0 1),.lin 103 8 (.red 0 1),.lin 51 13 (.red 0 1),
     .lin 4 8 (.blue 1 2),.lin 4 11 (.blue 1 2),.lin 45 13 (.blue 1 2),.lin 59 16 (.blue 1 2),
     .prod 988 (.deg 0) (.rootred 2),.prod 350 (.deg 0) (.red 0 1),.prod 12 (.deg 0) (.blue 1 2),
     .prod 89 (.rootblue 0) (.deg 1),.prod 224 (.rootblue 0) (.rootred 2),
     .prod 150 (.rootblue 0) (.red 0 1),.prod 54 (.rootblue 0) (.blue 0 2),
     .prod 127 (.rootred 1) (.blue 1 2),.prod 5 (.rootred 2) (.red 0 1),
     .prod 14 (.rootred 2) (.blue 0 2),.prod 85 (.red 0 1) (.blue 1 2)]
  | 3, 5 =>
    [.size 322 6,.size 91 14,.size (-5) 16,.lin 6 13 (.rootblue 0),.lin 43 4 (.blue 0 1)]
  | 3, 7 =>
    [.size (-13) 14,.lin 114 16 (.rootblue 0),.lin 14 8 (.deg 2),.lin 4 14 (.deg 2),
     .lin 27 13 (.rootred 2),.lin 197 4 (.red 0 1),.lin 289 8 (.red 0 1),.lin 190 14 (.red 0 1),
     .prod 9 (.mindeg 2) (.red 0 1),.prod 5 (.rootred 2) (.blue 0 2)]
  | 3, 10 =>
    [.size 1142 16,.lin 3 7 (.red 0 1),.lin 293 13 (.red 0 1),.lin 54 14 (.red 0 1),
     .lin 327 15 (.red 0 1),.prod 95 (.deg 0) (.red 0 1)]
  | 3, 11 =>
    [.size (-21) 15,.size (-59) 16,.lin 289 4 (.rootblue 0),.lin 78 9 (.rootblue 0),
     .lin 114 16 (.rootblue 0),.lin 81 15 (.rootred 1),.prod 598 (.mindeg 0) (.rootred 1),
     .prod 61 (.rootblue 0) (.blue 1 2),.prod 131 (.deg 1) (.rootred 1),
     .prod 49 (.mindeg 1) (.rootred 2),.prod 19 (.mindeg 1) (.blue 1 2)]
  | 3, 13 =>
    [.size 26 13,.size 107 15,.size 32 16,.lin 75 8 (.rootblue 0),.lin 126 12 (.rootblue 0),
     .lin 15 14 (.rootblue 0),.lin 8 16 (.rootblue 0),.lin 5 14 (.rootblue 1),
     .lin 12 15 (.rootblue 1),.lin 16 4 (.blue 0 1),.prod 11 (.deg 0) (.rootblue 1),
     .prod 19 (.deg 0) (.red 0 2),.prod 18 (.mindeg 0) (.rootblue 0),.prod 7 (.rootblue 0) (.deg 1),
     .prod 18 (.rootblue 0) (.deg 2),.prod 39 (.deg 1) (.rootred 2),
     .prod 13 (.mindeg 1) (.rootblue 1),.prod 8 (.deg 2) (.rootred 2),.prod 3 (.blue 0 1) (.red 0 2),
     .prod 18 (.blue 0 1) (.blue 1 2)]
  | 3, 14 =>
    [.lin 246 16 (.rootblue 1),.lin 12 13 (.red 0 2),.lin 27 15 (.red 0 2),
     .prod 78 (.deg 0) (.rootblue 1),.prod 759 (.deg 1) (.rootred 2),.prod 67 (.deg 2) (.rootred 2),
     .prod 18 (.mindeg 2) (.red 0 2)]
  | 3, 15 =>
    [.lin 77 14 (.rootblue 0),.lin 494 4 (.red 0 1),.lin 114 7 (.red 0 1),.lin 82 10 (.red 0 1),
     .lin 152 14 (.red 0 1),.lin 109 16 (.blue 1 2),.prod 9 (.deg 0) (.rootblue 0),
     .prod 690 (.deg 0) (.red 0 1),.prod 108 (.mindeg 0) (.deg 1),.prod 355 (.rootblue 0) (.red 0 1),
     .prod 27 (.mindeg 1) (.rootblue 1),.prod 280 (.mindeg 1) (.red 0 1),
     .prod 21 (.rootblue 1) (.deg 2),.prod 22 (.red 0 1) (.blue 1 2)]
  | 3, 27 =>
    [.prod 15 (.rootblue 0) (.rootred 1)]
  | 3, 29 =>
    [.size 20 13,.lin 16 13 (.rootred 2),.lin 6 8 (.blue 0 1),.lin 13 10 (.blue 0 1),
     .lin 67 12 (.blue 0 1),.prod 5 (.mindeg 0) (.blue 0 1),.prod 6 (.deg 2) (.blue 0 1)]
  | 3, 31 =>
    [.lin 12 9 (.red 0 1),.prod 46 (.deg 0) (.rootred 2)]
  | 3, 39 =>
    [.lin 3 10 (.red 0 1),.prod 2 (.rootblue 0) (.mindeg 2),.prod 6 (.mindeg 2) (.red 0 1)]
  | 3, 47 =>
    [.prod 1 (.rootblue 0) (.mindeg 1)]
  | _, _ => []

def caseD21 : Case := mkCase ⟨6, 13, 38, 21, 7, 21, 7, 21, true⟩ itemsD21
  [12892907520,14432226720,-1125052035000,1382524418520,807544882560,-21679753831080] 2904

def itemsD22 : Items
  | 1, 0 =>
    [.size (-3507435) 3,.size 11804830 4,.lin 3128834 1 (.rootred 0),.lin 1426067 3 (.rootred 0),
     .prod 16777216 (.deg 0) (.rootred 0)]
  | 2, 0 =>
    [.size 68466 4,.size 15950 5,.size (-448474) 6,.size (-167478) 8,.lin 1293687 0 (.blue 0 1),
     .lin 126669 5 (.blue 0 1),.lin 253339 6 (.blue 0 1),.lin 126669 8 (.blue 0 1)]
  | 2, 1 =>
    [.size 145451 3,.lin 85138 1 (.deg 0),.lin 85138 1 (.rootblue 0),
     .prod 311542 (.deg 1) (.rootred 1)]
  | 2, 2 =>
    [.lin 2289837 0 (.red 0 1),.lin 24825 1 (.red 0 1),.lin 49651 2 (.red 0 1),
     .lin 247675 6 (.red 0 1),.lin 123838 8 (.red 0 1)]
  | 2, 3 =>
    [.prod 311542 (.deg 1) (.rootred 1)]
  | _, _ => []

def caseD22 : Case := mkCase ⟨6, 13, 38, 22, 7, 22, 7, 22, true⟩ itemsD22
  [0,9442661838000,-125037822000,-264917721240,81028920,-25703961216000] 4001

def itemsD23 : Items
  | 1, 0 =>
    [.size (-40756) 1,.size (-2911877) 3,.size 1927900 4,.lin 798818 1 (.rootred 0),
     .lin 370880 3 (.rootred 0),.prod 16777216 (.deg 0) (.rootred 0)]
  | 2, 0 =>
    [.size 69413 4,.size (-166845) 6,.size (-57950) 8,.lin 1117607 0 (.blue 0 1),
     .lin 32477 5 (.blue 0 1),.lin 64955 6 (.blue 0 1),.lin 32477 8 (.blue 0 1)]
  | 2, 1 =>
    [.size 11463 3,.prod 28020 (.deg 1) (.rootred 1)]
  | 2, 2 =>
    [.lin 2112945 0 (.red 0 1),.lin 11463 1 (.red 0 1),.lin 22925 2 (.red 0 1)]
  | 2, 3 =>
    [.prod 28020 (.deg 1) (.rootred 1)]
  | _, _ => []

def caseD23 : Case := mkCase ⟨6, 13, 38, 23, 7, 23, 7, 23, true⟩ itemsD23
  [0,9762960,-2601934084800,1593838550880,2131903100460,-22273803578880] 1002

def itemsD24 : Items
  | 1, 0 =>
    [.size (-92186) 3,.size 56113 4,.lin 16777216 1 (.rootred 0)]
  | 2, 0 =>
    [.size (-91896) 2,.size 25954 4,.size (-227798) 6,.size (-157001) 8,.lin 138416 7 (.rootred 0),
     .lin 11558 8 (.rootred 0),.lin 2490855 0 (.blue 0 1),.lin 69208 4 (.blue 0 1),
     .lin 5779 8 (.blue 0 1),.prod 952 (.deg 0) (.rootred 0),.prod 138416 (.mindeg 0) (.rootred 1),
     .prod 138416 (.mindeg 0) (.blue 0 1)]
  | 2, 1 =>
    [.prod 4609 (.deg 1) (.rootred 1)]
  | 2, 2 =>
    [.size 29105 8,.lin 716256 0 (.red 0 1),.lin 139367 1 (.red 0 1),.lin 952 2 (.red 0 1)]
  | 2, 3 =>
    [.prod 4609 (.deg 1) (.rootred 1)]
  | _, _ => []

def caseD24 : Case := mkCase ⟨6, 13, 38, 24, 7, 24, 7, 24, true⟩ itemsD24
  [0,6664440,328833993510,4031907407760,-2587513161180,-38670628049280] 2099

def roots : List Case := [caseD18, caseD19, caseD20, caseD21, caseD22, caseD23, caseD24]

theorem rootsOk : roots.all (caseOk 5 96 38) = true := by decide +kernel

theorem rootsChecked : packedOk 5 96 38 roots reps5 = true := by decide +kernel

private theorem excludeRoots (C : Case) (mem : C ∈ roots)
    (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C := by
  refine excluded_of_packed (by decide) (by decide) moves5 reps5 full5 96 38 shift5
    (by decide) roots (by decide) rootsOk 544 1 ?_ (by decide) C mem neg
  intro j hj
  have : j = 0 := by omega
  subst j
  exact rootsChecked

theorem exclD18 : Excluded 5 caseD18 :=
  excludeRoots _ (.head _) (by decide +kernel)

theorem exclD19 : Excluded 5 caseD19 :=
  excludeRoots _ (.tail _ (.head _)) (by decide +kernel)

theorem exclD20 : Excluded 5 caseD20 :=
  excludeRoots _ (.tail _ (.tail _ (.head _))) (by decide +kernel)

theorem exclD21 : Excluded 5 caseD21 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.head _)))) (by decide +kernel)

theorem exclD22 : Excluded 5 caseD22 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide +kernel)

theorem exclD23 : Excluded 5 caseD23 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by decide +kernel)

theorem exclD24 : Excluded 5 caseD24 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey613
