"""Generate a graph of maximum degree 20 and diameter 6 on 9017497 vertices.

Four copies of the incidence graph of the split Cayley hexagon H(16) are joined by
perfect matchings (a compound graph H16(T4) of Gomez and Fiol: 8947848 vertices,
degree 20, diameter 6). Some edges of the matchings between points and points, and
between lines and lines, are removed, and 69649 new vertices are put on the freed
points and lines and joined to each other (the surgery of R. Rajiv,
doi:10.5281/zenodo.23052995, with other cut sets). Everything is invariant under a
cyclic group of order 241 that acts semiregularly.

Vertices: block i holds the points 2iP..(2i+1)P-1 and the lines (2i+1)P..(2i+2)P-1,
P = 1118481; new vertex number 241 b + e is the image of number 241 b under the e-th
power of the group's generator.

Prints the graph in sparse6, and on a second line the generator of the group (the
images of 0, 1, ..., n-1).
"""
import sys

import numpy as np

Q, M, ORDER = 16, 4, 241
P = (Q**6 - 1) // (Q - 1)

# The generator of the group: row i is the image of the i-th unit vector.
GENERATOR = [
    [1, 2, 4, 8, 7, 13, 9],
    [11, 8, 13, 13, 8, 1, 4],
    [8, 12, 2, 0, 10, 3, 4],
    [0, 0, 0, 4, 0, 0, 0],
    [11, 6, 2, 2, 6, 4, 0],
    [12, 0, 13, 7, 10, 7, 15],
    [9, 10, 8, 6, 8, 13, 1],
]

# The tournament (point x of i -- line x' of j) and the matchings that join points of
# i to points of j and lines of i to lines of j; True: the cut set is left out.
ARCS = [(0, 3), (1, 0), (1, 2), (2, 0), (2, 3), (3, 1)]
POINT_PAIRS = {(0, 1): True, (0, 3): False, (2, 3): True}
LINE_PAIRS = {(0, 2): True, (1, 2): False, (1, 3): True}

# One row per orbit of new vertices, for its first vertex: its point and its line in
# each block, then its later neighbours among the new vertices, all in base 36.
ORBITS = """
j4a3 8ad f4mx 8ad h5jk 8ad ekau 8ad 53k 591 9hx f0w gol gvn iba w6v wf8 zxi 1c1d 1cn2
lgij 1le 202f 1le i6tr 1le hkp5 1le 25d 5va 7t6 844 8gb m4o nk7 vpv z7g zm2 11i6 12x7
csr2 d26 67h8 d26 529m d26 meew d26 4kj dod loe oeh t7b v3y xwo ylc 15ti 15v8 1881 1cyw
de07 14 a4ee 14 3q9r 14 jtsn 14 6p6 6sl 8eo eps hk2 kfz qyt sib wcu 17ux 1b01 1bo0
ht7i 4v jftm 4v iwye 4v 30t6 4v 9pc gnr lbl 10th 12hr 14g5 160y 181e 1878 1amq 1c5z 1db0
mj0f 14l 63hz 14l 41gj 14l 28i7 14l 2g7 3ng 3vz 5vf 8wz i0b i8x o14 15k0 171z 1cjv 1gsy
ltb7 3g9 90wg 3g9 h7wu 3g9 8u5j 3g9 44v bbi ix2 j5s ngc oty uap vx6 1489 150c 1bra 1f4x
jx8a 65 346s 65 bftr 65 el21 65 1e1 4xe 553 9ed aqx gbl klv na8 pge shh 1a48
5ap2 16d bw3d 16d 4pkn 16d xsz 16d 47b 4oo 4pa 7d6 j4r p07 qku ukx yud 14c5 17ii 1ew7
a3wz 5aw 15qt 5aw 5ojb 5aw 2rvb 5aw 2ya 8nh ees ema fi0 fts pl5 qem xeu za4 12t9 1epe
64xh 1b7 3v65 1b7 gbpt 1b7 2is9 1b7 3d5 50n 8ai azi e4a ndt vg5 wkt zii 1b21 1cys 1dlj
jbpy 3ub 9wfz 3ub 84mj 3ub ldo2 3ub 395 7bz q4b xas 11ig 13e6 146s 15cw 17tj 196c 1go2
cjo8 1io 32i4 1io n1h2 1io if1i 1io 6ug dfn jjr kfe kz8 lo9 ot8 prw v0q 17e2 18o5 1am5
kixj 8p8 k1rc 8p8 clg3 8p8 k1f9 8p8 a0a gqb hup ntc p5l ra8 t9p 16ji 17ea 18z8 1bm9
59fh 52i a385 52i mdwd 52i n07x 52i 3un 4eo 5mr 5p0 b0b cox rz3 x45 10a0 1d95 1gtn 1hj6
fwo m8 6tfl m8 7rin m8 9hh6 m8 ilg oue u5a xwe ykb z4r 13dk 13ij 14a9 16am 1akk
4h3x 62 ce6z 62 84m3 62 6ccw 62 b73 hk8 jtw l3p o54 t2f taq tfa 102h 133h 16vw 1gc6
cdey 3y4 gn5p 3y4 9bpi 3y4 iids 3y4 4gk 9v8 e0j ji9 lrc 11un 12iv 1bf8 1bxr 1cs7 1e8b
gg4k 1nt 2fe2 1nt 4hc7 1nt mjtd 1nt 485 8me c5e dsr iiy jnz oik waq 10ue 16sg 19s5
cg9u 1ga etll 1ga 96g6 1ga 9cn 1ga 3vq 7t6 9bt elm hcc skr 116f 16dm 19ud 1fw4 1h4z
8i4i 6mi mp8n 6mi g72w 6mi ibnl 6mi eeb hqp oe5 r6i 11k1 17rj 1dpe 1egp 1gnn
jc21 c5 ai03 c5 3k7x c5 laal c5 5jp 6af btp izs p9b wn7 10d6 15mx 16gf 16q7 189a 1cus
5z3i 24j e0i5 24j 1duz 24j gf8u 24j 5l2 ij9 j01 mvf tce vjm 13dm 16dp 1cju
ibfy 3i1 2n67 3i1 esp7 3i1 59r0 3i1 ak7 f10 q18 yp7 z3a 168m 1arf 1at7 1bz1 1f0i
e2fd hsl be8w hsl 165a hsl h1t8 hsl 7ga 8fn 8vi ba9 col 14g1 19ij 19jl 1br9 1dqn 1hnb
5slz 633 amha 633 fg8a 633 cv7d 633 621 6i7 a4k cmp deh iaq j9e pcy to9 uuu
hh9b 7p5 f7pm 7p5 8kj1 7p5 2jlj 7p5 dzn ei2 fmb gkr n71 n9z t9k wzf zjd 14yi
i7ou 21y bvlp 21y drcz 21y ig85 21y 8a6 9xe jp1 sms 14z6 18hy 197r 19vh 1fay 1g23
6nl 3sl 5c4q 3sl itkg 3sl a1xp 3sl bi3 cgc kqr kum obe qi9 qzq zyl 139e 1bw5 1cor
lel0 w9 d22h w9 c6bx w9 ib5o w9 8jy 99b iz4 pqa qle vee 10ki 10mw 135f 1d86 1fob
ktp3 33t 1x3e 33t 7re 33t cak3 33t 8uw f0s gab lzv m87 og0 qwf y1x 10tz
gwjs 277 dh67 277 aqvm 277 dnfk 277 6pq f3g hog usy xu8 13d1 14bp 15qc 16bm 1ede
fnjy 4qz eoo9 4qz g4hk 4qz e177 4qz aez azo cov e9p e9r flj obi sb6 tfy y6r 1241
7vjf 1xv 2bk0 1xv 1x22 1xv i1cn 1xv 6cx 9yd bgh bpz gnc jeo spl ukm xro 16re 1gar
1e0q 4e1 fgoa 4e1 gtu9 4e1 ceke 4e1 din e27 e6g elo hfj hum lmo lyr ntn 17j4
cd01 1hw f34s 1hw 45xe 1hw ekub 1hw b22 baw egh p5a qt5 s9k zt3 10x6 17ef 17g2 1ezj 1hfh
f9af 25z asdr 25z 6prz 25z 480q 25z 7ee 8d6 daa kts 15i2 173e 187z 1f6d
7ohc 1ye 1q6c 1ye f9nk 1ye lbx0 1ye adz cal dre igp nt4 p3n p4d q81 s5u xsv 1835 1bzx
j3ho s9 fyw s9 5jqe s9 1l8y s9 fy1 hsy p0p qjm qpt twe u8e wm9 y13 y7u 184w 1fnk
hma0 2fm 6rnq 2fm 5rm4 2fm 5gyk 2fm 844 9bw ndw o3l rfi 10jl 12hi 17gg 1guf
9ydq w2 3ijo w2 3x9x w2 8pbq w2 keu lzh vm8 113t 1233 16ec 16jh 18wo 1bbu 1erl 1gkj
2hhq 79g bu7s 79g 87db 79g 30ut 79g aey g4w hyq jwq pg3 q7h qnk tdd yvr 11mn 12pt 13qi
n0hz 1g7 fm1n 1g7 2anm 1g7 fakw 1g7 d06 edf jxj kpw mzx rbx sxp ttz 16mu 19o5
nkx4 zp b7xi zp 562a zp kt40 zp 9cp atv gns ixq ohq q6r xy8 15cu 1gyq 1hmk
k47m 2n dx1k 2n ho94 2n z26 2n c4l w8y wkr 10bn 13z4 15yf 17wu 19ts 1dlp
k0en 3e 9wuw 3e d0tb 3e 50t8 3e cr0 d27 evy qwf ufe zns 1471 166c 1bmk
hkpy 2z c1cm 2z k9q5 2z 7v0y 2z b2y ln7 lxj nuh xzx zle 11ff 16cn 1awe
gl88 gk2 l9ir gk2 4ivz gk2 maku gk2 b4r dg9 hya jrd kx0 m7s xoo 11zc 14b2
e0xe 45x m7f4 45x f44t 45x 8b73 45x ej7 f25 hbo hyj iyi k7e qws 14ts 16hp 18xa 1994 1gov
va6 6u3 e0dp 6u3 jjlr 6u3 il76 6u3 a4e nom rif uzm vvd 13rs 17bg 1bwx 1c39 1cbe 1dqc
mfcl 15e 9mwa 15e dac8 15e ns1k 15e aor nkz z1u z74 10px 11qw 1533 1g48
8v46 6u0 izsf 6u0 e4us 6u0 a34l 6u0 cwg jdy lbf oad r65 tle 18ok 1ajo 1dhu 1ejn 1hq4
ju7j 6cp bmj1 6cp bs0t 6cp jz2v 6cp egn eqm l9z rfl vwp w3q 14d2 19aw 1eem 1f78 1f96
3j7p 11h i8s7 11h 6nh6 11h ejtz 11h gn2 mr1 ook wzt 115p 14a8 1g59 1g8y
bscs 399 4f5x 399 4p8h 399 int3 399 d9h djs fgk irv nr6 r2a tsw 10fg 17nl 1d3q
2ipl 3ik nkyw 3ik 820c 3ik mx9d 3ik icq ohf q3g qdd sr5 sta ysa 10nz 12ed 14tf 1fbo
34ei 83o kkpj 83o c80a 83o 2zy0 83o rgy rnc sur y8j 17sl 1a1s 1cut 1e8h 1hjo
eytx 6h6 azfx 6h6 iwdu 6h6 dsoj 6h6 eqf j7c opi s0t t97 vpk 114k 12xh 15px 17ax
dzvs 3r3 108l 3r3 eqn 3r3 jqix 3r3 cxb fq8 mnr vpp xzy 12j1 13ak 167x 1bv0 1eni 1gdd
2rkr 7qh cv49 7qh 8n9e 7qh 6ig7 7qh exo yyr 11d9 11e7 1ab6 1b8v
ecoq 7o 6wsy 7o 4l9p 7o nnpg 7o f2v fry t07 wgj wx6 13xn 14c3 1902
2qd6 atq bs42 atq 4v82 atq nf76 atq dpb e1n fvv oyn xd2 zr6 18lc 1bln 1coq 1go7
k6um 21 72w8 21 axbs 21 5z4u 21 exn l2d lt3 trg uio 10np 12ub 15ni 18wk 1bak 1ca6 1gv7
cldf 94y 1bhg 94y 2nbp 94y iaae 94y bqq h62 iia up6 17oi 19y4 1eey 1fek 1gun
fway np 8ilp np 83gj np 98up np isi mee mnn nwi rn1 s7p t7s xjz yrv 17t3 18um 1c3u
3703 385 adaj 385 g5r3 385 kq84 385 eom f3j hl8 inb lbc xac y8y 119t 1dkv 1g5h
b81z 31q 18xl 31q gesi 31q mk48 31q cqb j92 mhu mrh p43 tz8 10v5 16ah 1eoj 1h5y
3i1x 18n 47lw 18n j82r 18n bv9o 18n eqw lh0 r78 tkf w9f 181j 1ada 1dv6 1ejo 1f7k 1fs5
k5i1 1qw ki3c 1qw ioh4 1qw dvcf 1qw pt9 vx2 167k 16k0 1b0y 1eon 1h8d
be8q 55k floa 55k 1dyj 55k 8btn 55k d5o k5x pwo qdb vsk 11d2 1b6z 1d1e 1fyf
na1i 3vi fd79 3vi mhoc 3vi jnb9 3vi rfg s4f u9h ub2 uja xco ypw 10x2 12kv 1hh1
mzdf 4h8 132o 4h8 jumr 4h8 hhne 4h8 myw ojq snd tge vmv w8s y3g yg3 ykg 1aha
bax wy 5p1c wy sx9 wy d7ff wy kz0 l8z s3n 11pa 16pd 1fub 1g3x
fgv9 yl hkeb yl 3nnz yl a6as yl eaj mp1 qs0 sr1 wnk 14i3 14mv 155n 19pd 1ggg
fehj 1yo g0vb 1yo fli2 1yo 30x1 1yo f3v fc9 h1v hyy nav uin v7y 1bb6 1gnc 1hdw
820s 2w3 85a0 2w3 aryw 2w3 fkef 2w3 hc3 i1d olj r2c r4v y98 ya2
4zhz 2d2 lco 2d2 ibuz 2d2 8m15 2d2 ep0 evf hq3 uc8 12yi 17ph 1bqg 1d61
ag9z 48k h8qs 48k 8nsu 48k ahxv 48k m9u zj8 zp0 13i6 1796 1cii
jb0p 34p f3vr 34p gu8q 34p 37oa 34p f29 gyu suw 119b 13eg 17py 1cxm
cw3v 5ig b4xu 5ig etv7 5ig dgi9 5ig oi2 p4q zxv 13rl 15xu 16jv
cgl8 13a 8i4i 13a 18n4 13a f3vb 13a jqr kg9 p5a xly 10oj
n1uc 34o 9ber 34o ci92 34o b7xi 34o yeh z2l 1129 13jn 1576 15on 1dvj
iz1d 3et 7ymv 3et 2ub0 3et 4eqm 3et g09 icb ido kz9 l8c ny4 vya 13hq 1784 1cmq 1e6h
czxd 6ld 899o 6ld 4n57 6ld 3pf5 6ld n89 vvx wt4 zw2 12t5 14xq 19id 1ce1
cfx 4qd nm3z 4qd 7poo 4qd mwnu 4qd kca uct woe 10u1 13fl 152r 18o7 1dly 1gaa 1gs3
489g 2ll iwkj 2ll jquq 2ll kzia 2ll ks3 l3c mod nmv tre ul4 106l 14ir 1f99
3qqr 7sy i6ys 7sy 4o9x 7sy 8kit 7sy g2w v9l vri zcn 12hq 18dj 1dl3 1eva 1h9b
ctoc 25k 6ivn 25k 4hmw 25k 8bq3 25k hgh o21 ra6 11js 15te 1ayc 1bib 1bzi 1c2z 1hp1
9dro 1o1 bleh 1o1 eof7 1o1 3xlb 1o1 ol1 psk pvt vem w24 102q 11ht 13gc 18m2 18u5 19sj 1dkw
b6lg 7g h8z3 7g c7vp 7g 3rkt 7g jpr ros yjl 190n 1e01
eymy pt 84kr pt nmgr pt byzo pt nxp rfx ri6 t0c ve6 xt2 12nf 19p6 1cqp 1fge 1fp3
ie2o 1f nylj 1f 292r 1f 1rez 1f j7h oez v3a w8n 12ka 15xg 1ats 1fgg 1fjq 1fnt
efkp 7yh 28fj 7yh 1793 7yh hodx 7yh idg ulm v1r ww3 zbf 12he 15d7 16zc 17lq 1aru 1egd
4k1z 2bl i1s1 2bl 8h3o 2bl gs37 2bl jjf q52 tob uol 11ub 1d0f 1g2g
8ytk d aaa5 d i0v7 d 7gje d lgl nr5 w3a 15oh 15vt 15wg 1717 1ewf 1fik
4v25 19o 2c39 19o amy 19o cyxh 19o jir woe 12g2 15hp 18fg 1eid 1gzx
jwv8 3lu kzl 3lu rwg 3lu clgj 3lu mpb pf5 x05 xlx 188f 1a9o
99dk 13v hcu6 13v eza1 13v 7qaz 13v ktn li1 m48 ptr t4r ztn 113x 11px 14yp 18f3 1h7q
ffi6 296 hcfv 296 drft 296 hnzy 296 lf4 vu1 xhe 1bm6 1dnf
9e9r 6us gbrl 6us 9iv5 6us kauw 6us jv7 ljg q2j rvk scr xzy 18jh 1hj1
rfw 2xc 4z42 2xc ge43 2xc m8rd 2xc kxb zck 10c9 11gn 136p 1430 17vj 199x 1b5d
fvsh 9yh nqkj 9yh bv3g 9yh bsrn 9yh iv1 o6j v24 y8z 16nr 1dor 1hmd
27ge zw 3f73 zw em8y zw 2rrf zw izw m9l owh pvn wgy 198c 1fiz
fy0n 3ma naki 3ma kf50 3ma b51 3ma pqn rw2 won 1358 13xa 1566 1fzu
n9p 4d2 jqjw 4d2 g41u 4d2 6236 4d2 l6r rwu x8m 14q3 1a7l 1bc4 1dcp 1ejj
kr4o 42w dz4a 42w 9p4v 42w 246o 42w ok9 qws s0j t6u v6w 11um 18dv 193a
dt6e 115 89h8 115 hds4 115 b3cv 115 kfh srf ud8 zic 1516 18jm 1de8
n3wd 2j0 7lt1 2j0 fnem 2j0 fdz7 2j0 lcz nam r40 rb7 s88 ub0 zun 11tm 139n 1eya
bmmq be gu8q be 9de3 be 6hb6 be m72 mi1 n0y uwq vhr wi0 wri 12ug 1fpe 1ftv
ip8q pb iw98 pb 8ivc pb 2c2d pb po1 wdp yq0 yrv 18ow 1bu9
gtak x6 mx1r x6 gc4r x6 3mom x6 kpy uu5 vkk wto xq1 yga 14w1 179q 1ae2 1d0m 1ef0
a8x9 1nb jtx3 1nb 4of3 1nb l3gc 1nb n3d qx6 14fx 14pd 15oq 16f0 1akk
298w 26a nkqk 26a 1obr 26a cvdh 26a rvx 13oa 1b4l 1c6h 1fis
4xi7 3t 2kq5 3t f6uz 3t eptt 3t pag pk2 q0x rnd xm2 122f 154d 1a99
4eqm 2us aa53 2us 2530 2us g8rn 2us rgk rzn xla 11cc 162y
fqxg 4i5 6zzr 4i5 5qe0 4i5 18f4 4i5 nvw ypf 10eg 13ll 16qx 1abl 1gx3
l2nb dw ct3z dw 8qhp dw 3vhz dw v26 zvt 14tg 16ra 17c2 17kf 19q2 1bt8
bn14 la c31t la moxd la 4twk la oz7 txx ucr y4z zk6 12bx 13mg 1a48 1ckv
8sr9 1et gfcu 1et nygn 1et nvtq 1et mxh q3o sie wv7 103g 15o4 16fx 1a71
4eyg 2ro eziu 2ro 810h 2ro 6lxz 2ro y2o z7f 109s 1b1g 1gbl 1grj
j59x 1sg fsx8 1sg 5580 1sg 2z2n 1sg mju nbz nd9 niv yzx 1953 1c0s 1ca2 1cdo 1e6z
bv5o br 8s8k br 20zo br 1fq3 br oqy tqu xfo 107b 10eb 158p 1fxw
gty9 4kx 122q 4kx ip6s 4kx knz0 4kx mxy n24 q1v wk6 100r 18zk 19rv 19t5
mm1e j er7e j nkr0 j d5a3 j o5b yjb 10kj 10mj 15mr 1dqa
aiu5 4l3 fq8e 4l3 44bu 4l3 lovc 4l3 nl9 oio pjv s2f wo1 16r3 17ky 1eyl
3wrk ic h5c6 ic 36al ic ljbn ic rrg wcu wts 1af6
3g7n 6ie 5sdl 6ie hdve 6ie 5x7t 6ie og1 pkb rgu uju wpa 1eb5 1fzt
31y8 5a0 11qf 5a0 8m5v 5a0 83bk 5a0 tn3 11u0 15y7 1bv7 1etx 1fed 1gid 1hgd
8c9a aa 2if4 aa atax aa 3gc2 aa ytj 18ce 1ddp 1eph
km7u 281 baus 281 7yea 281 it6v 281 s59 uuj ztq 153i 172y 17fl 1d8g
i2m7 hk 72ky hk 612h hk fuwv hk pk0 pwk tgq 14yz 15u9 1d54 1deb 1hku
kpmd 2rb tqb 2rb n4mr 2rb 986n 2rb 14ia 1e31
9do4 k8 dtvg k8 k0dr k8 24pv k8 phn vus 1606 1753 1bn0 1hd8
le3c 5tm 7s8w 5tm 7xp7 5tm llyj 5tm pg5 tuz vg5 vtl w75 x1h 194z
ikh7 48z k5zo 48z 5kw2 48z axe0 48z pkd u3j vlv w8w xxc 1aqx 1h1i
erg4 n1 jvdp n1 30n8 n1 2ryf n1 pdn rx1 11m8 14qa 1cwg
bs19 3x fuk9 3x h4ua 3x 21lb 3x tr5 12fx 12ly 1d4m 1fz8
j8d0 47n mj6d 47n i0gm 47n 7cqq 47n qjn v1x yto 153z 16un
4zd9 5gi 1h86 5gi b5ta 5gi dp4b 5gi 1310 15eh 1em8 1eyi 1hpf
6yjo 4k 9av 4k kmrp 4k ff0h 4k rlf 10gl 11lz 186d 18g1 1e4m 1ecl
mony 3bw fyzn 3bw 17pv 3bw 9sw6 3bw wqc 13vg 1fbo
erut m3 kcv0 m3 1gaw m3 dguy m3 qen so6 ww4 xsr 167n 1dap 1dmt 1ehz 1ekx
b4dy 5ar ow4 5ar hynn 5ar nlx0 5ar vrk y26 191t 19ba 1a0o 1bk2
n013 253 7n5q 253 3nuc 253 77w4 253 sku tk3 yix 11r2 131u 1dku 1ept 1gl3 1hex
g73s yr 1zaw yr ldkc yr 8a9i yr vaw wew 136u 1aox 1c4w
804k 183 nosc 183 4p0r 183 hfrb 183 x6u 14kb 16hf 1e8k 1g4q 1gp5
70yb 2ta 6uvu 2ta c9yo 2ta ddxp 2ta 103n 10l8 14xx 153l 17gb
n5kk 677 e4oa 677 98xt 677 80cf 677 u9r zsx 1eb6
ftqv kx 4alv kx 3r1c kx db6v kx wye x94 11bm 12no 14ag 17xn 18p8
2ty1 3qm d425 3qm e43i 3qm jc43 3qm sgo vge vrn x0d 10xe 10xo 14np 17yz
832u 7rz 2xvw 7rz i1n1 7rz if1q 7rz wy2 xpa 1287 16pr 1coc
cd78 th 9kk6 th i6z8 th 5z2m th tts yfa zsd 13lb 148o 17n4
amp6 ax x6s ax dk8p ax eq66 ax 16yb 1754 1af9 1ah4 1ao8 1cfk 1cun 1dyc 1f8h
2t28 io g4q3 io 7otm io m7p5 io w5h 13r7 19mx 1aou 1e0t
3fad 3e5 4d9s 3e5 kwem 3e5 44xi 3e5 145y 16mh 1dtb 1e0y 1hby
5t82 ov ds9j ov mt3x ov kw2w ov u13 uyh xps 104o 10vq 17af 1bzh 1evp
8jb9 pi 6axj pi ab0z pi n7ey pi x9f 12bi 161s 191w 1ayf 1bhd 1d10 1ea9
bdcr 3db 3vu4 3db 7veg 3db mi9c 3db 12sw 189a 194h 1gt8
keo6 4fp fges 4fp lq7z 4fp 4mhx 4fp xwx 10kl 159m 1a3m 1c8d 1f7v 1ful
jz7b 1aj cs2i 1aj 4qzk 1aj iblt 1aj yfv yu4 115v 163t 1cbw 1fh8
h4xp 2cv nxa7 2cv 1rpt 2cv efxc 2cv 17ju 19au 1a7k 1dtg
nm91 j2 akcg j2 kcv0 j2 dm7r j2 uc2 uub veh ztp 129i 15be 17el 1ca7
9w4q 4b1 3w4z 4b1 dptq 4b1 5z4e 4b1 vh6 12qm 18us 1efp 1fvt
dn4z 59c 9esz 59c dl0a 59c jg9v 59c uc5 wfk 16hw 17om 19me
bsw 3o2 gmbj 3o2 hkrq 3o2 juwm 3o2 10z6 117p 1az3 1h6n
c1c6 4bo fqys 4bo 5ee3 4bo in7 4bo uri 11vx 13h8 1905
d40t d0 bkp2 d0 3qv7 d0 dcie d0 v1z w6k 14k1 18cj 1bdd 1bty
qdd cz f6u3 cz 6wfr cz eywf cz 100r 163t 171l 1b5a 1dtx
4xc5 2s8 kc6e 2s8 jzu0 2s8 9onf 2s8 w0w 10me 13u1 1ate 1bmb 1goc
fecs 4yw nwgb 4yw effn 4yw ldav 4yw 141x 15gv 1czt 1guc
3ahq 322 m92o 322 mwwv 322 7l46 322 1619 1cuy 1dkx
7i8v 7c6 avr9 7c6 lgez 7c6 kzd8 7c6 173e 1gud 1h0p
2mo5 23z cqxd 23z ya 23z 3sri 23z ya7 zky 16ya 1819 19lr 1au9 1cnl
doz5 330 t76 330 cabt 330 cmac 330 y4k 1b4k 1c3e
cgc2 1c 6pe2 1c ejzx 1c k3gz 1c 19ed 1bxp 1eta
lqm1 35c fdb4 35c j0kw 35c j0dw 35c 136o
37l6 27g 77n3 27g 18bk 27g 8jsk 27g x1y zxh 1b0q 1g2z
7ity 152 27p 152 4ucj 152 djef 152 1av7 1gue 1h6e
lg2c 12q fzwz 12q fucj 12q aoz0 12q 19bk 19sq 1a3g 1a9a 1e75 1fv3 1gru
628i 84e 9cho 84e lwfv 84e b1ug 84e ytp 11nw 13qh 14ly 18ig 1cdu
20e8 2ko i1lp 2ko cydc 2ko 99ew 2ko ymm z25 z5l za8 zdy 1e32
3kcd 1f8 9akg 1f8 5cbv 1f8 7lof 1f8 yuu 186j 188z
k09b 18x 30w5 18x 2vns 18x xwj 18x 102t 14s3 15ny 168m
fv90 12k 8il9 12k 50kn 12k 4fmi 12k 15f5 19m2 1di6 1hcm
jkbl ayn j2rq ayn 1ojh ayn fxor ayn yad zae 1d17 1egq
9suu 202 gdti 202 2lx7 202 122q 202 ypf 1db2
3hi0 83w afdl 83w 28c4 83w 9k3d 83w 13u9 1fk4 1ge4 1gha 1ha1
lv90 nw 8wwj nw e7sq nw goeu nw 136h 1a6c
3g2r 48f h0ia 48f k1b3 48f 785m 48f 11y0 126o 1dv8 1ecc 1gbl
g2ac 1t6 8o8b 1t6 wy 1t6 cr75 1t6 17w4 19c3 19za 1a7q
8sc4 6vb 67af 6vb bzjz 6vb jorc 6vb 15u4 17xs 1b4p 1d57 1emc 1f5x 1g0z
jkym 44d nrc4 44d 21zs 44d l75x 44d 15wo 16ok 1a3l 1g8c
48so d17 txc d17 7bbj d17 ika9 d17 12v5 1dub 1gfm
n183 3fr 3tpc 3fr 3ouw 3fr c3u7 3fr 10bp 11i5 1av0 1fjs
hbab 91 j8fo 91 2s59 91 cyzz 91 11yr 17ao 18gr 19hb 1cv6
990x 84s i4mz 84s 1p89 84s 9rn2 84s 1361 13gk 1hn1
87in 22u 5epj 22u cskl 22u 64gu 22u 12aj 140n 1aax 1fh1
6uru 3k1 5vu3 3k1 d3cp 3k1 bzzd 3k1 126b 12k4 18pi 19nk 1c69 1gkz
3amg 1lo 2owc 1lo m2gn 1lo a071 1lo 16ty 1amp
9jd9 78f 9pw0 78f fnyd 78f 80f9 78f 11xo 13n3 18le 1e0n 1h65
7d0z ao6 n2ri ao6 5y0a ao6 f4l8 ao6 142e 144l 15hr 175b 1d44
a9g0 kd 5nb5 kd n5my kd aapo kd 19w0 1exh 1fbn
6mwl ql 8a6u ql 1gyv ql 2uhu ql 12xh 186e 192i 1cir 1fot
m2te 4q7 ebk1 4q7 f0up 4q7 a3u1 4q7 125a 13iz 15wb 1bf0 1dru
1go2 78b 8258 78b 65qi 78b 2ny 78b 12xg 13e9 18a5 1d52 1e23
hgfd 1e0 kz98 1e0 eym2 1e0 7z0d 1e0 18ov 1e86 1foi 1g9o 1h8d 1hk0
1irn 5kf jcfm 5kf 4ce0 5kf lwx9 5kf 18wb 1bgy 1bhp 1dzb
iufz 1rf l8yt 1rf 5t2l 1rf 6grq 1rf 18sa 18yx 1ajx
b8cy fq 18nq fq l4tb fq 5a1e fq 19zq 1ayt 1dwz 1gve 1hmw
g6nl ng aiyf ng mqab ng hvl1 ng 13yz 14pi 18bm 1e5r 1gmh
dy5s jh 9i3j jh m4hx jh axua jh 14hv 171m 1d41
abf 6o5 8k3x 6o5 yod 6o5 hgi1 6o5 14te 14zf 1esw
h5lc 5p1 ftc2 5p1 ixiy 5p1 6yg 5p1 1621
81w2 6qk krx3 6qk 20g0 6qk hsic 6qk 1849 19dy 1das 1gbe
b2gh 214 6xvq 214 a7rv 214 d8wm 214 1452 145y 1aow 1bmq 1dgm
5qe2 1e3 f1tb 1e3 81cr 1e3 9gv9 1e3 170s 18r7 1csq 1g96
5l7s 2gq 4nxm 2gq l5fi 2gq 82ow 2gq 15cg
g5qn ddr 25bb ddr n1hi ddr b9al ddr 18dy 19e4 1fph 1hpc
79i5 7b2 b587 7b2 5uxr 7b2 lek1 7b2 17sp 18j8 18nr 19h1 1bhg
exyz 4d1 5buc 4d1 6010 4d1 4xo4 4d1 15e1 1768 19fc 19sa
fa09 2nl 4z0y 2nl a8dk 2nl mvmm 2nl 1dgw
876c 38t crl2 38t cfj4 38t jldp 38t 1e8j 1enz 1fqe
2sjw 6ir cky 6ir 5z0u 6ir felj 6ir 19i6 1du9 1f1h 1h6p
aeqe 4z1 h37e 4z1 gw29 4z1 7syq 4z1 17vz 19df 1bgi 1doa
2qud 3js 9t8z 3js 4e78 3js k91f 3js 19sr 1dah
its hh 2rnf hh f17i hh mqzp hh 17mp
3iyy 4w 5quy 4w 31h5 4w 2xxv 4w 16au 19tb 1evp
53mp lr 2rg1 lr 4iwv lr 2ha0 lr 16ve
ghx3 vv krkh vv 1ll3 vv fkug vv 1cj9
ego5 665 3mfb 665 gexp 665 9w16 665 1dth
k540 9bi icol 9bi bl5f 9bi 1eas 9bi 16td 1akd 1b9s 1hiu
n9n0 xo bzzd xo 6hpj xo bhuu xo 1dcv 1f3c
96oa b0 9ki8 b0 a8jw b0 mhm4 b0 1ex3 1fhc
cmq 2pu f31o 2pu egj9 2pu 7ri7 2pu 1bvl 1d07 1g3d
iazg 167 l8u 167 gkzv 167 edqb 167 1bk8
bqhs 9g dlnv 9g fzxf 9g cwm0 9g 183a 1ad5 1hez
jooe 409 duu2 409 ndnz 409 lnb4 409 1b8g 1bi0 1gm2
2y4f hg gbhq hg 875g hg 6de0 hg
9o5a c8 cct7 c8 74ak c8 a5 c8 1c00
dioc eh knrm eh ksxi eh 8emd eh 1bhj 1g4s
hlte 1cv ct3m 1cv axzw 1cv 76t1 1cv 1ana 1b5q
fxob 2fb nu6r 2fb fctg 2fb g1qg 2fb 1afp 1hgo
oaw 7n f0uj 7n 3fxl 7n n505 7n 1ciw
jzmm 1oi e4re 1oi klyj 1oi g64l 1oi 1983
cby4 hpv 6aki hpv harw hpv je9h hpv 1auy 1gmi
2wxi 4us 9tfm 4us lwqp 4us 3e3i 4us 1clz 1f3r 1h3c
5cw8 4de fj7t 4de 8a7a 4de 9bqu 4de
dv10 2vv he22 2vv 5kuq 2vv do9x 2vv 1axa 1cgv 1d0i 1fts
mmwv l9 16go l9 49xe l9 i0ur l9 1ciz 1cwj
k9nb dg a5c8 dg 5e5a dg 35m5 dg 1gvj
acup 8bc 9wt4 8bc jou0 8bc i2dq 8bc 1b1y 1d2z
hkih 54w k4p3 54w f3xz 54w 8j07 54w 1fy7
6o4u 3g0 mric 3g0 1ubx 3g0 agmg 3g0
1i3l 8dw 3w8z 8dw 7hmp 8dw nfty 8dw 1bp0 1fhu 1fq5
4631 7vn bm9z 7vn mflb 7vn lyme 7vn 1f09 1g29 1hjy
1e0a 7o9 ci8m 7o9 jorc 7o9 6bz7 7o9
ta4 4pe hnkb 4pe cwvh 4pe 2dp9 4pe 1e3v
m9gq 2jq c6p8 2jq g6k1 2jq mtz7 2jq 1h4x
gsiu rl m1o9 rl y8c rl dz1m rl 1fg7
luxa g1c bmmq g1c cqh8 g1c g88g g1c 1em8 1fg1 1fzu
h22a 3de ameg 3de 9shg 3de jmuc 3de 1d7u 1glj 1h5r
lvmt 177 6ch2 177 42rb 177 333l 177 1gi1
574x 3ol cddm 3ol jsfa 3ol l3sj 3ol 1dxt 1fix
h3kf 4iw fhu3 4iw haqk 4iw 9gs5 4iw
cggs 3n1 1wfi 3n1 gu4b 3n1 ev74 3n1
1vlp 23a 5ui2 23a b6y7 23a 8hdc 23a 1hq1
54wa 359 ng2d 359 4mro 359 5fqb 359
mu9l 28t h0e 28t j1jw 28t mwvp 28t
do0k uu 1gqq uu 75r3 uu 654a uu 1fr3
ap0p 2dq 46zs 2dq 7ukn 2dq 7st8 2dq 1gg8
23wg 2xy lmd 2xy b04z 2xy 1u42 2xy 1h0z
iol4 5eb hcta 5eb 7lcp 5eb a7ii 5eb
eo3a ej7 2r2 ej7 1huh ej7 muo0 ej7 1f9l
7v66 127 m8gs 127 85a0 127 nsw2 127 1hbh
kc0g 2it juib 2it fbso 2it dldd 2it 1fbb 1gt3
cjns 7bi na5 7bi hxij 7bi d4x4 7bi
2x7v 3bh ctan 3bh 8h8g 3bh 8yvc 3bh
k6lt 2a5 fwzp 2a5 l8cd 2a5 i1up 2a5
eih0 229 4xy2 229 2v8h 229 6gkw 229
kw6w mwc 4zz7 mwc a7q3 mwc knft mwc
641d 5ex g9pl 5ex ld4d 5ex noya 5ex 1ha9
nnb9 eu lbuc eu 4404 eu 9o6m eu 1h2v
5upg 643 3s2k 643 76hb 643 6p0r 643
1y4v 1qc kxnp 1qc asvu 1qc m7mx 1qc
7eq4 3cz 36oc 3cz ezsw 3cz 9pk9 3cz
gll0 19k 6m3q 19k 9iyz 19k 9gxx 19k
ehjl fwi lj4c fwi 125e fwi ctua fwi
713n 1tq cvg 1tq h9za 1tq 86hq 1tq
6ylg 1ds 8hiu 1ds vj5 1ds 1ffu 1ds
"""

# --- arithmetic of GF(Q) ---

if Q == 16:
    def product(x, y):  # GF(2)[z]/(z^4 + z + 1)
        r = 0
        for bit in range(4):
            r ^= (y >> bit & 1) * x << bit
        for bit in (6, 5, 4):
            r ^= (r >> bit & 1) * 19 << bit - 4
        return r

    ADD = np.arange(Q)[:, None] ^ np.arange(Q)
    MUL = np.array([[product(x, y) for y in range(Q)] for x in range(Q)])
    BASIS = [1, 2, 4, 8]
else:
    ADD = np.add.outer(np.arange(Q), np.arange(Q)) % Q
    MUL = np.multiply.outer(np.arange(Q), np.arange(Q)) % Q
    BASIS = [1]
NEG = (ADD == 0).argmax(1)
INV = (MUL == 1).argmax(1)

# --- the hexagon, on the quadric X0X4 + X1X5 + X2X6 = X3^2 of PG(6, Q) ---


def root_matrices():
    """Root elements that generate G2(Q), as matrices acting on row vectors."""
    out = []
    for t in BASIS:
        for i in range(3):
            j, k = (i + 1) % 3, (i + 2) % 3
            for a in j, k:  # X_i += t X_a, X_(a+4) -= t X_(i+4)
                m = np.eye(7, dtype=int)
                m[a, i], m[i + 4, a + 4] = t, NEG[t]
                out.append(m)
            for up, down, s in (0, 4, t), (4, 0, NEG[t]):
                m = np.eye(7, dtype=int)
                m[i + down, 3] = t
                m[3, i + up], m[i + down, i + up] = ADD[t, t], MUL[t, t]
                m[j + up, k + down], m[k + up, j + down] = s, NEG[s]
                out.append(m)
    return out


def apply(v, matrix):
    """Rows of v times the matrix."""
    out = np.zeros(v.shape, np.int64)
    for i in range(7):
        for j in np.flatnonzero(matrix[i]):
            out[..., j] = ADD[out[..., j], MUL[matrix[i][j], v[..., i]]]
    return out


def code(v):
    """The vectors scaled to first nonzero coordinate 1, as numbers in base Q."""
    lead = np.take_along_axis(v, (v != 0).argmax(-1)[..., None], -1)
    return MUL[INV[lead], v] @ (Q ** np.arange(6, -1, -1))


def points_of(lines):
    a, b = lines[:, 0], lines[:, 1]
    return np.sort(np.stack([code(b)] + [code(ADD[a, MUL[t, b]]) for t in range(Q)], 1), 1)


def hexagon():
    """The lines, as sorted rows of point numbers in lexicographic order, and the point codes."""
    new = np.zeros((1, 2, 7), np.int64)
    new[0, 0, 1] = new[0, 1, 4] = 1
    moves = root_matrices()
    key = lambda rows: rows[:, 0] * Q**7 + rows[:, 1]  # two points determine a line
    all_rows = [points_of(new)]
    seen = key(all_rows[0])
    while len(new):
        found = []
        for move in moves:
            images = apply(new, move)
            rows = points_of(images)
            keys, first = np.unique(key(rows), return_index=True)
            at = np.minimum(np.searchsorted(seen, keys), len(seen) - 1)
            fresh = seen[at] != keys
            seen = np.sort(np.concatenate([seen, keys[fresh]]), kind="stable")
            all_rows.append(rows[first[fresh]])
            found.append(images[first[fresh]])
        new = np.concatenate(found)
    rows = np.concatenate(all_rows)
    codes = np.unique(rows)
    assert len(rows) == len(codes) == P
    rows = np.searchsorted(codes, rows)
    return rows[np.lexsort(rows.T[::-1])], codes


def orbits(perm):
    """The orbits of a semiregular permutation: row k is x, perm[x], ..., from the
    orbit's least element x, in increasing order of x."""
    table = [np.arange(P)]
    for _ in range(ORDER - 1):
        table.append(perm[table[-1]])
    table = np.stack(table, 1)
    assert (perm[table[:, -1]] == table[:, 0]).all()
    table = table[(table.argmin(1) == 0)]
    assert table.size == P and len(np.unique(table)) == P
    return table


# --- the graph ---


def build():
    lines, codes = hexagon()
    vectors = codes[:, None] // Q ** np.arange(6, -1, -1) % Q
    on_points = np.searchsorted(codes, code(apply(vectors, np.array(GENERATOR))))
    images = np.sort(on_points[lines], 1)
    on_lines = np.searchsorted(lines[:, 0] * P + lines[:, 1], images[:, 0] * P + images[:, 1])
    assert (lines[on_lines] == images).all()

    every = np.arange(P)
    line_of = np.empty(P, np.int64)  # the bijection x -> x' from points to lines
    line_of[orbits(on_points)] = orbits(on_lines)
    data = [[int(x, 36) for x in row.split()] for row in ORBITS.split("\n") if row]
    first = 2 * M * P
    order = first + ORDER * len(data)
    aut = np.concatenate([on + 2 * P * i + shift for i in range(M) for on, shift in ((on_points, 0), (on_lines, P))]
                         + [first + np.arange(ORDER * len(data)).reshape(-1, ORDER)[:, list(range(1, ORDER)) + [0]].ravel()])

    def images_of(pairs):
        out = [np.array(pairs)]
        for _ in range(ORDER - 1):
            out.append(aut[out[-1]])
        return np.concatenate(out)

    attached = images_of([(row[i] + i * P, first + ORDER * b) for b, row in enumerate(data) for i in range(2 * M)])
    half = attached[:, 0] // P
    flags = np.stack([lines.ravel(), P + np.repeat(every, Q + 1)], 1)
    edges = [flags + 2 * P * i for i in range(M)]
    edges += [np.stack([every + 2 * P * i, line_of + P + 2 * P * j], 1) for i, j in ARCS]
    for pairs, shift in (POINT_PAIRS, 0), (LINE_PAIRS, 1):
        cut = np.unique(attached[half % 2 == shift, 0] % P)
        for (i, j), is_cut in pairs.items():
            x = (np.setdiff1d(every, cut) if is_cut else every) + shift * P
            edges.append(np.stack([x + 2 * P * i, x + 2 * P * j], 1))
    edges.append(attached)
    edges.append(images_of([(first + ORDER * b, first + y) for b, row in enumerate(data) for y in row[2 * M:]]))
    return order, edges, aut


def write_sparse6(order, parts, out):
    """parts is emptied, to save memory."""
    bits = (order - 1).bit_length()
    assert 18 <= bits < 31
    keys = np.empty(sum(map(len, parts)), np.int64)
    end = 0
    while parts:
        a, b = parts.pop().T
        end += len(a)
        keys[end - len(a):end] = np.maximum(a, b) << bits | np.minimum(a, b)
    keys.sort()
    assert (keys[1:] > keys[:-1]).all()
    high = (keys >> bits).astype(np.uint32)
    keys &= (1 << bits) - 1
    low = keys.astype(np.uint32)
    del keys
    assert (low < high).all()
    # one group of a bit and a number per edge, and one more before a vertex that skips some
    step = np.diff(high, prepend=np.uint32(0))
    jump = step > 1
    where = np.arange(len(high)) + np.cumsum(jump)
    groups = np.empty(len(high) + int(jump.sum()), np.uint32)
    groups[where] = (step == 1).astype(np.uint32) << bits | low
    groups[where[jump] - 1] = 1 << bits | high[jump]
    del low, high, step, jump, where
    out.write(b":~~" + bytes(63 + (order >> s & 63) for s in (30, 24, 18, 12, 6, 0)))
    size = bits + 1
    chunk = 6 * 2**17
    for start in range(0, len(groups), chunk):
        block = groups[start:start + chunk]
        digits = np.empty((len(block), size), np.uint8)
        for i in range(size):
            digits[:, i] = block >> size - 1 - i & 1
        digits = digits.ravel()
        if len(digits) % 6:  # only at the end
            digits = np.concatenate([digits, np.ones(-len(digits) % 6, np.uint8)])
        digits = digits.reshape(-1, 6)
        text = np.full(len(digits), 63, np.uint8)
        for i in range(6):
            text += digits[:, i] << 5 - i
        out.write(text.tobytes())
    out.write(b"\n")


if __name__ == "__main__":
    n, edges, automorphism = build()
    assert n == 9017497 and sum(np.bincount(e.ravel(), minlength=n) for e in edges).max() == 20
    write_sparse6(n, edges, sys.stdout.buffer)
    sys.stdout.buffer.write(" ".join(map(str, automorphism.tolist())).encode() + b"\n")
