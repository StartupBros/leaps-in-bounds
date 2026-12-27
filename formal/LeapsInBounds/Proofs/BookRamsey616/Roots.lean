module

public import LeapsInBounds.Proofs.BookRamsey616.Data

@[expose] public section

/-! Exact multipliers indexed by type size and graph code. Each list of
six bounds is indexed by the number of vertices of the first colour. -/

namespace LeapsInBounds.Proofs.BookRamsey616
open Flags Tuples

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def itemsD20 : Items
  | 1, 0 => block 1 19
    ["G#aiukcV$G$Tw[||:G%iXhXi","7G&Qrew[^6G'R|baTW.##-#$","$#%%#&$#'$&#$)#a-)$H)%R%",
     ")&QYzoiu9)'D5&%5)Y.8)Q&"]
  | 1, 1 => block 1 17
    ["G#zr`QoAG&|hpS8G'|hpm7##","+#$$#%$#&$#'$&#$,#G,$',%","&,&%,''5&$5,@8,*"]
  | 2, 0 => block 2 31
    ["G#QYjg]*G$RW{sFG%v_si*G'","QSiSu5G(TP`x=G)U^evy#G+w","y_[G)#,)%%)&%)'QotscA)(c",
     "wXZ;))$)*()+$2#V:2$%2%%2","'Ra|jm@2(Qk{a_B2)QbWoxL2","+Qbmzu55),5*$52%8)$8*+82",
     "%;*$;2QjTro4H#Y(Z3`M`MgE","d9^F^FV6"]
  | 2, 1 => block 2 30
    ["G#dlqRv'G&VjW|LG'Qnr]uKG","(Qn}[.G)Qn}ZGG*VYneGG+VY","nQ&,#$,&$*#^qzbhE*&**'&*",
     "(QcfwdL*)Qcfwi$**&*+/2#$","2&$5,$5*RRydPC8*&>$$>*RR","ycz+>286*SUUw}+62$9*%<2&",
     "H#Q0R9VLe.gE[$[$],],H#n-","gD[HQL]1Q'Q'S*S*"]
  | 2, 2 => block 2 21
    ["G#VRUtxIG'Tsxl>G+ReQSQ.#","'$&'$)#:)%%))')+(/#TO/$(","/%Que`p%/(Qwamk'/)Ts_eV*",
     "/+Ry{uf15)$5*$5/$8)$8*$8","/$"]
  | 2, 3 => block 2 30
    ["G#r`khi0G*QUvc#G+QUvaK,#","$*#+**$*+$/#(/$$/%$/&%/'","$/($/)$/+$5,$5*$5/'8*%8/",
     "$>$$>*Q)>/&6*WPUto86/&9*","$9/$</%H#eJb4gDU2XM&&U8U","8H#QZ/Q9SBg2gEHHR5R5"]
  | 2, 5 => block 2 11
    ["G#Zxo]3G(XWnJG)ieoLG+iep","9,#$2#%2$/2''2+$52$>2$"]
  | 2, 7 => block 2 14
    ["G#Zxoc3G+XWoC,#$,+$/#&/$","R,/'%/($/+$5,$5-%5/$>-$>","/%"]
  | 3, 0 => block 3 12
    ["G#qn[AG$QPoNG%Re{LG'QibB","G+We[IG,QXW?G-r^f%G/rVYL","G3Q`cE2#$20&21%"]
  | 3, 1 => block 3 26
    ["G#Q`U^+G&U_xVOG'|{zAG*Re","zP#G+RWsSAG,QavnEG-QavnC","G.Umcw9G/Umcw)G2RRr_1G3R",
     "Rr_-*#V]qr9*&?*)%*-$*.$*","0%*3*4#h}UdJ4&$4+$4.$43%","9+(<2$<4$"]
  | 3, 2 => block 3 18
    ["G#]dzh&G'VXkGG(UhP@G)QwV","NG+Qgpv?G/ausDG0ThQY(G1}","]dHG3e`oN)#$+#$+0)/#%/)&",
     "/,$/--3#$3-$"]
  | 3, 3 => block 3 28
    ["G#Qsf{m2G*]blk7G+Rlzo)G.","R{p[8G/R{p[:G0Rxri$G1Rxr","hEG2Tbe]GG3Tbe]=**;*1%+#",
     "%+*M+/&/&%/(&3*$4#eqj_:4","*44+$4/$43$54$9+(<3$<4(7","+$74%"]
  | 3, 5 => block 3 18
    ["G#i}tDG(TSRS;G)XTPn8G+UQ","Z*G,`v|;G-QRh{0G/QRh{0G0","asVFG1rhaBG3asX.+#fW]u@+",
     ")/2#'2'$2+$2/$20$23$"]
  | 3, 7 => block 3 15
    ["G#i}r8G(TSRS;G)XTPn<G+UQ","YKG/`v|;G0asX4G1rha<G3as","V8+#fW]w#+)4+0$+3%/#D/+$",
     "5-$"]
  | 3, 10 => block 3 14
    ["G#aXQ])G*Vdk8G+Ronu#G2RW","z`0G3Q]Wv$)#$*#j[zf-/#lV","tZ3/-$/0N/1&/284#tnhi=42",
     "$"]
  | 3, 11 => block 3 7
    ["G#]|drMG2rwaMG3rwaM/)%//","$4#exmzM9+*"]
  | 3, 12 => block 3 13
    ["G#RXbn?G)SQnq9G+QYXkAG1S","{P{2G3S{P{>)#%)-9)/92/%0","#ltihB0-(0/+03&"]
  | 3, 13 => block 3 14
    ["G#RSYkKG*RSgKG+eQYNG0[Rx","IG1[Rw*G2gUp?G3gUp?+#$0(","%0*(50$6+&?+$7+&"]
  | 3, 14 => block 3 17
    ["G#izT]/G+Yyde&G2RSgEG3eQ","Y@)#$)1-)3*+#$/#$//$/2'/","3(0#QkdupF01(5)+?4$7+("]
  | 3, 15 => block 3 9
    ["G#RSYi?G2[Rw8G3[Ry(+#'/3","$>+$6+&?+$7+%"]
  | 3, 26 => block 3 3
    ["G#QkmY,G+[pm/G3uyx."]
  | 3, 27 => block 3 5
    ["G#uoaP5G2X|w3G3X|w7*#%1#","|n]W'"]
  | 3, 29 => block 3 7
    ["G#a{d7G0[}S%G1t{W7G3t{W9","2#$2+$23$"]
  | 3, 31 => block 3 5
    ["G#a{f)G3[}S%/#$/,$//$"]
  | 3, 37 => block 3 5
    ["G#RqiJG,SRNG-ca)G/uo=G3]","Z-"]
  | 3, 39 => block 3 6
    ["G#XVx?G/]Z-G0YW-G1umKG3u","o?/3$"]
  | 3, 47 => block 3 3
    ["G#XVxAG2YW-G3ca)"]
  | 3, 63 => block 3 2
    ["G#Rqj-G3SRN"]
  | _, _ => []

def caseD20 : Case := mkCase ⟨6, 16, 44, 20, 14, 20, 14, 20, true⟩ itemsD20
  [-1701128169416280,18989984025996720,-42285121852248000,43663630335939240,-10175848885007520,-22626959532402720] 1807

def itemsD21 : Items
  | 1, 0 => block 1 6
    ["G$*G%+G&UY_mBG'Vjpm3)#&5",")-"]
  | 1, 1 => block 1 2
    ["G&7G'6"]
  | 2, 0 => block 2 9
    ["G)`Z`JG+Qoy;)'VgjH2#|Yr/","2'SV}>2(Tjn62)U`gO2+&82T","fv8"]
  | 2, 1 => block 2 11
    ["G&fkp'G'UZWHG(Ra{BG)VZyL","#&`beH,&Zqf%*&VXoB*)QPg#","5*Zdf4>*V^WC6*cRsJ"]
  | 2, 2 => block 2 5
    ["G+QjY4/#TTUR$/$Qu{B/(Rrg","8/)Qic@"]
  | 2, 3 => block 2 2
    ["G*go?6*]ln8"]
  | 2, 5 => block 2 1
    ["G+$"]
  | 2, 7 => block 2 1
    ["/'QZmK"]
  | 3, 0 => block 3 7
    ["G,gOG/[,)*h(2'R^@2,^620[","+;4QX+"]
  | 3, 1 => block 3 24
    ["G&QX&G-]DG.fEG/Ql8G3Qh8#","$Q7#+Ur2,3U0*)Rk**+bl9*-","c,2-S*4'R^&4+Ti-4/f043rI",
     "5,e95*Sx%84W+>*Qw4>4F9+Q","f3<2RU+D3T."]
  | 3, 2 => block 3 23
    ["G/Sb7G1Rg0G3rI)*Yr#)0Ru=",")3hbD(+Qb6+0w>+3QS+/$R'/",")[bO/+Zk:/-QiA//QPC3)[]>",
     "3-}K3/vL30]<31T/32[@54`6","8+Sz973j7"]
  | 3, 3 => block 3 42
    ["G*Q^;G+bc?G.R>G/'G0k+G2j","#G3].#(s;,(Qe/,*VeE*+QUM","*/UF*2R]D+*oR5+/RpG+2SL/",
     "(Tn=/*d];/+U^,//W93%UB3+","ar,32R@4*eZ,41Z642V/5+RW","A5/QT/54Z&>$f?>*i@>+SpJ>",
     "4z@64bA</S7<3Qu-:4SM=/Vi","G=3qAA3^LA4Z%E4W>"]
  | 3, 5 => block 3 19
    ["G)Ri+G+ROG-eBG1RWKG3Qe)#","(];,*Sl@+(SV4+)Xr(+/Qa+2","(Q`92/`M3/T*5,`>5-Z<>+nA",
     "72U2=3Y@D3Z;"]
  | 3, 7 => block 3 26
    ["G)Vs=G+}#G0Qd'G1Qh-G3W<#","*SW?#-W@,*U^H,-`&,/].,1Q","O%0R;+)cQO/%ZK/'Q2/([//+",
     "Tv5/-[0/3Q<5-XC54H>+R87+","q07/gM73R#A3^'"]
  | 3, 10 => block 3 18
    ["G2Y%G3W`+#,S|?#3[b-)3_h?","*2Sm-*3gr4/'Ze&/0bdK/2[W","#/3We442[lK43Uz>5/Xw554Q",
     "`J8*RuE90XXH94QQ$"]
  | 3, 11 => block 3 12
    ["G2j=G3z6&+ST+*2R|3/'Ra;4","2V/5/QP054c'8*Rk06*SR%9+","Ql3A4e8"]
  | 3, 12 => block 3 12
    ["G3WN#+Sb;)1TU:$1hB-3RrN2","/uL0-vI0/qN01]N5)Ru<9-Q[",":D4Q;"]
  | 3, 13 => block 3 28
    ["G+QU#G0X/G1Q]+G2Qd?G3b7#",".R9,)Q[5,.[2,3V?$1m/2)K2","+T[>22R60(hL0/QB5$`75-R(",
     "50QZ<8+Qk@>$jJ>%^;6-TK60","Rh>?0h17+W&D0Qk$D4c(B4X/"]
  | 3, 14 => block 3 18
    ["G2Qh@)/UfB)1SaM-+V&-3WV@","/._401VF02R`L5)l-50`>8+V","mL;/RW+6+Rx26/TW*90Sf1?/",
     "S{:7+SzOA4RtA"]
  | 3, 15 => block 3 25
    ["G2QY%G3YN,)QVL,/uF+3RqM/","*S[7/1T>0/Q[643ZI5/T%501","8$Q:>%a7>/WJ>4T?6+b'?+Sd",
     "D?0{N?4Q=7+Rw070Y2=/j4A0","R`.A4e7B4oF"]
  | 3, 26 => block 3 1
    ["/3SE"]
  | 3, 27 => block 3 5
    [",3QnC/2v88*UX@81QT'9/S)"]
  | 3, 29 => block 3 14
    ["G1S-G3p0+0N2+QuB2/U&03Q8","50,82`?>2U&>1S+72R(=2Qa8","=0m9D0a&"]
  | 3, 31 => block 3 7
    [",1i@/'VO/,a2//`./1lC01m,",":/f:"]
  | 3, 37 => block 3 5
    ["G-QDG/`EG3_.54;>20"]
  | 3, 39 => block 3 13
    ["G/3G0R#G3R<,/X5%/X$./T0.","3R%3/QM33R.54QE7/^&@/R)A","3[M"]
  | 3, 47 => block 3 13
    ["G2RA,/RB//(/2YA5,054[M>-","Q=>/G>4W-6.k994S+?.f2?0Q","#"]
  | 3, 63 => block 3 1
    ["5-."]
  | _, _ => []

def caseD21 : Case := mkCase ⟨6, 16, 44, 21, 12, 21, 12, 21, true⟩ itemsD21
  [-958140358560,-20934211438800,19892722461480,22368746584800,-75917192935320,-58204052669400] 2904

def itemsD22 : Items
  | 1, 0 => block 1 3
    ["G&SSWfJG'Ti^e@5)TTUR$"]
  | 2, 0 => block 2 8
    ["G)[uPMG+RxU$)'RVk52#URpK","2'Qh{?2(SY_02)UWtB2+RVS0"]
  | 2, 1 => block 2 12
    ["G&St^.G'SR}CG(ct9G)QSQOG","*czL#&VohF,&Tmk<*&}hG*)]","S/5*WRZM>*V_kB6*VgUK"]
  | 2, 2 => block 2 6
    ["/#RRxfG/$Q^[F/%RqYG/(gy:","/)zx+/+YxB"]
  | 2, 3 => block 2 3
    ["G*]TA6*URvC</a^."]
  | 2, 7 => block 2 2
    ["/$`p7/'Yx:"]
  | 3, 0 => block 3 4
    ["G/wK),Q;)2p.2'Z,"]
  | 3, 1 => block 3 27
    ["G'Rg.G,TGG.a-G/Q/G3jA#$_","5#+[E#.=#/]0#3WJ,&aB,/W'",",3Q#$1[:*)SpF*+U]?*2`.4'",
     "T34+aD4/SM42R384Q2>4H6*^","*9+XF94XOD3RG"]
  | 3, 2 => block 3 14
    ["G)Rm5G1Vv+)*e4)3Sv++0_/+","3SgN/%Qf./)T[6/,R9/-QY33",")yE3-QR)31Qs632QO"]
  | 3, 3 => block 3 39
    ["G*UXBG+V{FG.T*G0c#G1q;G2","dCG3e0#(jH#*v>#/h6,(s?,1","X<+*Vn:+2Qj=+3S&/(m>/+Qi",
     "//0ZA3%V-3+Qv?4*SS#4+_F4","0O43S.5,SJ5+Rf05/mN54QO8","3ZN>+RWI>/V59+Q294XO<+e?",
     "</Y/<3w.7+oE:4ZG=/b$"]
  | 3, 5 => block 3 15
    ["G(Q.G)Q]<G,R4G-T4G1@#*Q{","H,*RjH%--+)ST9++fG2'R42/","Q#3.-5-->+]H"]
  | 3, 7 => block 3 12
    ["G)TR;G1S=,1G,3Y(%)]-+)Qs","4++hO+0D/'UF/1X754G>%Q,"]
  | 3, 10 => block 3 10
    ["G3WS5#3`*).RE/&X(/-R//0U","S=/1f$/2Ui,42ThK90QD"]
  | 3, 11 => block 3 10
    ["G2cH&'o8&+tI*2r%/,dF42U1","8*RPA9+YB94T0</dF"]
  | 3, 12 => block 3 6
    ["G3Qu0)-d50-Y603U46'c,9-g","*"]
  | 3, 13 => block 3 23
    ["G+^EG0R5G3]-,.RD,3Q7++Qm","?+1SF2%=2&TL2+[02/T923Q;","0.Q$4+WD50T>8+SI>$^*>-UB",
     "6-R-6+R,60V$92TCD0V."]
  | 3, 14 => block 3 19
    ["G2|CG3W8)3jA-3QP$/.a6/3V","O00S;01R002SJ5)Q[(5-RK8+","Rj>;-U.;4QYE6+h<90g37+Qx",
     "N:0T,A4U9"]
  | 3, 15 => block 3 22
    ["#/R/#3VF&)Y7,1Q2-2G+3Y-/","'XG/*y#/2`N43U85/Y0545>%","R=>+T'>/]G9-QB9/Z,?%R97+",
     "S>A0g2A4Z;B4Q@"]
  | 3, 27 => block 3 2
    ["G3V&/.Z&"]
  | 3, 29 => block 3 5
    ["G1SL2'Q$2+RG2-RO2/S&"]
  | 3, 31 => block 3 4
    ["/,UM//RH/0U-/1oM"]
  | _, _ => []

def caseD22 : Case := mkCase ⟨6, 16, 44, 22, 12, 22, 12, 22, true⟩ itemsD22
  [0,-428717365560,-417971339280,-421089851160,-4975017307920,-5008673324160] 4001

def itemsD23 : Items
  | 1, 0 => block 1 4
    ["G&QyyyEG'SiQv.)&aV`15)TT","UR$"]
  | 2, 0 => block 2 10
    ["G'RX_3G)VuqFG+Q{s#)+QPSO","2#X{QL2'Q92(QaZ62)Rf{$2+","QcQ%8*Q9"]
  | 2, 1 => block 2 10
    ["G&TSfGG(U)G)QPEG*_hB#$b]","4#&vY;,+Qz45*QodK>*Qp^+6","*Rp^2"]
  | 2, 2 => block 2 5
    ["/#zpUN/$ZVD/%Qba=/)yk3/+","fZ("]
  | 2, 3 => block 2 3
    ["G*Z]#8*Sl16*Rpz3"]
  | 2, 5 => block 2 1
    ["2'RQ("]
  | 2, 7 => block 2 3
    ["/$QV&/%e[1/'ccF"]
  | 3, 0 => block 3 4
    ["G/QEG3SI)2R%20Q#"]
  | 3, 1 => block 3 10
    ["G2ZE#%S2#.^5#3T6,.T6,3Q;","*2742-5'Q0>'VD"]
  | 3, 2 => block 3 14
    ["G($G/ZBG0e1G1[%G3l8)3kE(","05/-S1/0`@/3Q*3-TN31QL32","R,:/&"]
  | 3, 3 => block 3 33
    ["G+g$G0Y,G1Z#G3nM#(Q^+#*R","m',(i6,*wE,1^&*+H*1RG+*R",";+2(/$TB/+c+/0T/4*WB4+V&",
     "4.T343R?5,TF5+QSN5/c:54R",")83Q3>$T(>+X464T29+S.7+S","-:4$=/Q,A4C"]
  | 3, 5 => block 3 7
    ["G)eIG1Q>G3L#*m,,*q.2'Q+3",")$"]
  | 3, 7 => block 3 5
    ["G0QIG1Q=,+L/'U(/+Q$"]
  | 3, 10 => block 3 6
    ["G2V-G3Qi().V//0}./2a&42R","4"]
  | 3, 11 => block 3 9
    ["G2X>G3UG&'u<,3S1*2UF8*w+","6*QO9+R>94S)"]
  | 3, 12 => block 3 2
    ["G1hI0-%"]
  | 3, 13 => block 3 22
    ["G+U=G0R=,)RH,/T2-35++S22","&R72'S%2+VN2330(Q+5,'8+>","82/>$RM>-QC6-292I?4'7+$7",
     "22D4."]
  | 3, 14 => block 3 14
    ["G2Q3G3y=-3j)/'`-/3T$02Q3","5-R,50$8+4;-S,;4T,6+t/90","WO7+W9"]
  | 3, 15 => block 3 17
    ["G2S-&)S8,-,,10-2:/'Y&/*T","=/1U+5/]98$T*>/L6+Q79/XB","?%<7+R@A0VAA4R:"]
  | 3, 27 => block 3 1
    ["8**"]
  | 3, 29 => block 3 7
    ["G0R7G1?2+O2/R&20%82'72'"]
  | 3, 31 => block 3 4
    ["#1K/,F/1R75/QK"]
  | _, _ => []

def caseD23 : Case := mkCase ⟨6, 16, 44, 23, 12, 23, 12, 23, true⟩ itemsD23
  [0,6670699506900,2012320177560,-1333703273760,-7648675223640,-25538954976480] 1002

def itemsD24 : Items
  | 1, 0 => block 1 4
    ["G&R]q^EG'Qlqy')$QT}^E5)T","TUR$"]
  | 2, 0 => block 2 13
    ["G'Qb|0G)UwvLG+Q`XB)(YpC)","*xH)+VvK2#_qlD2'SWB2(yR)","2)Qo|82+zSM5)eJ8*Rm0"]
  | 2, 1 => block 2 10
    ["G&Q}vOG)Sc'G*WR0G+WZG#$f","z'#&]d:,+Tb$8,c+>*YRB6*Q","rW>"]
  | 2, 2 => block 2 6
    ["G+]t$/#lQuM/$by8/%QRj@/)","vP7/+c_H"]
  | 2, 3 => block 2 2
    ["G*TwE6*QnuD"]
  | 2, 5 => block 2 2
    ["G(Q$2'n&"]
  | 2, 7 => block 2 4
    ["/$Y)/%s[*/'cPJ/(]A"]
  | 3, 0 => block 3 2
    ["G-R$20<"]
  | 3, 1 => block 3 13
    ["G'i0G3Y7#%ZF#'_,#.`A,%Q#",",.[M,3/*)V%4'Q/4.K84*94("]
  | 3, 2 => block 3 16
    ["G(S#G/R,G0T/G1b-G3C)3U&/","-S4/0R23%,3-TE31T$32R=54",",83,73(:/6"]
  | 3, 3 => block 3 26
    ["G0TGG28G3UC#(r/#*Q_+#+Q0",",'U&*.R0+*ZI/$SD/+//0QK4","*U84/-40Q$41R(5+iL54Q/8,",
     "RJ>$R>>%F>+Q76*494Q$<3D=","3Q6"]
  | 3, 5 => block 3 3
    ["G)VE2'.2+@"]
  | 3, 7 => block 3 3
    ["G1(#2?/'M"]
  | 3, 10 => block 3 5
    ["G3UH/&S//0ZK42Q:5/R5"]
  | 3, 11 => block 3 10
    ["G2R2&%UB&'s0,,0,3R>*2Q.4","2I5,T68*`86*Q0"]
  | 3, 12 => block 3 1
    ["90QF"]
  | 3, 13 => block 3 13
    ["G+R0G0Q*&+QJ,/R2++RC2&?2","'QJ2+Q?50)8,)?4)72?D49"]
  | 3, 14 => block 3 12
    ["G2OG3SF01%5-S050';-Q#;4S",">6+d?9-'?(*?4'7+J"]
  | 3, 15 => block 3 12
    ["G2R.,-),1&/'V&/0F5/a-8$Y","C8-TF>'R&6+F?%&A45"]
  | 3, 27 => block 3 1
    ["5,T;"]
  | 3, 29 => block 3 5
    ["G0O+0&2'22/Q772&"]
  | 3, 31 => block 3 4
    ["/,Q//0L5/R?>%$"]
  | _, _ => []

def caseD24 : Case := mkCase ⟨6, 16, 44, 24, 12, 24, 12, 24, true⟩ itemsD24
  [75408157440,146946713760,-1960538168160,2078296667040,-477799218600,-44267652432960] 2099

def itemsD25 : Items
  | 1, 0 => block 1 4
    ["G&QlXj3G'RQfV#)$Qb^u&5)T","TUR$"]
  | 2, 0 => block 2 9
    ["G'Q^v.G)V`}#G+zu;)*ez%2#","b]^&2(yw72)Qwy52+QQt@5)V","^?"]
  | 2, 1 => block 2 7
    ["G'f{>G)Sh6G*]_?G+]c$#$h^","+>*Xb?6*Qwz'"]
  | 2, 2 => block 2 5
    ["/#ktW$/$pz7/%sg+/)u}0/+b","X-"]
  | 2, 3 => block 2 2
    ["G*Y{>6*Qv{L"]
  | 2, 5 => block 2 1
    ["2'Qq'"]
  | 2, 7 => block 2 2
    ["/%y{*/'eX9"]
  | 3, 0 => block 3 5
    ["G%R&G/j+2/N20Q<;4,"]
  | 3, 1 => block 3 10
    ["G'SOG2[##%],#'XH#.V**)U/","4'A4.R18*X/84A"]
  | 3, 2 => block 3 14
    ["G(R(G)%G/RBG0]3G1Q[2G3T1","(0R0/%U-3%@3-V(31S95)N54","78+Q*"]
  | 3, 3 => block 3 23
    ["G*}3G.KG01G1U#G2p7G3QK#(","g3#*y%'*:*.V:/$=/'>/+RC/","0Q/4.QK40QG5+X754QB8,V(>",
     "+Q,6+:<3T.:4<"]
  | 3, 5 => block 3 2
    ["2'Q%2+N"]
  | 3, 7 => block 3 1
    ["#2."]
  | 3, 10 => block 3 5
    ["G2b-/&T-/2/42Q75/R."]
  | 3, 11 => block 3 8
    ["G2c.&%Z#&'k3,*Q7,,Q<*2R2","42=6*Q3"]
  | 3, 13 => block 3 14
    ["G*Q6G2Q/&+SF,+',/:,27-30","++T$2&QD2'R32+R4>%B92-D4","$"]
  | 3, 14 => block 3 9
    ["5-SC5028+66+R+9-SF7+T+:0",")A49B4,"]
  | 3, 15 => block 3 7
    ["/'SD5/W78$QB>-B>%Q,9/Q-?","%5"]
  | 3, 27 => block 3 1
    ["5,A"]
  | 3, 29 => block 3 5
    ["G0=+032,22/08,Q-"]
  | 3, 31 => block 3 4
    ["/,QI/0Q-5/)>%QB"]
  | _, _ => []

def caseD25 : Case := mkCase ⟨6, 16, 44, 25, 12, 25, 12, 25, true⟩ itemsD25
  [0,4577958918720,70821875520,599736379440,-4691582860800,-50642032768800] 3196

def itemsD26 : Items
  | 1, 0 => block 1 4
    ["G&RcU%G'SlP%)$TTUR$)&e[h","6"]
  | 2, 0 => block 2 12
    ["G'QZi:G(Q}DG)Whh9G+RX_&)","(RTf6)*RXTE2#oWy82(fR02)","QzaC2+Qa}05)Q`]C8*TfJ"]
  | 2, 1 => block 2 5
    ["G)k$G*bp##*u,5'q'6*zUI"]
  | 2, 2 => block 2 4
    ["/#[UfF/$Rzq(/%ayD/+Qb5"]
  | 2, 3 => block 2 3
    ["G*^s&>$uL6*qXC"]
  | 2, 5 => block 2 1
    ["2'YJ"]
  | 2, 7 => block 2 3
    ["/$E/%QRp:/'fPA"]
  | 3, 0 => block 3 5
    ["G%T&G/q>).e82/V%20[?"]
  | 3, 1 => block 3 8
    ["G.Q[+#%Y,#'b)#.A*){E4'hG","43O84Q."]
  | 3, 2 => block 3 11
    ["G(0G1Rk,G3c;/%b&/1S'3%T-","3-VB31sL32R:5)]854T-"]
  | 3, 3 => block 3 20
    ["G+Q|5G0SLG1TJG2V*#+T3#,H","#0B,'T2+*jM40'5+SD54Q;8,","QI>3RM64'<3XJ7+YB:/4A3GA",
     "4Q'"]
  | 3, 5 => block 3 4
    ["G/$G1R>(-$2'Q0"]
  | 3, 7 => block 3 1
    ["/%N"]
  | 3, 10 => block 3 2
    ["/2_C/3U9"]
  | 3, 11 => block 3 9
    ["G2U#&%Z>&'hJ,.QB,/S/*2RL","5,UI6*_A9+Y3"]
  | 3, 13 => block 3 9
    ["G2(#*S5&+SG,+Q2,-9++aA2+","TA7+7721"]
  | 3, 14 => block 3 7
    ["G2X25-T?5006+F90R47+c1B4","3"]
  | 3, 15 => block 3 4
    ["/0=5/Z7>%Q.6(;"]
  | 3, 29 => block 3 4
    ["G1S62'Q#8,<72-"]
  | 3, 31 => block 3 2
    ["/0R;5/TB"]
  | _, _ => []

def caseD26 : Case := mkCase ⟨6, 16, 44, 26, 12, 26, 12, 26, true⟩ itemsD26
  [0,5283217394400,-1425806432160,2148612906000,-3077436611040,-87427230021120] 197

def roots : List Case := [caseD20, caseD21, caseD22, caseD23, caseD24, caseD25, caseD26]

theorem rootsOk : roots.all (caseOk 5 99 44) = true := by decide +kernel

theorem rootsChecked : packedOk 5 99 44 roots reps5 = true := by decide +kernel

private theorem excludeRoots (C : Case) (mem : C ∈ roots)
    (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C := by
  refine excluded_of_packed (by decide) (by decide) moves5 reps5 full5 99 44 shift5
    (by decide) roots (by decide) rootsOk 544 1 ?_ (by decide) C mem neg
  intro j hj
  have : j = 0 := by omega
  subst j
  exact rootsChecked

theorem exclD20 : Excluded 5 caseD20 :=
  excludeRoots _ (.head _) (by decide +kernel)

theorem exclD21 : Excluded 5 caseD21 :=
  excludeRoots _ (.tail _ (.head _)) (by decide +kernel)

theorem exclD22 : Excluded 5 caseD22 :=
  excludeRoots _ (.tail _ (.tail _ (.head _))) (by decide +kernel)

theorem exclD23 : Excluded 5 caseD23 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.head _)))) (by decide +kernel)

theorem exclD24 : Excluded 5 caseD24 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide +kernel)

theorem exclD25 : Excluded 5 caseD25 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by decide +kernel)

theorem exclD26 : Excluded 5 caseD26 :=
  excludeRoots _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey616
