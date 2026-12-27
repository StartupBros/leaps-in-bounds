module

public import LeapsInBounds.Proofs.BookRamsey616.Data

@[expose] public section

/-! Exact multipliers indexed by type size and graph code. Each list of
six bounds is indexed by the number of vertices of the first colour. -/

namespace LeapsInBounds.Proofs.BookRamsey616
open Flags Tuples

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def itemsW3 : Items
  | 1, 0 => block 1 14
    ["G#RkWZTkSyscd`jac{`?G$Vq","fwSzvpvxpRQVZv>G%`P]nmqU","ut_kSimqyLG&ZhRtsRSYV]jg",
     "u^ixGG'_bWebm`xoT]lufX^C","##VZY_obe]Tpi}xkr}X$&$`Y","wbYYyUps_mfVURH#%dwUuPVQ",
     "sTrc]`R]w6&&[Y]P_jvelsVt","}v[m=#'_rTscYR^fufmpr|f.","H#l<R];_UY3TTUR$RhbW@H#Q",
     "Wwr#Vtny?VlwQ8TiPh9XXZT%","H#YcWi_7XXZT$Tt|j<UWvd@W","uaP@H#`fbqiIV]PlMXXZT$QU",
     "a{/tvh)"]
  | 1, 1 => block 1 12
    ["G#Sq|bZvyldpXiuVgzX3G&}}","Xk`e_gwjVeUwQ@G'VTY`qwjk","Uyc|ZUjqB##yVPnP|aYj{fe^",
     "V[mB&$aahwbdmwvau`mfvcD#","%dd[pS|}WUSg]bfzk'&&Qkgl","gi[dTrUvXdXY8#'z{tTWhPsk",
     "^VS[zY(H#8ngt?cY{NXXZT%V","_Rd>H#SQ-Wiib/WdWaMViqp'","XXZT%H#Qjpsl1VZ]},XWqq2V",
     "Ytk*XXZT%H#RumSd3XXZT$WZ","_k-WRuLQT|_C"]
  | 2, 0 => block 2 28
    ["G#Qol|]ZeoeipddewV,G(QUp","]i]S}Y{fWtYn3G)ZyVan|{p|","zThxz^%G+Yl]`X]n]v}Vis}I",
     "&#SuYkuRf]o`t`dSkt8#$Rgx","[[eVs{ZcnfYf$&%avR[`wjuU","Sc_p{PF&&SSR|t^]ehf}nS]Y",
     "G&'UgRllcVilmQWoPs9#(So_","|S|U`kldRSgf?&)_Rvx|Zi}h","lU^Plp4#*WzfXyr^iyr|Wswd",
     "6&+^d|cm}yZkpjuph|A2#Sud","Z]`W[ZcuUsO2$f_^ZgWiuZ]V","zw=2%XQtuhnS^jmqZ}D2'Tny",
     "Xn^Xl]|SWSE2(eht_bcdoXda","R.2)ZTmX{^}{WkpY#2+gR{YQ","akUqggd``#H#XTFQr|9R_{*R",
     "_{*iXy,XXZT$UqkyKUqkyKSv","TRLH#Xhr.xaS@_ju4_ju0VhX","@WfS}MXRys=XRypDXXZT$H#R",
     "mrh@Tggr@UW_c/UW_d@XXZT$","S_g_CQRnn&QRnj<Tylu0H#S}","gsJQ=XXZT%XXY}/Q+-S`Rr;S",
     "`RrHBH#WVTi8XXZT%TTvq1TT","vv0dk^)QVea)hYv6hYt6xSw#","H#Uhdw6Vxf{@Vbzh9VbzpCXX",
     "ZT$RfhU%xdr0xdaOTS]uHH#Z","Rw_<YAS`RxLS`Ri>QV2s$XXZ","T%XXYv4QS#H#Z_lSLQw^z+bT",
     "i&bUe=WTkQ5U|vT)QYZc5QY]","r:XXZT%"]
  | 2, 1 => block 2 40
    ["G#Rm[{pPh^iWzihea|:G&WV`","xsvQ_owRxk]o<G'Y^{Xdv^hw","WT|[x`EG(TQcYRvdX`Sg{{qb",
     "0G)QVURWmjwlYt^ypS8G*^QZ","fnwso]]|ZXrp=G+aVercfi{c","ZaiywT@&#TTU|`lce{{kW]^{",
     "{)#$SepSm_eqvz_^snr3&%Xo","Pqt`d_QYzQWTR5&&Q[rXVmUl","}avSbw`B&'ZvmRUpzYz_hXnu",
     "[&&(Q[rqlueuZ]pX[fo8&)Tm","`deeWndPcg`TqO#*YQ_wkgQt","dZqsjWi*&+p}][R]xrsUmhXg",
     "K'#RuSPSm|UVzX^^{l[:'&az","kZxocq|Res`jWE''UgzXdod[","muW`Srv5$(QWvXzvUfb}srno",
     "|,$)SowWikp`tXdyomz0'*Wt","htWopcfmSnbPkA'+clTV[_lU","pqVv[[pH2#hzdqji}}PXP32$",
     "Qrzo[mVdc[frc^D2%Zjqzm|T","m|SVaf/2&Q_hoUjqc]wbY[D2","'[}n|US`rqrwM2(QwwQjrgX]",
     "Tl.2)Q|ggvbqhmohI2*RVgzw","VxXiQf#2+T{umhux|`sZ9H#'","Td$SVDjo|-h`oAXXZT%UfoQ,",
     "TaeTKTbaX4H#b+dj8l^+VmlP","&Vo_k6QVd`JQkP^LXXZT$Wy|","{CH#UU(VmU@VWQ@TqtjATkTQ",
     "AVYSbOXXZT%SZpWFQ{xU3H#j","]'XQtbDTyjhOVqZ}HUy_P)Ts","fXATRyX.Wbh_:XXZT%H#TTU9",
     "V}rrHXXZT%Q}bfFSX|l3Qm}V","6SV^T.SSTdFRSfc:H#Rr|b-V","SX[&XXZT$SyR{=VPTtA_^Y%Q",
     "trn$Rgcg3ban/H#RosyASX{s","MSyye0XXZT$QSawJ{r]'VWT|","+U{Pk5QWvmDH#RUh]KVm|U$l",
     "^q2Qkkq.Wm[^<VS}iER_{DRV","jg>XXZT%"]
  | 2, 2 => block 2 22
    ["G#SruzWXQeeSnPxyz|OG+`ci","l][ScqtamzXRE##T|]pgiPds","{Tjk[u|3&%]Rq^]cgtr_xiPh",
     "Y/#'eUVY}`^]|hckWi[O&)lq","jj[Z|luusWYgp4#+c`T`rvQ}","fnb_`rsM/#h{j}|qaijvYG/$",
     "UljanvzmsnRgfhy$/%Qppb[Z","is|Sg|}gi#/'hvnndXygdcZE","/(RRn^Srq`}TmN/)QoSQktWw",
     "uVa@/+_jm|]m]sPkf4H#E_>S","V3SV3k{k@XXZT$We`P(We`P(","RWq|2H#VW.]pCRYf0RYf0k]D",
     "XXZT$Uipy1Uipy1W[Rh?H#hi","b$ddzCTkvp8Tkvp4XXZT%RrS","YLQVPPMQVPPGTs{e.H#jPo*%",
     "XXZT%XXZSM*+WT{i3WT{i0.H","#Wu^m'XXZT$Q{iW7Q{iX.Uaz","EQXiuJazYDazXKQ{[yHH#Usu",
     "WKV^fR0XXYS@XXZT$Sr{X(TT","TaNQbvcDQbu[LVxn|,H#WTi`","71WT|s8WTyq8Si+Qe,XXZT$X",
     "XYc.RUOH#][Wf:|ZeKReXm'R","e]S,XXZT%T]]jEQShxGQSlwJ","VddcM"]
  | 2, 3 => block 2 30
    ["G#SktllZTnTSTi}vkz'G*QhY","oqxglY_go_]x0G+]Rgt]}zjU","ta|ngx=##TwjdPuV]dQvxfQj",
     "l)&%[^cjf}ZaaqpZ}zp@#'ec","efpTkhVtQaubU8&(VXXUYa|h","Qx]`_|q5&)bWiTdVcrzxgsw_",
     "|,&*QvpQlehu[yz}zvs?#+Z_","gilowmYz`s^pt<$#Sos{`y}Q","oveT}Snu3'*Vsd{wpqYz|z}Z",
     "wvJ$+]gYmwXVrrpmyhty%/#z","z|{XTg`XUr1/$SQZjd}|x]uo","iSblJ/%Vvg``vry_Sp^`J/&Q",
     "Wxxvh}q^xzQ3/'sb^lQv[SZu","S+/(Sgfn{g^s|wd)/)R}m[}j","prTT_'/*Sd`Yq{yxv]RE/+`T",
     "|pPtUW`go<H#(Uw.SyH|gp?]","uy3XVktBXXZT%VkiU,Rvr_1H","#wGQ{tLQjqDWRae,VucQ/RSi",
     "dAVqq'WPzyNXXZT%H#bsHes`","$dgfNTVWR@T[myMXXZT$V{SV","DRchmFSSzv*H#wq@W|Se,Tqj",
     "pAVfbuNUv_Y+TTdU&SpRf1W_","eRFXXZT%H#Uuz&V|^l%XXZT%","RToY&Saq|BQXUVESPwg)SSsg",
     "CRYyV9H#Qe^S7Uil}1WYmt8V","qac2UR`oHTSs[?UrtP>XXZT$","VhYa2H#Qy[z%WxlVEWZp^OXX",
     "ZT$Wi_[8Z[dMxW]ASag-ji`3","H#QcYgLVd^T>VRdW'T{n}7Wi","RdOUtUi%Vpkz1T^g`8XXZT%"]
  | 2, 5 => block 2 23
    ["G#[[RVka_xcmnmdrd?G(QgdU","fhZstZ[q}Xd-G)Uq]_[tZnSp","zPcat2G+RRkPiw]vYU^wXWhJ",
     "&#bxcUmjaQ[XRX||l8&(`tdf","fZxgPcZU}f+&)QVaYis}|TkU","zYSeJ#*^gd`da^e`}Yf^q<#+",
     "QupdwfbR[flQ`jR@2#QSqcWg","nYrnl=2$vrzVWSglirJ2%bPq","]meRToh[b?2'miYtz^yZfq&2",
     "(TYdZrxyVvRD2)Tawr^n_jfs","$2+WzQu}trYfhAH#DVQoQ2Ty","xUGTyxUGTUZd,VlrbJXXZSOX",
     "XZT$U[jt?H#S$WZjb$gbx6gb","x4VUc_GT|ue;ueo*ueo(XXZT","%H#RM%XXZSOXXZSN##XXZT%X",
     "XZT$#H#]7U_|W%VyUtAVyUtM","XXZT$TvkxDUdP}5UdP}=Rdeh","*H#^kU8StP|HUpWn)XXZT$V]",
     "Sd*Tf}s4VcVd@Wf[^4UjTm8H","#ha|DRhk`7XXZT%R`[|$W}yp","=RthcNRxU_?R|vu2Rot{,H#i",
     "u_HXXZT%QVavCV`s|9pS]JSl","RZ#SduQ3QslT7U][VL"]
  | 2, 7 => block 2 19
    ["G#QhivoqVbszwyQnmkHG+RQn","fotuXcSbSw{d1##Zf{hibPXn","QYn}oi$&)ZYfg}kiiiecWZk6",
     "#+Rzwr`uksy]kP^s%/#Q`UxQ","gbtano9/$pcy{t`egyo:/%]u","ch}taWZvYgh7/'QZ]{raP|Sg",
     "Z7/(VpniSvizvjB/)T[o]xbe","jgaC/+fe}der`Quc$H#Q9UeW","h8T[]|:T[]|:Rseg?XXZT$Tk",
     "b{:Tkb{<Tv]{=H#R7$XXZT%X","XZSO##XXZSOXXZT##H#X7VQi","xKbWt4bWt2Vff|-SkXkEWdzK",
     "WdzKXXZT%H#m1Vu_j+W`XP/W","`XP=XXZT$W]UP(TT}m;TT}mG","UWTa@H#b^yOXXZT$Wl^q+Wnu",
     "w*WSyf5UczIp`^BmvWCQYri8","H#avr:Vbak;SsZR,RhnW#Wl{","e9UvS|,T_go;Q|ahCXXZT%H#",
     "_qm$SRSpEWae]OWxp[%Sj_nB","RriwIWRze&XXZT%SwwgD"]
  | 3, 0 => block 3 31
    ["##vmSruq[nSd]i`hJ&,Sc[oZ","Tu_gvZ]jqG#-VTX`ombS{lQh","p{&&.Whcb]{ak^r[yhp;#/Vt",
     "o|PZe}hwnjTT@#2Tv_wwnYxc","gpk^a1#3chwe`jgxqYXe[C2#","WTscgbh]SdbnaF2,TjU}WRVV",
     "Y`[P=2-c][lz[qpUllT=2/[W","Vi`_Uej`Xz020Wp{XQQaU]rr","X&21_m||TimlTQaoA23bQ^W}",
     "sdzq||d&D3SWx|Ydg]|}QPEH","#pt,########Wkf_KTcdt1Tc","dt1RTrTDTcdt1RTrTDRTrTDX",
     "XZT%H#QU{A########SUg[@T","}]zET}]zESzSb@T}]zESzSb@","SzSb@XXZT%H#QvqojlRuz_jQ",
     "0%###############H#QZ}G#","########XXZT$XVtZHQdv=Qd","w-XVptHXXVm7#H#Qna=#####",
     "####TSQ_$TUXsOXXVm6XXZT%","TUWQDTR}kC#H#QqeF#######","##TuWd>XXVm7SbPm$Sa}XGXX",
     "ZT%TuYeO#H#QeR$#########","W]py'ydr3XXZT$XXVm6yeU8W","]s|=#H#QZYH########Slxw$",
     "ToSn7ToSn7XXZT$ToSn7XXZT","$XXZT$TkgQOH#hjzD#######","#TTUR#}bk@}bk@hrm$}bk@hr",
     "m$hrm$Rl^bHH#SnvlloQPu_e","S4##%#############H#Snvl","loQPu_eS4#######%#######",
     "#H#SnvlloQPu_eS4######%#","########H#SnvlloQPu_eS4#","####%##########H#SnvlloQ",
     "Pu_eS4####%###########H#","SnvlloQPu_eS4###%#######","#####H#SnvlloQPu`WdD#%##",
     "############"]
  | 3, 1 => block 3 81
    ["G#aydXRkq{]smvWWEG,Tiowv","aSa`Slk`fGG-z`RkPrVSlobt","l5G.Uo`[eQb]l{tSTz;G/Tx`",
     "xortuTtvwwv+G2Qv}wTpdqZY","d^Ss=G3ZQSxwwp[bjnowR;##","QVyaYm[TcSfwUxXH#$R[twrh",
     "r}|m}hvg7#%Yykxam|VVtt^u","tL&&TYz_SpRvqfrfRaE#'dfw","rgSRn[Viwi[N#*hdS[ny`wxj",
     "shraG&+Q]XQzwgyUW_Xva9&,","]Wa[{dXxiZf_{pG#-RRsakei","zQhVYqW@#.^^iQ[Q|}_Xde_r",
     ")#/dbzZbsw[|c`v`|E#2[dPn","ShxantSQxV*&3ihi[}k]u|sy","lP7$#QZT}aZbQpYlzhz{B$&g",
     "rbS|XtidcPnyT8$'wibRRz|e","ds_dRf?$([_w}Rw{QreRr]}-","$)aW|Y|ntogYssY[D$*lj]mV",
     "VUiPQ[RRiF$+bs^qiWYbsXv^","kbK',[eu{rVplVb{iPn;'-Vz","oRRsthdWzhaV>$._eU{kk`UX",
     "friQu'$/|Q|Q{nTXR^]PY`9'","0Ucjaktznr^]_gPN$1Xn}iyv","zUs^adcTC$2]SvlUvZvPu}U[",
     "r*$3{clh}g^keZ`aXe'2#k^y","SxbUtqQhti:2$RWqsq^WcvT]","c;2%[ubzhgfQorV|?2&U|l]f",
     "}iXlYcwO2'h^UurS]Yw{^[{f","22(t|wVv}hxgjah<2)UuVqob","iVVzl^,2*R}x|qQoy[mazTx9",
     "2+WsYljrraz_wq62,S]]gmfm","djYU^&2-mySgnPfutT}n<2.Q","SXax[nhUliQk62/WtSPsiTfl",
     "SzP_m620]_s]wgXXsxbwYo,2","1T}dsdmYdwxskizE22WUrpsk","PrpdjXUVD23S{gvZTPo`sokJ",
     "4#VvzstuVjYcq[%4&VVey_sd","Ypkop94'YwjQvWVu]Z|r>4*s","`{SnwymlVXp24+SgrwpS}Ri]",
     "vkD4,QWflgWkuWt`t(4-Qlvy","oVnaoYmk<4.qUpg|QQadqsG4","/yvdwtifggVT;42]RrPfoemW",
     "rR|,43RT_u|tmdZ|fdeoOD3U","`^_qgtlXXSd>D4Qunuu|]rQh","{yKH#bCRzYLSk|1T||/Rvl9R",
     "jmDRwj2jxz(fPo$XXZT%TxaY","KUUah,TfpWLUTul7Tg`bCR|P","p/Spz_4H#`i2SQc].oipDtX}",
     ":QZmk&{iq3QZiY9VYiP%Tsqa","9WY|S>QxSy-XVdb9RSptBXXZ","T%RQkcFSqrd-UzZZFH#m`DS|",
     "R]KQYneDcfR8UY|@QilP0dWt",">XXZT$Rj_o<QzStJVsi_5QRx","nHVQrx9gepLUb{g,Unf_&Sgb",
     "^,H#QSP/[fU@vdS;Upzt%WPs","oMT{{qNXXZT%yTlN]zbOSxPI","_sa(SyjgESUmq:TR]]6Sy]P(",
     "`ig?glz(H#Rbb8WPVBS{eq#S","S|.XXZT%U_n]:Sbmt(beoBQ}","bxAennJcgw-^St%WYp6Yvq=k",
     "{rLQTtk-QSSe;H#RZv/Q{}3V","ikj,XXZT$Zhl(QotdGUV{q.z","SpBQSbZEYwn:[j[/oaj&WY_)",
     "Xth?flmNS}}?U^dNH#Rb]HS`","cTIXXZT%VQ{Q/ShStI|UuHQg","gs?Q^gjHQfRQ)hRlBqkv)Y]S",
     "3QtpBdko8{a{Ax{o=bXi4H#R","ad)Rvh}0QYdPJQ]]q7QRQT>X","XZT$Ugza6Qjn{6T|PyLQR{cH",
     "ZmR.mw:Q^Xe<wQ0][l*xwVAU","Wy0H#Sp|AQrSPKquV?Q_UwMS","RXUES`T_OSopa+SXpl6XXZT%",
     "o`f;cWk*Q`nlHfTPOQWVaNQP","xW=`Pr-QXwbCH#S^VFXXZT%R","YgP)Qdb]EQSkp-WghEoi}HUp",
     "{pLQm[U&lfa)Qk_Q.R}b_8RS","vyHSUbyBRk}l)QkxY:TURu9H","#Rt[/Si_Y*[]n8nVj5iz|JQe",
     "fJn{b*Sny_#QkSzAU`hp&U}u","f2RhkQ;oak2Rou|@YvcNXXZT","%VmXj6H#ReP#T^s3ew5iba,|",
     "vn*jyt<QSQU:VoKT[j@Ww`@T","_PDXXZT%W{PU)XVrn>Wtge*U","kqDX|U?H#Rh^#W]fbOQvQk:R",
     "bZwNQVs^#Ql|QA{]{=uXm:Sj","SfLXXZT%S^np(RajoJVf}|$R","Udj8Vbye;Qpzr1UbiZ$H#_el",
     "&Qhl,|q+TYli0TtlfFTZlW;T","rnvMze@QVU3br(y`4Wjdy:XX","ZT$Wi{m%XWZy8vw7t^%H#zzc",
     "@QmuR.Qhb]B`S`G_xz4^}i=`","fb1Ti]jKRrvpHRSu`/TdpWCR","weY'SiyeNRx`x)SjwfLXXZT%",
     "UmpU-H#W_PT^&Srbl%QbpR/s","Uy5QQbZ6sjh6QQe];Trkg/Qt","ae-TTYP$XXZT$ic`.ogTLini",
     "@orUBTXy^;UuvbD"]
  | 3, 2 => block 3 44
    ["&#Ul`rt[bwluSj^Vw>#-ewhy","R|[eUxrcwl:&/_ize{sclqPs","y|W;#0Unw}lSlcpWYbPz'#1d",
     "pn`|wWchhb[}o7#2abkX`uvk","i`tpxe6&3lb`sSVdj[pwYvs1","(#QQP}ksdVvvepi[{B(/feVQ",
     "UzyXYVUUjs=%0XTjZtpvRYef","^zC%1emW_{]StQXQgZlE(3Ze","Vdd|Stcs^g_TK/#QxXei{mxk",
     "ihSa]eF/,}vW^STf]du{hJ/-","^^R|v[tQotzzM//tly|TWV]X","kna*/0`pg[{glZ]qlaXp%/1{",
     "[rS]wYcQ`uU</3UP_m|ZUuyy","nY,3#Rok{WxpThijrnL3-{dd","P[yvxzirc@3/W[ybdz{iiRoz",
     "I30VyyWXe_Rg]pd.31_jouXS","mPh^fkL32ViurhPYiZ`q}qi+","33^fp`]QpwlpgSJA3aQ[Yzwb",
     "YPh^wh@E4WSrW_[RWnTjb(H#","hd4########V`WvLXXZT%XXZ","T%STm`5XP[`GTb_z;Tb_z;SU",
     "][HH#Ruz8########Qtoq=S}","X|4S}X|4XXZT%Txj{3jro4jr","o4QuZW.H#SSS4########SVd",
     "ZAStcs<Stcs<SWqg%WzQw%XX","ZT%XXZT%Wmgh;H#UhXQpuXer","|f}F%###############H#U_",
     "k$########T[&TTWi/TTWi/X","XZT$Wqps'Smrf4Smrf4edwOH","#_wk3#########TTTo#TTTnO",
     "##TTUR$TTUR##H#]SZL#####","###Tjyq>Z|U9Z|U9pPh$RqZk","8QxXr8QxXr8XXZT$H#Z}gvwP",
     "SRc|`Z)#######%########H","#Z}gvwPSRc|`Z)###%######","######H#Z}gvwPSRc|`Z)###",
     "###%#########H#Z}gvwPSRc","|`Z)##%#############H#Z}","gvwPSRc|`Z)####%########",
     "###H#Z}gvwPSRc|`Z)#####%","##########H#Z}gvwPSRc}s{","I#%##############H#e]}?#",
     "#######XXZT$QZ{fCQZ{fCRe","ynJgTh@SePQKSePQKS^an5H#","Qxju.#########TTUR#TTUR$",
     "##TTTo#TTTnO#"]
  | 3, 3 => block 3 98
    ["G#SmbUjU[X}ecpYW{=G.R{z`","Wt}Tewxscm$G/S^WPuSrv|{t","kwo<G0SiQwncakmy^Z}u=G1V",
     "{lQ[ntt{exsx/G2Xo`gQPwRc","j`|crBG3dfx`zrmw[ogZRbL&","#RyPZztVdocRQpPkN#%S|k}t",
     "Q`g[iayWYG&'hrmqYPvlfSt{","Rd<#(S`lQ_XY]Wlctxf;#)dc","UbmS{`Tkgjga=#*dete|yPPm",
     "Yc|lR;&+QYauQZ]rg{Src[y(","#,k]`sPtkaxX^}`}0#-X}evi","uaWgzbblR%#.kpcP_eT[u|Z]",
     "oUO&/`xtfr[Sspgg|PvM&0XX","bVjmrl}PQob|D&1QtooRtxyh","iYxYh8#2RsVWutml{RhcmRE&",
     "3gVcyoyrnb{kdhlK'#To{m`R","r^x^zU^P_3'*eVwwsRm^mlqb","r|L'+z^]Yj^Uykkgi[a,$.Sd",
     "Tu]`clwZzlXsG'/]SZa|dk`Q","kQRecC'0]tn{m`v[[Q|nXN$1","X}f]fSaSWwiXav-'2Qxwae_h",
     "ZtVcfmb9'3wTlRZpUbue_inb","-%#RmvR|kTh^kc]WSRE%*X{f","{hSSR|nX_wWD(+WU]UZlRe`}",
     "^Ybj$%.T_QrxwUSocuTsnG(/","UXb}`haiPT`lQV&%2_ip]}yb","[qvpt]mO%3Smli^xqZbtsWqk",
     "@/#QPchfn}mTVn|ilY)/$Xev","q[}xXlWuxO/%UvdWxkbUSd^m","9/&k[YZuTR`TVztp]-/'UX|r",
     "Qzhqvoah#/(ZrYizR[pQjkUI","/)amyQaU[VVfX]%/*knhVRSi","{]p__^R6/+SbbRjkxolb^h8/",
     ",[^lznT}`xXzS(/-[lPnYRz^","S^Xy7/.SvdUfZd|XrfsF//Qf","a{UVzaaqVVcT)/0f]xa^alt_",
     "}tpD/1USpQZv}fg[uzzn+/2`","i{ZulSvj[cQ*/3pX[[RrxUPU","zPzL3#Shj|xnaiqZdoQA3%^d",
     "jewaw]PeyU=3'e}sq|^rTQRQ","nK3(Ul_ZlTeVaR[ZG3)oTkkk","h[WvdcdM3*aoUuPchPS`mYD3",
     "+vYhaqgdhxkhx+3,Trl}`ZmT","cSrZN3-^SjXYvcQjksu,3.`w","rewX|k^bsYe13/V|wXhZPpSR",
     "r`#30[QYbXrmsl`|ik|831bs","dYwtuijviS|eG32Q{sgUwjks","QuZuw+33T]xSkruigjdZ24#S",
     "aib}Tn}Rhyc#4*ToaUkUr|X]","eVG4+iknojhe{YkUZ24.^lwa","tlnxpZqJ4/n^XqU`]U]w{040",
     "dasZ]k^cvr}A41aQvXy^gqlR","jH42Wzti|gs]un{k$43Y]qQt","vX|qytiCA3tuXjZT`{|qgyd]",
     "(A4SWV[upToldv^ghNE4ez}h","qPzqnUxdQT)H#a6R]|7RZ+R^","v8S|[CU}Y&QxV2xii/[iP5XX",
     "ZT$V|wy+WdtZMRdWRFT_pU8V","kScETa}|'Rlrd'H#bgBgil(f","ct%QQrsDQQrqKQQ^bNZgg?la",
     "U.cpg8Vkxv)RdSl(XXZT$QcS","oHV[x]2Rv_r2XShR+QnRs+H#","icK^xi*WanBQdcTM^[[9Tr[:",
     "dw[)R^yYASYhp2}||>V[jmIS","xFTUqR'S^QpMW[w[IS_cX/XX","ZT%H#QlcLe{lDQTTv6RdnhHQ",
     "^X_*Rk[YOXuiLQz]x8Tb_SJR","bbr0Rfjk&T_Wt*XXZT%Shbj;","bggCQixdOQZ[XIH#Qkj1Rain",
     "1S]TaMXXZT%Ru{x1S{SP9Qdz","rJVRtQNTzZb5TbQ}JTjq}Hzj","bGQTWp4S|fSKQsdSKS_qvESY",
     "e]HH#T]yMThrWL`jBQ]h>Qsy","ZDRkmn:XXZT%U`y{${mq,Tmr","FQuR`NQX_UOTlw=bjSDm}w8Q",
     "PS{7Q}bZ7H#S][;UPfrMWW]T","#Tshn0Th_t@XXZT%hgX(k`x8","Vl`0_owHaQTJjYz*[V_<lbi*",
     "zurLubl;apt9H#U`t5XXZT$v","`s)Rbpt&RhpuMSUy_HU_xs/j","h_5zrZ6cYp?iUeG^dfC_h_J[",
     "Qg5`ma,Qmk,mUT=H#Szk/QQn","X1XXZT$TgTPFVeqX2`UqIUSp","T:SjXTCRl_eDYWe&QX_cFf^z",
     "%^R{2oUU8SR`;nw_;mUr(H#S","VQ?Tx]c*XXZT%US{P'Vubi'T","kgbOTgZhDTfbh>TRRw/hmg7u",
     "Q^?YUZ<u``%shn9ajc<QpqY'","Qpsh/H#Sxa$QbivHab^@Rfnx","HWfPdDWdPc1QzQvAXXZT%U_i",
     "f'`sP$rd[4QTTb*QPsv@zwh(","Uoh-dszHQShTAH#R_q=azZGR","acV5UaidDTYwZ8Rzyr.fov-T",
     "cRS5WdcyOU}uPOWrb[CWbsQ;","XXZT%RxwZMVzqo2Tzg|JXPVp",",H#TnjFQWof8ivkBQ[S_9otq",
     "@Qc|s3Qg^e#Rs|XOSzk|5T[k","VFV^y['UZmf8T[nT6QxQ_FRq","^SGWS[rDXXZT$H#Ty}4[QXM]",
     "ipMpXf-QXqP,[uRETcZ#Q__q","9W_uCRYrW0TX_`:VVma+WUoR",";XXZT$WY|U<Ssrn/SsXp0H#S",
     "gtqq2vhT>Qv|SBWSQ`-Sjwb'","ShhUKaXn)XwyJSvbg1vyp8bb","o$Q_g{@RmRp/XXZT$WUo[>Sk",
     "bUGTYl`*H#XSvfmFRSml.kVW","3QV`q7QTXYD]Uv;Qqnf9Suhs","BWvftKXXZT%UUQmGi^/Qup]4",
     "Q`|[AQr`w+VczY0SYohB"]
  | 3, 5 => block 3 76
    ["G#Q`fSXbTgh]PWamnMG(S^iX","wXcrvw^W_q1G)axeliS[ePgm","|`e#G+YvUQWTckybxocVNG,Q",
     "^cfnrWk_^vxst2G-fciRf|UY","}Rocg;G/XX`iVcxqiTph^s'G","0WPoc[mgX|vel^g-G1Ue}bZq",
     "mWVizRsTAG3^zuiw^V]qhsdr","V9&#czZ}ngTnzts|qP=#(U[_","gyzllUZp]mX>#)tfasWXVhep",
     "yQ}U<#*tvzrxcegoQ{hoZ&#+","Q{tzbbiZ}P`}hnI&,Yhnk[u[","ttxj[u`:#-[foUs_srT]zVcS",
     "9#.]{xShzu`arZXxXF#/knVR","UPjqymW[wyJ#0VxtgcUcdujm","zPP;#1_wV[fSzVcWymuV,#2a",
     "]q|}p]Yw|{}|P:&3mrdehQ|u","|rxRl(%#blcSkv[aiugoW^4%","(_{vdfpUX_edUyS%%)sYoTyQ",
     "fhhgRigQ3%+bbxp}z^^g^nzS","hM(,Ul^n}zid^kbdx}?(-U^j","QSfSdQ|vn]V9%/y`sZTzgYnf",
     "WQ]&%0Ug]PxlTvPRqz`f2%1u","||fV}ebdzpRXtI%3tbdS[nnS","UQk^oQA2#]k^qRaWiV}52$ob",
     "enUwZ}Zt|:2%XPXbonUh|sg]","jy'2'{derTmgPUWu72(f{apw","{QnRy52)TiorbbPvV{yVcvD2",
     "+Xvu_ygnctl)2,QnXTRjQozW","#2-Q|eTZr^wUXL2/Sekxwg`w","mq*20Sq}mfyWtpe:21Re]T`a",
     "[}S]823Tz_[vToR]S93#l{oh","kWbrql33(QQmPQfiSVw_`#3)","QycaffllfhR:3*RgXYxXvTtp",
     "gSK3+auQ`ZYdTbb'3,S|h{V}","]vw{A3-TPeQdsmfaz'3.Uirb","hYtzzzN3/UnQVtb_fyq730TP",
     "ikbeVTr`B31agkbk]UatRF32","WTdtjf]]W{333XYzidXfufd5","D3jZdzkq_r`}{`ag-E4SloWs",
     "oo]|XaX3H#$XY9RT#RT#QZI{","]sHvdp.vdp.wSn0Webl4XXZT","$XXZT$WcyT8Wct_$VvUc/VvU",
     "c/WZd],H#:_l*dzJdzJVPIwz","{0T[yW@T[yW@WyS}ES]rx1TR","zU;TRzU;RY{xF`WS8Ttiu*Tt",
     "iu*XXZT$H#HX`*ZR9ZR9mm0W","wnZ&RcdS7RcdS7SP^m'_Qk0Q","hiu2Qhiu2R`QnBXXZT%QzWw-",
     "QzWw-Tlyl4H#K#ny,ny+##WZ","XX=WZXX>##|pt?|pt@##XXZT","%XXZT$#H#R=TSf6RqV7RqV7U",
     "]rLXXZT%Wab]0Wab]0Vfb]%Q","l}S*T}wk8T}wk6Vjjd<U[eW>","TflX,TflX.RaTWFH#Y3#WSQJ",
     "WSQI##TtPX$TtPWN$&XXZSOX","XZT%'#S[Vx(S[Vx%#H#]Mahp","/QcU2QcU2Zhr&S{||BQWcv@Q",
     "WcvFVQag'Wbcq8Qh`r9Qh`r3","XXZT%RxpsMQ]Y|*Q]Y|.Rruz","8H#v$XXZT$Tjrw>Tjrw>SwsP",
     "MUq|S0UZUh:UZUh:TfwaLTV[","g<SseW/SseW/S]Ww5UtYWNV_","RSGV_RSEV{m[KH#WV@XXZT$R",
     "_^_<R_^`5UmVdKQxRiMgV{@g","V|-R}ik8Qd}]1kbZ%kbZ=RpX","aGRu|V8fngEfng+Q{Rx$H#Vw",
     "9KXXZT$XXZS26'RuPu7RuPu.",")#RkdhIRkdhH%$Rtsr1Rtsr2","#H#Yt@ShXZ6U|UjKU|Uk2XXZ",
     "T$wsy(sX6sX8qPU0plW3S`R+","S`R)roU/o{c4Vla&Vla&x{w$","H#pP.T_jjER_qqEXXZT%VXbY",
     "MwXw,RwQpHSPen1QPlt@QZYX","-smo0USwoGSTPv-S{j[#U{cT","?Syr8RSrl)H#qTKTQvTGXXZT",
     "%kxy)SihT)QtawKUzsx&Rw`U","0Q^RxJQRWV+UXjV1Skiw#iwW","(QY^T#R{Tz*UwPS,QplS$H#k",
     "l)Qgpu7_]`JRjwRFQbco'WUS","u,UznaHXXZT%V}tnCRidx4Sq","x^CQf^k;RnrPHSR{V$Qxgp@T",
     "VScJR{m};H#cr>Wrim.Scn7Q","r`V'VSmSOVslwIQR`^FscgDW","RinEVlxT@QYTS8lnr'WY^dMU",
     "m{dDRXPqMa[z5XXZT%"]
  | 3, 7 => block 3 68
    ["G#bQokcU[Z]UXqnj-G(fjekn","gYYP]zflHG)gdotymPyUT^{^","tAG+ZsTRPcd{RpopPZ1G/_Uq",
     "hnzTPwz^VQ8G0Zkquzid^t[[","okZ?G1]ykWZYYhWPWRTs(G3S","do{smj]ta[pd]F&#QieVfzp^",
     "Xgk{kzx:#(Racj{QYv|ZpbY}","C&)QZUg]uvaS^xg}VM#*waS|","qjsVjVrXjo?&+_yqXngRuvje",
     "UWUM&-Us}dsxcw[}qSsb7&/S","{TUzixsw{s`ZYK&0Qje}W[lU","U{{cu@#1TPwr^_fn^hS|_g=&",
     "2RounXhhlcfVdY`)&3USVcXw","}PccTsssG%#QZ]qh]^bfy[sS","`s-%(VT|flc^Ql`W`jy%%)^e",
     "mbc]csuvkQp{B%+qYn`r[{Qp","cVyS=%/klTsdnppuit[f+%0T","Yht|nmX[n_}ZfC%1UYm|sxlw",
     "gQkdedA%3Tvu|c]Qalyn`TsC","/#Zf^n[tVvn^3/$|PjewYiih","_r&/%XSenUjQVbjd`Wb&/'R_",
     "jqmeowtqclJ/(]TlTbWs|rd7","/)To|autkphbWh{cD/+YXgrq","Sx{Pj*/,QdRp[vkfqa?/-Qam",
     "]sw^wpuD//Wl_ZU{ZmyxM/0U","zt^oU}kPoJ/1Qmxkexnxu[K/","3V|tl]enrPp/3#nggleyvxjY",
     "I3(SZQe`U}}`axhH3)`TdU`S","SnqY%3*[hW_vttRrvx_jjJ3+","^YjrruW^rkx03-SwfUUWeXkt",
     "73/Wu`nvkUdwgI30XSmiqcRp","ZjJ31XqUa]vXfzU632Stuue^","dbP[533iyripZidWf*A3jZd{",
     "Z_PxmXUTlZFE4m}Q|dkVsQyv","x`t/H#,if&Qb6Qb6WZ0S[^nA","Rwh};Rwh};R_i|FRybWGTT_s",
     "8TT_s8Stw_)XXZT$WgTu8WgT","u8WsxQ%H#G#bR$bR###VbqaM","VbqaN##Qtxs'Qtxs(##XXZT%",
     "XXZT$#H#Q%gsH^e4^e4cyDTp","mx2TgXQDTgXQDSxor+VX|r%T","vYb3TvYb3XXZT%S|xX@chTCc",
     "hTCiZ@H#QJ|SJjcLjcLam7U{","P_*VRl$VRl$VXxW<Rmqp>QYn","h@QYnh@dZEVhTcCsUY<sUY<X",
     "XZT%H#YBUqy>RXtORXtMQoP/","U`wt@e_W4e_X?Uye`2XXZT$R","covLRcou#WiraKRxhc/QXxP1",
     "QXxPIRfx_:H#Z+#Vl}>Vl}=#","?Uhb}LUhb}I>JXXZS9XXZT%I","3RhYT/RhYSO.H#XMWYQ2]wgL",
     "]wgLSwf9XXZT$W{Xk0W{Xk.W","yhW+TXna3Rft}ORfuP$VweZ>","WziqFSkz|LSkz|JSxSf&H#QR",
     "&XXZT$VTci.VTci.Qw_p<V`W","{3U]lw;U]lw9TsglLTnmU1St","w_OStw_KSXit#UvQxDVsTT$V",
     "sTT&WcurLH#[u5XXZT%Tebl@","TebjFd_l,QRwe)ZVr:ZVqGQu","{}BwTw4cSq.cSp=QxQz9Qigb",
     "DZbc/ZbcOQ^iT-H#XU7Q5XXZ","R2XXZT%%'RubX$RubX).'RlP","f+RlPf.,+RsvdORsvdJ*H#nT",
     "8ssTKRqk}7Rqk}'XXZT$QP`e","&hkq(hkpMQ|PR;xZm5lcXNlc","XHRQltBQzpW*cWU*cWU2QRaQ",
     "CH#eb?WdiP8bQX6QZxo0UumP","<Vfl`Ejyg$]{}6Vsiw)VPwtK","QQnQGWtj4WZ^bNUR{TMQ}jqI",
     "QUq[6XXZT%H#`kLyjg)XXZT$","WZox-Q|rE[gaEWiV{=Wxr|El","TbKmczCWzSg3WgvcCZWw$nXD",
     "W]Pb$XVyi/xZ|7H#iPCVv}P-","W[uk*Wsbf+XXZT$RnpQ3SShm","/SkTh4S}{U.{Yy'QaRfLQwmb",
     "$R]e|IS[SRFRvZeHR_njEQyu","|KH#d_4`VXMknX7QUsQ;Qb]P",":XXZT%WzqS(WblYMWVTY)S`i",
     "l1SlRm*TVWf2Tbog)UWun(Tz","^m-TbXt%TUos,"]
  | 3, 10 => block 3 40
    ["&#TPysd^PqRWdR[Pj3#,f`Qs","e[dh}`n`QcE#-a^ZcbYUYsQX","a|yD#.Rg[utsP_YeQbbVG&/g",
     "Tnhbg|mX`map]1#2[r^m[qZn","[u`nxnM&3gilz[^drvghjqh?","'#Qv`xYQwodoemmhV/$2]dfj",
     "dPk]v}ZWck3'3ecfgy^ypqvc","xqRN/#jjerrh[naWnnvh#/,R","P^x}zT]did^Ri//-fyQjY_qo",
     "{vUt,/.WijqvUWyPssw4//UW","zwczVZuW]SUY9/0owaoPprpt","srddb%/1Wnh|hQeXsxfW(/2X",
     "q_g|hvykrwl{n-/3V_VioVfT","wQ_w%4#Qi|bxsbxT_hqjC42b","pX[lkwhVzXe#43avpYishls}",
     "m^KA0_[pRV}Y`eQe[;A4Y]Q]","[{Wwvrwj*H#SnG########Us","y^?XXZT%Wi{P&R^gm8Wi{P&R",
     "^gm8Sx|aFRjidAH#Rp`*####","####XXZT%QVPW,TTV}FX^h#T","TV}FX^h#S`Vm9Syml7H#Qgy<",
     "##########XXZT$XXYk*XXZT","%XXYk)##H#UhXQpuXer|f}F%","###############H#SqVA###",
     "#######XXYk)XXZT$XXYk*XX","ZT%##H#UVYJ########Q0XXZ","T$SwZXHT_uv;SwZXHT_uv;Wp",
     "iW$fgt$H#W`{M########Uw}","z3QwRl'YUo?TPS`@YUo?TPS`","@S[Xm6XXZT$H#Z}gvwPSRc|`",
     "Z)#######%########H#Z}gv","wPSRc|`Z)###%###########","#H#Z}gvwPSRc|`Z)######%#",
     "########H#Z}gvwPSRc|`Z)#","####%##########H#Z}gvwPS","Rc|`Z)##%#############H#",
     "Z}gvwPSRc|`Z)####%######","#####H#Z}gvwPSRc}s{I#%##","############H#QUQkO#####",
     "###R[zYNTTUR#Qgt[NR`qR<Q","gt[NR`qR<SZYn1ZvwOH#Uwzf","b$########jmQ7ZYP4QhtkBU",
     "Vuq=QhtkBUVuq=VjqzHXXZT%"]
  | 3, 11 => block 3 53
    ["G#SYTURcjtbrit]]<G2|Vcvm","wkSyxgg`BG3R|nlZtj}fze]_","YB&#SsfXg_VxS`eny[|'#%Rj",
     "dq_apVykgdtyL&'Vfrvazmft","l|hih-#*ZzythxobmiZyenM&","+vTTsSVgZfhuWQZ)#,]hYoUZ",
     "}XZuPblu0#-^|k`cq`|Zmdwt","p-&.TXt{q]iv^d}q{mG&/aQ^","]nkddoijcz}>&2QQpxwnr]|u",
     "e]phF&3`TVo^vZcYswwU{4'#","TfnfYoRb[ayojSi1$2WTi{u]","QRoivm|uM'3_lXlh]ZZjfrRZ",
     "q)/#R]geU]k^eQRvr./%RTRf","`stz}avQK/&^dtoXgzzZnew-","/'VPqP^gVVPuki(/)V_lu}`g",
     "n]gkY1/*XbSifovZQbf|7/+U","oqp]vPtwR{TK/,RwUthcxVZn","vgK/-kcyrcsiZr]yZM/.Wyk{",
     "`nRZWVfht`)//dvlsSwVbRc]","hR}%/0UQ}]lqxTgoekgP+/1Q","syZf_aegqtjYL/2YVSebwk]h",
     "TciC/3QglvWR{ZRka|@4#W`}","SPehk`urqi])42Qubj^UfYZz","lZQd443Rr[cc[Ta_lpY1A0Ss",
     "d}vgweVnkj<A4UfSrYyhs`U^","W+H#nEQyq0Yyx/TvW+SyPJRe","ZMSxx(sf_NcPsAVnaQ-XXZT%",
     "VW_{HSkZP4VWaV(Sk]t?UVyf","EQRkU?H#qe0r[p/TZZc=_tqH","QY]k$sdd5QYWf>TPqd=RRpq>",
     "Thzt0RkPo8T|[oBRTpQ7T|fj","1RTUp5XXZT%SblP#H#Q[R+RZ","eUFT`qzEXXZT$pm{$WfezKot",
     "TFm]X5S|ew9tvdOSxPX=yp^@","T[njAy{Q/T^[g>RWmf1RZPx(","H#SfpIXXZT$T}}5QpXZN`U}=",
     "QQip3`gY;SZVpMQbynCQnPi'","^]|6kwRJV[yOky`+Wr`;]W|$","Rs`AH#Qvx8RngkGscf/XXZT%",
     "Qow[2XRXX,RuY{=RUVy-S{a|","C}luEktYMhV^5vrf-kkd4R{z",",dfs.W|`NH#RfYBYsV;QYm6d",
     "^sIXXZT$`gqEW}Tc:YtR6`co",">TmYAR}fFQwf4aU^=VquGeU_","'Qr|KQY]3H#Qmm6T|}n;Qfwn",
     "EUlvGRsq`%VjayERaqh3Uhuh","$XXZT$R{VW2RTe[1Q^`d.Q_o","VJQ[YQLQpTS0rUz6QZhY9H#Q",
     "m^>RcxvETe_p$VWkQ/VWm^Kc","zxAV[aaFXXZT%RpXTBQTf{Ke","_o.Q]^f=gnTAQZqX#V}z+rxj",
     "BVfs:H#QWt,QTjz$Wff|#X]v","=XVr{?Teck'XXZT$Vo_}1UlT","k1R__|8Qdy+QZvT/mXe.QZfU",
     ">ydU2UooT5SvZP>H#RU]CizR","HRwQq%TcqV&g|t#RldY+fts9","RiZ[,Vwlg&Rndf7R`[{LQV}t",
     "(XXZT%QWlo#Wwn]?R`aQFRQd","xHH#SVS9jQU8XXZT$[ah3RPq","d'Rff|&RRSq3TsWd1SyXd%Wr",
     "^GoZV4ovo/RjzX.o`r<SUSk-","U{PlOQgpb8H#Tnl6Uv#WQ|Fe","px=gXl4f[a6auu$Tgo0U|}>R",
     "vSCR`PBi_r#XWkh%iYu<XXZT","$U_kKTPo,H#T{c5Qi8l}/S^_","HSRSGSegLRyx+[o'[ZDRqAQW",
     "lFXXZT$h|U%XVnpOiei)d_'Y","{2H#T^e+pqkMSmScMo]zO_|}","OptZD`]b$gbvEgTn'SV|fAXX",
     "ZT$T|yZLQUd3UQwe7U_})Tks","X1RV[pGH#Vie?oYjFSRo}*Qz","^nMRWzk0QzVwORWwi%{{o=Rm",
     "qX&SvQZ)S[x{JR]US,Q]nx<R","]mp+QYgp$Qq{Y9XXZT%H#[r^","nx:yY]BlVn2RgxBViQFRfz9V",
     "h|EQ|ok2Qc]QEXXZT%S}u^6[","ktNQTnxK[lT,QTnh-SbW^NWa","U}-"]
  | 3, 12 => block 3 51
    ["G#RbU^[^Pqf}{XWylLG1SPiw","_T]{Yjvbto@G3f^effbZya|n","kTuM&#UmwrnZThernU]dUF&)",
     "cvqlVua_h]sr{s3&+Q}mVnSu","ufcQe_mk<#-QVX^e|QkslyPP","dP5#/Yr{yzxiXQl{Pox,&1`y",
     "ui]}ihcQS|PfK&3QXzse`T_j","elbUyo*'#czRpxjW]T^tlWg$","')[ex|wQ^QkTVSpa/'+qpgcQ",
     "zuYiqigyc1'1c`v}kknn}^xt","zxL'3_eTVZswqtTYmk^N2#dv","yQwjuT]trSL2%R`RcR^sg|WZ",
     "Riz82'YWhiPq}kmUl}>2)QnX","aP`}s`khuu{&2+QxTwu[RnXq","o}E2-Yvx`pnpUUV]|U02/R|X",
     "]Y^S}XbTw&21Qhefwer`TUZb","023Uwey}tuucruch[60#oxsa","[Zt_qk(0)RPWe^__eo_a=0+Q",
     "QSedl]jhSW*0,TPvt_QpwseM","0-TYQzrid__a$0.Znj|}zrZn","vF0/T`XvQ{g{x|J01RUipj{W",
     "xhXb403jbtjuqiuq^LD0w[P`","g^g{ickxk|4D4Ryouiqcr^qd","fGH#$QjKQh)^1Rh*SSC`Xh3R",
     "z*llsKXXZT%VTl].SxcT#UnV","j4VTktFQXTy&UnV`&R^|iAH#","YK^b*QzTE[tKefNRSoDWf|T2",
     "qnNWiZV'Rl^u+Ra^S$j[P+fv","k4Ra_{$USV^Of{{;XXZT%H#X","AQXY,QkT)kz#Rpd0Qgw9Rw}y",
     "ARyUER{QQ:VpgX9Sb^Y?XXZT","$U{T^ISb[yBXRrSFU{Wz.T|b","q<H#TnEiRV3SrQz9Qrir0QXf",
     "s)SuXYCVd}PMQvdW3Qlus:W{","Wx)XXZT%Sdon0UQdT5XWtU6T","ao}>U_d_BXR]j6H#Q[yKV^^3",
     "Qc|dOdyX5XXZT%RefS$|n_@T","tav=T]Wu;V_EY^P9QkaXE}kl",")vTuDSeei8|`Z-ggc&H#QZs6",
     "_nbMSW]`Fh^W8Tghe:SRrpM_","v|1XXZT$QRzu?_gU1QkscKo|","^CS}mb&Qsx|.yvi'SsPP8ZRd",
     "8H#QanDkxV:XXZT%QP^Y#Sa_","zLWZZS0Zz[6TRZ^8YTd4Xkn.","R{oc*[f{LQWwk-Rljc5VYsDy",
     "k{6_^+H#QxlFSmZR7Socn%XX","ZT$QkR}<TeTt0RpnbEU}r;b^","cMQ{Rq&QRgh&RZlQBUkaJQVe",
     "|DQYjQ0{j`?}{}EH#TVW8XXZ","T$f`{BRyln5Rl]FQ_hsDWc|%","bgS%lor/ltx6Vn}0hbm2kR[A",
     "hU|,old,kiT<RP`GH#Q|j/Qm","[d0WXpU>XXZT%Skwt'Wbl}$}","fo6SXqPFQmWY@R_igORXgb;R",
     "zw6iZ^JQsz{(QbgSKQ[ti,RV","fV+H#QsX6QsbCTYgQ<WigIU_","UZ.TQuS%[oU)Tjwi8fXq'vU(",
     "WjSz@asW-XXZT$XU`c1nzk7W","tls<S}x,H#Qto'dTm.Sz[m5l","gsITY{Y1Sf}`?SWwYAT|vt>X",
     "XZT%ScwV/Tg{{HVQzt*SxQl5","SmQvKWecx:ToR[0Tovs:H#Sx","X&RZz7om]IQz_{DQuxXKm]i/",
     "XXZT%QqbkOVzyuFR]Xc:Qx}w",";Rn[pIzz[#Qth{$S_ip?QPqg","MRtvnDH#RnaEQpwu5QpTbKRp",
     "]k?RVrkNQjkn+Rmej.R_Sb;R","Q|l:Uz{f<RVlj3Quye0U^dz$","R^S|&XXZT$UWra#V{Ye1H#Qp",
     "^fd8RcUfJQlTU$RfXR'^tgMQ","lYo8Ssk}@^er=RmWv,TYmS4X","f6XXZT%|WSNuoEQdU},{lpKT",
     "Tlh*H#QVlkREXx:R_ZV*XW.S","`Q`?R_Pb@]m2S`Ty0WwN^jMX","XZT$kpGWWWpEXXYV.Sy#WW]t",
     "1^b)"]
  | 3, 13 => block 3 85
    ["G#T`cfr{Tp|}{UbQn%G*VQga","wWYUtonnpf/G+cUtYT^XgYYX","kb`0G0ZghRpfZltj]jjqFG1R",
     "Zp[jdp`jTW}eq*G2XW}Yhh}r","mS^ZzX@G3Y{XZpRYom`WYuq.","&#RRqprUngom`ru`_@&)cUwv",
     "wvlXQgaivwM#*ZVxPdV^Rlgo","l{q$&+QirmYe`lWvtdcgnK#,","^^xaP|yZpS[je|L#-tdshwY^",
     "ZrSWelr7&.TjWmZvxegv{eeh","=&/aeRp_kilfwYWcZH#0e]bR","tckcPt^_mV+&1[mZs}lul_Uj",
     "QWg0#2SXyq[VQyeo_gb^6&3u","YXezyT[YjPYm`H$#SPdz{|zW","n`{hjps4'+c|yimSXphmSmd`",
     "$$0WqfP{njuPyQWsQD'1Yvce","eWet`nuo[`)$2cgryZyS[|oi","vdV;'3`heoTm[c|_RvUS*(#R",
     "kv{jfs_ia]`}lUO(*^eporo`","kwkv}j_%(+Qb_zg|^vgjs|dU","[H%0ZfeibUyY_|rZv|1(1WUc",
     "}}dfnkmhVuoG%2]nhvy[[jzf","u}xk,(3s}rUThm_vQ|pYiA2#","UoZsYfoxpRk}:2%XV^gTcn`t",
     "rhxRs>2&SQXmbidYt}R`V@2'","SbPvgv]bTTtnTF2)Y_cPdu^w","{tuf_p12*QRi}Zhsm^Rka82+",
     "TiTejiVYY]tiY|+2,Q[asfUg","SVq]t=2-scybUoTRvkY92.jS","np[xR^_[j82/|^S_x`bs}}p.",
     "20qqarkuX|toe821smUao}V{","wUeC22SrigZYYvwr|d`Y+23S","rjdtkq|l{j_Rz$0#QWgY}Wdk",
     "npT00(fmmuadwPtTwhXE0)Rq","godgccq_WC0*Qkw}o`oYiin5","0+QavWumQgsW[;0,VgbVd^Pa",
     "ao&0-Wkg}k^naSh:0.cZ}k^_","bS{p)0/WaV|bt{wvo<00Wjto","^cxwtbJ01QsaXYr{[RV`>02Y",
     "qufQYkc|p=03kVX`w]wu{c(4","#qWm{q^RwPR'4*cPTpf}T_nj","E4+ScTPy}rPmz]$40TlqeYeY",
     "xzg<41Y[]]bllQYoL42Yz}YT","ZoWwyO43ipfu|jT}ruJD0npv","XnjzaqVqifgJD4QQtqmzy}|P",
     "}{,B4StQq_fUuvRR`LH#*]1[","e'WfMSWEQfp]KVaY(R`ieHzR","V-UomvDVksR3V[^P1VPhm#Ww",
     "`pBVaW^>XXZT$WbVm)H#NbXN","`y:__N[XKXXZT$Q_gY)U|WZ*","tpt:z|y1SsoiGQ}nQ-Shfv'V",
     "e_xHRQaj?TdPbDTvr[OH#QGQ","mwC{vMhd6QUw*RrQQDsvl<Ve","fgLXXZT$Rrmx=Rh`P8oj{=R[",
     "|v4Tct}'SxW^1UVZx,VmUQ9H","#S%[_*ub*Qri)|g,SvjP-XVk","b&d[Z<T]|XCRWy^OQ^e^GTpW",
     "|#]UxFp}s7XXZT$SlXw7R|r[","DH#VLWxs8Tl[2SRk.TWa0Th`","k<VnTw-Uyx}EUTPb+Venj#VZ",
     "}`NW|e|'XXZT$SvrkIpdz5m{","V?Qmtt(H#hNm][,bRw%_jZNc","ck&Sutn4TQgr*Sy]h+TStV8X",
     "XZT$Vcy|LWtu`7VbQ^.Q{ym8","R}|^6Rez`ESR{fNH#QrFXXZT","%SzRkCSd]tJSbQsBU[nu1TqU",
     "P/Tcdf(S|P}&Sa_WHSWTyJRp","rg&RmY|4URxw7UuxULUv]|<V","cyW$H#YQ5XXZT%V^Yq$S]sn8",
     "QT_}-Rx`ZLSW[fMQ|sZMbZbI","RQaQ*S_Qs7RnmfId{i.SurZ*","RTfoDQP`c-nSq>H#ayFSQq[(",
     "TT_w?`nWOXXZT$fdk@Qhv{3U","d^7Sfmt(a^qIQrnhFVQV'SUV","h:QYnmOR]zjNx{VMRogXGH#b",
     "W%YUU@U[m]OXXZT$Rfws6Yoe","=Qiw}ISWfY;QWYbNdo^@QZ^V",":RwUx%z^q>ahz2Qmj]@SPkWG",
     "QZab,H#_V.Vmy}-Wxf]5XXZT","$W|Rs+Ujr|3UP`]:UP[vIUfQ","YIT]TZ5V^jV6VXi|MT[`o)TU",
     "vT9VdRlNVeWg'TQPt9H#Qvm:","UavQAQqsYGfroIWk`R/WjlpJ","fQhMQqRR%UbiZ)Tszv@R_n`+",
     "QSmv&XXZT%V|qiKUwm(QUVy&","U}db&H#RWt1Ru|y&QZyZ-U_]","mFQ[cb<TU`|)XXZT$QmR[*Uo",
     "ze:Se`Z;lhy8U{m{8QxsqOSf","}lGWiwrB}oyFURjU+H#Ruv#R","sPg(Sr{3VrcQ(SymkOTXvj>Q",
     "aSVBXXZT$U`eo,Qae}<TYZc8","RlzhKYvxJSaSFRsc`*TRrl*Q","Y}X4H#R{h.VTcbGXXZT$R[Rj",
     "&T_xQBR[|SMT`spLQkbsIgcr","%RYpd)T^hR&QmndFeWS(Qlry","4fRq;UfTs+Sb^[/"]
  | 3, 14 => block 3 62
    ["G#STnRw]awv}qrTRQ;G2Xqny","gpqyQsh[^cEG3zhkzwcciT_g","^Tq@&#YZwhdnrPfmTr[gt(&)",
     "cQS`|jUplyTQ[Q:&+lVxef_W","fisxPji2#-`qYxdzjxYu}uRk","K&/llY{Wv^rhPRdTx%&1e^}|",
     "lcf`[wYq{QE#2^fWcvv]`rvc","gRqK&3_plUf_z`ZmjdXqA'#S","li`pymr^svqx{SB$+]Z^rXTn",
     "d^ugUWi<$2[oukavQQwbXuc^","#$3ZXh{roec]y[ZhnB(#Qvmq","ySjycRiRuSo*(+QpSp`]gYuj",
     "fwknD(3qSgsVyhvicoZ`X=/#","bm^]g}ysqnY//%dayYfax|cQ","WlqTG/'XtRYxQh^XdkoJ/)ns",
     "Sv]|glzZjczc?/+_Wemwejdr","vb5/-QkblRuxQjdgL/.Q[`QW","w}rmPv4//Xhwsy^omePqray4",
     "/1XdoqnpvhrWb)/2cXZd{shY","`gq3/3Y_zgyr|wewRC0#jQPh","zql{R`O0)t[bTdlncSh=0+Qy",
     "srizTVu}fG0-RserfUxid[G0","/UzSwPZYvoy&00SiuW|pmUu]",">01eXdjPW_uf^$02SeooP_SS",
     "sxK03QVxSt|QoZVZ34#S}x}a","pU[[P`$4*Xx^XtdPxzkYm&4+","TTm{wstqj`V,42RPgQhg[Tgi",
     "uD43Qc^Yznflva[$A0weysVR","Xgj`lyTj1A4TacxbVmkyXcCB","4Qim[YcrTS[oqX{s+H#$V-l;",
     "QULQx8Qn'rQWORh'^ksKW]qb",":XXZT$Vr_ROSoeo+VW[t=RgQ","R1VrRY>QXWTLH#RH_Y4QbqGR",
     "nCXW$W'R[j{){|0R[QP0XXZT","%UWWyGVbjr=TtbzNVu`nJRyY","}0Vgmv$Qmkq/H#ZMav?Qkd3b",
     "UK_tDy}ORgT[)QrfDRizh3T{","QzAS}ZiMVnYvHTdd`'SlT[/X","XZT%To|fNRXha.H#d$Rz/`j<",
     "Vb=X]FwQ=Vb[o;QRjNV]wWGR","S{i*Q_ht3RflZ9QdgZ.QQ[fD","Tar`2QmzT:XXZT%H#R{(WafH",
     "ZVo9QiVKWRk#wj,VvXR4Wbd,","Vxvp%XXZT$SrhV'Wwbn$T}Rw","3b}[DV^Y|4Qn_e=V}te'H#vn",
     "%b}S7XXZT%Qgjo1aTq;sbw8U","eiq#UiTU5TjcfBXfvNSdcUOR","^rs$SvgoIUuafKRtpu5QkZS2",
     "SihV#H#QdfLhocEWP_x9oSw2","Rxdb%S|o],Qjkw1XXZT$S^mt",">g^aJUY_tIQbkd6Qrsd'SbPb",
     "@RWqx8Rw[R>jvy$H#Rxm.fqW","1{ae&rns4XXZT$RuQXMQtpyL","TUckHRdf{EQd[kHlR`LjdyCS",
     "TjW8a[X$Qeb{$SPVfL{zVEH#","WueGXXZT%QQ]}*Q{UZ/duv6T","dR,[lh'Qcgo%RsbCc_|%UssG",
     "ZQk/i{tBYvV'i]jNQPyDqawO","H#TTW<RXQl=QavvATqwf7T}c","YBXXZT$yeY<Sui[EU|e;nxT1",
     "QxbfNZdb<RVhZ9R^p]IXli1}","uX7}zkMH#Wjp0Qupm;QhS^GX","XZT$y^]MSwyyLVkm5QWbp(XP",
     ":Xvi8`eCW{n8]eu/]]b,TVg=","evQ4S[g,H#R_gJS_TQ.XXZT$","SsxjIV]de#VykS%Wa{b&W}jf",
     "CVuaxOSWpsOmeV/Rukd;Q{TY","+Qefo-U^qe)QYpSCUvoZ1H#S","z|=c[UCV[{q>tSy@Svf^=VQZ",
     "bBppY>TrW[Az^s(Q^]R=Wbal","2nty&Vh[|FUlSZ3iZlNXXZT$","QUqT6H#UQs3pm[9`Th1QXVk&",
     "RvZs)`Yb<WQq0QZnhAXUR|8U","em{>RRPb(RUbb?V{V[KSZhTM","[ZTGShsiJXXZT$H#Urc>ozx:",
     "{R{ClRT:wtU8Xme5XXZT%QPS","ARxTS3Qog]+R{g[HVrqU@RxZ","m7SgsUGXTan&QVxhIRuUy<H#",
     "YhwP]<Q{UbLWVXV(xos3UgVn","4SWfq1RQky-TjUk-RUgk9TXo","T>UzzuN|V_,V}sz)XXZT$QRj",
     "PMW`W_*QgRR2"]
  | 3, 15 => block 3 63
    ["G#UbVyrRlyZz_`pq]MG2XcXy","QpPoYbwz]Y=G3VvQmivemno_","|Xx2&#UqhRPnsmaff_dc|&&)",
     "k|[iUvobgaz^ob;&+Q]XyfVn","mVTulgRo7#-ekQo[PVPs`TZP","p?&/T]egTjR`uYrl`jN#0W[Y",
     "}]wYPQ_lpg.&1U{erjkYfsfh","Sqo7&2[kRaqdPmocZqSx1&3V","w}eSSWr|YYZyx;'#ZnsSos^[",
     "[abotzI$2ToqV|V}tZUWxUV?","'3RggsatvjSeu{PX-(#VYQbs","m`YqiPkrsc1%2[QWqhkehdcc",
     "wU|#(3dTZfftyisqv]oq</#T","]VW}zxfW^v`f(/%XYYQqwoli","lTsnRA/&TiThY}ijghZb6/'T",
     "`kpgR^u{Qd|5/)Y[P[YgsUY_","ov|]5/*T_`|tfip_]if)/+T_","hhVYsjcisvRm2/,Vq[oV_opS",
     "iWcf2/-V_lU[RXaS_olf;/.f","^s}mUTlvgmj3//UsveeZxZPR","Xt#/0YpnViv{V^VbP`L/1Q]y",
     "azskrzyUkD/2SvQQhaYQ|qzY","ll9/3Slbu`Tzru`_}Pk80#}x","c}wjkQ`b00)QVcsi|VPXz`70",
     "+SdgpW^^[Su`:0-T{Ro]yeVh","g20/[gUedrhfbW-00Xf[v}Zx","zUT#01gQfUySdZ}Y-02Viyhi",
     "{]vZw#03QYpYWaPmYnT<4#Qn","]Yg{^_fYqK42eUgwb^oxQV04","3Q{tRla[ygSRJA0ngh|Uhr]W",
     "daby}>A4Q}lvtUfcosVV#B4Q","^otWlopWT|kQa`-H#,Vg=^U+","]kFYvBXaiEUf`AQ^ec0QSls8",
     "XXZT$VkjfIWUPr>WexQCWRrR","AWcfa&Vuxf:VPPhNH#Q,QX@e","_0afJ_d,VrhS(mR[BXXZT$oX",
     "k)RPsmFQgSu9nrq+Qw{T9Uix","k4R{Sh0Vlld*wRP3H#QEsYDQ","__.Q[yAam-UxYd8XXZT%Rhc_",
     "'QhX?nvT-QcT^6RcwTJQz`q@","Tm{p,Warg:T^ld&RX`RMH#T1","RgX/r_NnpOqk/QdX_HSl^x:S",
     "^]h7XQtzFSXrSOUzy4Q[UzC`","hm>Sd|R4Rlpr&vhX%XXZT$H#","n,[pQ%hcp-d^sDWoZ.RQrZ*T",
     "clVBTVko0Q{lt@TqUPNWTWpI","XXZT%SkgR;QbhU:S[sV#Rcqu","<Qxdm4H#wBgYU?WxRIgmw>YS",
     "W=Tac`BRhXP:QXto$UdTl1Vf","aw/Sbs`)ThW}MXXZT%RzklCR","Sf}3Q_{n(RQb{,H#QR1XXZT%",
     "VfQS(Whlq@ReSh5VjgdBUs]S","BU|Zx;Ul`tNTdsq5SrTW/SxS","_GShqeHVsng(Wsq^1WcasDXT",
     "je0H#[t'XXZT$TbP{JTj^Y&V","r_IRtmlIQgYTJQiyl2_Y[BRc","QZ<Qdcv;Qcy`L^xfNSTRu4QT",
     "uQHQZRi/Upv0H#ZQKem^0XUR","[3XXZT$Qta=XPT7Sgui7RfXp","Gdhc?]mY$RqUz(QsZy2]vp#d",
     "Pe4SXma9Rn`YFjle?H#mt*Ro","[m>QiR^)RU^x6XXZT$WRy7hs","[*swg4Seyv?fofGXjW6Z}}<S",
     "n[dGvUz9QZPk-QddW$RqmXGH","#pkIUkqi&Wi`sFTrPSJXXZT%","VWS^JUf`}GVefROTpji1W^mP",
     "5TcgPFUQs_DVRwV'WkuP<TP|","|8UPYXDVXbl/H#Rbt@Wm^W5R","kda3TVlR-yZa=Rdee%RlcVJQ",
     "RZw2VTS[OUiV`&g]q0RReRJR","}ba4`^lGTpi},SVbo;XXZT%H","#RQbHU]Vl.UPQX2TR[p*StWb",
     "HXXZT$WzTpOV|`S7VpZq/vq]",".QTvn(RRl]<R_pm<RSaY,QuZ","v.wfX?kav;H#R[w8imdEQxi]",
     "JVw_[IXXZT$TcwX5SS{a%Qxv","oKSYri9Q_aqNiT*T}_VDV_ZP","(V]wa#T{{h@vh4Q`raOH#Q|X",
     "LQUkw1XXZT%SgufLSiuj=Rdy","wMTlq_>WS_X<pUHiff+WlTnL","TSzwHR|pXMSQQ[*TQk{6Wndj",
     "Fkuh'"]
  | 3, 26 => block 3 22
    ["##VpqS_vfyZzXdz`zH#3uR^y","chk_vff}my0/#W{ixub|gfoh","3//Tcn]VcSgdQ_M/3ei|S|sy",
     "teoTe{Q@A0pWvqfpw[pTRSoV","7H#2########Te^a0XXZT%XX","ZT%S`Yu@XXZT%S`Yu@S`Yu@[",
     "x+H#Ri<########XXZT%Rkou","HRkouHRq`eLRkouHRq`eLRq`","eLuuVGH#QdG#########T|Xz",
     "8SZQW1XXZT%XXZSHSZQW5T|X","z>#H#QZD#########WTiy<XX","ZSGQSoX1QSoX/XXZT$WTiyD#",
     "H#QvqojlRuz_jQ0%########","#######H#Qn]1#########T_","hlGSwpf.XXZSHXXZT$Swpf)T",
     "_hlB#H#Q]v)#########Wxkx","JXXZT$^mY*^mY+XXZSHWxkxA","#H#U^nM########nmdMUz^#U",
     "z^#Qit1Uz^#Qit1Qit1XXZT$","H#SnvlloQPu_eS4#######%#","#######H#SnvlloQPu_eS4##",
     "##%###########H#SnvlloQP","u_eS4#####%##########H#S","nvlloQPu_eS4######%#####",
     "####H#SnvlloQPu_eS4###%#","###########H#SnvlloQPu_e","S4##%#############H#Snvl",
     "loQPu`WdD#%#############","#H#SXm,########XXZT$QaTZ","KQaTZKV|dd.QaTZKV|dd.V|d",
     "d.gqp5"]
  | 3, 27 => block 3 38
    ["G#UVXYTSyqbXhx[ax;G2SSVi","{rWt`pfjsm<G3`bnSr]vy[lT","rvpF##VuVvZhiocxpoaT`F#+",
     "fyimuYyW|e^lbW'#2Woyxnsh","n{gq_VR>#3oq]baZRt|yW[T_",".$#VUQe[ecsbauVsdd%'2Y}m",
     "_icVfYj}sjc<$3t}dlgxfhmn","fb^^L/#[esiPlcpUhnI/'Rzq","cTvUPjrRz;/+QU_kksZdZUkp",
     "$/.QbeP|_Sl[aw5//S`n{rTl","k^Ta#/2Sa^jpz{cb`SO/3QgY","vVU|ghfQiA1#TwindYd[`[PD",
     "12Qhl[|X^[RYQj^H13lPrUlj","uVdztlh3A0`tVg]hkSixg4A1","QiUtporouuSZhWZAH#(b,d$S",
     "j5Sx)Sn'T]-yYy:UX6TX[T0X","XZT%Wbsb>Sh[l-WbsfBSh[g0","Rhc{*RaMH#{8RrfNQS}7QSpG",
     "v|OQUV8plOXPx#QxP(XXZT$R","[PT%U]wV@tjj'U]ut9thv7Wx","eY-Sev.H#SX/Umf/zrOg]ULd",
     "n_+g`t1g[Q)Rc^RGQtYY3VRt","_+XXZT%d_XGVcbyMckZ0Vd[l","ATqrV<bTy2H#Q_{,xmGQXnNX",
     "XZT$Q_g^#VsZiAQuqh0bhXEf","UdLW{S/WVS+T_[QIRTq{FTbp","_>QsrQJ[eW(SQn0H#tgJbbU=",
     "ncv2Ss|i0VwwZHVU|g&XXZT$","V_Sm&W`fq:QyqxESVvmIQnVV",",Qh^j&sYz,QfZ|-TbaY(QRgZ",
     ":H#Qba9aZWFdmOVYif5WkSRN","XXZT%T[eSNcen/QSXS'QrYaM","QTUw'smhGRRfd1{[w?QXvlFQ",
     "ov&Tk=H#TbqCXXZT%RS|gI_s","Z.UU]#pPyAzarFQU|?qq}6_o","Y+upAvoHneGQs_%_[yF[X^CQ",
     "`S>H#Thd)RTsV6XXZT%RSQBW","nZ*Tse8_y^7YV]+ci`,YfHX{","f#Sw[Cqt)Sjb6Qkw2YnQ8T`S",
     "@H#Rhq)QWVtIeVaHS^vx-VYs","_.QYqU1XXZT$pPr4QqmyAfyz","2TlP,cWk>RUwv6ihi#Rp^i=`",
     "pV3VcrFH#S}X8yYg#XxhCQvU","i'RXicDQdfkEqdS0xtVMXXZT","$xpqAQX}qNUrQ;QZUPFQUWCQ",
     "sSP8QRet$Rsyb,H#QpW/QY|v","NQWimFUTua;Uh]`?TvZb&TRg","VHXXZT$QWak(Sqcm)SevU)Q[",
     "_T-RlrfLQ_e]6Q}][5Vanc<T","ufy9H#RbdMq}1drNRm`QJQc]","eIRieY6Q]Zx3Ryl&Qwv6Y`W(",
     "Y{_3W`q`IXXZT$Wnrg0Wpm`6","TrY#[|S1H#Rk[5erSLUgb)Qz","kW9QTxtBQps`1QdovDRj^w4}",
     "aP5Uitc8Tr|b(Suxs,UxmeES","]UW-V`dz&Qj}WMXXZT%H#SSy","NU}f.^{v8`o[?nTR9_lT@p]f",
     "BU^tl-QiSc)Ra}S%Uwom+Rlo","VFjXQ6RjXz3kyf%WhWc2XXZT","%H#TvQ,jo^%Vrq'mmnHvwa'l",
     "rlBysc&XXZT$RlnP'URxwGQf","mYKQbfRNR[en&Q`|WKR[t}4R","eSw?VT^f=H#R}ShxBERBUiRp",
     "AT}]i,Uhpg?T}]X=RbIY*[Fj","=Wm{e0XXYs1WmzzOXXZT%^.Q","PH"]
  | 3, 29 => block 3 44
    ["G#grZ`bSYdejwaytEG0Tb{mm","{U[thQzpTBG1Tpeabjzujrtg","zq=G3_hRYuQboaayq[x-&#lj",
     "`iTx[UgTgY_o@&0hkenX^{V^","^]tg=&1eVRkYfi]nwbxlV/&2","Sfp`kx}ta`dqUY%&3Svwx}Si",
     "Vd_nhTdI(#R[fnYik^[RslQi","jD(0mQ|[mZ^u}noXk((1[|v|","QTS{]zdPagA(3T}hktQgVegX",
     "Z|hD2#YhS[|smcgS=2'cqySt","Tqo^fp,2+Zc||ZQj[pdH2,Qn","nab^o{Zx52-Q^vWbqqjskG2/",
     "QnqxqSf[ZS*20Qgjshm{uyX@","21RnRmRQ^vlrE23cpe_p]qhi","kD0#QVeSZ}^m]fm900VwpkR|",
     "VPWz301icjvYqPdVXA02_`z]","rfkRT_E03Qao`qTwZoyP/D0S","mxW^ZRuR}ss;B1WvenYi|ZSX",
     "qMH#)[p@UP.UP.c|;Y^W&`ke","(`ke(zXW$XPPd@XXZT$XXZT$","XQndJW^[q#Vlo[IVlo[IVUrv",
     "GH#:TU2QTr?QTr?hjFWhyx5U","[}g-U[}g-S`jlDTSU{CVd[{B","Vd[{BTtZwFXXZT%W[QW&W[QW",
     "&TYjP/H#R?RVx;rjFrjFQwvL","Wavh*Quev$Quev$Sgni*Rghz",")}{r3}{r3Q]ie$ShrP5Q{bw>",
     "Q{bw>XXZT%H#R0#US%US$##W","VXv<WVXv=##QRV_7QRV_8##X","XZT%XXZT$#H#YCagSKWYQ'WY",
     "Q'aln7Vo]`9VqqU.VqqU.VRo","S#ViqjFSlZp2SlZp4XXZT$Wk","Pr@Rrtx:Rrtx:TkkxFH#QQ/#",
     "hvl1hvl0##TnUg8TnUg;$$XX","ZT%XXZSO%$SP[}2SP[}3#H#Q","f/uq[HfPU@fPU@a}x%Q|eRGS",
     "`ah*S`ah&XXZT$Wfyn+QYvn+","QYvn/UWY|+nYg0yta2yta0Qw","|X.H#Qu3XXZT$Surg(Surg*S",
     "[wn'USyaCTeUw4TeUw4Tea]I","SYq|6Rlt^0Rlt^0RZkf0UWgk",",U{po(U{po*ViQ`8H#[T2XXZ",
     "T%Rg`e5Rg`e-UxpZAQy{QHhT","qNhTqFSmSi%vYQ;sdq,sdq(R","mRiGR}t|*nTtHnTu#Q{[V1H#",
     "[`$*XXZSIXXZT%'$SPiQ7SPi","Q:$#R[axIR[axF##Rz_X$Rz_","X##H#acBSc`X>VQSY6VQSY0X",
     "XZT$y_yJRX`2RX`0cT{?uy_@","VixBVixBwpsDm|q3]ge=]ge;","|ocNH#hd>Wpr{?Tnh_.Tpix2",
     "Qn_R8[om9RtjR1Rrhg/UtsX-","U_^R2R]Ra0R_Sz2rVsFRUt]1","UXP|+UU}c)XXZT%H#lyCSy}W",
     ",Q_laM]{p$UhiSJXXZT$R{mf","7S}^W'Q[^f1R``]<Ry[_$Qwk","m8WTXZ4VlkUNQa}h8RcnY(Ru",
     "{c?H#ao:qqh0Wp}QJWXQ_FXs","t9QX|k/XXZT%Vpt[K]fZFXi[","6WWts8WqYkJq|SJnt_#WnQuF",
     "WZ|i,[qQ6H#ft$Ta]l;Uyp]:","VhsdLXSXS,Tf_h8VPrYHVmub","/XXZT$Qz{VGbheGZip?Qs|bE",
     "QuyY?]fh1`kn(QyP`<"]
  | 3, 31 => block 3 37
    ["G#TPvku_UyX^XbZPt:G3QzhP","xxejwis^|{,##SdvhYTeQPj[","PZd`K&1f|dvnj}jpk_cjt/#3",
     "VdnPXPaWRXf^{h)%#TWcYmjc","j|xl`oke5%3VaZQnSgPgotxu","d//#cd_[U`_aWy0/'WYp`Qlw",
     "vkq{fA/+izTj]oqiS}^dhA/,","VqX^Vl^gTW5/-Qtvslcfes^+","//VqvqXv]{S['/0SSvdgo_Yf",
     "eE/1Tk`^dZ^VopD/3WenuUg]","uYQxtH0#UQnj`[pqfeQD01T_","tz_rjo_aa)03VlSPRoaU[pWR",
     "3A0Sppkynfe|QuQ1B1nprXYx","YSur|{rp$H#$T_8Te&Te&QZ+","QScX0`he&`he&Z4S_bt9XXZT",
     "$XXZT$S`x`0VRWY8SX[b/SX[","b/RpMH#R&Qc$QRv$QRv$`u3V","gZ^FS_by,S_by,hb@T^}UFSa",
     "br:Sabr:UU]a4XXZT$S_wxOS","_wxOoZ@H#Qf7#WkAWkB##Qwz","Y?QwzY@##W|q*W|q+##RRRh:",
     "RRRh9#H#X*RWgB_U9_U9YiBS","nTxGQhV[JQhV[J]oHXXZT$SY","n}:SYn}:Uyiq+Sfff=Sr_QIS",
     "r_QIRmYGH#RQ>#mfn3mfn2#'","T_bYKT_bYL#&XXZT$XXZT#'%","SZaZ(SZaZ'#H#QrO`zhFQXT;",
     "QXT9]qb2XXZT%Tp^l3Tp^l-f","g}4WUZt)Qh[h0Qh[h8Wnv|;U","sWYDRsnr>Rsnr8nnpGH#RcEV",
     "^fQ7Vrbr9Vrbr9QX{y+WvjcD","V]xq6V]xq6QqT>Son|JSe]UI","Se]UKScwY3Vral$XXZT$XXZT",
     "$QmivBH#Xd*W[h`+TPtlJTPt","lNRQ[s>ShY}'S[fV<S[fV@cu","dIVSTg?SkrDSkrBVQ[]1SXzT",
     "JSff`/Sff`3XXZT$H#aZ0$XX","ZT%XXZSO##SRxS9SRxS:##RV","|VGRV|VH##R|bz9R|bz8%H#e",
     "f@XXZT%S^kT:S^kT:hnk9_k;","|{TI|{TIWUj.Q^^S=gk}9gk}","9]az%bko)Q`nR'Q`nR'Wcm{F",
     "H#QPe7kTZHSWdf8SWdf:XXZT","%`Xi8vuY*vuY,QziLyvo(oWh",".oWh0R^x]&Qzoo-oZjHoZjFR",
     "tdp3H#QldOlhcNvmq6vmqBRY","_SOQPjp(RQap3RQap?XXZT$Q","rSo-_}gN_}gBQWWvCWzX<zm|",
     "'zm|3RpRyBH#jy#RtixISQcX","9W{ao8XXZT%Rr]Q&RgcqNRci","q)Rnc`IYxqH|iFTz{P.UWt]H",
     "UrpnHUgwaGkxz@aQw#H#if+Q","_YX5XXZT%STYb'SsujCQZRQ*","Um|uEUmej2QZjcGT]S1VsrsL",
     "TgolORa`Z,Rmh^2TZgi=WQzv","<WzT$H#n^,T}zf/S][a/S_Ue","KQkeV4XXZT%VejW+Vgd[GTsw",
     "VES`gNQuPj8QsVeISfuiBST|","X-Qb^Z(QdW_D^g{3H#mw$Vin","g&RQTo4RQnS$Rfx^1RUW_=Rc",
     "bz@RbwhNVzro*U]wdMs^lOsw","PASrpoEwaZ=SoXz&Snnh4XXZ","T$"]
  | 3, 37 => block 3 34
    ["G#gfbRwn]}ZWW_[mIG,R}]Yx","rcf]nr|jh,G-VSlrVTWRRQcm","qQAG/apmmgu}ftVs^yi,G3^p",
     "eSXV^[zplZQS<&#U[ugxy`cW","lUt}e##,TtU{{]`cssywb'#-","gSaheqa`oQm`h3#.Uhiqwyzw",
     "Pdo_bF&/bukueTvdUP[af7&2","]_{{suj^Zodvv0&3]rfWViuw","vli{kN2#QcVck^^b]a72,YQS",
     "qprip{>2-Z^{dpeaqmJ2/odl","bmi]rTA20bRRji_]fQ121]po","{agzYy.23`ibVbfXmd@D3tQm",
     "jPbz[`lOH#%XXZT$Rfkg<Rfk","g<QYVT;Rfkg<QYVT;QYVT;Sf","se0WVprFST{l6ST{l6SnWWBS",
     "T{l6SnWWBSnWWBUTPR4H#%#U","{uvAtu|@T_]f%UV}wOn}xDT}","]`H##XXZT$QT[^<V[[b>WS|t",
     "9|dY>WYol+#H#%#R`U^+U{uv","ASQ[V?Slpi7T}]`HQ|QY*##S","YhoNXXZT$Tb[P/T|pc%WYol+",
     "RvdkM#H#(Vz[q=v`^8v`^8|{","i7v`^8|{i7|{i7VeZvESXlV(","RnguARnguCQTwW/RnguCQTwW",
     "/QTwW/XXZT%H#)#SmriKSwdP","EV]o^0WgWj=SZboNSR]l0##R","qXy<Rxcx.XXZT$UklsITYbv6",
     "S|v[?#H#'$WgWj=W`tP:UaS@","Vbj)VW_Y@V]o^0%#UklsIUfw","X&V}R#TskDXQ[R%XXZT$#H#'",
     "SiRR9W`XSJW`XSHXXZT$W`XS","LXXZSOXXZT$V]ZW<RvZ}GTYl","@TYl>Qk{^OTYl@Qk{^MQk{^O",
     "zoZ2H#<#Vjj]JVjb=XPRS:Vc","}y/XXP;XXZT$%#U{fZ(U{_.T","Zfq>UuhyIT_p4T_ucN#H#D$S",
     "WuU$Vjj]HTZ_VMSbsWHXXZT$","S{y{*#$RxZaFU{fZ(RZox2SS","Zw3T_ucNRTUiB#H#Q)UdncIR",
     "nd{#Rnd{%RRXpNRnd{%RRXpN","RRXpNXXZT$T}^U0RQ[q9RQ[q",";Rs[d1RQ[q;Rs[d3Rs[d1SPv",
     "v)H#Tw=WcYS%Q_bx9SfQP/Rl","tX1RkUs)Sgod;QaR^CWdwg5V","nvf1kQ]ERqnc;SaVt#QvsW5T",
     "[RQ-RTcy5XXZT%H#Tv#QQngO","SUvV.Q[{X3Udcv<XXZT$TPrd","HUxmbEQqVr<ceQ*Tjzo3RqQq",
     "8VxhaAVrUiLRjmyCTdhw>]RY","5H#TX+VhlwKWjci;WVdc5XXZ","T%Tuto:Uwka,UdlZ$VfbyAfg",
     "o5j^P/V^x'QXTiFRX_wDQViX","'Qjh_-hqm=H#Ry#Qnow.Wndl",".W}xe3RPUp5RQiXGXQ]{AWmQ",
     "TIQm]`OQf`Y>WfS|>XXZT%RX","f`'QwXj(Wv{_$Wuar;Qul}?"]
  | 3, 39 => block 3 45
    ["G#QysTolqgsxwzqvp8G/Wl_Q","j]lSmo{rTW:G0R[WPoUog|VY","rkw9G1Zec[_zwddQcZ}f:G3_",
     "UjjiaV^SSlpb[.&#bUcY_eh}","nxapsl9#-ql^zq}QPehyTR4#","/aj_iVpgkZUXvl<#0g^WUclr",
     "nfRmwUC&1_wp^TkyhtmyWu$&","2te[fPzTml_zs]3#3W`dV_{V","cSXk]_1%#TgfhYYyP{PgpiQ+",
     "(/^SbQZ^cQjwzWY;(3okzsrX","pQTv_ZiJ/#RZiwQ]h^{f1/,b","TbRhi`{S>/-^abxP`ynjI//]",
     "|n`w}}`eaC/0QVzeQgY{^wJ/","1_|hl`vYkq1/3xo[nXSbul?3","#QelzTiswgZB3-X`vkjhyrtH",
     "3/mhQhrXSjg130ayd_Y`k{U?","31aX}USjzWgH32YQU`jaU`c-","33ogsQy{U{V%A3Qvtke}dPbl",
     "g3E4s]RRX|PdXvJH#%'UYx[7","UYx[:#$TyU]/TyU]0%&XXZSM","XXZT%##WwfTGWwfTD$H#&Sgn",
     "aGTxX};TxX}5{ki/XXZT$Wmn","s+Wmns)Qa[c&aqfKRidu,Rid","u(Sz{_/W_uX0TSywKTSywMRU",
     "Vb@H#)S|avDUtkn7Utkn1TiR","V?QcTQ3weoGweoEqiy2QvjaC","RXysCRXys?Tugu0XXZT$QvTZ",
     "%QvTZ#R[pb?H#')XXZSNXXZT","$%&VgYu&VgYtL&$VgsW1VgsW",".&#XWoqKXWoqN'H#1Uxg_GQU",
     "rQ1QUrQ5VmZ?RmbhFRlRGRlR","CUcVt:QvyS?Qsin0Qsin2Qys","gEUk_9ejrEejrAXXZT%H#+SY",
     "jl6yz}Gy{P$UicVIWYxt5Qcp","Y2QcpY4cjTHRadDUxawAUxaw","=RSow-S_P_+XPx|2XPx|2XXZ",
     "T%H#Q&Ql`[LxUj&xUj&R_[{N","TcgjA}WRA}WR?SgmP.QZUqGm","iy1miy1XXZT$RWT{:Q]S^'Q]",
     "S^%jsr%H#B&VtgxMVtgy'/'X","XZT$XXZT#(#Ube`6Ube`9%'S","}rV2S}rV7#H#R#TqRs<RfVGR",
     "fVAXXZT%TbWT1gpP)gpP3Vfa","T;R}nx<QUr^7QUr^=msb?URh","|>ZbhFZbhLVju*H#MW[yb?V|",
     "nbNV|nbDWT^x%UjWS&Vrqh)V","rqh+XXZT$W{dg8TTlm2TTlm*","Tzmi'VTv|FSrnlKSrnlKU`g]",
     "$H#ep%]je;W]gPCUiVw<Qesp","BRagsMTmct/XXZT%QX^hFqfx","LWqcdNUTZd'QypUOQzk`8US`",
     "Y<Wr^n9rbT5H#a`8WoVZ<XP`","xCVvbV9WWktBWwPdKXXZT%WP","[`JW`fP&d}S&TscLQ]rW+{hg",
     "M]TwFSTt5QTw{Gsn^>H#frDQ","rmo0Ql_]?Tsy|LXUwz;W`sT*","S}uV?vYe2Rhrg+Qp]gDQnoe-",
     "Tv]V:XXZT%W^bz>S{d}&sw]F","RkTnNH#hxBWXeZ:RZii7TZZh","DqoW%lwgBT`RX9R`aY(W^[xL",
     "V^gQ;Q`k`8S`]_EQlma*]Tp1","UZPb:SZ_c+XXZT$"]
  | 3, 47 => block 3 37
    ["G#owoVzc}iyca{xV*G2T|`Wi","t_P]atuxZ=G3VmnecfSxztgV","tSI&#ScVkskXViRczj|K#-`^",
     "}}v]_W_ZctQG#/RrcvwmYcls","_pt#&2Q[gkhuWn|eT^S^H&3^","^jUntlqlwSkx7$#lZfldoUYh",
     "RUVmZ5'3c[fQVahh]lgjVH/#","QcyT^Uuwgc</-V|iwfq`gg(/",".Za{]cZx^e1//ou}wknYcy5/",
     "1aehc|xkbqC/2XTWf}{grc./","3Quo[hgtXax64#Rmol_zzSWU","E42mu{T{WeV}>43RptkYjZ}k",
     "l4A0QUyRarTa[t|9A4Q}scmy","SqztkAH#$p|m%QPigEY}|HQc","0Y}|HQc0YzsGcxs8XXZT$W`s",
     "w7WQzt#Vhh{.WQzt#Vhh{.W[","p[:Up[j-H#%R|p],XXZT%Rhb","TLRSXX?RhbTJRSXXAUqXS-{j",
     "w'Ty[}>Wkob$UenaCSPxP?Ue","naASPxP?VwYn8R}p}*H#%##U","}QY'TPVb$U}QY(TPVb#####X",
     "XZT%VY`[MXXZT$VY`[L##H#&","XXZT$kqR/T_xT8oaj.T_xT6o","aj.|_jDQeRu1W]we2QpzU5Ri",
     "PrOSsxZBRiPrOSsxZBQmYmLU","cps#H#)fQkFWnw]Nt{x%ufa'","t{x%ufa'XXZT%QaQ+Quke0UQ",
     "VtBQqRW6Sfz_.QqRW8Sfz_,W","YgjORchoEH#*$#V]T^,V{P^8","V]T^)V{P^;%#$#UPxg@XXZSO",
     "UPxgAXXZT%##H#,Qa[cNSjv}","9Vuis2XXZT%Vuis4XXZT#Sa_","qBQjX[#T|fs7Qbyj;QWf]<T^",
     "fm(QWf]<T^fm&QRxjJSe_pLH","#<VWoyNQPxj1lk}O|aR$lk}O","|aR$QuvXOWYVp%VyXGuscNQy",
     "Up/tdT)QyUp/tdT)sQm6XXZT","%H#BTjvhLUVbp.UzdmIVgVbO","UzdmEVgVbMVdWcIXXZT%TUQf",
     ":Twyj0UQqd)U[XiLUQqd%U[X","iJRmdx#Recl8H#Q4-,W_U_;X","XZT$W_U_:XXZT%,3/(UpQh)T",
     "uzr2UpQh$Tuzr3()H#QMUzX^","(VlWu:QihBTgi/Qih:Tgh6WU","Zo,XXZT%Vfca0SuWU7QjV_Ie",
     "zWEQjV_MezW-TSmr>S}TZ,H#","_w4SRo|$RtWZ.XXZT$Wyp`OV","wzf9WVeYIQrb`+RPzSKRTktC",
     "QvSRKWZUzCV{lX?WvPmEXTib","&Rpfg;R}P[(H#foJWdcb=Sxr","XOW`kuDStzm)XXZT$Tmiy4XT",
     "ch)Tir_9oQ^@RxmxMkYqGR|e","eFQcwP'RUvX;Q`Qd,RYms6H#","gd-Saww1Tigd&{bY:V|}RNRW",
     "lv1Urre&[wu>XXZT%TxY{FSR","V_>Rdr^MUfl|9Sn|zFT[b`@Q","Zg]IVow}?H#fV,Uhbt&XXZT$",
     "RbtPC]R^%QhYhLTXQvFVb|[2","SrU{BSzYb6VkQp4S}|c5Q`VT","=S|wCRjwe)XPVn&U`_`4"]
  | 3, 63 => block 3 23
    ["G#oivX]ddj|qmmst9G3QkjYj","XtUlioucm2##|{zaQTiTj`Un","S7&3sey`a||ZlXc}%/#WV}uf",
     "zUPka5//TiyjwbSXqY//3RS]","YzyRdghye2A0Qp`Yp}lkjPY9","H#+TzT]FSYhS*SYhS,Q^bd%S",
     "YhS*Q^bd%Q^bd%QV7XXZT$R`","q^'R`q^'SYjT-R`q^'SYjT-S","YjT-Z|+H#,#Vzgd4TWwp'QYP",
     "x6Rrmr/QvSi(SQTc:##XXZT%","T{SW*QpiRNS[VzIRk^P+T]vS","+#H#*#yRr9VQdoJSQTc;Vzgd",
     "5Rmks:bgmO##QRaQ=WUxR8T]","vS*XXZT$SrQV(it{&#H#8#Tb","U]3SXg{'QyR{(QXl`-URqiHV",
     "{tfL##SVoo-R^Vs*RZVa.whz","%U|SqEXXZT%#H#7#QWQV:SZT","UIV{tfMTbU]2UUZh9Qvi|3##",
     "vbr1R_]zKXXZT$SVoo.VQQq7","RWXa>#H#;XPvtMRgWiNRgWiN","UTfvKRgWiNUTfvKUTfvKVl-X",
     "XZT$QojyJQojyJU[hkDQojyJ","U[hkDU[hkD}o,H#Q>XXZT%Tw","}SOTw}SORcTkCTw}SORcTkCR",
     "cTkCksIVcRPCQxdQJQxdQJSX","}b1QxdQJSX}b1SX}b1Sox?H#","U'#W_WW(T^_z&Sa{n:SPvZNT",
     "u]d;XXZT%##V`giFSqpP&R[p","V(Rlui?SYrf@UfdlE#H#T/#u","ZX*Vgz|BXXZT%W_WVMW]pd=y",
     "hn8##pc|2UnSk-UfdlGV`gi>","Tx_UDlUg&#H#Ut$R}Xo>mUUJ","mUU<QvQb+mUUFQvQaLQvQb-Q",
     "VbV6RxhpKh^T6h^T*Qy}R@h^","T4Qy}R4Qy}RBXXZT$H#]iJZ}","n@xsyMxszJRPm`Kxsz*RPm`+",
     "RPma*XXZT%QekeF_tr#_tq&u","Qx$_tqDuQw3uQx0Sg|q&H#Td","1Ytj8WTwm4TphiNRXigMS[y|",
     ";SmWT1XXZT$Q^WZ3mwyEWhz|","AT]eY?Rllw/Rvvm.TRZd@WsV","rBxSoDH#Sd7VdUTJWtYVOVj[",
     "U1Wz`W8VpPX'XRTZ,VvVX;XX","ZT$Q[qm1TacHQUklHZgd/}vj","'a[g%wpi>gbf,H#U[OW]_s>Q",
     "}WR?Qn`v3Smux8To`m>lvS/{","m^;VZvl$U_ylAQqyB^S_<Uk[","Q7RqzfARj[Z,RyRe:XXZT$H#",
     "S]%Rho[(Qo{c+Wwfe2WPrl/V","oi|HWh]u;Q`rs<RXgTIQwq|@","QQPUCWXiWLV`u_IW`g[0XXZT",
     "%RPpR$Rwcw/"]
  | _, _ => []

def caseW3 : Case := mkCase ⟨6, 16, 45, 3, 18, 18, 19, 19, false⟩ itemsW3
  [-767835164612317383239476669624800,1955919201713967986489603943250200,-175912052545586453563511100984600,2778358058072606730035378606464800,55350175384653712109055190689529500,938999521681609816981370587705704000] 3638

def itemsW5 : Items
  | 1, 0 => block 1 9
    ["G$Qcf{=G%Qbfz0G&^PpgRz7G","'aiukcV%&#QX{PY4&$SRbw,#","%RR{qA&&QUlbR{;&'_oT7"]
  | 1, 1 => block 1 7
    ["G&_RUp6G'_^dk7&#TXQop(#$","_u{mF#%SgQeo@#&atg2&'a{s","t/"]
  | 2, 0 => block 2 21
    ["G$QPh5G%Sy/G'Tnc%G(]tz(G",")ebJG+Skj=#$e^0&%cmfE#&g","wJ&'SwRPk?&(U{hI&)Trx{oB",
     "#*f_hPw'#+RQ`[cM2#S[J2$Q","]p22%QwS]C2'QVJ2(_F2)YK2","+xyC"]
  | 2, 1 => block 2 29
    ["G&abP5G'^^FG(Sw^JG)QcpS`","OG*V]EG+Qps}H#$WqrA&%nj^","@#&QXXUzO#'T_[Qi;#(sdC&)",
     "Ub]yy'#*TdWsz+&+nsTG'&Yq","S0''_dqI'(S]eTrK$)TY{mlC","$*SUP7'+Uz]xR*2#Qe=2$RuH",
     "2%Rxf82&Qjg;2'e(2(V&2)TJ","2*U/2+x5"]
  | 2, 2 => block 2 13
    ["G'WpEG+SWjhi9#%^]`wpG#'Q","TTE&)Qytn/#+_pcB/#_)/$dd","#/%bD/'WJ/(Q=/)O/+`xJ"]
  | 2, 3 => block 2 19
    ["G*Tp|bmIG+RS{gD#%Y_W6#'R","QroQI#(QmwSS:&)^unsz#&*R","kZ[<#+RQ{@$*wh@'+ccW6/#T",
     "_L/$USu?/%^Y4/&Qh@/'V`=/","(g//)[>/*_A/+qS5"]
  | 2, 5 => block 2 14
    ["G(TfnFG)nZQAG+mcn4#(^Z;&",")[xv,&*U`Y:#+[p`52#RC2$M","2%VpH2'Q02(+2)62+/"]
  | 2, 7 => block 2 10
    ["G+Qn]SK#)VssG&+RWcD/#S</","$Q(/%lU8/'R#/(0/)4/+:"]
  | 3, 0 => block 3 33
    ["G$)G%R/G'OG+lPyjEG,R]IG-","SVyt+G/[|*G3e&#$(#%Q$#&W","K&'Ry(#*X[<#+Tj@&,UzxTI&",
     "-SijUH#.QYqT{7#/kprQ.&2X","wrX(#3aUO2$`>2%SiN2']r<2","(Se@2)Uv;2+RY/2,Zk_]B2-R",
     "]vB2/Q^zzb@20^dzyJ21Xa%2","3QSOD3d+"]
  | 3, 1 => block 3 64
    ["G&VjJG'zyGG*UtlzDG+yx`h)","G,V`VS>G-RnXx8G.`kRi9G/U","S|:G2Tjmy>G3Xb#&$ZqkW4#%",
     "eedt8&&cXC#'folQC#*ZhwQ:","#+SoTzA&,fYsrD#-TYp_6#.Q","eXuc7#/awcg5#2k};#3QxWm1",
     "'&XwhS5$'jlQdE$(ToA')ReQ","_L$*[wov%$+ZSzs&',di`h:'","-TuJ$.U|:$/QUtoi9'0_sdTB",
     "$1{gdM$2XxukG$3cd`Z72$a]","M2%Q_syb12&Ru{U82'z|^@2(","S^opO2)Xp'2*VRtf/2+XM2,V",
     "$2-U<2.T72/Qhyh_*20b<21U","<22Z723Sth{64&Ve_H4'YRWn","04*S.4+S&4,C4-QN4.B4/A42",
     "f@43RRWhHD3bzwyGD4WTmh8"]
  | 3, 2 => block 3 52
    ["G'Q(G(1G)t5G+Vp*G/eYMG0S","hz4G1qftk<G3Qg?#%YdB#'Q1","&(Qe0&)USXA#*TP@&+dYvq(#",
     "-Wo|^5&/R[r}WD#0QSybgD&1","_wo{0#2Wy$&3SZ}s'%'R+(+T","n{]#(/Qn&(0X`y]&%1_kzo?(",
     "3QwB/$Rq1/%Wj=/'Q_@/(SUJ","/)Uh6/+SxK/,Qu)/-nK//Qhy","RiI/0TYX[A/1qJ/3[aC3%Tm7",
     "3'SX-3(Sl=3)Tf/3*YoyaJ3+","pt`a03-Qiw,3/ReY<30Spz@3","1QhPTYA32Uf133ys,A3RR*E4",
     "]c>"]
  | 3, 3 => block 3 77
    ["G*g^>G+QW]vZ)G.]{y8G/T|n","+G0TXgP*G1TWRrOG2Rxs3G3Q","q}{*&%zaXx,&'WR&#(Yior#&",
     ")QWzcqG#*VV`v$&+^[_^*#,n","UriB&-n^aU%#.knUZH&/Qdlk","u?#0Qvsqn(&1}wZR9#2Sc$&3",
     "Uxj|E'*Uz`i7'+Q]znw0$.Ug","|{@'/sWX^,'0Qz`})$1f[nf;","$2RQum1'3QT_}SO%*Qs`[?(+",
     "YY_|B(.Sbiw$%/Ta{z'%2eh;","%3cu%/$R|Wf(/%Q_b[X=/&St","^R,/'TYB/([aobN/)ZuYgE/*",
     "WQp}%/+Qq*/,Uo</-Rs,/.Rg","(//Qhye]O/0WTtZ./1Wwgp>/","2pQJ/3T}Xi/3%la<3'^xG3(Q",
     "dvQy(3)hTD3*UyVS83+Rq-3,","QiO3-Ubdd?3.]X33/UYV^E30","RY>31Qn]|_'32SWT{<33]VhW",
     "@4*QM4+S34.24/H40841642x","eR'43RRXkEA3iRso,A4lrOE4","nq^[O"]
  | 3, 5 => block 3 55
    ["G(U{(G)opvCG+ZRZu/G,YhIG","-TTR?G/qs;G0Tnef.G1RkVx+","G3QWvh0&(Vg)#)VsSx3#*Qqy",
     "t;#+RSVg%&,]^px8&-tdb:#.","TQpo3#/cmsb8#0Wr7#1Serq4","#2Ss{`'#3Q^T]$%(g|t=%)^p",
     "{hB%+Vnhf9(,Rjfk>(-Rjfz0","%/^^%(0rUL%1]iPZE%3aPb[I","2$D2%Qjt_q'2'@2(,2)QxuQ(",
     "2+-2,$2-&20&21(23&3(Qi&3",")QJ3*St?3+J3,/3-13.93/33","0131QO32633Q2D3a_rzIE4QP",
     "F"]
  | 3, 7 => block 3 48
    ["G(ZFG)Y{&G+QaXP&G/eOG0Yk","mu>G1U^`R<G3Spk`A#(RQ?#)","yQnN#*WXtdL&+Qcey%&-Tv{u",
     "G&/QpXT%&0t8#1Sbm`7#2jqi","M&3QoUZE%(vI%)Q_j},(+WT{","iA%/^l5%0TZa{-(1QjWi/(3R",
     "V{l>/$L/%QiSj[A/'L/(./)S","e'/+,/,%/-&//(/0%/1'/3(3","(q43)@3*Q[Tb,3+RC3-+3/53",
     "0031QK32,33W2A3a_r{@E4de","wg-"]
  | 3, 10 => block 3 37
    ["G*Qtg]m*G+lz|kEG2`_{h9G3","qt&#%_^`RD#'ZZVr+&*Vc_h;","#+RyN&,vva1#-QaqI&.`k{T8",
     "&/RWRSQA#2Uf}}'&3_<'+qy{","o)$2^zL$3QWM/%Rk)/&TY&/'","RsA/)Ygs_M/*W-/+SL/,Q=/-",
     ";/.@//Qhybu0/0Q&/1R$/2Q(","/3Vd14*X,4+SQcpE42Qv/43V","YdZ&A0Xjxe@A4bwht9"]
  | 3, 11 => block 3 32
    ["G2SxmZ>G3Q}`jH#%SZC#'T}-","#*Su`_/#+`z>#,SazP8#-`Tn","nM&.Sv^vI&/Qjwsm&&2``5&3",
     "Qx:$2TV8'3Uc`i1/%Vz./&Qc","``m./'TP(/)SU9/*Qs3/+SSC","/,p:/-a7/.h%//Qhyea'/0Sf",
     "lq3/1j7/2e1/3rUrJ42xdj24","3QQ5A0RTQ]2A4Tnz`A"]
  | 3, 12 => block 3 32
    ["G)bq9G+ZUQi.G1ci%G3|l%&)","RQT{/&+d|alO#-a_gsA&/_PW","P;#1_[#&3[d|_.$)w0$+W[L'",
     "1W`sz='3wa<2%RXwhO2'Wosm","(2)QTN2+SVUY:2-RX|^'2/RX","{k,21WSN23Q[Wu*0)@0+40,&",
     "0-&0..0/&01Z?03SXyu#D0Ts","zr0D4Q_G"]
  | 3, 13 => block 3 63
    ["G*^b.G+UkWb<G0X^PRMG1Wmo","S>G2XcdT0G3QUP7&)^J#*Rb|","7&+Rgah)#,T|&#-_Yn`-&.Sq",
     "tiL&/Ssb{,#0Rnxl:&1fiR##","2RSps?&3QUogJ'+[WaWJ'0]F","'1Yas%$2TP}P2'3Qgq_H(*S_",
     "hW1(+dhv{D%0RipwF(1VSv5(","2we6(3WVRe>2%TSZZJ2&Qlbd","e%2'Uo`Q32)cI2*Vy{u/2+UQ",
     "WYG2,oO2-pI2.YH2/ZC20X92","1^QC22SVSgG23SVaa&0(U=0)","ZH0*T30+Weq90,O0-Q&0.s30",
     "/D00Q,01z)02Q%03d]|>4*C4","+RA40,41842SJ43SOD0S|s|A","D4['B4l)"]
  | 3, 14 => block 3 40
    ["G+RdVbMG2^kXj4G3]Z`wG&)S","|j]1#+Uc1#-VosW2&/ZkZ`(&","1STes(&2UZK#3fY4'+SgB'2R",
     "myu''3Tv}wC(+QV#(3[jy[@/","%QZ$/'Skyk:/)[1/+Q^1/-R*","/.R1//QwfX#/1^;/2S:/3g#0",
     ")40+B0-%0/&00%01Wf<02%03","sO4*Sxun<4+S%42SL43`)A0V","|ssHA4nU_,B4kdlr5"]
  | 3, 15 => block 3 41
    ["G2Ux)G3U_sR?&)n{.&+Qa[u.","#-_XR}D&/T]:&0RzST9&1RVz","o7&2uusB#3`Q5$2we]K'3TYz",
     "|4%2UV8(3T[`X4/%Raeu6/&Q","jgpr,/'Stl_J/)z./*Tw]U-/","+TwYk@/,W}a#/-W}bD/.m.//",
     "nL/0qF/1QyQn;/2R|U{*/3Tw","VwF0)YI0+^10-30/I00=01b%","02=03d[sI42S843Y*A0UwhtE",
     "A4hLB4hd_y0"]
  | 3, 26 => block 3 9
    ["G+b6G3Z{]m+#+r-#3alPd9/'","R</+gF//w3/3RnHA0XwvlB"]
  | 3, 27 => block 3 17
    ["G2rX;G3dY$#+Rgcy,&2W}7#3","Rh[]A$2`N$3Tmp|G/'`S5/+R","u6/.ZA//Qwey)/2_7/3V[Ym'",
     "12W[-13Qi1A0QqnTJA1Tauj,"]
  | 3, 29 => block 3 24
    ["G0QVCG1RqoU*G3Rt_T<&0Tm+","&1QSep%#2f|O#3RdPv((0k/(","1{`4(3R}@2'Q&2+62,%2-'2/",
     "%20&21.23+00=01Qwij<02Q,","03Sk+D0QuOB1`("]
  | 3, 31 => block 3 16
    ["G3Y];&1QTsb;#3RdpXM%3rh(","/'S*/+QlVcN/,&/-(//'/0)/","1*/3cu501QwiQ303b^,A0bDB",
     "1Qoqk*"]
  | 3, 37 => block 3 13
    ["G,R[.G-Qju1G/cn9G3akF#,Z","<&-UI&.l5#/QYL&2Rd:#3W<2","-$21%D38"]
  | 3, 39 => block 3 25
    ["G/YQHG0TWFG1SY^AG3hx*&-Q",")#/S4&0}@#1SQN&2QfK#3z6(","/QkI(3QoD/,$/-$//$/0$/1$",
     "/3$3-$3/%30$32$33(A3Q-E4","7"]
  | 3, 47 => block 3 16
    ["G2x*G3Qe`M#-`E#/R_2#2RkK","#3Re$$3b$/-$/.$//%/1'/2$","/3%43$A0GA4Q-"]
  | 3, 63 => block 3 5
    ["G3Qr%&3t&//$/3QxKA0<"]
  | _, _ => []

def caseW5 : Case := mkCase ⟨6, 16, 45, 5, 18, 18, 19, 19, false⟩ itemsW5
  [-50515034791500,-5878124617973400,18795699666848700,85345553276262900,873238755373119000,16084644591533383800] 1736

def classes : List Case := [caseW3, caseW5]

theorem classesOk : classes.all (caseOk 5 158 45) = true := by decide +kernel

theorem classesChecked : packedOk 5 158 45 classes reps5 = true := by decide +kernel

private theorem excludeClasses (C : Case) (mem : C ∈ classes)
    (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C := by
  refine excluded_of_packed (by decide) (by decide) moves5 reps5 full5 158 45 shift5
    (by decide) classes (by decide) classesOk 544 1 ?_ (by decide) C mem neg
  intro j hj
  have : j = 0 := by omega
  subst j
  exact classesChecked

theorem exclW3 : Excluded 5 caseW3 :=
  excludeClasses _ (.head _) (by decide +kernel)

theorem exclW5 : Excluded 5 caseW5 :=
  excludeClasses _ (.tail _ (.head _)) (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey616
