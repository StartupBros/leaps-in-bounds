"""Generator witness: a 16-regular graph of girth 10 on 2050536 vertices.

Start from Hashimoto's 16-regular subgraph H_1(16) of the incidence graph of the split Cayley hexagon H(16)
(doi:10.5281/zenodo.24858352), built in the trace-free split octonions.  Delete 897 whole orbits of vertices under a
group of 24 collineations, and join the 16 neighbours of each deleted vertex in pairs, the same way along the orbit.
The orbits and pairs were found by a local search and are stored below.

The field, hexagon and sparse6 routines are from calderaprime's cage-13-11-upper-727948.py.
Output: sparse6 on the first line, then generators of the group, in the format of the cage checker."""

import base64
import lzma
import sys
import numpy as np

Q = 16
P, DEG, LOW = (2, 4, 3)                      # GF(Q) = GF(P)[t], t^DEG + LOW(t) = 0, elements are integers in base P
LAM = 1
DEGREE = 16
SLOTS = 4                                        # most new edges at one vertex
# generators of the symmetry group and their orders; the group is all products g1^i g2^j ...
GROUP = [([[1, 0, 1, 0, 0, 0, 0], [0, 7, 0, 0, 0, 0, 7], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 6, 6, 0, 0], [0, 0, 0, 0, 6, 0, 0], [0, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 7]], 6), ([[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 1]], 2), ([[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 6, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 6, 0, 1]], 2)]
# deleted vertex, number of pairs, the pairs; vertices are numbered as in Hexagon; one of each orbit
DATA = (
    '{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;QU9DC|v*zKfmw*PT*yC7u^i(Ph}sv>2zfX^3RY9^3>j#3rdZQ35YiCf-b}TLx+#drk4{t*a5CYx|`e@'
    'uyfrX!h&vD1s?@~H4Ymwrag?(9UVzHBu3O(ywab@748_Y;xP&w5tNAIrxH?L`9C8}=Us2NvWpxjf&Lei<XFi$+c?ujqtG|<-s%SXgilqy(k`y('
    '&R^#tpg{TR@|#wiY)7PNs``t@+D<AxJ?6vO)dxlmH@PQGacMaQK}@Qq<nzgPEexIC44BaClwjs`gO|})Ofupxv8(JN)#f+)5eGHN3`v1oR!ll`'
    'P|tpLq_EoVmcq{G+bxoF0(-E)hk%RC8y9w(95f1@Kod=Ygs&TbqfT8Llbv6!0<SmnbHyJ+oDQU_@64f!51o3eh_fB(MBBNX?*#MgmsUrQc9{%3'
    '#J*WV<b-S?CK`~daUo`UTPt|Cpi8kZa4+?5bj`2nQN-c#M?8(QB^m#o1yzGTbZkDK`?yJ5Qx2wV5Xg2Z&{n0}HZCR&kGflHnATLI=D4hvHg@dm'
    'q6L&AvHfytox1`g%8;SxA*4zWAEobj2ln!V#bNF<#ZOn_(Ctm>5QXFu<c<1~1N}A02xth?rG2+lMX=CRqc&Jrm8{@3R|G&n5Z|~zQmX7`Zb&LP'
    'V}J(AQ-M=oO-}xs&kRyH6Eg+GVb6Ft7tVPD--H=Hy1Tv~HlKxw+0Hxtxk~?jn5^J-mJL)Y<7NgS!A9ckI~nHfwOB7;>R|$qn0*$uFrh&G0?ecm'
    '3GxHqTDtN*6LDeHFvmbA`6O+dEcdR4VM(=avho1gkoVbhUg=y@3OWjfklg;76DR#hBVwGaID+NIsz7XQ+I(x+vf{qX?#+8`n8g$|&=#d1n{Bqr'
    'jn*{r=d4oxM4x-EGXH_~3;^XJ7<u=#-xXhq*=b6kWA5|gE(G^E9jMAPmU9V=rX&*_21I<tAo7`@ZCW~^{j%dEbeZ33ToAY@O+~Dkx{{ZIXAYw!'
    'Zs#OH7l-JlW3MRgm=dSjr+5T*;YYEs-}%;b5c#xl?k*8?fx7c%#LS?)oG^tzk3S9I<NalPw;n<N;tco$^!G82y%K*zf-D|wVkb(6)CU+Pe>yr&'
    'GG`gE>wa>25G5J}#VwM+Sawn4Bc#m>;FGCH83B^nY3=uIx?yN`-u@h?n+#Y&c!Tt7A1BQmLbhR%cz0bzkD=WGLe6QVD=1vNjQ2Lq3elYT;L*_C'
    '=%Yz)7oUW*_24>H|Ct@32~hl-fEDlQfMFHzq<h`C{~G}3eD}l|vHgsW_4USZqDcOsnDS~~8^-r<rM)_f(_!c%#!G;1-eLcpak)m$N>1QV5JJ&H'
    'P`;XK3FKA0upzbf1}|vm$ZL1k{8{gvt1_i5tDtkuxr4dr&sF@|sb9KN%gf=dL+BmLR+n$m)?M5q`=5_C=XyysZV-@kispWkvF@|JXvThG+|Ro)'
    'pAXj~?wSn#lHnTR?+^wpJY2$>IY;v8yUP#D2<gbkm!_$f2lri$y{$k5B|Ki!U4Ep1u9A~KH2?H|amnN_T<#ij(zBuicIbHR{sn?Gu`5RQJ!U5J'
    '4enCf6nF4O<8c3!)VNto4%2a1R5q~<W6H(l#HlWg8A$zn@d9sDOMO_LBhQg+O{6>2M2IEaceP<Y`#oMr6!+1C4e(;q{PX+JYAC*mE^LELw-bE_'
    'NoFRd#W*La-k#GQfwMH>r4+OWd+;q)`DcN6TT3T<-1j*pwPMo8Ch$bbKNxvm@SCmnC8E>&rz=y}*CJmO;R-q|Rn+0ymp&8tbeVv<9Q<QJ6@sDu'
    'BD%#E!j7UHo@)Cr4c>!UM&73f`Zi?`D|z|#^!O`)_~eI<uIuyKf7jfv%3FsUkjd-lXQX;Y-oJz97}p}*v#+LOb9b**`K<vn9KbPUMbdB88^i>9'
    'EL#T^6RbBmte@U4gu!CXY5|aHrU}r_u^)TWT`5-S6G^Yb)G8Xo;?KOCP;q=9G4T?0WZdlTwSiY+RYLqQZvgo3tL$u1{iK>PTi77<clb1h+^}ac'
    '@*1uILiLfKJyri=sM83A!}Oo6GQRG!GEPvFkARO?U_7k?wF|bu>W@Uq=4rvmaZn2yJ*(@ZZOkT^L)+-BQ`73w^4?T_tSlJJ)173&)>O=(U~x~P'
    'w&SaH9!QccxH1}7TOI+Ll6za%1fSrQ(mqpR#~MjrnXcKBrp`nERJ(>GT__5au(@uReiQa~bEi*@co-VA5SA1`yD*h<bN>S((@g7#LLp&1)e<jg'
    'q7hyD1vXgE-CUyZ{Z&eBR~a2$llPKS<!6n{Mk}7N_<D!sXUZsa?^U;9(FR_fa7?jMWW16%@H6*vek2ty9?e3$GXrM9tQl~yXNidmJUlw;>eB^='
    '7{&p&ClFXAe6-oVtxtC_3F=+EBd#D|6kQS^bq`tHR?Ro&rfJ#*S(X#rD&?#ql}s9kW{;`Ti_AoEsQ!<qrO(+(^J%*ATJ@(34;uO>-PVJn#h<K@'
    'Pp3m=S3(Yy=6XN+gkp2kh4rWSIHqk|RKa6<i_`h`B~alckBqbnVixA93NbkI9-8T^k=B1w9s_cT>8@LmHc)c+)=$wAU;%0uBkr$5Vqdv1B4pkU'
    '(@2<;2lKL>F0<Q$jJUF#>u(&kb+_6ZMx(Yr;h|M2<vc~T?IVU$a41hu^b!eW_D!ln!EMpqCcrb=FRn~;VKt~~fB8|mzU6QPfCSyh*PJw6FS*do'
    '71rSsZ;}3eA@lNzx&wFp>s%>2!J=uPk<zwEGp{3LIj5X)Dz_XFG%WNDaQ44XGEif_C+$RBM1uwrNRcGm(H9!_<`wO<?MGNFqIxKjy;CS@3Dxrq'
    '8ytYqhst?kSH2oxiB|EAs-a?#O<i%1Ppp)u)_WXR+(Nb)gV^=$db5-pBy^_VgHoT;Gj#H>*Q_hiC*==02*kbT{#K0q5%mjT8a^^UZ0Fl~B-0hu'
    '7pllS&h34v&}gVioltZWJH!#*ZD(C_2-1ub9TnX?4yBcu5A=~PjQ4@4*hvD0(}$}GhkrUe(-D3?VE4x%WZ>{e%Z`4l7&CE1kV+8F4aRNJhl7Dt'
    '+jEPr_}lvorY{vzt#taoLk_|<$?~78_!}c&Y<fYN_H~t{7oWNh!o<Uqq8GqYZ&`ZKBmthgG}B}di@qD5J(w8-F2}kAl(p^19}yp29gSdHQKe$H'
    '$_{xYA-)9Ki&?o?OKV$4c5kMG1RH@gTXd13x|B$uyG#s%FB(l66bxxb2XnKdba!2JSn$O*_sRf^04W9~C<k$N!YQuq-RHUI9mv>+=dC%>cWw?='
    'Co{3MSa_J=_0HDTy|}uK2dmj>Q<PnqBa5fv%Xy<aePaf;1$mmOIXgM!FnBj#lMX}omij{JETn8O=52A5<_r<!8lhTT09;E^_wE2EN%w%{`UjAg'
    'yQ4=cJPUcjovf4tCk$t&y{gvN@}8E$nHa>u<Uc&}*P&Q3k5L$Eoa<|GsbUb#2_)W+67nkc_5WhG>mX?GB=lp7_Y6RZ^RdAk#D<uALVtOma|KKC'
    'em}eZwc5$I4IJ6iBLVRXDW;Gir)G_KlShhlk0<*HWPA@q8CPM%{$OB_(+uFp^vra@K{iHesk{$0_<$^Y=SWmc9@l*dn4Q-jH|w8jf990ESQCxv'
    't3pO#JF|Kk*6kdBw9vVYgR6a0v!ImK9Cdc!PEFqyUsd%7oyZFn=+s)ES>yy+jX+~APVNO>kSUmkae^wev`ud;p~o-sn-l|hqA7GcA=wM@1gf4S'
    '!W$1AU8t!>s1`Ivg+#CQWTw62FwdnCu!JizyxBz+y!3s8(7bXGCX}3o?$$JD&Xah$x_T+*>LB-ySuge(xemu_1U$Y0m9bk-!jrf91PCy7ZnC|R'
    '{N;GqlM_rOJNad|-pa#dmaU09>k5RZ3D$2UZg_P?ZPtwOLtoU%`LZrWbB(;~#y-6HjmE~XjhV^+*e?6R?yP1FYc<0}O|yVo#ezlZ;%3yzi4G8E'
    'dqQLAbYX4bmSsmZ9tGoaco5cp<p2k)t|>Idj3r&1OooJtFfmWhDVsjE>IwOn=9#U@m!VU0XTZhMa34E>Q)1}AGp}CpW0Wgcx(LiSAJCqd-}j^|'
    'OElyM2}@xiQ6~*(Yxy|x40tmnqX*VNtYKX%=aliQ{q(2UgJ+oaE(lgq@z^js6gF`Vy(3W*Ik?9`@F|2+NSjFlKse%=ll0AtYXi^CtDarLpx`q0'
    'Houhs3E&u6!@3BtUOUgKI*^_IUyD28?69lN1(R~F{fwHf?*tGiDtfCOT>klML1T?IY^@n}G4UC0>_miJ(Gb<GmT!@-_v36St^BWqiIt;vMpr+k'
    'lResvVX=}&PI>2i6AkWs$XJv;xSTzr9oFm-r0N1NZ2VM$N^F}6DjW5u<a2TkK#bC%nNq5-TL)n0eP{GG2VhGR`wry*X1lb}+m|H35hTNSSiMZZ'
    ';=3DuZRB^jiZ<ZoT0th{NgW0EuVv)eb=Fb}hLU^EvoDg$K>r!A_^#a+t%@VqS5*kh4nh@E5iGGyg<(+Y7vxCGc)WG*DWyTIhQ`SH#ietVkJXpQ'
    'g*p{N4vslpc_i76#)Tcv{hWQ@WP=kPJhSt#>h!b%jfai08fb5lMkP_|bsJUhU7e5EOU0-{N87)k$+KzqhxRm0KH06+{Ac@`!zcG|l94bU7-)u_'
    'D2rv(_SU$S*>o0vzKSgZWRs`I$<+YSx2vk|R7ysPgD$n5B^Z6Y>^Tuwqp-{9OR+kppbebPx4SOl$It7CzHo$-vSYW`wY6lp7e%e1?(CM^)?-El'
    'L&Ze^gc2T)+}4*UBk5GV6ZYlMGDQjam&Shf(i^P>K|y=<iADP1$yVw1yysw^RRbZ~k{{pZWk#<Y!f#GNd|mjc-gUqVb}GJt*Mn{@LyL<52RhIn'
    'A4m#rGFViuqr-0E$U(9N?v)E;QUxpCa_X`yL<A|ju!|}BcgqOUMOhTuMzP7ipy&N>y$G7K8^eCxl;_e)wZN(+iUcFhbIK>OA*q;RV?pOVyg=W<'
    'Budv>w-W~6brZux2$V_-2$$yY7%)?LNwTGxqn0nCx{B>nfG`HY!NWC8_2-NdY3h|lKH#Q&8q<6c_0iW@NU@Erm%ud-^}zuIHr#YDzh?jLgdn{{'
    'M*3O#!2%gZ4&FFCpgQ0X3Hbqw2-^s*OsUiJYh{<cM=w-1(cwIjY7+m!divr}2~MQY_xZ63(X!i>G9FDKn;6lc4_GtiQ4W9(UkuLWLcId*%Uf+X'
    'B&T^r`6CvRv5R+>=s;s4(cj+>3St!TFKCNJyKpZbE1W~?)mmL>FoG1fZ8Mq!7g1@?wP<jh9Be`Zs^2xbEO9+Qr4f_ca&l^fJKgw<r0n0@cGSpc'
    'k-#yuut{8{I8%wK-C868pmR(UJ)@&cVst1_8#41}!&KQ=Wr}=O^`oo4`7^vI-Mb}`^xw1YbhirjbOQk7TMbH$K^JoJFVQ77$V|)AP_b9abQ|Ff'
    'A;Sz#gUW0Pd8Tj}vM{*K^Sh9GVW!Q4*W>P0<;Pu@UV7JnFx*i=g-BM+oBRi%5!&1tfgA}%_9+eyI!7}*(5{G@N%b8#_d}YPGl7z;JhTYn0`c?D'
    'Yf9osX1;{HrHyZ%G_UfW8h$$<L-QtHHUGqnuItC^4uLamrKQ?@TZ21p@_+U`IE;1h)8*uaYkgS{-Oj=XE2>aJO49owr4d0b|1|@V8}_!3fT!)j'
    'UX*U!jix$S&gpyJ8)C0<3rv`EJ#`B8$Le-uarVd-iIyn!r+XgC1w}A%y2{F$&9LsK0_h(*<nBew1~I)Xb0|J+-r!<6kJfX8LkP&_n+)b7Lbo{Z'
    '{XCa^52tA^5&7i|CaGIZX9<3|_MqjE^kFbRkVIt%t7~fXLk<W5!q;YCl_*qgO!DfPfQiEo_ys(4?a-YZZ|DO8Mp_*F*g1nEQ@Be*(@c(bKew3I'
    'F#gGvxZ)T^a&UBDKj)vWS<tTIjb2$uxGLqq?~{^Y*Z8W>)OYb_nIa)Ho*q2XHYX~<Z0AvISm<5nNT_h>Pta<MMvPBhqg}6Rr80H&U}!`Jy_zC#'
    'BS^4L8R;g#Nz|6L`#YVfwq!a)TZAZ#))9O0vM&H<nc4aEMpo77{z1{?2D|&=^Q!{b>pVZ4wrY}bKJzL~i7;J0aS9T4C@ydHQldKU`A+TTIT#d1'
    'Ss$Yyua~p8sYubca^q6hMmoPG`JF^mIKC?5b8vFC3NGv!NGnS;AyxNP&Ta~zT766E7xQC^seV$Dn2NgDz`YuGs|aE5JwvF!h~lCYxl4|hrq>cx'
    'mKG2}$~|GX+!KxnuwX@DZB{xy>s4i}9-Bc%c>LuV{Dw;5y<9dIJ?!565`^-`O$MeMA_=F3OFLO$OkI*P24YTM8KGz8!3XgHM4iT4)4-TyFgB_h'
    ';BgAlwMd>xT>zcg|NTL17if&uIdoybY$0V@+^^KV(l@tOgLErZuoNWO3TNjF^xCd56b64hA0c@~4Uc&}c>}-JovsWQXeI>6Pv?cY5$9Kur`VvI'
    'q|A53UEy$JO=0_Q7y!wvv{xbvK6X=Y*%@4X&63Mnde_-~IHs{$(iydr!sD0+-YhunBUJcqBIz;I<S~_(H_Bl;s7Z{{y~9ae&mgw8q79rsL6!E9'
    'TZQt0=^pH1JJ2TP?ZGMlv_6tgOfa&7vEe1kTy3L=gaPA<21{6UnrjQ&LCGgnzC-+jPFfP^%T`_RyqCXSA$KNZZx^|p$$Cvy&QdBj@>4l80MtP3'
    'ibQzfA`?fmvQGJE(lcYhq=U3>H-=4ry(au$XICB+tLUsx)pAMTUSwW#%fCR#)|_q;k7Jm0jWj&w7lZHNYUs$VXV-zIY$g20oCpF)u3Y`f{i|SA'
    '`+d-v%m9$T#WceA+J7vVq|5ZMXfIasdpW&4Tdv1WZE4{+cs8zhHhQX}u9+S@<o=v_32x7SmirtTLXudJOfhD>;MfUJxh=B;zfn)-LA2WLzCnp;'
    'PadHx(UlvDP>!e1Piwb9`a@vzUSp&YQ9hr}$EMh|>_LB4JaK2Qme5Q#DJn!+PfP(h;iP!SMawkISV0iu^c(c)R^BPT6?5y;hDFyA$h7OJeXk)}'
    '3G%#gKRpFL-KYTwzC?i}JyiOydW3<B9`C&Ofsepg(Dnw|X1g_N`{gP(O4JV7AXc6*k|}(a7id8hq|*=Tlwc+dn(Rb;M=uA2`BLEt^k$SA%`-mJ'
    '_A6td?;6DhXHQ5=?qa)S?sSr@Wy8D;yR3^8MsQ%cw>>6KTDno4ghpiU^~VUgQE0sL)CLw~o^}@-CN>A+33YzY=K4^sCrr{$IT8<pDGpPqk)Hx('
    ';jY+JTu3aMB2_)~W8blKgLWOfmAS!Q;G@rl+FD0r%1ybvt^zF)_WSN_s@?_%B=gK7_gLp`#$$n&<aS^M6hF8aA`6ahrxRT<r(<70Ds(dBB41C-'
    '=}|I9Ntb_*JwIiU)|DsoLIhi;gM8EP*=2Isd9SI_bb3FR`C+JgGq&ip=w5gAE}=&+YzbjQuInF$n~ny$K4UN<yn~k>af2t#A}DQM=R;>E+R~t?'
    '9e-S$d!~9VVPgT$VQ`0)?h!RgW=hLrr0I-z|E)~JyTC(UvC2SG{FJS6gzoC=3-W?{K}m@|0Y`NmQg2v2%NTMJF^c}}o)@6V9lb>AAHqhg`6I*Y'
    'QYO6G_lg9Ka_*(t-03`S^-@2%JU`D9_juQ2zCeo_kMcmOlk2_HQq99ZR^qBdod6_5K||e7R(l{H_v7pEESRKsDW^zM<{HTEJk6xMZaF98#e3Kr'
    '8q)p3<{@)<VH6|=Q+@TcF*&u+Td#G2eErlXWp1_E#iN{5OgSdr->?cf5V3*E7e7@uP?o7@x6ICGk9)tbAvZr0&&?7%fk#Pcy1th~gXP<;t&oa3'
    'KL%QIz1h7vx{^3D)depD1?{wCUkc%_C6+tNA>ZSmOj^2)aZ6`3;JSZ*bdmtW=)9dB$VO3ry;|i%Z7gvXXSO0;k_(%1b8BF8xPt$$gZy}a%4JRG'
    '&DXwtB(&FZ_v38oeBL*4ys_Dp)$aFe)n{Yb;_s}$MAs@={TDbq$Z?@dakRiRp={Oh@^wk7hbSK0Ja|qq>{u$@&D1=ub=o(W=Nm6HMm;5>L78X`'
    '#e1fg!lhiwz9pY`@ZbU=o2X3)U}=dlyFX2#LM?)1slRzffIxx%8<QgV33&<#XqDcW3*!*Dvi(ou)~3^|Aj*CdtL71LRHQ$r&`cF0Xar&5@dBst'
    '<~saw<~7=lmUcpEFbkf;1^L=J)<q~i8Mt7nO<|^kjda8#js_@QjQ>60>aAx~|I8`vLn>q1=s^RLyDx?3?^;661Fx>{yDFCuuml&eKlvvGx2>V&'
    'G!uF?FpG4PoNqLM*kF8ejpNjF$YgoT%L&STOUQ)+$;T;y<H!aID~no=dUJX<s_<7(LRy%xeQgfNCW%@vkY5gU#mchh^I&z3Wl08`?kTVGU!A`%'
    'XLDe<{|Tq2Z#;!UfwHup-Lm$EMzim%(}*_Pj>qlU2}6wf4LIkg6<c_?I={!etkOA2<Md0e3}l6mk}a-ftZ%C>HaE&xv~oM9Q0#b3=D?X$dS~q!'
    'Y6Id0N9aVN#nbQ{AD7IY*jX7lL!Uqg<5Qughr<cpU})&YdcHb*XA5L?7md-jNx_Ding#@6QAq;-Y0gJPikl_3!K-N0@R-kU(kJr!xO5jNV&n0M'
    'JKDXVn!9xn+f?yZ-b&?4#~)nT>0S_9yZF;*%R0$?3PKD<|1$q~O6Y4Y?Ac$v9a-k2p8XnbhQH8Tv}yh+$Hfk24bpB9Dumz&`|bKal1!;cNr|t8'
    'Trkx^xUs(17S!^U)!i}gR%Q_`3|JeGp&GxDnKgG_LfrPGYoB~yVK-1^lr?{6`m-f_Yk>F76`}{fgALy=QF$Z&%A)<J5%C-+`tc#dp5E+4!2()M'
    'O31^{NY&;V(*w(AYS4i>{6CJ8yFu!A&1@}_wP7xkfX{XCs0iL#x)Vb+G6U4VISZ=|7Qh%!jwi?ailkVo<`+Rc7;zlK#ff98XJftpY;@CPVl0H)'
    'U_=wm(J$74MizFz*R3{sY?XY89qJDh9|027QI<sRtUw}17}77Bw$@`~#h5gQp(=LOUf32j(??9LTAg5+GNccZ@oi&_?>Lx3SVDq_ofNc|<Y=3x'
    'F<C8|lO*T)dpMe~-m#c}z9<##PU$cM^&2~PIT!oYygB{~jBR82s=O<+dX9e;8aq-Iekja1lX0TWH}0d-)*g2A-IgY}2_q%gK2k3niT6Bbk)Fp@'
    'h&m4hz_8z=9heIZchXre0fzt|flg+?R7@!9h96#kf=3HyS)GSrSODf1)2>3TJ4rET{@K-rnx>nF_o@=*H}caixW&S~&zh4s4)$Ho3#q%d6FOW5'
    'v82imnJjvO#erk^$}83)$N3J^YVb4>bN$vT%1_zy>nvI;Rs(JJ>}EjLq`(rG=AGj@PRGNR_BB_y0=VaTPo9j?U^koju;95FV68TmnAC6T^PciV'
    'GudqI8&l_@w$F#gy|)WCNfb2Z9558H(4nA-AVWMMB#|&hc&ksvI@PK`@|(7se{8G$LmUFx0<uHWu%%rG);|V;kJxbK0D)8y1GTD<rP?CTx0&GM'
    'kgdS8wR=D%w{5?Elz+r#%tLPY3CZz?L%2I~aWCH#iD#rYk2T}XzWyEj0!(oM*?0q!Zs-xDw0O3dyzw}E>-}C2@NWgQw~B6MXHBJ91>Q1)0Np=i'
    'ukk*S#BB-uK(51;Sm<FU@!$3rr`wpgmSBuApQ)UMlJG!cYU^sd(z^zz-fA2qt+xLsUui`W#|)ht(w9;$r`$@eTOjG_pE~5hIJwbnXR}djP%&|8'
    'v^TDWL-eFg{?|0Y+_A;bV!d)0#99?gBP=n9E^zRCnXM}429fkL&O%7Fqp_v5#A&iFeIh-|f^S-hIp3EBWi9p@9?PmCX**(vihUVE!hiI#o&M4j'
    'EgWZCpWv3G(#8(C*IZeBGR0!>?1eT{>gXh(D?l#wwRQ_lk^Il&`?+T<l-xLoYjyp)^$g7?T2oGI->+uH0?o-U41W&5r-EgpLahjZkvExStV@Vj'
    'g=QK|1hu>#=>!)wR(Ecrr{`%?T?2Ph7O45I7<u3yDfr|R=0w%52U+5FVe18wvI#US9u$K7Ued*b$11{_>1l2hw>SKpIx!z%YDd52OE!`fmgrVx'
    '5fI!`^-*+iN9*Ilc!zuro=DL4VXtl%OMwUdZ6?)?ts(Njc29FL`&%|S>3zvrjBv)7#Q;1SrcnKNWEm!<fc%9P%MyPId8tF|x2+crwW68bv6iES'
    't!?^Q;nye6%#fjV`qzaYc8@^VSo4m&9<Yk1oS(`f!*9%MhYj)kf`|8wVCOetz+>O)6it^LL~GFdK(bN-_h}jl>9H5qp^yCAjo^BKqLe_!@DST)'
    'zrY(t42HTiEp5g9ATqSqYjj6fsYWSfqFkvvs$$qTPB%i&`=WRPLZ7Wsh$2o#pK)<}&{6Cl8toEYr?fBVfKbv+d73VC40r{RoTiRKlf!`)7LUdn'
    'G8{nqxesghGN79il5%oc1fQ#q&uRs+djqV?kn*ML<vcQL&~Jd_fr-08h&hN!R?TW_FfT~t8!EYQ(Nt<o0og0%HKbZkPU9#xG=t-zLGs3uk7AP!'
    'qz<)|pjKf{`dF1EQy3Z(ATIe}-c_^R@XxktE!V->Ru^47<@=&@RI~0VKw!~qBThWWBg?HXP1;&n*UJDb_0eumIfS|UNnl}>N42tk>_74cE(WRT'
    'cU$2W==95{F)ZS85^5WPAQL?zfQxmbjrcEJf_}i`Jghq_DQr*M*rTa3RVvLum5H@K^hilNz9bd>N$oGBEp!he8&!@)G3}ROiD7SR@H@1HKS1>0'
    'QxnD!FZH&p{+8sWR}kaT9I<F^mR(DB=tK*Ee5`u-q-vYsel#H=FiLznPZ!(AYX+VxH6Y)%YfaD-!GPrYJaw2mzE!;BLgc@rTnAps4`ezxsF6mk'
    '2u*(*fAPW29NDLOYWy6Ar&AZ&KoIQ$UZV1jrx@cb+p-m@1}Yg(>5C;ZuO&i2iM9v$0UY5y+YbXj0vyoG<_iSMG|-(Db{Y8s6$Q3>SPLN;aDPsF'
    'Yt+|i{MNm9gBom-9UOpO;E&(OBU61RS1ST{iT2WaR*RSgAKEVy&-_frv<FmWqkGJ%VE+~54JTdHL;(@TeT?+3P8Cu?-YM~WHgTY}klrT;FUis|'
    'o|Y&)4%-9Um@&usY-oXO9)0SPey&C#KH#7^vh;>Mosi<Tu<MBbbBPFA*!HQ?Ig$@att1R5x?97rEe%7Jfc*YZCpNJtvx*<@Oxc`8CP0#jnTJ)T'
    'gAcS)<EGI_{~m;Bz2j+8YJt%GS<+Ugj#Be%mL54!P@{GSkh<jz)c_!4+sM%^kl%NRZgQj=Z#}CZ?n2JK_%EeTjQ_9onIOcMA*5OBq@|jgj{|26'
    'S*}7BzA#>wSVIqLzB%<TD4}lGeYPVS+t$z{8U_G!(x>BY(_AA*Zf{h1!sgIt^n(iv?-{vEguqDeVi<B#%-XQdcUGr~Zg#!_EiXDKruw7ov98Kv'
    'E^uM2N5<Jl`fY~KwINXe+QsW`-nklDq<C<3WFl5#9L4~P#k|^E&_Z-gxj68XoI)T1grk5i<jkkKjWN_c0^9~JqVM|}9Bd4#8BQk66Q;7o^<-Yq'
    'JLgR9Io2tOy*@Bm*^CjeeT%q!^&xj5d%KtUB>Nw!j9UkcI!Q&U79@(ds1&d2+Cwdf&1wOcN=5|@d%vc)OkkMYEY^=TbKhmsnZ9jV)TLcLW%%)B'
    'A;c|%D{|bke*^RhzXNe5X*0RsUL=0}YV-YO;y8**Rh8cIm(AjLY_>yIuwGCyZnJn5HATp+p*kp|&>QXN$QJAV_zjD{1PYN476;BC6X=MeTdNri'
    '2QtP#><okW0_rJJYmJRt(<)7p1}WBfa5FG<*NHe+2b)atc!IbeQNiKV*~E<qWMFnvKU2xcBl4A0foSC%jL+6k4dcu3hw1SqmdeW#_Cm#8=;?e<'
    'f@(h&_7r=QG-Ujzlx$wlB>yl5x<+pgM%7V82O$6ypv4stpcL^|QL#&xBcH*+&t+}THil5xcT&Eh4-=Uv<HCj#&oW9Rv?9R*yIp0Lp;QfvZGG+W'
    '+tf`ReWi_<t}PdAM-88<Qg%XZ#2VDR@}S$t`H6p%c5zz!ghbsV8E&P*NY_i#ufXG-YDffi*@<**D4L~3xklcOPPms3Z6ILb1hQbv4B?n^N7ZS9'
    'D+6ea4z*KYp0*p!sHf*my~qUDfYASjy64t6l4=1!R8pJBUTskZbvb>xh%$0V>^5y+VL!yb>eH`B*of>g$t^0Y^T3<q_0<QfKVM>mGH*ibnf$(V'
    's3qjWM-9tmDvU@iT$ps%Dm5v8D0-FaSv~|R`M0_eY;x2`+pPi0t5M=H#aNr?6wHoJPq3(tOO!b8^0-rvu(j}+IWJ>R&-n1+$IGzo3?!ottLx26'
    'GbX?{I=_88UT?#C=+;iU4$7MYvUzO}_NY{kI&BB)&^=0Vr>PjTnuG=09q(wrnUfy_kRhmore=+FZa}k2VO1v-no4ZQIrH1ON;#!QGWn{8NcpGl'
    '{Z0Sk)0v%vGaEnE4M#HR?$4@PSl<0*LGi6&1*e3$C0X$-GeC!*iY3U@`e^a1<TthYb5)mBjP(!#maQS0`T#I%<d3EWb83@J;W}zp^2-ota*0Vh'
    'uj&@VW%i0|vGW<tkoT+7`0)M#72luQsd_&<<qHm9ahnpP-?h`&)Br@{os0Lmb`I@@3q*Ue^|-h4q$j1FP)viWY7*CtXw6zEa*TL(u&u#DreYNZ'
    'b+C9SXHr1C+cm7I&B~CEpVeSIgDrk-;(gOzOi;^%m~XtaQ7?(l$^UfCKe{sFpK}RO9zx2Xy#ba9Ai}9m6L&P-X#~EpXp*g(#+%yxbe7~p<6!6K'
    '+_Sd~Ou6&-8EFC5NWR3lns26=m1z<zs-RpISv@5k10_&VU}G*1)_Z|4m?-nHWi|CS-b!)%f191Rr9tRhveXxJSNhO4swOfG9MKdl1BY{o9eX@h'
    '>6yw{3|`a~KM;j*!AAgQQNfJgyVYq2AXS%j1Zc&u2p44-m;j&XQ`GNx$BT|7g)<=aDNjMGK5^;FYA{iMTmcSLE5*v}8WQrvUn3e9iNcG3C~eiv'
    ';k2@qL&PjdIVWo3ZH_~Ao%N3fHk>{OJkFp(Fz-|-Kg)|qip%rWe>A??a+(F0`g{{nzE@_Qw!AIX9hFCdCezg-Dxj+CF$`n$PEfLJw4Lvc`kYxa'
    'D?u<0lSbvNu5olad`dASrgdf3*{4n>fT-`d9kT=b287u{h|-(eNCqYna0@}3{-4_I4QF>-%>zPF`ZEl`I%>DjedP`p4dFrYpzw$$cmUN<AdJ22'
    '(D!hUg}t=7LS4`PGK<}tChP&cI}i2W?yiPIFvauM4v|_gBY=uj)koSN$og$~<v4?Rz>W7=tOtH8@iG>Jc4wXo&Os|QN$jOe<6oNkR`V_Qq9#%O'
    '(#3;sn$Fz*5u_uA0}4i%z6LZA4O(FR5#VL>NF(#TQ`BHCuFV&C;i<pyhcE_Wcb0O)dyZ&<dmHe9U7ef_#aqCBY;bjjbM~vJ@dK$QLa%^mpLg;1'
    'm5qiBoM^$jI`X!xlx+L4@E}@OOBdpJ#8~q<k|s!@R$OjmkS$OMQ1qh#D>l>E)*9`c3zo`{^G+geHk&+A$+r1)%+lwg-KEJQlbCsVi?V|zY3M3J'
    '^O>GKo~FVIl*63`o6pv^zJi2iD!uTFr!H75Q{uXrO0?w5?{A>oiJUv8ZU$t>4z&28xg0v)TIJzx`QkQ1#2qLi(h`6A5CPCzHJp(Dg~?l_(m5bK'
    '#&tAsws=y8vpnklg@PAFwn@u~_5YkV|Gs8MGwe1W7A#LuE>-7s__42@(A7*wD~)}{nd*MD^oP9;a^ZyKKb2lpLV>Z&sT@9M)gqc3zS-Z{Z@f1}'
    '^gII%1^+&8n=2tIS9-B|g<ayYs)(DLOJd@jQng<GDxaaZbUUf&V=wT*L^UFsg(}hJa=RN_9S~q4HF#e&@;6IacD^tO?H@7YG0+%{{%#b8Fld1Q'
    '+xVs16T*AzR<ofaKUCNQb#S{Z@qyAOgVkyU5;ORh5%cSKB8Ln-Vt?9I2|b#ls}-*IU=PuRFWV5yN&@JFG$n?O8#MVP9v3=BAl`^cEOo0vsJ<?A'
    'IJTPJ*n1zgBV?H-V^AzjhAk<=QgWz>>abUDxe}_ft@0`Z_%wiyWDLuSz3&3Fn<Z&UwXX=7HWUjWIQu3`dM>Iz+rQ)Vw<1AK&CWqwCY7~Hc{pts'
    'HIXU^Nx!{_r~s`hxe#Q={uxI$FDp&?+z#XwG_e4cn}cI(!(&kZm_1MWqvc8zClsDdP3eO$PIku{Y>$k0KEb7h)hg%t64KvD&x8dU#7AL}#yX18'
    '9886b$*0xEmAUQy3u45W)DGC%f9FcGp~ojWU1*@WNGj59S;^r=;Gi3Oa+=YdMGKlmRWh*?uhuuGz6I%~1aVWf)H(QM2&zm&Euy@hOl&@_g!?ZZ'
    'Z;GJM+xJjnggK2Awfr7~rf^_%QhpouU%HRPFmx}uBodRh(hc5B+>!J!dX?Z>*I?v#RZAMJA_x7QjQNvlc&>@_z~5wNZN<fLh<@<d+@*vlCnIpt'
    '4y2V&!<+qpOLqg)PE=oCTKS5p&r#-tb<L%#W~;rqcW#E8hkkpMaDlHxuWWpziV<Y!@_$dEnt$02?sv*R%+le0=Sl6Xz}-RbA1P*Q8h_zDdXtSh'
    '1A%6#;Aurebx#}8@KVZL6Q7pb+RR65O2I3V++X><UEsK3dD{JfoS*lU^NcYA<@W#fLjU9<v)A)ZlIwsf*_HaFB6dQenAEIv2pt)ZrYcQPpUU$G'
    'L(d)SmT)#>>D{Qj-O<1ld6r8dz|xeK)LW5FP4Q{i2?Pg76uIN!BC9d%`AN+Z1|+fW+(x%mba6^i$lo#obUr_<YpKzipE}C4>*Ueus1Vtn(vqH*'
    '>~nhsY|vgDq88xosGQL|N%0ER2q!gOwjfXBfwrxbGMh6#?M=ct3`QK$>NR?pRs`N3zc#U)KAppX3?@fIh)v8tQ>tb#j;^}yc>dwxyxeP`Z>Tr2'
    '#5kxwQBwf-H5Ckk!7J22F>!UU7sKp~S16CwywIK;as{|6#%|@h{=NHKtKMbF>7ND@op|{~AHLA^d~c~+afD$lvO$OkDP^uv>6X1ECGtUK!_NU@'
    'fa_v;=Py`p-AHbikcK)mR?dV!(ZEZAp|CxfkNQFUiIzOJZ5Hhgy%3D9RjR_>)(*(#$(ki@Qfz^CVqy3ucW~Ink8Zm<zE8vTNzrv2*}Wqx_-S(^'
    '=ot$KcluyZwgxk{3kh8%P5Z>0)#Unc;I|T(hcWk^CG{WSgAbQ`F1}w2S4IRJgjrgN%si#N^}#4Q#>;1{Dt#z?b>G7*Mj&pObKS*Zhk%jH(C^Q!'
    'm;~s?l6$~HfVzj#f;8e5H3`MrsiOa{TiiSWfh<iSIxjTsGw}QN#Kt7v?~i8c0$x%(c10M6`Uq?uWI1JMD|{D=$v~h&qMa3N0H`1Ay1>byB$6*{'
    'h&D6qLR)w8N0dSAw&q)A3cT1i^UtcCoJ`D6Lx{eto7SF(@4oQQ35YuUR%RLqHn7Nvuz4u;nI`=f#=uE@5;s?nVnlKt^eo~!)bR%A)SXZ?y*dWJ'
    'e{_{TAmS<FmO>&TqJEMQ++s^xT?+u+aL_c4#KxI8NiQcQa>KUe>bQ9`_s`d_Rs?x}((Jg5KPZ*@U#MPX`n%Hq1&&DCb@K2ew()pKyv|5qwqYp$'
    'izDYr?!18b>NoLtkV(GttPm&y*r$*BGb}dGJ5JKF|A|;u$o2(ukHVR%eJS|%PX20r+2T6wxOs&@m9ldV!nX7237iiOzv7Lv2~PN60v|j=F;xa&'
    '(Ixlq&aCxb>T;#ejP!dV()UlY2w&sc8{w7A1v;l#oW)i0ZmOESKNW+HSi|z{NU2%b-{^s8YqGdy61K(6kwhX@iUWgIK8Bph<S)Q`lO^{cfq^)7'
    'Mrn(eH{k42?yhF<xqHO){<X6}e*K4Enwd9|)5CKKk3-71`6wIyt$eN&>Z@$zgrzCP^J|MD{U}=7q%c?P?_Xw5CFvp7<X6Un2a?8iUK2*ZP#sGI'
    '?xo0<(g>xrC;}sb6Rze8JOk1a-?lL|kIh(6ZHYaAYqYc%Qv9v358=osyPUhKp`A10vvaoVfyha|0ah-}%?h^IQVBJH@xc``YpyW7$F?<*bC5{)'
    '5Q{!(;0l_L4Bxw#!w~wxknOI;&}Dt`W+t96F84yfL6(@A6rE28mcFg`sI8De<_Ci(b!Em~+gxhi&O4q%{oV7^S+qYS;(Obc|AFF&UzZ%e;KniE'
    '!B*UcpQ7Qd1bgFB{aWVt_C-*keRv%Wzib0=9QqMOj1yb|h)(IZn-2oV@)$~RxtK5!W@dk}hwT~J4~_qrMvzVb#Ut?{+1q9?nSB>hNfprCo)W+4'
    'x|O(-TXdI7SYXxtw9vKBS5zN(Fjd5F$O!fO4=|D2Wd|5xygf*ro0-TQq`%*oBdjC`$0kPFHNxy~!?-WYz0dcBzMg+#qu|%j&Y4o%(ov^$yHAb}'
    'i(5%`JRhhI{Wxuzz$(RsWb4p^*lq;v(z%BJwJ8!7*ql^!vGB`>%1TcNQ|{pS3UP4NXN!TAZjpyfC&E#v)i?g>+BkQg0&>fff^;EY6OMIClUNAg'
    'bq4^o`7R<DJ#*nsEZ^rGbL+aX?7#Kh=WgX4uX36!LQ1maDoIc$9lXQtGZrpuk$t-mwDqenNr3Jh!1*;&l=BhwJ06!~Cqn!8ZR>SWFIAv2_#USk'
    '3FUHqCUZF5ybb9W%r*YPF|vy%5BjWs+qKWbU~x1BvEj7}th+!PlxELy#`I`3fcOIQWl;)hJ<;sy(ePNRqPfj8u=vfQFpD%V?BSZ~oc1L0n{s+E'
    '=inU2RRU*^Qbs$7y&uPG6K5a~m%?C|*rNjQa6XQYuRo#y0R_skP!r1W#oNmw2~sj=Rr0lKO0;&L*YpdZOOy^=bp@#V)#LX7adI2jOS!Xpakw9>'
    '%Cb_XlQB5`Yi28XmGZP2cpAAOrtIZuOtORIQ;iV5kpzB65U-xmxPXD6qbb90uV-aJ1~jaz*-LXYR?k0}I<*KKbfDTP5H|+m^|ZPdG`IyCKk#Nq'
    'Aq|Fe2jWM-Rp5oWax_KOAcROTX(mU=c#w&e8YnG6XrwW}DvUp1?{DliKi9sVcj|tT_S${Oup@uAO5qHGEOJ~xmhRywg_G^!*P<oyVPMk?@dJZ#'
    'q?03|V~i#tP`|>ocC)HI6s~NB!@nqu_Naju74w={)UuDnIWJOwHKVn`S-Lne%dyJ}77H;v>1I|3JW=Z#RCO<e>!eGWz!iWsaR?K<=P)mkec_g6'
    '5#&PTC6Kn&A|q!2@#pCHk%5dS|M^w)P<2kZoh|YT7PAt(`J+vSrhxMt!82<jX-|SRWYE=gJ_*6?`6o3BzqvM%%JXHI{!r*#!Oirr9%=DI*z9Oi'
    '!CD6)T3K&fjceC%XHEf`dLrCxA8F`~g5C)Mjuf<mMz=#mJvnLZW&CjfC|^o85N_51IrK9oc~6Nx)C*ImOH7fT?rZ}cxKHlyB>I<Ah~Z6rJ^zTo'
    'IHCxOz6|)_+b{QEujsjwUk%T48s=Zv%J7NLKES@@HmkpC_ca}|X9ic>uq0j9qN6IT0$chK<G|2bfLXr^JvUr@g9L_J$s=T&ePfu!4-kK)Sa&$G'
    'oI9;V`Nb!)_zE3-NLN{Q)^YPx_rsG3-T-|R;sES5%Ou*PH1vu!%e+3mL@F}|2^$h>3<C2ec)}qt_$Kj<?Q#w^wkX>g*<E-%I<BVPd851Me_j9q'
    '1RNY8=`G^@-Q;J6%OeD}`%m?Gvx1go_#PN&C*iWNn<yrj1cS95%2h_$2KjV|FlSU@1e>w}ot`Ui&7~#aWcuE&WOieh)k)V$WBj280nCy9xl$=#'
    'KKvxF-BvtFru_t>LYUOy^R6jYk$TwL|D*>=726zr8ous+a;W16^9Xh%uf+9LqsqFZ-~eQG#=hLu^(CF4oD2;cKU!=UA`aZFZV`d63gwP*j_hI;'
    'W-E}>U_o-Wt7b86*SuVn(RlTbVbpxpece4B+AIi52ANhBhylsuJ*&*);~43bMq$W`U@5eC4ZY-dm8mXPaX$H62<$93Az>l2<ks+PjV3BWn1ZSO'
    'TeC1-iXndKA|_gmJ+x2am<5?HtM2st;iPn!KPbs&I{$00olX7qndSN-e-+TptYbAeSL0jX212ng$3U?h;msqhrybY8wM^qj;2^%o=8-hWvd=d`'
    '@o82tctx!71n#sHy!n+pzQN&u*h0}{`^v%c7HuPteB}oi{56ZTgWE(}NIz-mB>l_okW-D*vQW8e554@0Emvn$)^21yeAZK#uX3_=>zpWg{&r0b'
    'vz9W7GEhCb#E&}mp~!kcFeTQ?DnB+v2@fnzlG%G6q2ePhJsf;ZL1BenF-t$gG$B}3l4)tBuqzz|7qNp@@cxNLQLc#g6H(5rSe}pv+5!~aa_tHP'
    '?ym7qm!J+!)nkXrSAI6#k6qLns|xu~G08j9@VOZn+Zb;W)mhV0D*@q6{NNL2P`W6x5H+wG49<XZPwfgIBeyLgcjRa<N1u{Djo3NlRtoqzn9f%e'
    'aTEf-+e&T|I%{eTUYYGwQLCBN*(DKK1`X!?Nq|%TX-p(v;z}}I?9PWQ>)m+8z}=)it8xzC19_u=F~j!UI2u-fY4NVH!D0WjyKojQl9S~%NVTZ*'
    'h_Yn76Jh85O`>u(lxm=hy%&y6yzK&uG1u5AAZ3`QstPLuPqhgq<E1qXdAG<pCPq{O<(BOP&v)FeKKGj`St|7L>&zF3k;_nn@A)R)IA>T=si7EB'
    'Pm~B`&cGJfuNE%_@EY=Z)S?_(OulS{(dX0YwPrWwgm9-h@E`44;REB~U8sh}5Q)Gg7-*j9pFiD*b+k>Ol+-niom#5xE?z^1g%+`J#p01B!CZ<E'
    'edoZX6iv9`8W&i3)>F5(1+1Blc(#Lq$)YYGVFqEe#Fwo#XajNWbK_)Qs#kciCm0g5$G-|1`}3aV1!{PHqEU$`&wv8mz%UI`zm>~1Y1lU1aJ<V='
    'wKgtt-F8fk!KLqv(-L+OmuOC02xezk$JmpJN0(}7CRIX%yNB8rXt<`fHC1RCuk#@()lVX}$2cZgL00kkH>O?&qHtpHWj*6FfUSH4d!)6@V$sE~'
    'L`fAoWDWI+&bQSom`ynRAx3fy@K~W<&$%R3`0FGnUJK*Wmy?w)6_c!z)%o^rn*FlX*!x4U*G@b@x-m>U`vw83-YTg12SHHkau#tMe>^KY>Mv4!'
    'UjL~<^|s(R#!mx2nY!A#vtz_r*_n}Ob4d@G=2T<)c=8$o6T1!0B^k#OflmXapKiO$7pR-RLILPj<VG2lhoFdF{Xq);)T;duC0ffsFAA+2AP%ap'
    'C$m*#5uByP6MSUB^olXfz}+;Y_fyOh04ou=7)uMgp2l6XvTi?S;jt{N9yQcd>=3-t`nWWnyM&5|5lne#byEVLD3S?Hvn0<ycO{VW;RZ5YJ4hWD'
    '<!7b~t<wthz+Fg++d;9?6jMANz>ZBa1-A5_oG8Pk;80uF+po<&stRNF(}F!EhqD7S$?i^npaXEFeM-Yigh~6*^%~dg_<-Q7crC3v#ss9~fs(Z`'
    '9EjbZjy#~K6X~__xAZJ0<k$(wLh*924LCop`nvg9){{0g8Ad8z>orQb-*{NMhXaAyCq--GS(@)p(_y~Tj7%srkf>NM$H0k*#V5jGKi)3i>z~ze'
    '3k`1unGD{E1cp;34*w6jv_~r{b2aX+A<zYJd#1ij9ftPxymqhZKe`pNo$dV@I&p~XhcB=q+hNZkEVW3^Is$uRwK@^D#-T^cW6_LikODeKV><$}'
    'Z-#{q(Oiu|Le85GC#0Z$iPCOYZD(&0Q`1Ojf<Vkul}kB)PK!8_L&L9%@0{^8satUb$H)v+!G!icVq<NDl+Md{g<<w@M|2$>XEfHo;x=e+^uUVE'
    'jw^@4SD^`GjDw)dusvng1dnEMyy9HcVj}kHGo>Q!&n0}LH}yA2_2JugDU1eaiJY%uffPJ!+fcMY{C)Ln2F8*4#A>&X<E{N^n`_e`Pio0*0;V7j'
    '6U~QflO(zHg))Bx>SHWvo&Ldv_Q_}uFj0dlg1-9~E#MV^QY!&>M)mVMPXXqyHZk2^ZX=fT{b{%nQzS<-GqA{N=+5P|@!L9X^>94Sl^A0@tAHS2'
    '6${IdYtU+OOEsA8IS~NQwv+Kwr*QYQ)st9N6tx9C`<XB?sQ36m9J%pP=*}?C?kx+5gA)va1u9y}PKZA^Xe18T^>fS$dpMfM1D8|tHoE-;{s1A+'
    'S2Um^T(^Yuml^s>BuuE#5tX&1R;Vaf1+BqySV{+;qG+L+ZA2L9LVO^GDkuAHhDZx4jnK#*$drkUDW}kXA<+fET<*QC9zE0D2<`}J(oE)~*xa2P'
    '0N^?~Eylk1o|;Z?hAk|#kvbhlY7-^)*}tPuk*hNLG*qqff0`-6W?IA&4t)-bbo9LWt%sq61QtF$;r{k?V=>kEB<%pRN%$;dgpr22TB`ixm!94~'
    'md!Qwf}o9T3+XY3`lh}_s&VySTGu0W>PtEgZTj|RNVIMPBy#?5#Ldv29|y{37Jcn<91ylFeVci^U-It<2#6sYOvy^9ytg9GAARmX+34n(6wO!S'
    '4lUtmh!@Wq`6VoV9?&{BfR_pZsziuc*{_@sgLt?TC1%&}kptF5iN|=%w%ik-M$*1``hTxc`}k@c0ao2j3W0B&$aH@-;#J19BV17ecN6aMt`;hq'
    '*W?JNcD$@golu$Hj>uPGTT}0o`{7DPXU^6zz?<3^RgHhnApV?FR&8mRTgxM9ZqX^4dgBD%%U_GKeAZ~G+ImsmE<|?rtDjAT=Flj8j|xfVnA0Dh'
    'v+eJKPOA;mH~=%Rc27JkfLbzyeA1MRt{;e}!JAH4<2?OI64Bi~^qCMF#%XD9OCB>h$d2H`yi}{nC?h|4sC5IJ@ZT*OI{XfI0zp0g1y|6@ex#kG'
    'UGS}JGxuYdM~&t3J$1s7$_g};;x1YPZ~u1V#pGi(QgA7*6dTx3nywJ`0-QN6YFd9Ml033Ki9pPFY}eAWGF^_TGX91VhC=^pKLM1{Oo2&g=Cy;R'
    'WAW5r2UD)x$|>|W*9wj5u6W?qJAWOZTIjar)$Sr(yhn~M%r`Jk1I%j_Cqo3IT*&V35W-HQ%HKk9WLkr>Y`18S)=wR(xCFAXHzxO*d5i2Nk(&_z'
    'V1`eD9J8e@Bo4r)DI3xvmraZL=qAr$Z{|u}#B`sny62GZOfkB-@>AXCIGwC6$a!lXytj*n__oS3iIqbRtS;fsOBO*uC=`(>EvOfBEh3Tv$UQ**'
    '-I<4ZXB3|ICFoxMR)myq?F}q=bQAr84!&5$Qk}K<hr#XVrxZ5I{8w6zr}3K2o}vwX4bB=6SdU{Dvb${P*N4)1=a-&PXzyhWQS<cZWE=t-*ij{2'
    'z3%n0E(IbOd`&MLGV+Cu@&9rNNwPZ))lONB-y}TbFJu@qNRO{<71B{P2q)kJsIW!$7M6l3jk@MG<-H$B@VpGJAP5`TwRxfQ0E$9G9s2q4@c|0O'
    '8`{KXVB3_aOF&aMdSuR0wVA(~tzPV4Da^t=enlN##Oy|^-$fdwJ^!1tMZ(;xs(mD`U&pGziG4=;o6l&Nlqi$SP$~%)#9N08xPHTD|I3av<dB0D'
    'S85unTSn$+T(@iq27&{^sBe&z4W7RGrUD?js?nEI)!3k`iH2L@T8UpZ$Q%Emh&1om=}JFc`?_{C1e7@EYZ3Oq6Iy<_+qK?%g9p)PpkIDa3Oiqr'
    ')Ed=^ysl^A$3QU6R*?6Gc%~5_iFF>(zGd#!0k6T0A5_6bF@{y(v567OKGc_7u|$xo3jO}G2^;JWi&rb^)4{HxHH;NUtu>bB6^<Dpz-!v?Op*=M'
    '>;g_e6FNRAFpp~uce6_QXMkgZ=rCxA7r7f`!6bQWQj$pV$$*Rz&XNrP=L;UCrmRF}P+D`Qd1lRL#Um1_r7JIX9$fTQ090ygsbZUE!m#0^a%M?I'
    '#DsuEwVWUfei?O1{nGb>XXJJkl6umf`i6>HU6k(MgMO6O-{i1ORpqLH@Z)$Ac7!o*LL(4x@B8Z6#K?`gs~g|m$yxFl!+}iUF_=V)nt9%9Yd5EZ'
    'N|dy9+rxsXp-oTuL~~ShM`;@E1V>|x$1DH87KsqqxqVb2tKenMTsx|aqPoA><DBR5E}ep6+Y#yPcQQr+;|WCs?iBiKw+7pbI&B`q+$RSaS_&x='
    '&lFa>WCL(z`ei5|qQ#=y>eJ#DzJUOl1z+JTK|1@0S0b$B{Ne3RTU%#E*7H)a(xEg?jg3azrZh&xY9$p)ZbZ<r!nLPF-Z?msxBhVyPBHvVR`GH8'
    '!ee>YO>Cow!?FPKdW0?Meg)0_gO-$mlrRn}1g}S!_J(W}zk|nLfA>j&W^CtWUPs6#h18Wvu1ZfDw)e%nmx=;!foM~v!n-EO9M-M3S7!1%tDu8#'
    'N1Y}j;hq)7nVYA_k&#5*T)mhTra>m4#FKTxB(W|f2?i~Oi`JQpZfr^xep`E1F9Y#4rnsI5#m9`8wUO2#7^q4U9xxwBs;B|6;AI^=05w`977YpZ'
    'Hoqz<mOhpXEUpsZ9jtlp|5-ForQYhm$j}GnE4~+j5!@Pe2`9R1{A60<5MgRz+4OSf{M1+~86FWe#dlf4Bba<*MQO*7_o8&!uXzALq}@=dzIC@D'
    'Al0s!d4EboB+a~uk6z|fJD9EVXeCk%#jPgXN%!{HRk4DZLE@ZY=MJApt?EhlUg3{Jc^4=^k=oL;Xx?Iz<i@Y{cE7Zhk~TBLXqdlxW@S1u@l-kI'
    '-zK*FG9BJHwOavwMW%&2;6YV&H5fY%Eu{+#RPwRp{{nJ51|DDEx>3%t&fUdH4bFRGSX%2`3Q3K(@Z70fkT8Dok&RLE98+QA81Qf}VfSb-B6#D9'
    'aF2MvO-}@?y$^jjq@+_8K(--uU4r$d*SLYcBUC<=-z@h_d4if|lUPA1VyYiZ<FvC?w~9UEXYaG<S{xv41@~jT$;JH0+$#bz#pprHCw~JOC3Ub?'
    '?dvxbXAp0upQ9$9k~6{<GuqR7q+4}@2I?!GUa+89n~He&gZRBd@eU)sf<KBbB>!;x(wG|P$bgPvMVTx#Tn#7%TvP!HScn8)eI*-kfFmMdto)ff'
    '^bSl`Dl)fyi=uVG({&MpE4*GsukoPQ#D%5e7-_^TQd;28nXlE*)HGVYkAR4?usyV?g@h^)HEB|-t$OX9aOkSott`|{vcGRSI5|~8{1amoXl=Tb'
    'r%`(0feGBlN5Zi~)ZN6Vi=jJ;9mMuY-6DJM2W(JPJAciBP|0B5gQ-u7!MF_>4E2t@o#g4jLyAfA@iuw7V4WhJ>PeyfPNC*p(z1xVlyyC2*>dsv'
    'oet6pd}m@+oG;y3SvYM2fHC*J9(Dxut&&-^FcO&p+Pc|#WV2-fXv!_%53cQLK%Up&0M9Qdh$lTwbgSV(lEoYsnvea>{U)}OS%zhEXbM)FDkfb4'
    'L;en0$mOZl6q=0T%PGOM8y40khX=SX>6~NHU5QE5;vIKM1Fk&Ktb(jV@MxD;)q2a${c1~I6>YoytYB4RY;cqW)W6<eR7XUuz{B1n-g`-Uj)18f'
    'A+#C*!@?}!>NJT+$4V`~pamBre%@b9@mE3slx<v*C)gM-I=Vx=*B`;-7aHbe=jRe$Xk0DO1^L6pjT(V{+3GoRM>PcrQPqp=k3!nVx=IZ!3NJ(z'
    'e#O>5kP~atykf5$@**GmjxfgF?OD~I(J<$ijeSwXb?K32u)o3jzK_-lw#me34i8SflGEUgk$UxkIfIQBphpWuK2c&zU$G(2M1UxgxkBge-st+B'
    '2ZNW%F^K*A`ArKU0BL}~-U|n%O6Sb^cx)_Dvd%-RIpu5z)|lCE(G_HJe@38eLR24t=pcS<m6pCgJim7#8fnQ)&y$*Zovb(GnxYSrzxl<W8vr+='
    'hJz?te}LI6W<5p{sovxAdRve{iQ!4D3(n<A(A`3Eoe1!$63<)V*R6Ly!UnJCE%HbbzcR!fOufO-918k?136oa8#vc!?p}UetAQ6_X>Xho%F{*X'
    '9AxCxjqzA4&`#?GVglWIkbZYIj5?<DTT;)KB;k8^5wU=VCDab77k?nFdrxIxj+%`=W%?|qb%5b&rZ(y4KpC)}o-y`Jh42ib7`oN<w5ee#scGbx'
    'u{S)9DR?V)dkz@Y-;d|~aixztjBEOvubhZ3M&=%vGQ>^`sX75qTAZoHG4s&;qbCO&<kP!mU5mN(Dk6MqJ;ZxILR<+2&UhTDuDJ%RF&M)v0@N`|'
    'tP18lmUDne7tNsPI8Uv@pN9F)7KM#(M}f(59NJl$gR9xLP^m1$OjBq>*jQc4RO2>m4o16ScUA+WIfT9G5TFey>RbsAX6qR4s&Xk{Q=?sS3DJ-z'
    'g^9X*u7<0iKs^H9pyowcE`5G7g(oysonp_I>fN5iC$g&9(0j3C$)1TH51&Ig4Pzu6B2IU3$PTi+llAx}5A*oS=+WBlvCzr9Jk5<hy000rG#BcA'
    'BtmUbq<bW`yf@`Heu=5;4e577em>GW5B3>OZj$Zh!waVF6-bbJoj*cZLGQR;F*_kmC)7$cHn@=R1C+Y}#q&4tAdm<#n2yL)0ncj`I34?mjomIa'
    'qsm*>4w7_~)8WNi1D(396MFsxXxa!3QSb9MkKGh;D%aERl5X1;gg&G^?Q10;w%@vllM|gm&DbhW=!rzri);P5piMjUiz$aGt)McU?{pts8`A;b'
    '!dQ1g5eTNPr>V^+$N)uMLAe-(fe1Wvoa}x*)pEX?=M3YO*}Fap+s$HrN~7e|0**Z5(>bGmP)*C11WoHxEGwxv1qrLDM|rftFOpe?ZUYksBoNY$'
    'v%g}pS538LVDqe$mUPVO4cr+AE@p^3zZiM-?$ib`pJL6tRuOG$)>rEh)zN98?Tj6~cyf5ix&n?P+y`=%EGmk3VC!zK3P(TR;4-Df0SW8=|KyE+'
    'h{#_i`zRCia6NPh_EF1f4qi#tpNstVH%yIxkLh~~B^t2uYb#2=(Zz-fKYf^SYHIxQ(+7hkj94Q4mo7XQg#Ou@Uv<tSurV4Q45#(-<mEG;!Z8x<'
    'MM|n_-+PCXopZgK{~c(PUeaWjRypXT^5^e89ydbDaf3i`<dM>u$5|1^-GkKJ%;MUYTU%V|0R~gn=55`JIWWcA3QID=S+BrOtzWQayd=Hm4Jd&G'
    'XViXMBli=vCI_>+zcY=u)^mF;u$j;Lkr8YJ9F=gO49N4|L8wP5|6xzX9X>2%?Bm&?)Z6r($Mybr6vQpEWR^ww!23GI0nij-r&5zH;#4dZblVda'
    '7Jc-FO!Cyv5$uEXx03CBm;SV+rf05l`r>tQ2L^H9syV8=y%IJiZJ?L9VX^zwj36TT83xq8rr5>->76KtaUP9cu^|N6N3Qg&#wAL7`xiqYGGU#G'
    'iK@?ocxF8et|$)GT*M@z(F>K~MFfK7kE}0le0I`#e;9hKn8X)JZ<*)tP$K5Fv<eqRCB2uI!;P)A>QuK6=@I9AtVX=(r$(WLJ-_Xm<*(fH92Pkk'
    'RPtr4Q;uEKNRU=!9U;*k1t612bVLLzP2uZBUI|O#SphGBO_h(Ys}n8+x6zFLUbW;-t9raNJWi7of1NZ!r7tpOSS6sj=xGD)tbgC{di*Ua;8mnM'
    '-Ca}}f&rGFdt|2U(w^~`I{GF=YMD0I2rJhQCdLK`=7;*nS3I2J=hNJ8x;aNAzuP}rOx&=BT#oVn?tYKGp}%kZV*=%tHs2vK`5OUdezs(SQe!4{'
    'W4Ks7{tL4zf+)F-!l2q7?{yoWjk-h-XkzA;X;o8-ocAMLE}Sg(Ax*yllW1D+x>%eX10nTC6lB$*w3pj9gp^9W;RX{Dne*BwFl_fWM~1e2+kq{V'
    'EH(T~T@IHjKG0aBLMh1ImD7&2?142PBKA*Qna?X1Fvjv48=-^dAkYGYPb+~71ojSbF+E|vFI|No4T~RV29@x&yuwhi2Rih(S|t@0GCj#8d`&vD'
    '@eb@i6GPA5^X0%&9O;Ta%z>UKpdZ_j%W#Y(EKQ`uvpg`W??=gU)z)`Fc-C5N=hpdV;>~6j{cOy;t|fBhn30OGcXZ~2kxuvbSimW?4Rslnud0q#'
    'lmW%TsZ%nXU=FBF8ncL}NCq~^Cf>}L8cx@=1LfB2SYgflZUXytO4z2*K*l)CdVxw0hy2HtkZAUsN?<R0dZN5A|2(WooO$w5Q6_AK<}O`aDj1Ng'
    'T|<`jGo-xWJ-;q%p(9yi#x@O*7d|M)M1DPRH5I+qRgsZ#7}J9n<WW7#aYSRR=`h%;Rnv$N)^#_8$)@Y>m)eVzT_)-`Yoy+a8WVGAv`S6DEVso='
    ')Hc|YoJ@Z@l(I-$BF(Bl5*Wa(YA_NYc5dA_lR8`~O{YZ*ebCAnel|3BLY8m~F<uKeVfMg;AuDq;7g&03t$|}u`T><_V3h(r1$1&}!XTWm=gw;v'
    'hRBu19K<ie^VoEExZZWj{nOLa?gcQnPJ}?|{M=_`qd~nnJN_o)F>9f%O{Ix=SES%v{1S1iR=n#KRwHhWO8sw)f4gvB8s8L)FzH!K?+;p`no0B&'
    'P#fGK5^$a!m-<GziZHoWKoI787{=;^1~^3<L}4bbN6zc_zg3gfel*nkx|;4qR1xc+4i0PBB<}kr^4VlLF;RbYxS7h+GpIL3p@eqzX8ZL>ti{C<'
    '8lWy==SMp{b9F$u!7l@vY`G!?LHpS$)g>MrUNze}*i?fPN&ELsqrKn@PdDUiaZkGXY%656{>oMbUS?Ay9Y2@W)3a~qZj3?D{!w*H`I#kF7-bRO'
    '=+A?*;$4bg6sZq0`VktS0)~0Q-<I{p;AioLw%Cp5Xcbw%-pha76=^A6PHFb|UAZYO%HK>7RbcfxTv8qhBDeyTJ`UeA*bXOm_k{Ja_lQ881Ptcb'
    'B{PS*T{k!WihEtX1mK*~hh*N(RFAhsm8O-dWZMEKmNl$P7zSK9n^^f}m+=6xu|jRYNMwep%O6Fs#XMkb{p`$#D)StNfp@TSl(b4dec1I@oG-~{'
    'wSkAGtzk8FER*Mcs{2s|FBb!_6mr}dVj7?B1BJs6ifj-zfwFWFL76OqN>GX+?2s{Bj}*rORqNuQctP5=98@61u!s2Y3O!{-V0mp8JHv8IqKI^3'
    '4GRSTlzX9!#3~OGy}wlVu^F4fH<w6;$c0x?`9O(4p&mhZAnQkJ9X<tDlHOj(po^V)xm~@@EPf*e7>la=DW&tx$Mz{rl<p77)w(i7M|zq;5tYx|'
    'Md-pjR}@IhF{AY|6TFa4P|mV7%TBfhS}%CHnC>fa=rnWl1V@3|S`N@J<~lqf>9GksGe3BiI*a@dIEY?qFC&3!T9G*=AH4tymG7mHou`t!Ko{S8'
    'VNOF#A~gQm;LF<?j}W_>aVuIYXVRii>WO1HV#U{WS`OAYKvtL<+?tvt*+y_IS>DnmZ(0vI!2P~bm{7e6q3J4rhxmWK4u+d0xj_ZXf~LhjP+=93'
    'qP$U_RdCmCmSN}TL)g|PZYlBi(`ndfA(7ceVdf8fp~9jd-E?8=+#RxeB}#*RcC_8HT49LjEb<J8iBx>Y*jIT4yD_&YoUd_L8N7Y_!8E334hJLH'
    'YOZ=m)dk!IFR6(A0tAu*KB<^`2S+$wf>~Tzxvw>V-X^M3AtLgL8V5N$UXow-lVS5CI$V+I+f=vj!_G)W10V9yL{{3{V`gbbvr0RhwKRpxAbHnm'
    'a>OrDnfYt`JyCV`FaYvDzkvS4pP?Dxy_q(Voh(C+>U3L-WuKv^`8~nr>>jSOEtW?W#nf&C%Ov=2+rHA0FXvVk%}O1l(_E&JDKW+F!M1+SHzhv{'
    '7uQK&ImA7%gQ0HO-TZoFyP!jBgLZjd<r@yd_gK#Z=Kyn<$fM$<0dF1^$4v#aB3>+|mBU!V_rv90J=f0Ii7Y3MPQO07k-Bw<Tdb!sP5lZH47zt*'
    'bG+Jw>8l8VH>7D*oc&h16Xa9dnm_(5=w_mJ7UqR*@=ZgOO%U(rkBWhV*Xp6n`#ttTzdIu<y_5`G|JnO<A+(+zGxIixMgZ6PW)*_|;tdD=KdecZ'
    'a?S@+oZ+m!g#?3x5-IO6T%$%+q+)u~8G@32mqm50i7=&u$*4*U5IaCB(B~$+CH1E5y7Wyg6(m=VP(8)MYaIAEk0RXekY&5>513D|zb>uE`E7cI'
    '@$;K!zJr5IL>Gz1Hm)o*lEnCy-)}h|BHOO)AdefjR{c$F_DnDZq1S)l3u%Q3nZI2hCuK}5RIvCxpK_5SgWj;i$0I!Gzn8pX1TXB`NRqDDl_fBB'
    'b>k2zxm0Y=l`s%h8c>F=^DkrYI%g+YPWWZQNLy6+P6R@wG#JpL?!!#`yp4-J*W%wOHc|rvUlQVV6N3q2I=*Kl#jeK2_7q7||INu>pl|r$-`&&B'
    'Wc`6j1xk%1yVbNO$9M6chLr!p<yCvFs!m3yhr;yL32mZ<nDqnbOtS^=@&9%;ariY&cc_|vM{K1ZlS?+2zJMyw^V>gCO5e-7l&yy-A;f4Na%z&i'
    'j6|Z&#l|ERO`s%wU>LHO&*Kkp;E`C_r2sq2lQ#<gw#=<y9u`!dA8=*JyoS6M2L^95Pg})>19}#DFM7==CGlztLjaZ!9<mQk^c8U*j1mDL@soSb'
    'IL1GR9?$S)Kx1R2Qt?QLT1#W9B?J}%k?RydVyUnpU_a_GVUs*zeB5c^FtEf*6qUWcR1@7WOKMS2vXpPh$R@I6x7sz2olwyhz6{RlErA6ml=_<v'
    'Jx8LND_mt?ftuF0P?&D}eKN=rWj;>-6n?uM=Dr@Fh?pr`5(%bu2Mxa6F}(gGWqHG7>|yeiBjRyU>7e03$s;;8xm>Ynqs`w=$lP7(n9jPh_h3fq'
    '?u*C!M|NeQL@*3%`CrTZi+^x`mKHMcDS02w2#jE|27keta}49w7Swe^{H|aS$X2tlN>L#<{oLp(6rlq4@abyL5&juopJ$v#D8Ld2e2cCz8Z>eR'
    'H?)Hs7qqGkSgjrvDzc8Q!iT;6^l2vsUsBDXF2nK0Q$$2mv<KveHwVI~F;NmA=b-}-S{e(wQdy`_i~oZy2r-XzL@C`vio0KggJd>kQ03@3MF&!S'
    'eV+n*Q<U<S;?vyW#rtE9`v(j2yGnA10%#R6cuYXWNGVTA-q2JMnrXJeo<JCT&Iogo_=y-1#f5)#REgwOTz&1<7W)Stb_1!-rT3i^NEG)?$PKWg'
    'pYR^JVbL#`y{wRy;UAPSBZAM#E6YN*P|oGjAk@6fr(3%WOg<|e8Slp&p+CZ@xEm{!S@bOv<<3QFiKhjMeko$`Swb*rQ)SyBt>F6VIvHs)*cQO!'
    '7pI(o>YB}44fJQ)rYEs$v-%o}rdkRwC;^{Qj5+|#`@>trE^zhJb@6oz4<<D;uQdD2KcUAz<PwdBxl~{o5U>C62x|??gPN1s0<_A&2ggxpY%Uy<'
    '@@gVEBu*liA0El(_&Pz$(o=IPW}6&8e=5a8qg4|Tc=f+l{i3IWiB{Z_(R$N&*SfF@DBF)2ot7*h2a7P1l#1=m-4`TN1Q_Tqf!i;BInoH-V-x#g'
    'xuRW3fn*4S&g?ieNXAgKy;CLEl+tc^3jeN0GgYvV3979`F5R{)GjBGBfGjXzHxoAIj&LnSFSok<nYuQd1AjM^vk-QkOJ^bT0#vJC=uE>^H^{_M'
    '%+5X$$@!^@Afzd9r;+SJ^bF$t2upSN;gTf~QQZN3y}#G0Hnv@c(0<;{)p0+pLh*u9!Ezy5zdFn?4<9)Wp;ZiKW<v`x0N+UZHa);<z@JJpvFD=p'
    '^Mp&R4<T5l7{Qw!OXQJ9^gYzDLbF+s7#RCw8xSu?7xhE+=A;)qqy)iWezh1<(s)uEVwU2)&+NhGnXgFeeS#+oywQYUXg!mdpCnD|ugj`RsvL2d'
    'VH3OpqJ9^s{zPQ&r%{q0!G6aQs*k{1lC@y=>k_%c9woO)kUiVeldYS}IGww2nu1ejy<rB|mj?FhkuZzae$7e(V9as`HF<*08@)}h-|rKRd~ciU'
    'SJmnB<w}gY4$G#NalL1FV40>h(5B|HxV>f+YvNo+9;b)I70X_6TDMX>M?03=)iAEA-6@jpnHul1#^lL~L?1Xa$}`t$vp5F0iPmEWAI)%X&8k36'
    'B{ERFd5>qJX}Fh*GnXlaTWTUlF?Jhb{OaiS8dShdnAp){x^{MQ@hF<-crrEd*hKWR01@8ilcH8FVcye|24^^rWf%^QRnnPG=yJngmO=q%NUX_|'
    '_L@xDxossj>(XqEe?_DGKXOt_omADnwC{A?7OVeJm@vpT8;0?PVxCytUT-QP!O(IfMD^np33;K1P=WhST<+nr-B+2gZ-KK9!_YSGQRz}woWg1|'
    'qLytyf2A<^MPU9)(0JL;0DX1><*7~6>iyCsk!A5RDm`?tKdx&akPMVE=V+g~h^1FS^?!6BFKX<)I7OOP9v;?k-PQLkp?hR|>D34_=jOHGdvV5P'
    'Gy8A5ap-1s^zvKF5HS}CNEg-|97&6>j(=-<X7|r-c61S^Hlz1Y%1Lzj_7Hi5Qy^n#4w}r%xEOVUI?=%c=*nWnR`rWYulmrsYKSzBYMG2L=J6>^'
    'KxCf&wh??7wYgG!PqRk8zJWl12Y1F5U4QmSS&b=r2IjJj@s2u-qASj|yU&8KYJq(ul(jGGxD<o#Z~Ww*J{9#)`kdPwnFiZMp2MS1uG^4U5#Fn8'
    '(1Z@<=8%OvrpP}@Kr%1T-AAyGyBjhHSr55*{(OLYQsrGa>S*D)jl~$f7)m8@#|dRaf_II^XB(Vn9VCoU%F-9;?M$COvL@@sv1iWbgmDu1kv2#i'
    'afbswOkKN{(OlNX>1Yvn^dg@*Mj6G0TkcEhp@h3o-zR(X;40~k?R*%UgIYQ{x93g=bS}|VKOqA0WMsW!G|{P5gjb;Y0hDm9O?5!4K^`+>*a%CP'
    'ld~S9vlk+$Z5LhE_*W<HmWMeon~(PP_6+S=7fISPwzM}A62SkHJ=@6mKx?ppj1^z5IenIJici7K|3`8ZMukS*STl36ya;ft<e%!hpQ_@|Y2seW'
    'rE=?E55jr8vK-jy0|XJ8Pw=j4D)|G|NJub_Rey-N8Y&HBN<p8#y5olknm(T@5&>=M02o)n&{@-oczj;GuBGG|B+uN8*~mfhZ5jc>UXKmqlKf5t'
    '_K;>zTCBO(Q`%F8s^kJ_<7zZI`ehzVs_H!f!l9OjrEScRbgpb)iUs#b29UX4DJ_o$$kz02t?$w)aE+K&|1VdlqpBt=F$QxF#$|YE>6dABf~kOm'
    'q^|$Lb)B7PJKTrlH$YHuo@CavbIo|W?j%p}T1>;8E#{f{uHb751<`IC=<3!5gmUFV!KKRn6Xb8dgi;K;`G1*!{GiQSHP=<#eOk`qn8}e#m$x9v'
    'EBQS#`XCCpxuG=C4lJ8%SVh<G<!<}=wE<q>jxgN8JexaHAbv7H|3+z>caE4i3(DBVk(;1aJXuSV?i@V2UCs-Rbn*}IH&lVO_^LF`@crCUdBzow'
    'D!<Op6H{({9m=LfY?KJKBKf02ph&Nkx=1R0fux&^)tO$BbBaZ@+Dm(Y-H*(Pzu;CpYq7hpDi~YMk0M0*c|sO?Wn-_RB$g$#wUjKBG=4BoyaZ&;'
    '$`3kUt7n<#rkh?Fs=Pubs1eXUQFJ6F{Fg~4c$u{06ncJl9=+H(8pnmt#1CzLHAf@;y8(B8&-!Y^sEaP>1qeoH!%47%CH`!qe?wy%2`lGT0@vz#'
    'zpf^!fso*YKJi1|C4^2&?&K0cvJ%`sZA#iZji+GZ;M6AhF5cmV<Y+q?KjZiO+;(-?hpGH&*$XWLcPF+*zU1FC5Ax{o{J*j+RPXYAC%F0}G^07k'
    '-b14St6x5jyT%PeH7wa7K<Kup*jUt^#%$SJ+AIni)8wQM;5@ff+~?f^HG`5~7jS1D{VbuaN_voPwtrUn8#KjLP=_eOaF0$K-LYj0L+1`;&kb>J'
    'w_R?$U#T)TxH(MK6TJsSfbo;>nfzvpN{GF&?iPmgrf`NpR?9dg!SsaM`)`W^t-Py=H-&2uMj_;jU-FB$G$^5+W9_kgrK_IgQESZ0?jRwI(NGX^'
    'a0cU=+n4Gu!R;nAYPZvf+ui%@=c-UM)FqiPRWYHsH=+UUL_nz_pp04{enI&m1U}?#(}eNBzmq*MEf$?u<!nnKJUn0B3JKV!PiaJgs_Kxp^hE1W'
    'AiIudY_zTZd+G62@i*2?SfzB!6`Mr34WPtq3iFg{>Oa)au@n`VFo~exhyhwaqG<!{+G%q<E0UpHDckDYP*RV?*wzd8RoL|&+m;eAeKnu+mc0ww'
    '>CxIq@}1J}8KIMu6ZeNB4Ww{+T;u`P57ZsOCG_i$^fECdT6xrAwJi+^q)N<|8UbVh$9(e<zjN6IWX9A7!H=ZM?-b0JIEsUXNSRt{ofpd4dWz{`'
    ')mTRHRvDJhjEs}haIB$T#siA}A#hY7*|3*RGX=LQwKbpx05=jvD46J+X79n*L~PJI6180Kytv9-+~h#Ei3Yln8_nKPytg==l?t{Xvhe+Pp`y`w'
    '6=dD@>pz{178yt3t2*@6GtW&9aOx*}m9K|__(ng+)1-v-ov;MNc7e;i<WK>%m5i%o6E83G$2iL%5+WO9`l8OaZ}MbZPIw5SPme3BfYIkV5QkcG'
    'I2VRMc+<xFi0VTNd#i`rWH@qe@yV-7yZ{%x*d@|uJtDY_KmGHzLTag+8;y}!BX#vQIFZ#nPtIIQOPpgW%+EauhQ6KT4XDd+J<>2WDk^*zzU2ZA'
    'IA(6O08=aT14lF4&p_ffJ|f)gRTP{Xez;RCgQ_=+Q^GZZ4R~I>JCCfL3V%RJM@YpKNAuCbZ<kuDBA`e)>Kb$9T;TQ0C3(8vIH{HytJOu=eh-d8'
    '$;K}2V^LY;SZ^LbaV{?bX0i=}SCYgBW3S}g;<_key_%)fhq}fpVE~d}%s{o~H>%h8Guoqc*4bi;2pLhsPSyeBIz<YMVS>?!KV+6zy)HU6X9Gwc'
    'eyN32>RDZv?eKi;Q|I4Q%(BV@`n#ule)D*paOgftH71FL!_ed*3?nSKcoF`1$;Jzybo&2_yDJF4be&wDxuaqyADxVM=KnT7d9}Um0cm%8YD~2<'
    '@fy%bkKvLj$D~M@I9(05RgsTY;(yk+Yn9oDUBimk_%h0UK^S~Mca|VE;awNRt0VV^>ttH!>N-Z$`}=f!vp9QAd~>^cdpG3BQ0?UWE{A{)qj=$h'
    '{+!R}60woNY{Tl}vR&Spc)ZOn=qQ!5Q>es$bcYeo{=;uYlj3Gn9H|P=_b!8Q)7)Wjx%IBaXm!A?Fn|3|bg}~GT@*R*3eL`$0JW;o6@#W&nIx~k'
    '&=+D-9S%N2QobzO9A%Mnz4t#5>!d+OD%y{|Y(hMB5t!4vb7g1}+gVykTpE(oh$3WRC`D2dD>zc(fdD!J;`_?Y6ghx+FV3TvhOT?6b1+fu;(ku%'
    'Lr->#(L>Ah%7U*Lj;`UNl}xU*ks789@5l|$AS=V^oiJQ&wx^Dmk#Z<KyqNf9p=wd4>iXRe42EH`_xO5gsDe8anmsn2sd)|Cj{LP8psTf_RU04Q'
    '!pjl0h`2BjAb<>S-@gXxq~?uRSDna*paOY#vGEo4Yi*IlXzgiCA9*&%&?3URJil;QF2BXesG`68;UMpw3zH94z4l@Ry<2?JYMEOgW@834L?s68'
    'O0?vdHqje`;3DP%P@Aj>n_J+Fn00PT0!<W$=*4IKUldZ6F{6WgdW)?Ai#6I-24gV}DeJ!B;BhTL=V=awx4!yQ-K(mPq2qwS9gAQ<>97N;=o{B5'
    '6UX}*tkh#PJSz_CvXzGCQnA%MMW2ROfR{bV1It9^+Xh=AxP@UkfLG}+BBNlzGz)@IA!p}2Hl^?X*OZ;C%Tnrvqyfh40)G_B5myq|Zz*2HQbKSD'
    '_P4ui5wh`p?c_py#VDeZ2>N^{4GhbQpuJ+JFP<jwiwpQEGnOm<#eNV#ctG7Qm{tOT|4P#ExtsnyX)Jmp5c&*h1!3Am5R!F2zi4@BScBA=1_e%q'
    '++<O<>!-T-n(UVuy~6Tc2p=j!CVHsXAq)?Q)>%b}0;Y?OQy{OWNr+b>`#kStK-`z8M@y<a9l1{8++BcreiY_9jTr%M^{_s?U#Z|O8xC}IYi+Jo'
    'Bu6j<#x*KZE4H`NC7~Hxa5VCuHuhZbcqjp@&)ZzP2sm}V7nx~=()U}!=at#uCI?+oxAx5s3x6lmXMcE!#^Y@1t8MvWOZ;=&wT`!*av1N8Wm;~N'
    'ezLEFlr}RxFRx3!`C*wl>R4gUWqWk#^Vc<I#sJ7^LR8LWeT4DYADEhy?12O_ak!_5nN9Yb;4C=w&*h^ySkV}e=4jdFPw8(87M&$DD?CP_Ypg?r'
    '1qV1S3=OOA(89}O14cvWP@_FQ1^6&Nue26c1uK#cT*NjS<Jf$NLq)izx+D81i5a4DwR+{%JdCN)N;rKA)EK*a)97IC#~Vh&l-=5sw>nO$08)CV'
    'Dj$7wCgE8()kTSp7O(VOO-v)qq;84%kY~-rWZNGCVm6?cf5qICY(-iL+i1l5b-B>kz2n!aGJSoDNCYS{LCS)6+9w6{xH*zr9a9mi$+3Ijm+VKu'
    'Aa?OOZ4VhWT&G|4U8ukJdELeT4`TRdg(6RfJde$;!GeIt(S;FY{n;QF>?shf9JI{^S06i6qj^sAPsZ}JC@PW)9iDZjgeeV3G>S|H`G9BQiEugc'
    '@)jB?DLG0tmgfCHFf`$?Y_%&x3IGr;#`M3rnZ0mcymhU2Pt=Hdvgf>LEdp%EF<?LTV8XPo2&fbfia{%AFdUq3C4#4NC!?E7-$q>RG>VzMUdD=Z'
    '*R2*L!$r*Jo6ub#u%NKX3dQ*VlWkbh(s3$5{ph+xmAGa&C3sO}B8bPJ2ACUAb(~dClevLQyK}R{aJ5Kl=nr9+SX<k-wxk=$#Lwr~PH2(m62*x|'
    '{-I|W*`z<H80)s?<)mAM#m~>Jsyp^x_U}Vmee17Oz3>5`>xk}X!I9#s30)&3d&Zf8FvsRjw2~Ga%oz%4L?Lq2J<n6lj}4I%2cb#`(f#irWeW@$'
    '7P-ik{g%!Qi@%ANNlWpt3ONgYD%oBjYGx@d<2F8O4#k7-8hCl;3za<rDrD!3xbkd|QiGRbAf<7sG*d=53w|c5(*Wu89Hmg&jmVKQr-DhWI`qIO'
    'y91rwXv%E^I!P4cC^q^f;FE1FvyRPBF7?WddOpg)TG;rq_Ah6i{nk(c?c+sO+!Y-mZh~Ni-be(>qg+4RhSpqk_Ll-3&YWY)ZpD6E!*#bfqnV}$'
    'wgitfou;+VimyGptS`fxHG-X~4GcdDTOj|dY=s&_beDF0b5>~*T_&Zd4}6x}Ths|t=D(eRHt@E%B+S7d+sO3~E?l<MHAzw4#{CVHH^|pYwmhmx'
    'LF-WM*_NMgvpzj?kyx{!ln&cgnt$U<Igb(SiIMR++PYk~eIJ|;S`!|m5u>V5u#_yprq&|054skC8^(9}LK6yf6Qr`q>pc$gczeA(rTRkxtt~o$'
    'wmSbF!s+>C895QH1szr1%y6;UOHNyzpvEDLyVlCN2JQ&bbC0;56sEoLDTEeOk2Uq>V^3LBJpk8R@2E2y0RKTsHOboen2ZQ!y6T-Lmo4KZ?scCK'
    'fSi)M7?mI5cOq3^qnp31wn%x3V$Y)m3*$^*$psBPr_e2twkRiokhG2vJ=#$hhSBbDJOH6381&HaL4XtBzy973aq#UXjioo8RQ~tMaVoZcG7fo+'
    '24#ozts2t}rKWGM%W0R$)NW%$Wb_r}RF@$|`x=z{9+Zh=daM?n2x%`8b`8e4W6Ya_yZA7Ou!6pB;6_zHUutzFb2J}~X1$KNC-FlXp4O++_LB|r'
    'mgY>gzoR=Y4)p!6$cAMf?>=@~czvHVV(C~<wYf51kL9An8Zf7^0*R@Ocv{a<%&iHM=v~Mih9V%SVD5x_>}rVjT9>krCHG+@goo$8b#V(wKA4C~'
    '#)W6AI&E_hUKwufa7kgE&>h#kFgH`ACI4pfsyx4GX4$<jTmAy>F=<+T@B-1HS*9g7m#G~#V{p<&4|R}tf`TPpx!&MkGrJj6OnpPcW^C}C@d0YG'
    '##8kr$zmJqvN_A*?*>;>gRb*;qAL;c%9l3*s1ZSJW+0{u`j<@OZx)h`Uf*N1a!b552?OF=AYO7ysXtZ#JPe@@#f40KzM5316sazMYrs1=OX;$m'
    'yung|ZaN_w))d5u;AJg+h*#UNO#mgy?IBl4cqbC#yq@#{ZO0K7%C3b%{K?jD>lqPM*9OWE%9&P{id1{iGw~mvz@$BwR`!4{5_K*gkTx5sReqRl'
    'ddr3Tbmp34S7gmeIwk3N-U#41+`lEzEE6kdDQ?T$`!#F-{>ZQH*{x>y{rdQDtScg_l&qH?t<cz{yOEJvYqml_3gg;a_ooD9DHkhQjw$p|FrVO3'
    '<G=3PKcFFB=gAG9pJ1F`GYb6jg@mb1P_qi;Q8g}F*QB(>PEr*sDpKy<PaM4_;k~=7+B*(oP*~Z$<zdBP1KGiGe_KS?ZsJGcvFdC>nhMqH$HdrL'
    'U{Y$vrFZdxd%D!BMjVoF6C@=nAMQW(fZD@mTfN~X2O0>i2#H4aqEC<HERwk^z$jL+eemfGKI7W$CuQLbu@$s9xFJ5PZ4Qg(NV^nYLqSKO@RIJL'
    '6aT^hp96WFOx&p|%NxW7Hs)9=M@f2?cdP{+#m$U?Tsk%ODt<aLM~Qlk&U8vDydmP$=37Z63`|(y6*c%L2;PdG)!)?kz|iUCG_?^+v3S&t4kp8p'
    'b+p3gxm4+H3xa_ksX}j$ySe2S1i8>grSv2^P1&i_5=ygiEJ+I=K_&t9I1KvM$d}La6jqS$5r;QEi_aIc>UXQ~R4Po*rynk(=$L8q57?t{C4(zw'
    'x1@uI$@boa;_Xp1>~gEqKDqe(d51t1Gl-J-%p#7+kE~JWJj%+>lK+V{SO1Gdk`l_3bBWMBpCXHtX`FPuU(aiqha=i4%sK3OC;oY8rCX)xJ9V8u'
    'v1luKyl#T(fVsyLC?iez_b`dta^4@O2}Q5sM2Qr|ki#A`=SO=Pe_5KA_-k3btY0^#DmZtZQanY@49KJ2<|_}qr`;MbEQGu070d+IP*EPo(PG~)'
    '%g9th7u-tUq<<)Q7;T#W2Ne$4A4vS$`ch~nhp{X0#ee?^Qz&G#!i4Ny|I{@DNIyx`DBbEHs)2=_^P_|p&Jh+Jjt9JO9b51BwEPd;Bw%gnKw$1W'
    'Kk+}EAn0<3&$w*IS8>drrGnBUd(CIZKjvzVf816GuLQ2i%2RqC;H_Sa@v@3}%)Q|WdIh)92#a=%9)W9bUW2yX^tFFSq$@2H?5(&7Jd*t5b-@D3'
    '3>!hog36X(Ikc8kZ`3MnpAWE2s(V?=t6>>XNZ}bWNSSh6##!oSBkn^pC(FlyJse8_7?>A`Uc%up2q-G?^WB<8zSrF1#l#i9>oKJrVU*8hWbOY~'
    'FS#%rH&IzJVg?ajb6!f;OtVxh?~9#3N8G)V(07^NR>dub%;f12Pk39m><G#q1t7Y&mnAmAM^z`4e;`#+7Zwn7Q+*Yq>d$vS&C{|^51~A7x>bDq'
    '=&h4|qF$w7Q}n;Y!nR0BjF6N7GJAeJ{`_GnrGN&~_@<@c`#bC#mg4|XZ5DPnM9lAWKdX%^2RMG;kj?>SQIq*@rFF|-it=uVLf3hs>!a;y2#8_r'
    'l4iXZQ5k~f?#PV!a@#CyoL{Yb;LMmX>_W9hXez(vkNDQD$SA5Jw=zA;?5E4coevM(QuUN(ApqU=4a=-(<w~{E%fa*W-9G*KssnmKN@q2NFkVVk'
    '5bU&pVXqH+06{Y*EPi0IY=$ck+IElUZ4|be<WS`YI~%-cJ!1@C7$fp;Hv?}(<(G>Mk&B>_&DGX(<}jhV(_1q{l9w_7P5OU}(m7V>+N&G@Vf5=l'
    'w><r3+vk*uN2p)s5tad^fuLV@0z&`8biqcJ@<3E?-8<GeSH9WIuwF{>?bIjF2;G{&<sGkK(-GDj<xF}P<5x~<OhO4YlicIJl2aRF1~?@V1<$1p'
    'vn4Xovc)r!XM`x2NSvq_&M5@Tx6bwB!bEvy-2{H1<h~+FEX9NIxXC@00?yj{D@@s#XRG#sZrqU^zXz#~xD{+xL=Zf9zp5xmww|)qyA+(t&rN3A'
    'qy%egOIAPI2>kYf=33CqkN~@(z-dMQlU9nv{?&3i(2I2lJAsRp$aUsOi9k=33c|1fS=-tr;#m&$3}gJ(EUQx1aIUnO^69(_xPltbQ^1}xMnTUA'
    'U1n&BE4ErijxMm}T?9cCAb2I6Di26FY<ggn<9X$(l9uou7WKEweQs(~ap9DNNT7rFd`Iw3Rln><)$4sp<(@81E~1UDgIS6_`ZO%Yo?)<f&dDCD'
    'xfeT&F`_M2pRR@@!YwT~9;J5%>dwYms1Bh%)W_RgoCmcpAz}1wPd>I;^h>_E-e&1s)3+lGOUr@)GvU=CvQcEXN*kMXedah2@2-?q1UgS}15%_;'
    'ZewI+8+87J?S)hydM%+`8TZc#GoHHpQ+29<MYgddzCzu+ZbCaqIx6|%Eo=Q^rw{WaXm^_J>TvV{ZGA@%4#Tt3ZVV<LY?s{QUo0QlY#1om+2daD'
    '*c0yl%-(xTv3tph^={n}f_&%^sFpxCWuyCKzg4g}xI?o*k$Z>{vT|0QNoK~=LjE^L+nsq5{)`9bk+zfU&xY#N0;mZ8x<AM9P`HHfBKj*53*aM1'
    'lci9fCq3B+@kxg<&Q;UP850$_8UB4G?3;8w6BgtK&cW^#n4uNMZ*be3@Sh#<X{HyN5;L%t$Ndnwmw~(Ksi{|G3Yv~+qP5bNH(Mijap2y7u){fJ'
    '3JaZZg}=seScDA2w_GeTY<vF!=I|Et7lv1aDk2Okh;4ctge`7SdMJ0_(dPG%L_75TaN%0j4+jo8&vG~WDL)|SqTmk}phUc}3>>KY3X6OQ>Tg=D'
    'P|9LPNBEwKYkya#)evVScLArJS0CP$V}l8KPGSnh`P~^eUfvce^2HcqAIb2b%wZ(3e$XO<-@LnO&W^{V@2UMr!V|8KQv`|=Q%HU81fAo$gTB4g'
    'xU)#6O~tns<fYV9p%2&R_2ls)y<s)ttVFnLs@OVV*(sMWJ<ckT3C&Hg?^5d6uZgwc`(y_LBy4Gw%d{SQo(R%<yE(Qvvv?ws&?~pPcaL9KZzjI6'
    '-%*4c+e*#Mr0xvBI)V3n&1ZN+8c~CO(Q8J}YY*8)?m!c#`(2VhsVmoi<|kuW1XlN%C)j~+8?G|_RR*x!n^%0)HL2OP4QRvuz+|LET<T{r!TH|$'
    'Fqbwc&GRD^K{7mAa)%(EAx=!$_*k6ibM{K@NdX+b&NOr;I|q;;j8WR`VImJ*J*0>~v1q`)KN-@zqD%GbD9}}dj${t-V&=}lQnH0<ns(Dm0=-~`'
    '0lelZ=JBN&)MF%f+I9)ZQq8QV;9YwGq?L)g!b;7UtzC|9)&{64rJtCBH(Dg_bqagFirlV4A{}FjTdH;QNHg6u9~UOi6Hk~gQQp#>7uK!qMCoOx'
    '`4#S_wK_36yJ3u-nE?TsW6R;a!LOBTtUuAZ*YptO2_QuHW!+gU7`-D3<u}JaJ)vr=q1-P@%DTU7wHBK8ZjvwEWw2==B6KgQ<tgaaQ}Q3;O8l5f'
    'x9JUl+Kl2?r;=M~6FHR=e1AL}nmKrb2~q6BA`@7)kvdUjb*oeWr8%s6=28~pba}`@JFPCmo3VC3EXXRaXoj%sR5C&moioek)u^Hd`@#%RJbWJu'
    '#~}L_A`DiIYJblvJ#uNA_R7#WMwY_V%bg8tMhsYo;4mfntJ$4WUA{<@Y&FOPn9-atQ~y0;<xUIMOAIY>ba$S~y*dl+2p><s%~)Dq*LD@Ti^aOJ'
    'UI1uiu@i(JrR?J8-XA_mu|PUg6-QXITY>DoxjOX`!PCAm0GLBBLcrHdU~-stExphubU#aY9o=nSs(#JblERVI6%ZPOo*Orz3W+A`prp~ve&Ey~'
    '?IH7FH;T<r->Vt~GJps8QBrrg$*Sd`YYk4?v9Wm4Sb1X(ya%Z(aEeo5k)F(;4eUT*^v1b@i=m)UQZGKn+L+!cqeIfLU@xOhjX$4ABZ%x{+PE{J'
    'EAegpy;PaCJq?ZC<vogVn(`UuA$pFMmaAOGDgT=M$;i)GUJCEjh7~7vJ@Bt1WhhfVXx83*JIwLj$;sA^op#VoaGj8tjA^O#pj&AgHAEceA(w~Z'
    'dT!#cjF~EU&Fb!>Gp>!E51`QL1zv{vZL3th7D^lB$XRzq)O_LVcfYzD+0sgud0}7G@G50U#0DI!SErj%KklEG##W8uD7lm~w%}lvuhVkSWX)ZT'
    'uA-G%x7f8fFv}U=jLrCZy2SAUQ$F5=WeAlaXy&k2`P}C2)4VdXU}(y=9k5-r3TCj6>P=plPxwV;0XR8GvkR%`L02X|6+6Qka}z!-1kiyH=Ii4<'
    'SZzlhiGiVoD`-K^FcIR8)bqA2h|4!iVZID2+CMoPD)@zVJR&YRZ6GB!?Uu%wO&aC>nx-t`cC7G^oB={FLMXmO6a17}a~fahVxRRST;XemqRNJ@'
    '+6=G<%h+$eM9uj72-PlqgSMzp!EQ7x0gXpF|1lx)SM&3^^|ipSY`z9=FuRy4hGTqw^xQE^nA#0gLs@wQ6g7gjFb|LEfCS59)H3<Nv!jLK<Stee'
    'z8x0M)fGAQ;{>w|3#{C0mi)Bo;gMMtnoz&PG>`FoFt8sN|3eTTFLFcBjd0$qA;<m1?#8Kl^B<jCh8!BrO|6L|@WJz;2K8yS*A%6&YRG^aQUi%b'
    'Lt`9=#M&c4U|)D;3p0Ijy8YEtLax8RU>a+ZS)Gn_0(`cfSytl+oc;>vUW%fO56|nYdn=h+{4oI)^940)ByXKbU{fz7wv7VjBzNlo0UNO4)5`@2'
    '5sW;Q%PcV)@g_4M#5wx>uzZ(@irxT#D7b$f-l=#r0O2m95@LR6C=NcKQQ->BJ{<2#qpLa{64En9=tOYZ9oIf^wSi#-QigFF4~u{rhy;AA>_<i5'
    'u90k(w&Xo3duY5Mo%#DB>yoLr(E$x)A96N36$Z(CGnS>SNjJL!lMDjcnADsT@eZ!nY#e{-CBK3w@@Vd<wS16kexxRek-=y9n9A|J41^m|r&Xg#'
    '=J%(&4+JzFin@CH9l+CKPjXr?g!K>e=SA4vU%6CPKgV|aovq>MBs2^SE7<IUHuvEgw`c167vl~884S)N8c?FL_TZ@}Fq1o=wNd~;^57DF7Ws0>'
    'uu)GLU4!|LBJ2=g6l+d1v^Qi30<VgDIU2K_31r>7TETPasRuo@7FPydRx`lNi=Dh#WD#ai=XS24evo=D9R@)(e5HRp{6J>-05kh*-)o%iTaI`~'
    '9<Z+s0`pO*1{${GL3%;KX55ol@DR;{W$79Fsu`JS=8Hl)*6Gf66mVZha8wYw*x(ir*mFK0hMevD3732&?Zg#GF*%%3yq1SJij|Dyp1~rXcg4oy'
    '00qUSb}C>vKxx(v5w-X%YTwci#tzvE7Zl_G&J;?ss-sdonh=*NsWH^t3DBeV6Io~y`Hu;P6bR;W;HCmRt-RnpHQ_+8VzywmC|QJuVag|~8uQ=3'
    'pp`Jh%q8nT(3+2QA3naBAYO<`TFMgjq=XEhmAPkpf`rA2DXK!e)Yc?1CI3xS2C9;cN7IdaBjMMfn6^@A4i0{(o&YvLW+Qi)tW&O~rvAgbV%80Y'
    'ME;wxW*1pb4*9@l`3?kwmdA9eW~3{)OskaVx8SZ3@^Tc(ZRW7;gZi#!IPQgyEA!ab4|c$1M4MO)Li}WQ3AWQg{UlYlTxrUKTg(s@v_o{YeS%a-'
    'WQ1pwz8fhEZEg`5FV_10gXbBW;&t{Q)OfzH{VBzB1EACG<z??;iejScdN<bJUR;+vt1wRWAG%cE6r=uSY$`U!xf{*cS<7Gjw<l4vwu^d>fM9Zq'
    '3Sx7L`ceVI_9g3)*jk5i5T}f+?6E!gPVQDkjO5BNg~Mdg1*`?ONSbO`<uOm<DCQfA`Au$P)uz1TN(9~5X9OZUHzyhzQH3bb%5Ra;#MnVV?&mbd'
    'k{@od_6adJDkZ_tC>7J7fS%bhN%9P1JWCu0VG<oZ+Wxi`SqwA=d>0zyOlP8Ele5??u8S!$V`gU9;dK+Ngc!SE@id)kAcDONM9=VHhlCRl&Yfxd'
    'ZiBN_$<IR!!ev*}AOid;(gje%S1#1zPl@-~WC<!^`u%0e&rK4TwCZ?YAjz{NsS>{RI4m8t0?d*&9EJ1uF{eI-X@x~6XMs8Mj7I>b4wi1I9GuMA'
    '4dce2BelE`bY6N03fv=9NzURmKHCI`(T6DsA4HZV1xU@^;Dr8X3%i}(F=fSYw6>2;BgBr>FG(GXFJt@Z3^<<37<VBs;-3AbHh4gOuf^ShHI1`o'
    'f5bVTf~A>dG(t2!N!Y2NfeQyNiqul2am1@>8>n^e_=5v(R8GPkfK1p^&;i0uL+F-hh}NuTkF%KOlZI24Mxe)~FS2u3!cnc0p>0wqJbD{wRi}FN'
    ')phhn+@D{kGSS7GNMLzboxu8w%a^Y^coS+OT)F^A`zrBUarz7JI&+-}-e$m+)6caV_(RLRohj%5ND6GIijN6xux%d?Ce+&?9*Hs9F;c@jdZpqM'
    '9|MV6BVZ-$8R9kd{iZi%h6&s@5wE$uZ)02Q0F^M>(RtF7MrLs=ka){UBfWT-7xXI1w!<OGHoP=y<_#(^JuVv8(}HlNfJzElTT^^1X+4IZ4gm8w'
    'z>DAt(mP$X@ucCT<}_Vc5`N(p4OE?-$P@5!U&+f99zI!|xr{V+#W1H2*RPo`VyN%=nyLz$Z>BWyRi5~7YN;>$)GH5=d4g0f%RlKt{)OAFB-sQ9'
    't8@JzIPo9QXajzkDF!!c98Ir^s(MnYDO3=-I`dse!hfo>(^;)A1cL%)O*(6}B(_a}$f!|`IOOzP!7^1?IHmzE&;IB^bv2e$R!g@r1e5K*$JCc)'
    '?RMPH3`kCor5eVYKDBbD%{x&J%T8-w6W+N7=n@!nw&IQ4Ar`@m^~IR+NvLMF>W~!CDle$c3KgV>B_vOSyo6ehT5he7usS={osPonqMU8L#zWpn'
    'xAc?t*pl5y%y|Z~U2`xbZImO9lv3G<ck6<6Hf5|#dAh})kML8U_U$3??_~D}w<8R<vROJOMq9e1Bg4i~;^UjsHd6aI`i$odOyur%Etc22ctVJU'
    '0;N3=eP@1qf(v}@eg>0SO&XWzaU^|50Kv0B`G0$7t6D?UXI44&*&&hTT0E`w;|GwSxiC~YLK@pk@N0@bjYK^;8)Iei?7<k2!nYyQbXezZ+5y+A'
    'iPC~v^(6WP)_~o-71fvV89wk0$O6bTs|+f3is<3h{jt3?<1$$7^e9B$<uP%%-Gk(<@aF_p;WCT~0t}K<;P$EiIlI<5Guy_$tJF#Zf|YSTZH;D7'
    '6FvENT?MzMYZ(|75Z=BN9Lhh#IYv%e9DEX9%#Fy0YFr$ivr;~BIhKA}+o7IgeZ8<+htAn|K7J~<rJZyfZ}_wynh=go#$MYsCM`+WsO0m^OTAwY'
    'vS|K44I3F5Uakh4S}UhzkEbqA`05bZK%D)MPYpIe3p7dff5aqD8J+#WcbTs5g9nK)SiCBKCNR=elAeUgd<n~v2Ts|bxF0=#>F19h0H)%!I(lxy'
    '7Rz4fWSgo))h%!n**j(%-Yt8>TLf$<S0jG>flu=zDi+d#fvWFRI6aEm0a3B#yk?tTsFzecdnb@Nm-kRs_+>h5iheo@TAIz9UXY^hX?3iZEM8FF'
    '4{fi`4Eo@1x|$+Vm>T^}0(@ce-Pm%LdENwUe}RiUgpf~+G}_1L!WUlxW(%QX>w3mM&K4Usy|&K;a6}#K0Q#^xKZ6vTP6v(V&bZ*6f7JV~qR~|Z'
    'R+;1!o<qNNHmqiz$J#J9R!mNsKtZVcqCQTS65S{`ceN;Wgr=YfoINMR7h--`U8A*6k`KVBE|-fw7?3Pu{0xl$2|p()lm}jz#>=fyyC!SS2xJv~'
    't`kn(iq%nIdHY?$=$FmfB(lMZ;U}@0=+5T58Xhv&BI7K2$uctHU#zqyCk7;<*PPWk_I0i_Bh8bNd-o--b$W5xQO_B${Y!!Z9#SZ<x*4F^#J;}5'
    '!epfnuys`r-FYzGK{;zTSo}@vxy}fG0FK-Q_HnE<+G8cH7?WHF<%{18v~mM}O3W{e1~{y+-+b9k5)N5@uNg%c_9Y8HrvFsUi}C-tQ_&cJ(TdX3'
    'xig|=ZVWl5n}fW8Ko&2BQu**Q2)WirZj@Rz%v$&+sP7S<pP=mDeMH({58px8&i(VOBeQu1x#rPGXGUva1(xIJtc{wIRcZx_mGDlMhZ$7+1RF|4'
    'TB1W1&I$&>Klq7c=&%fUHha0$c?d@*LRvJup8BN@<@o|14|efxR2VU4-$@ev)qWf}DFsF%CO1-o2n%|)*8a2dUGSss+#Ht1lxbMTz*?_g(~V6p'
    'u{ebjCCL~^k6Ij~FUm1)tu6yZS%rYm>*mJC2^-XZo?6HT84sG3DMX7*Y}D~;MIy(Gn(+q`CguT$XA<EDh3B(#c=e!?W4UndiU3clAV`kXI@AU~'
    '`ic0N4&1~fFb`fm|C%{o9q*}L$NA_jldYypOP(LRD#T6c(KXGE4~Q|tCO{@e9BI&gtG69}s`03T{hsZgZ*bI`n3W&i>lv!KT)!E}=wVH;Llf~`'
    'q76Z)0wn>0uq$ck`GJu!pbj<U^YbjC?@bfx4@0UXF|}}?AZFE#HMGgVZ?<~aYhL^Nat-N2`6qg3Z8%t2l}sV!jp<EE`lF)q$}6*1D?<fzQm|3A'
    '%Wh6A)r<x_Z2zYN-sENJv`~{GG8n3J4v2oVt#D|)skR*I_kvD#+BEv!@aXR?{k|WppZiL(&NmcM=N?gf1ESa2THAZ((f3^C32{|Sc9`j@akZMo'
    '3nRzUF9?}H6n5^*eA^@lY;gO94VW3L`=dZV9tY%a;Iyd4$zg`2wzlr#64}3~;Gj+x0pjFxp}&2R$i4^n#a?4bxyNKuHElzk%!2au+ec+F_WNnE'
    'j4UkdYc5&LdTXOy8g`A;A$Fh4p?){Xd#1|9fu<H52BOQoOR0I@W1!TO1tUuj-DnCm<`jFnpRRX`e&046(h$(5wN3Hg^G?=qr=Tge>#DBCx0Ax&'
    '`{JCT%}&}6VaeMR2?-O&B>6!?@Pj{#Z@uH*wy){24HpgRD*YEhx9eip!-J=y<nQMRr1ySuhLc)AziUe#<ZC1zgq=Nl+fJsuw6T`4hU7fp)P4Kp'
    'j9-ffqNNn5_^{^#g^X=C!C{!N9|qp_VJKnyW?nMK%d)<P2GayLiH_ev(^!7>w2=jh@8N@pvtTFv`1KudH{Yt1B^c6fvQgI2o4s9k%Fg8$g|hqo'
    '$@QjWOj`#TwsBTl-0gICFX#1h7hLsR<M)iyofK7~zfK5J=L}1-S3u13Yox||*yB&(yCezO>!RLtmR%9Y7w>bPkB`4OH^^<@tK11Sny#sIvU&YG'
    '_vaZiBKNgQ8~vUIJx41ag%oUEotY(j&1b8QZSIETVyM^oJ3$4`9|qO@WrF&o<vWG@X!wC(IBzno7=YXLjG|oJ{$UC*T#%rKKQ=v(NNj%vJeU~N'
    '#$0&07tX5Bx{=Pst0t;v8A>W1=;JC2@wMt%DmhwUs5*irAX#0lIu!z-k8=k2QlPC*F_8h1@HXxA4)o_79M8GK#{ahOcK)xo(1exWKih{5&uHH{'
    '6Ifmu&Z%R}gkI=IuD6F#pYkH@RyNj@_{v*ym|U2iR@^fW)6UZKc+IW|-J>nb8Y4`lhH;)W%m+>2-p}6Ew}5^Da+T1X*s>uLxLuw<_R!Wixj3da'
    'HA>U3_mL*N8OV{dr6^@)UXFNA%MEDnpFOIb3%y#}<VkKWUOx~vXlcpmzYRjhfH_}Apw)gZe_GtZ-lH4%)amm}0o}wPheH#IC58hs+)al%w!sUE'
    'uS?d35pZoSY*jYrf?vYMGzkHHx8)hXd}M|wNK0wBUkY?>Q)Qf!|Ivr%nc|q`+8-shN6;T!6F69jt&R*_FiBqyQw5seX%v-m>Vb*y))ZFJ75B&u'
    'v~^*rz=&J&>0f3-cK^>0^bp8OXJ#_9c6a{2zqWM<n<xGyU}vG{)1t^Rr&C=D2VEWT_xnw=0_#n<kcWt0>kzVII{-Zn{1{&{@88z<7F{@S3Q1ZA'
    '@;PDQP`=i0-vV?*zs~7ek_}k@V0E3aB-MF~Rb&&1Fes=ZM$@m{^l*}u7Rm|(#>jm*_jbYzu0Y~p7+kVXOa?R@50jBjVI<omRXpLaY|d_Uk?-?c'
    '%k5~<%VHZYoLGpkxBR0mWEz8WhAJr?Gu*cD;>kxA>ssua5Hb3|HQav@2LMT&ubzB!g=%&C&wYo;loOq^)AONNons>8vCRqL&@R3o-=<BMY2PK3'
    ';z!D3CnX4{-Y{m&1-@5p*2*^20sj;5Ryw4v<I5Dno-!565l4De-v}&x(nk`#KK$C!z9gLZ0_2-4?;|*1W%(!tHckbo5?U$@-^xSG1YNe=ySCDd'
    'l&oS`9n!g<g@J%+cVi!o!Z)i0iQi!AsM@r{e<rWrFXq`~2Q<Qg;he=WB{?j6Z_=chuyNlAF<=yG^qzaLz3Nq9Qpw1Tg$T6e{jIvHMO9b7oJxNs'
    '+?XcW%@%X0>z+!<BQqX>Ib1N6N@h4k(=)%(aylimICdENvr=1fQ<U@*&3pb30p%&qY9KwVGGh9Jr&GQq>9FhfP?@oDGTamzu;M)I<M?pma~f=j'
    '!TM0!YDa{1ki1Q@TSmlW2n(*1@eIU_`T~mHm=c`VOx|kiImlL9X%gP>S{_t4EsdhDJ87fVu3K!}&<*LcV+9V;aG~W6ge_lcOvG*5`tn5STd&=b'
    'K4RxzhULPnPLniSSx=y-Kxibh13&)q&vgDLdfSj)s5XTZ_5+vmDs7DM%D4Tngm)Zyt;Y#r&t;~1EfXzXLHEjbZZhu3rK6N}j!84cnxI)C_{`=#'
    'q#o7vhf^@hETs5&OiYr^l15Pm&~j8hmJZs!wwleI9ZEy}Iu*v-l5#ZcvN-X0Sqc|W-Pcs{$e^k!^l&mspX}8AfxzHc0LkvL@(>;xJ?C4Y1m|D!'
    'V@EE)v@?k@h1u!Q{skYz-4CAib7}_Kxb>h<h2T0D4?RdTaBn1(2YVx_#7&M~Yp}+iSkj2A9sG{D{$DiS1wvz3!BnHak&all$nGdB?7MRhh~g<w'
    'nu)&#=;92va|-+T^76G5-_q;V9NOS0VZ4~QQg$Wj!x;YQO51GLPV^Iz-nMlp5})rsZiRnj0aI|fwn)wui?mc8#E@m!z+HgOVKE}W+iC}QTuH2u'
    'h)93p)k1kcG>R+#7Rnu4soFEBTFN$fU<#zgfhsMeg;FCv82xsXT6FtAV_v&6%xWOSVZ>Q%ZKUOY{W50fqgn`*5p5#x%SGsTBe)d+aS|u+;WGl%'
    '(be<*1SQ}|{v=*O6{D2<Hvc7oq0cYAbC~OoZMgDYhcuH!!9#b&w1&8Z3iGxNPEJ|rE!1DE&O292%ua^0Zy`3`ALS&b&*G__fxmlSfeKRr-kl>p'
    'A`I5AeYJ9Rq3)pLz~2}A1XKD%6G=QXgrPP6{0G_`cli0_gXp%Jj%~LSip1d#*;iIb>j#_CoZTPwb0c`3M?#<yCea5MX?46g0!#Y}16fInWF#AA'
    '1%aYsT{Fd}yibFu0e9^0*kU@F%*hu8q)k=ST)RJ5G^mp2&wfAEC22<YI}h;$4k=hq5qim=bTja1eu9xAN+bUYZ&CRDW3N0FVML`o7)6WW{5KMj'
    'UfcWUYEZFLGP%ye=39fBPHExZ;ABcEt6(3SYZK&(!tu&RD=-q~u6w&t$&S(!Io@ltQGS31=1D8m^*iRpmNj$B-YgS<7H_-;umAtU!YC{-Btl>o'
    'BHZ$t^BQ+Zlh~OnmPrE|XR;T855}(=5F*k~xg^rXbku)HI!p;u8@57>wDPgY<Q<M@fY63nvFP2&vxTUnYMR)p>-vWDkdnN1KEHuQOE>JdHCa$J'
    'R;GM<3v^guJ~`&m6o3cJyRbuq)9yTVJ!@2rq*RG23i~fq#a>G^=g9S=vYco!b1jHFhhG}W>6mRd`HWl<r<IFX3X6#9%tU^PC#mm=T}nz+<9B)8'
    '*oy3Fm8uI@2;;YMlLNkPy;aLWs@k4-HXA_b1`GC~L*NEMa_!q;fyk&yZ`vd{tI<&T)Q{6K$iyh-4xAEXiQNGWhS0+nwB1U*Fh0X|o`co>iSVqO'
    '#@#`Lpow}PJlx!T@JXyZlh_0|>wM;7aMSg5bAb9kCP6#Zoh-TXALIp8)4FfqrAGmmY5gPvTeGZ6;M)3f!lA`*l!P9v&*RJW8Te(kgV+$-H~UOW'
    'Fboe1H~jugko7CIE)N3vsp$6qCTcG*P_4zkR=>xrMO2nLba+AWGN_WEFSH%^XtyWP+%90{z`Q>rvlWks=d^Na_GUwcs@`X0sOlztVHJtWzhTP='
    '3c|b>f5``B_i>#-;lcI*G`t!f?%a{ZYuyq;cJ(B@*=g(F{5}gus(?)_&fvZ*doJq^cD^4vu&nScS3S+(P>Ou&w3=c8RQf%lkrRwQBuAg})MiK7'
    'b?&|*rXyUnrkU6KG?f=3s9P78t#cU`CVdVerX~=g%&L1`%IB_pnd^ZLRJPLqk$N&%))Qhl00G3L0?7CSRfJN!vBYQl0ssI200dcD'
)


def data():
    v = np.frombuffer(lzma.decompress(base64.b85decode(DATA)), dtype="<i4").tolist()
    out, i = [], 0
    while i < len(v):
        c, p = v[i], v[i + 1]
        out.append((c, [(v[i + 2 + 2 * j], v[i + 3 + 2 * j]) for j in range(p)]))
        i += 2 + 2 * p
    return out


def field():
    dig = [[(x // P**i) % P for i in range(DEG)] for x in range(Q)]
    enc = lambda cs: sum((c % P) * P**i for i, c in enumerate(cs))

    def mult(a, b):
        co = [0] * (2 * DEG - 1)
        for i, x in enumerate(dig[a]):
            for j, y in enumerate(dig[b]):
                co[i + j] += x * y
        for i in range(len(co) - 1, DEG - 1, -1):
            for j, c in enumerate(dig[LOW]):
                co[i - DEG + j] -= co[i] * c
        return enc(co[:DEG])

    add = np.array([[enc([u + v for u, v in zip(x, y)]) for y in dig] for x in dig], dtype=np.uint8)
    mul = np.array([[mult(x, y) for y in range(Q)] for x in range(Q)], dtype=np.uint8)
    neg = np.array([int(np.nonzero(add[x] == 0)[0][0]) for x in range(Q)], dtype=np.uint8)
    inv = np.array([0] + [int(np.nonzero(mul[x] == 1)[0][0]) for x in range(1, Q)], dtype=np.uint8)
    return add, mul, neg, inv


ADD, MUL, NEG, INV = field()


def normalize(V):
    lead = V[np.arange(len(V)), np.argmax(V != 0, axis=1)]
    return MUL[INV[lead][:, None], V]


def key(V):
    pv = np.argmax(V != 0, axis=1)
    k = np.zeros(len(V), dtype=np.int64)
    for i in range(1, 7):
        k = k * Q + np.where(i > pv, V[:, i], 0)
    return k + pv.astype(np.int64) * Q**6


def on_quadric(V):
    a, b, c, d, e, f, g = V.T
    return ADD[ADD[MUL[a, a], MUL[b, e]], ADD[MUL[c, f], MUL[d, g]]] == 0


def build_points():
    out = []
    for pv in range(7):
        free = 6 - pv
        head = min(2, free)
        rest = free - head
        tail = np.indices((Q,) * rest, dtype=np.uint8).reshape(rest, -1).T if rest else np.zeros((1, 0), np.uint8)
        for h in range(Q**head):
            block = np.zeros((len(tail), 7), dtype=np.uint8)
            block[:, pv] = 1
            x = h
            for i in range(head - 1, -1, -1):
                block[:, pv + 1 + i] = x % Q
                x //= Q
            if rest:
                block[:, pv + 1 + head:] = tail
            block = block[on_quadric(block)]
            if len(block):
                out.append(block)
    return np.concatenate(out)


def directions(points):
    """the Q+1 other-point directions of the lines on each of the given points"""
    n = len(points)
    a, b, c, d, e, f, g = points.T
    A, B, C, D, E, F, G = NEG[points].T
    z = np.zeros(n, dtype=np.uint8)
    unit = np.zeros((n, 7), dtype=np.uint8)
    unit[np.arange(n), np.argmax(points == 1, axis=1)] = 1
    rows = [[a, z, z, z, b, c, d], [B, a, z, z, z, g, F], [C, z, a, z, G, z, e], [D, z, z, a, f, E, z],
            [e, z, D, c, A, z, z], [f, d, z, B, z, A, z], [g, C, b, z, z, z, A], [a, e, f, g, z, z, z]]
    R = np.stack([np.stack(r, axis=1) for r in rows] + [unit], axis=1).copy()
    h = np.zeros(n, dtype=np.int64)
    pivot = np.full((n, 7), -1, dtype=np.int64)
    idx = np.arange(n)
    for j in range(7):
        cand = (R[:, :, j] != 0) & (np.arange(9)[None, :] >= h[:, None])
        w = idx[cand.any(axis=1)]
        if not len(w):
            continue
        src = np.argmax(cand[w], axis=1)
        hw = h[w]
        row = R[w, src].copy()
        R[w, src] = R[w, hw]
        row = MUL[INV[row[:, j]][:, None], row]
        R[w, hw] = row
        fac = NEG[R[w, :, j]]
        fac[np.arange(len(w)), hw] = 0
        R[w] = ADD[R[w], MUL[fac[:, :, None], row[:, None, :]]]
        pivot[w, j] = hw
        h[w] += 1
    assert np.all(h == 5)
    free = np.nonzero(pivot < 0)[1].reshape(n, 2)
    basis = []
    for s in range(2):
        fr = free[:, s]
        x = np.zeros((n, 7), dtype=np.uint8)
        x[idx, fr] = 1
        for j in range(7):
            w = idx[pivot[:, j] >= 0]
            x[w, j] = NEG[R[w, pivot[w, j], fr[w]]]
        basis.append(x)
    t = np.arange(Q, dtype=np.uint8)
    out = np.empty((n, Q + 1, 7), dtype=np.uint8)
    out[:, 0] = basis[1]
    out[:, 1:] = ADD[basis[0][:, None, :], MUL[t[None, :, None], basis[1][:, None, :]]]
    return out


class Hexagon:
    """points 0..m-1 (in lexicographic order by leading position), lines m..2m-1 (sorted by their points)"""

    def __init__(self):
        self.pts = build_points()
        m = self.m = len(self.pts)
        assert m == (Q**6 - 1) // (Q - 1)
        self.keys = key(self.pts)
        assert np.all(np.diff(self.keys) > 0)
        L = np.empty((m, Q + 1), dtype=np.int32)
        count = 0
        t = np.arange(Q, dtype=np.uint8)
        for lo in range(0, m, 20000):
            points = self.pts[lo:lo + 20000]
            d = directions(points)
            pv = np.argmax(points != 0, axis=1)
            pd = np.argmax(d != 0, axis=2)
            # record a line at its least point
            bi, di = np.nonzero((pd > pv[:, None]) & (np.take_along_axis(points, pd, axis=1) == 0))
            d = normalize(d[bi, di])
            p = points[bi]
            on = ADD[p[:, None, :], MUL[t[None, :, None], d[:, None, :]]]
            ids = np.empty((len(p), Q + 1), dtype=np.int32)
            ids[:, :Q] = self.index(on.reshape(-1, 7)).reshape(len(p), Q)
            ids[:, Q] = self.index(d)
            ids.sort(axis=1)
            assert np.all(ids[:, 0] == lo + bi)
            L[count:count + len(p)] = ids
            count += len(p)
        assert count == m
        lk = L[:, 0].astype(np.int64) * m + L[:, 1]
        order = np.argsort(lk)
        self.linekey = lk[order]
        assert np.all(np.diff(self.linekey) > 0)
        self.lines = L[order]
        del L, lk, order

    def neighbours(self):
        m = self.m
        N = np.empty((2 * m, Q + 1), dtype=np.int32)
        N[m:] = self.lines
        flat = self.lines.ravel()
        assert np.all(np.bincount(flat, minlength=m) == Q + 1)
        order = np.argsort(flat, kind="stable")
        order //= Q + 1
        N[:m] = order.reshape(m, Q + 1)
        N[:m] += m
        return N

    def index(self, V):
        k = key(V)
        i = np.searchsorted(self.keys, k)
        assert np.all(self.keys[i] == k)
        return i.astype(np.int32)

    def permutation(self, matrix):
        """the collineation given by a 7x7 matrix, on points and lines"""
        m = self.m
        img = np.empty(m, dtype=np.int32)
        M = np.array(matrix, dtype=np.uint8).reshape(7, 7)
        for lo in range(0, m, 100000):
            points = self.pts[lo:lo + 100000]
            V = np.zeros_like(points)
            for i in range(7):
                for j in range(7):
                    if M[i, j]:
                        V[:, i] = ADD[V[:, i], MUL[M[i, j], points[:, j]]]
            assert np.all(on_quadric(V))
            img[lo:lo + 100000] = self.index(normalize(V))
        out = np.empty(2 * m, dtype=np.int32)
        out[:m] = img
        for lo in range(0, m, 100000):
            W = np.sort(img[self.lines[lo:lo + 100000]], axis=1)
            k = W[:, 0].astype(np.int64) * m + W[:, 1]
            i = np.searchsorted(self.linekey, k)
            assert np.all(self.linekey[i] == k) and np.array_equal(self.lines[i], W)
            out[m + lo:m + lo + 100000] = m + i
        return out


def encode_sparse6(out, n, M):
    """M: (n, k) neighbour array with sorted rows"""
    w = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    if n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    carry = np.zeros(0, dtype=np.uint8)
    previous = 0
    powers = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    for lo in range(0, n, 40000):
        rows = M[lo:lo + 40000]
        r, c = np.nonzero(rows < np.arange(lo, lo + len(rows))[:, None])
        if not len(r):
            continue
        v = r.astype(np.int64) + lo
        u = rows[r, c].astype(np.int64)
        before = np.concatenate([[previous], v[:-1]])
        previous = int(v[-1])
        jump = v - before
        size = 1 + (jump > 1)
        at = np.cumsum(size) - size
        items = np.zeros(int(size.sum()), dtype=np.int64)
        items[at + size - 1] = ((jump == 1).astype(np.int64) << w) | u
        far = jump > 1
        items[at[far]] = (1 << w) | v[far]
        bits = ((items[:, None] >> np.arange(w, -1, -1)) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([carry, bits])
        whole = len(bits) // 6 * 6
        carry = bits[whole:].copy()
        out.write((bits[:whole].reshape(-1, 6) @ powers + 63).astype(np.uint8).tobytes())
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([int(bits @ powers) + 63]))
    out.write(b"\n")



def orbit_maps(H):
    """the group as vertex permutations: every product of the given powers"""
    perms = [np.arange(2 * H.m, dtype=np.int32)]
    for matrix, order in GROUP:
        g = H.permutation(matrix)
        step, powers = np.arange(2 * H.m, dtype=np.int32), []
        for _ in range(order):
            powers.append(step)
            step = g[step]
        assert np.array_equal(step, powers[0])
        perms = [a[b] for a in powers for b in perms] if len(perms) > 1 else powers
    return perms


def main():
    H = Hexagon()
    m = H.m
    n = 2 * m
    N = H.neighbours()
    pts = H.pts
    base = np.zeros(n, dtype=bool)
    if LAM is not None:                                            # Hashimoto's H_1 inside H(Q)
        S = (pts[:, 4] == 0) & (pts[:, 5] == pts[:, 0])
        L1 = S[H.lines].any(axis=1)
        P1 = L1[N[:m] - m].all(axis=1)
        PH = ADD[ADD[pts[:, 0], pts[:, 2]], MUL[LAM, pts[:, 5]]] == 0
        LH = PH[H.lines].all(axis=1)
        base = np.concatenate([P1 | PH, L1 | LH])
        assert np.all(base[N[~base]].sum(axis=1) == 1)
    # the excision: orbits of the listed vertices, with the listed pairs carried along
    ops = data()
    centres = np.array([c for c, _ in ops])
    pairs = np.array([p for _, ps in ops for p in ps])
    cut = np.zeros(n, dtype=bool)
    partner = np.full((n, SLOTS), -1, dtype=np.int32)
    used = np.zeros(n, dtype=np.int8)
    for g in orbit_maps(H):
        c = g[centres]
        assert not cut[c].any() and not base[c].any() and len(np.unique(c)) == len(c)
        cut[c] = True
        e = g[pairs]
        for a, b in (e.T, e.T[::-1]):
            for i in range(SLOTS):                                 # a vertex may lie in several new edges
                if not len(a):
                    break
                _, first = np.unique(a, return_index=True)
                partner[a[first], used[a[first]]] = b[first]
                used[a[first]] += 1
                rest = np.ones(len(a), dtype=bool)
                rest[first] = False
                a, b = a[rest], b[rest]
            assert not len(a)
    keep = np.nonzero(~(base | cut))[0]
    nn = len(keep)
    assert not used[base | cut].any()
    newid = np.full(n + 1, -1, dtype=np.int32)                     # newid[-1] = -1
    newid[keep] = np.arange(nn)
    out = sys.stdout.buffer
    rows = np.empty((nn, DEGREE), dtype=np.int32)
    for lo in range(0, nn, 200000):
        k = keep[lo:lo + 200000]
        r = np.concatenate([newid[N[k]], newid[partner[k]]], axis=1)
        r.sort(axis=1)
        assert np.all((r >= 0).sum(axis=1) == DEGREE)
        rows[lo:lo + len(k)] = r[:, -DEGREE:]
        assert np.all(np.diff(rows[lo:lo + len(k)], axis=1) > 0)
    del N, partner
    encode_sparse6(out, nn, rows)
    for matrix, _ in GROUP:
        perm = newid[H.permutation(matrix)[keep]]
        assert perm.min() >= 0
        for lo in range(0, nn, 100000):
            out.write((" " if lo else "").encode() + " ".join(map(str, perm[lo:lo + 100000].tolist())).encode())
        out.write(b"\n")


if __name__ == "__main__":
    main()
