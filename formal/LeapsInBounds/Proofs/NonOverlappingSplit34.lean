module

public import LeapsInBounds.Proofs.NonOverlappingSplit34Block0
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block1
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block2
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block3
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block4
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block5
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block6
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block7
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block8
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block9
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block10
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block11
public import LeapsInBounds.Proofs.NonOverlappingSplit34Block12

@[expose] public section
namespace LeapsInBounds.Proofs.SplitPotential
open LeapsInBounds.NonOverlappingCode

set_option maxHeartbeats 120000000
set_option maxRecDepth 120000

theorem upper_34 : UpperBound 34 104308960 :=
  from_root (by decide) (combine (add_child (zero_child (combine (add_child (zero_child block34_0) (combine (add_child (zero_child (combine (add_child (add_child (zero_child block34_1) block34_2) (combine (add_child (add_child (add_child (zero_child block34_3) block34_4) block34_5) block34_6) (by decide))) (by decide))) (combine (add_child (add_child (zero_child block34_7) (combine (add_child (add_child (add_child (add_child (zero_child block34_8) block34_9) block34_10) block34_11) (combine (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_12) block34_13) block34_14) block34_15) block34_16) block34_17) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_18) block34_19) block34_20) block34_21) block34_22) block34_23) block34_24) block34_25) block34_26) block34_27) block34_28) block34_29) (by decide))) (by decide))) (by decide))) (combine (add_child (add_child (add_child (add_child (zero_child block34_30) block34_31) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_32) block34_33) block34_34) block34_35) block34_36) block34_37) block34_38) block34_39) (by decide))) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_40) block34_41) block34_42) block34_43) block34_44) block34_45) block34_46) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_47) block34_48) block34_49) block34_50) block34_51) block34_52) block34_53) block34_54) block34_55) block34_56) block34_57) block34_58) block34_59) (by decide))) (by decide))) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_60) block34_61) block34_62) block34_63) block34_64) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_65) block34_66) block34_67) block34_68) block34_69) block34_70) block34_71) block34_72) block34_73) block34_74) block34_75) block34_76) block34_77) block34_78) (by decide))) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_79) block34_80) block34_81) block34_82) block34_83) block34_84) block34_85) block34_86) block34_87) block34_88) block34_89) block34_90) block34_91) block34_92) (by decide))) (combine (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (add_child (zero_child block34_93) block34_94) block34_95) block34_96) block34_97) block34_98) block34_99) block34_100) block34_101) block34_102) block34_103) block34_104) block34_105) block34_106) (by decide))) (by decide))) (by decide))) (by decide))) (by decide))) (by decide))) (combine (add_child (zero_child (combine (add_child (add_child (zero_child block34_107) block34_108) block34_109) (by decide))) (combine (add_child (add_child (zero_child block34_110) block34_111) (combine (add_child (add_child (add_child (zero_child block34_112) block34_113) block34_114) block34_115) (by decide))) (by decide))) (by decide))) (by decide))

#print axioms upper_34

end LeapsInBounds.Proofs.SplitPotential
