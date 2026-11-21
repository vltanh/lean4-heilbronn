module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Ledger
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Cases
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.UpperData
meta import Heilbronn.Common.DataReader

/-! Fixed leaves of the right-pair, top-point case. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def RRTmpmmpmmmmpmp : Leaf :=
  ⟨[.capacity ⟨capHDF,5,6,((1, 3, 6), false)⟩,
    .plucker ⟨0, 1, 3, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨0, 1, 3, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 3, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 4, 5, 6⟩ ((0, 4, 5), false),
    .plucker ⟨1, 0, 3, 5, 6⟩ ((1, 5, 6), false),
    .plucker ⟨1, 0, 3, 5, 7⟩ ((1, 5, 7), false),
    .plucker ⟨1, 0, 3, 5, 8⟩ ((1, 5, 8), false),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), true),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨2, 0, 3, 5, 7⟩ ((2, 5, 7), false),
    .plucker ⟨2, 0, 3, 5, 8⟩ ((2, 5, 8), false),
    .plucker ⟨2, 0, 3, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 3, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 3, 7, 9⟩ ((2, 7, 9), true),
    .plucker ⟨2, 0, 3, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨3, 0, 1, 5, 6⟩ ((3, 5, 6), true),
    .plucker ⟨3, 0, 1, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 0, 1, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 1, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨3, 0, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 0, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 0, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨5, 0, 1, 3, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), false)],
   [],
   .geometric (.plucker ⟨5, 0, 1, 6, 7⟩)⟩

theorem RRTmpmmpmmmmpmp_checked : RRTmpmmpmmmmpmp.check (initial ++ pathAt 40) = true := by
  decide +kernel

theorem RRTmpmmpmmmmpmp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 40)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmpmmmmpmp_checked

def RRTmpmmpmmmmpp : Leaf :=
  ⟨[.capacity ⟨capOHF,6,5,((0, 4, 5), false)⟩,
    .plucker ⟨0, 1, 3, 4, 6⟩ ((0, 3, 6), true),
    .plucker ⟨0, 1, 3, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 3, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), true),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨2, 0, 3, 5, 7⟩ ((2, 5, 7), false),
    .plucker ⟨2, 0, 3, 5, 8⟩ ((2, 5, 8), false),
    .plucker ⟨2, 0, 3, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 3, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 3, 7, 9⟩ ((2, 7, 9), true),
    .plucker ⟨2, 0, 3, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨3, 0, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 0, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 0, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨3, 0, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 0, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨4, 0, 1, 2, 6⟩ ((2, 4, 6), true),
    .plucker ⟨4, 0, 1, 5, 6⟩ ((4, 5, 6), false),
    .plucker ⟨4, 0, 1, 6, 7⟩ ((4, 6, 7), true),
    .plucker ⟨4, 0, 1, 6, 8⟩ ((4, 6, 8), true),
    .plucker ⟨4, 0, 1, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((3, 5, 6), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((4, 5, 7), true),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((4, 5, 8), true),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨5, 0, 4, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 0, 4, 8, 9⟩ ((5, 8, 9), true),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false),
    .capacity ⟨capHCF,6,5,((2, 4, 5), false)⟩],
   [⟨.leg (0, 1, 4) [6],⟨3,true,279/1000⟩⟩, ⟨.leg (0, 2, 7) [],⟨1,true,5177/31333⟩⟩, ⟨.top .d [],⟨2,false,628/721⟩⟩, ⟨.top .x [],⟨12,true,29729/51000⟩⟩, ⟨.top .y [],⟨13,true,296687/360500⟩⟩, ⟨.pair false true,⟨10,true,70939883/140998500⟩⟩, ⟨.pair true false,⟨11,false,329963279/541831500⟩⟩, ⟨.order false true,⟨1,true,279/1000⟩⟩, ⟨.pair false true,⟨10,true,1699/3000⟩⟩],
   .polynomial [(347/500,1), (279/1000,157/250), (347/500,109/125), (279/1000,157/250), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (37/250,563/1000), (283/500,459/500), (187/1000,609/1000), (291/500,1), (411/500,1)]
    [.triangle (0, 1, 3) false [],
    .drop 8 (0, 1, 7) [8],
    .affine 1,
    .affine 16,
    .affine 17,
    .affine 19,
    .affine 28,
    .affine 29,
    .quad (1, 2, 7, 4) [5, 6, 8],
    .quad (0, 7, 3, 1) [8],
    .side 7 true]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTmpmmpmmmmpp.txt")⟩

theorem RRTmpmmpmmmmpp_checked : RRTmpmmpmmmmpp.check (initial ++ pathAt 41) = true := by
  decide +kernel

theorem RRTmpmmpmmmmpp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 41)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmpmmmmpp_checked

def RRTmpmmpmmmp : Leaf :=
  ⟨[.plucker ⟨0, 1, 3, 6, 9⟩ ((0, 3, 6), true),
    .plucker ⟨0, 1, 4, 5, 9⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), true),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨2, 0, 3, 5, 7⟩ ((2, 5, 7), false),
    .plucker ⟨2, 0, 3, 5, 8⟩ ((2, 5, 8), false),
    .plucker ⟨2, 0, 3, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 3, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 3, 7, 9⟩ ((2, 7, 9), true),
    .plucker ⟨2, 0, 3, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨3, 0, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 0, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨3, 2, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 2, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 2, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨4, 1, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 7, 8), false),
    .plucker ⟨5, 2, 3, 6, 7⟩ ((3, 5, 6), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨6, 0, 5, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((5, 7, 9), true)],
   [⟨.leg (0, 2, 7) [],⟨1,true,5177/31333⟩⟩, ⟨.pair false true,⟨10,true,70939883/140998500⟩⟩],
   .polynomial [(347/500,1), (33/200,157/250), (347/500,897/1000), (93/1000,157/250), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (37/250,563/1000), (503/1000,459/500), (187/1000,78/125), (99/250,1), (199/250,1)]
    [.triangle (3, 4, 6) true [],
    .triangle (4, 6, 9) true [],
    .triangle (1, 2, 6) true [],
    .triangle (1, 3, 4) true [],
    .triangle (1, 3, 9) true [],
    .triangle (0, 2, 4) true [],
    .triangle (0, 2, 7) true [],
    .triangle (0, 2, 8) true [],
    .triangle (0, 7, 8) true [],
    .triangle (2, 3, 8) false [],
    .triangle (2, 6, 8) false [],
    .triangle (3, 4, 9) false [],
    .triangle (3, 7, 9) false [],
    .triangle (1, 4, 9) false [],
    .triangle (1, 4, 6) false [],
    .triangle (0, 1, 2) false [],
    .triangle (0, 1, 3) false [],
    .triangle (0, 1, 6) false [],
    .triangle (2, 6, 7) false [5, 8],
    .triangle (0, 7, 9) true [5, 8],
    .triangle (6, 7, 8) false [5],
    .drop 8 (0, 1, 7) [8],
    .affine 0,
    .affine 1,
    .affine 12,
    .affine 13,
    .affine 14,
    .affine 15,
    .affine 16,
    .affine 17,
    .affine 18,
    .affine 19,
    .affine 2,
    .affine 20,
    .affine 22,
    .affine 23,
    .affine 24,
    .affine 25,
    .affine 26,
    .affine 27,
    .affine 28,
    .affine 29,
    .affine 3,
    .affine 30,
    .affine 31,
    .affine 32,
    .affine 4,
    .affine 5,
    .affine 6,
    .affine 7,
    .quad (3, 9, 6, 8) [5],
    .quad (0, 2, 7, 6) [5, 8],
    .quad (0, 7, 3, 6) [5, 8],
    .side 7 false,
    .side 7 true,
    .side 8 true,
    .top false true [],
    .top false false [],
    .top true false []]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTmpmmpmmmp.txt")⟩

theorem RRTmpmmpmmmp_checked : RRTmpmmpmmmp.check (initial ++ pathAt 42) = true := by
  decide +kernel

theorem RRTmpmmpmmmp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 42)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmpmmmp_checked

def RRTmpmmpmmpm : Leaf :=
  ⟨[.plucker ⟨0, 1, 3, 6, 9⟩ ((0, 3, 6), true),
    .plucker ⟨0, 1, 4, 5, 9⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), true),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨2, 0, 3, 5, 7⟩ ((2, 5, 7), false),
    .plucker ⟨2, 0, 3, 5, 8⟩ ((2, 5, 8), false),
    .plucker ⟨2, 0, 3, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 3, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 3, 7, 9⟩ ((2, 7, 9), true),
    .plucker ⟨2, 0, 3, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨3, 0, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 0, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨3, 2, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 2, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 2, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨4, 1, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 7, 8), true),
    .plucker ⟨5, 2, 3, 6, 8⟩ ((3, 5, 6), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨6, 0, 5, 7, 8⟩ ((6, 7, 8), true),
    .plucker ⟨7, 0, 1, 5, 8⟩ ((1, 5, 7), true),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), true),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((1, 6, 7), true),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false),
    .plucker ⟨7, 0, 4, 5, 8⟩ ((4, 5, 7), true),
    .plucker ⟨7, 0, 4, 6, 8⟩ ((4, 6, 7), true),
    .plucker ⟨8, 0, 1, 5, 7⟩ ((1, 5, 8), true),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 7⟩ ((1, 6, 8), true),
    .plucker ⟨8, 0, 4, 5, 7⟩ ((4, 5, 8), true),
    .plucker ⟨8, 0, 4, 6, 7⟩ ((4, 6, 8), true)],
   [],
   .geometric (.cluster (0, 1, 7) 8 (0, 1, 8) 5 6)⟩

theorem RRTmpmmpmmpm_checked : RRTmpmmpmmpm.check (initial ++ pathAt 43) = true := by
  decide +kernel

theorem RRTmpmmpmmpm_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 43)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmpmmpm_checked

def RRTmpmmpmmppm : Leaf :=
  ⟨[.capacity ⟨capOCD,5,6,((0, 3, 6), true)⟩,
    .plucker ⟨0, 1, 3, 4, 5⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 3, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 3, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), true),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨2, 0, 3, 5, 7⟩ ((2, 5, 7), false),
    .plucker ⟨2, 0, 3, 5, 8⟩ ((2, 5, 8), false),
    .plucker ⟨2, 0, 3, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 3, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 3, 7, 9⟩ ((2, 7, 9), true),
    .plucker ⟨2, 0, 3, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨3, 0, 1, 2, 5⟩ ((1, 3, 5), false),
    .plucker ⟨3, 0, 2, 5, 6⟩ ((3, 5, 6), false),
    .plucker ⟨3, 0, 2, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 0, 2, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 0, 2, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨3, 0, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 0, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 0, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨4, 1, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 3, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false),
    .capacity ⟨capDZP,5,8,((6, 7, 8), false)⟩,
    .plucker ⟨7, 0, 5, 6, 8⟩ ((5, 7, 8), false)],
   [⟨.leg (0, 2, 3) [5],⟨1,true,93/299⟩⟩, ⟨.endpoint,⟨2,true,837/1000⟩⟩, ⟨.pair false true,⟨10,true,261983/448500⟩⟩, ⟨.pair true true,⟨11,true,51553/235500⟩⟩, ⟨.order true true,⟨0,true,837/1000⟩⟩, ⟨.top .f [],⟨3,false,70/163⟩⟩, ⟨.top .x [],⟨12,true,108159/163000⟩⟩, ⟨.top .y [],⟨13,true,852159/907000⟩⟩],
   .polynomial [(837/1000,1), (311/1000,157/250), (837/1000,897/1000), (93/1000,43/100), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (37/250,563/1000), (73/125,459/500), (109/500,78/125), (663/1000,1), (939/1000,1)]
    [.triangle (2, 3, 5) true [],
    .triangle (0, 2, 4) true [],
    .triangle (0, 2, 7) true [],
    .triangle (0, 2, 5) true [],
    .triangle (2, 5, 7) false [],
    .triangle (3, 4, 9) false [],
    .triangle (3, 7, 9) false [],
    .triangle (3, 5, 9) false [],
    .triangle (1, 4, 6) false [],
    .triangle (0, 3, 5) false [],
    .triangle (0, 1, 3) false [],
    .triangle (0, 1, 4) false [],
    .triangle (0, 6, 9) false [],
    .triangle (2, 5, 7) false [8],
    .triangle (0, 3, 7) false [5, 8],
    .drop 8 (0, 1, 7) [8],
    .affine 1,
    .affine 10,
    .affine 11,
    .affine 14,
    .affine 15,
    .affine 16,
    .affine 17,
    .affine 18,
    .affine 19,
    .affine 2,
    .affine 25,
    .affine 26,
    .affine 27,
    .affine 28,
    .affine 29,
    .affine 3,
    .affine 4,
    .affine 5,
    .affine 6,
    .affine 8,
    .affine 9,
    .quad (2, 7, 3, 5) [8],
    .side 7 false,
    .side 7 true,
    .top false true [],
    .top false false [],
    .top true false []]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTmpmmpmmppm.txt")⟩

theorem RRTmpmmpmmppm_checked : RRTmpmmpmmppm.check (initial ++ pathAt 44) = true := by
  decide +kernel

theorem RRTmpmmpmmppm_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 44)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmpmmppm_checked

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
