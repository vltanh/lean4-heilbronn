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

def RRTmpmmppmmp : Leaf :=
  ⟨[.plucker ⟨0, 1, 4, 5, 9⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 4, 6, 9⟩ ((0, 4, 6), false),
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
    .plucker ⟨3, 2, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 2, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 2, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨3, 2, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 2, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 2, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 7, 8), false),
    .plucker ⟨5, 2, 3, 6, 7⟩ ((3, 5, 6), false),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 5, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false)],
   [⟨.leg (0, 2, 7) [],⟨1,true,5177/31333⟩⟩, ⟨.pair false true,⟨10,true,70939883/140998500⟩⟩],
   .polynomial [(347/500,1), (33/200,157/250), (347/500,897/1000), (93/1000,157/250), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (37/250,563/1000), (503/1000,459/500), (187/1000,78/125), (99/250,1), (199/250,1)]
    [.triangle (3, 4, 6) true [],
    .triangle (1, 6, 9) true [],
    .triangle (0, 2, 4) true [],
    .triangle (0, 2, 7) true [],
    .triangle (0, 2, 8) true [],
    .triangle (0, 7, 8) true [],
    .triangle (0, 6, 9) true [],
    .triangle (2, 3, 8) false [],
    .triangle (3, 6, 9) false [],
    .triangle (1, 4, 9) false [],
    .triangle (1, 4, 6) false [],
    .triangle (1, 7, 8) false [],
    .triangle (0, 1, 3) false [],
    .triangle (0, 1, 4) false [],
    .triangle (0, 6, 8) false [],
    .triangle (6, 7, 8) false [],
    .triangle (2, 6, 7) false [5, 8],
    .triangle (6, 7, 8) false [5],
    .drop 8 (0, 1, 7) [8],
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
    .affine 21,
    .affine 22,
    .affine 23,
    .affine 24,
    .affine 26,
    .affine 27,
    .affine 28,
    .affine 29,
    .affine 3,
    .affine 4,
    .affine 5,
    .affine 6,
    .quad (0, 2, 7, 6) [5, 8],
    .quad (0, 7, 3, 9) [5, 6, 8],
    .side 7 false,
    .side 7 true,
    .top false true [],
    .top true false []]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTmpmmppmmp.txt")⟩

theorem RRTmpmmppmmp_checked : RRTmpmmppmmp.check (initial ++ pathAt 60) = true := by
  decide +kernel

theorem RRTmpmmppmmp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 60)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmppmmp_checked

def RRTmpmmppmpm : Leaf :=
  ⟨[.plucker ⟨0, 1, 4, 5, 9⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 4, 6, 9⟩ ((0, 4, 6), false),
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
    .plucker ⟨3, 2, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 2, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 2, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨3, 2, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 2, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 2, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 7, 8), true),
    .plucker ⟨5, 2, 3, 6, 8⟩ ((3, 5, 6), false),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 5, 7, 8⟩ ((6, 7, 8), true),
    .plucker ⟨7, 0, 1, 5, 8⟩ ((1, 5, 7), true),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), true),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((1, 6, 7), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false),
    .plucker ⟨7, 0, 4, 5, 8⟩ ((4, 5, 7), true),
    .plucker ⟨7, 0, 4, 6, 8⟩ ((4, 6, 7), true),
    .plucker ⟨8, 0, 1, 5, 7⟩ ((1, 5, 8), true),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 7⟩ ((1, 6, 8), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 4, 5, 7⟩ ((4, 5, 8), true),
    .plucker ⟨8, 0, 4, 6, 7⟩ ((4, 6, 8), true)],
   [],
   .geometric (.cluster (0, 1, 7) 8 (0, 1, 8) 5 6)⟩

theorem RRTmpmmppmpm_checked : RRTmpmmppmpm.check (initial ++ pathAt 61) = true := by
  decide +kernel

theorem RRTmpmmppmpm_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 61)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmppmpm_checked

def RRTmpmmppmppmm : Leaf :=
  ⟨[.capacity ⟨capOCD,5,6,((0, 3, 6), true)⟩,
    .plucker ⟨0, 1, 3, 4, 5⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 3, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 3, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 4, 6, 9⟩ ((0, 4, 6), false),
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
    .plucker ⟨4, 0, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false),
    .capacity ⟨capDZP,5,8,((6, 7, 8), false)⟩,
    .plucker ⟨7, 0, 5, 6, 8⟩ ((5, 7, 8), false)],
   [⟨.leg (0, 2, 3) [5],⟨1,true,93/299⟩⟩, ⟨.endpoint,⟨2,true,837/1000⟩⟩, ⟨.pair false true,⟨10,true,261983/448500⟩⟩, ⟨.pair true true,⟨11,true,51553/235500⟩⟩, ⟨.order true true,⟨0,true,837/1000⟩⟩, ⟨.top .f [],⟨3,false,70/163⟩⟩, ⟨.top .x [],⟨12,true,108159/163000⟩⟩, ⟨.top .y [],⟨13,true,852159/907000⟩⟩],
   .polynomial [(837/1000,1), (311/1000,157/250), (837/1000,897/1000), (93/1000,43/100), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (37/250,563/1000), (73/125,459/500), (109/500,78/125), (663/1000,1), (939/1000,1)]
    [.triangle (1, 2, 6) true [],
    .triangle (0, 2, 4) true [],
    .triangle (0, 2, 7) true [],
    .triangle (0, 6, 9) true [],
    .triangle (3, 4, 9) false [],
    .triangle (3, 6, 9) false [],
    .triangle (1, 4, 9) false [],
    .triangle (1, 4, 6) false [],
    .triangle (0, 1, 3) false [],
    .triangle (0, 1, 4) false [],
    .triangle (2, 6, 7) false [8],
    .triangle (0, 3, 7) false [5, 8],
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
    .affine 24,
    .affine 25,
    .affine 27,
    .affine 28,
    .affine 29,
    .affine 3,
    .affine 4,
    .affine 5,
    .affine 6,
    .affine 7,
    .quad (2, 7, 3, 6) [5, 8],
    .quad (0, 2, 7, 6) [8],
    .side 7 false,
    .top false true [],
    .top false false [],
    .top true false []]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTmpmmppmppmm.txt")⟩

theorem RRTmpmmppmppmm_checked : RRTmpmmppmppmm.check (initial ++ pathAt 62) = true := by
  decide +kernel

theorem RRTmpmmppmppmm_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 62)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmppmppmm_checked

def RRTmpmmppmppmp : Leaf :=
  ⟨[.plucker ⟨0, 1, 3, 5, 6⟩ ((0, 3, 6), true),
    .plucker ⟨0, 1, 3, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 3, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 4, 5, 9⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 4, 6, 9⟩ ((0, 4, 6), false),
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
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false)],
   [⟨.leg (0, 2, 7) [],⟨1,true,5177/31333⟩⟩, ⟨.pair false true,⟨10,true,70939883/140998500⟩⟩],
   .polynomial [(347/500,1), (413/2500,157/250), (347/500,897/1000), (93/1000,157/250), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (37/250,5629/10000), (5031/10000,4587/5000), (1871/10000,1247/2000), (3969/10000,1), (1593/2000,1)]
    [.triangle (2, 7, 8) true [],
    .triangle (1, 2, 8) true [],
    .triangle (0, 2, 4) true [],
    .triangle (0, 2, 7) true [],
    .triangle (0, 2, 8) true [],
    .triangle (0, 7, 8) true [],
    .triangle (2, 3, 8) false [],
    .triangle (3, 4, 9) false [],
    .triangle (1, 4, 9) false [],
    .triangle (1, 7, 8) false [],
    .triangle (0, 1, 3) false [],
    .triangle (0, 1, 4) false [],
    .triangle (0, 3, 9) true [5, 6],
    .drop 8 (0, 1, 7) [8],
    .affine 0,
    .affine 1,
    .affine 16,
    .affine 17,
    .affine 18,
    .affine 19,
    .affine 2,
    .affine 20,
    .affine 21,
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
    .quad (0, 2, 3, 9) [5, 6],
    .quad (0, 2, 7, 3) [8],
    .side 7 false,
    .side 8 false,
    .side 7 true,
    .side 8 true,
    .top false true [],
    .top false false [],
    .top true false []]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTmpmmppmppmp.txt")⟩

theorem RRTmpmmppmppmp_checked : RRTmpmmppmppmp.check (initial ++ pathAt 63) = true := by
  decide +kernel

theorem RRTmpmmppmppmp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 63)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmppmppmp_checked

def RRTmpmmppmppp : Leaf :=
  ⟨[.plucker ⟨0, 1, 4, 5, 9⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 4, 6, 9⟩ ((0, 4, 6), false),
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
    .plucker ⟨3, 2, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 2, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 2, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨3, 2, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 2, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 2, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((1, 5, 6), true),
    .plucker ⟨5, 0, 2, 6, 9⟩ ((2, 5, 9), true),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 0, 6, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨5, 1, 2, 4, 6⟩ ((2, 4, 5), false),
    .plucker ⟨5, 1, 2, 6, 7⟩ ((1, 5, 7), false),
    .plucker ⟨5, 1, 2, 6, 8⟩ ((1, 5, 8), false),
    .plucker ⟨5, 1, 4, 6, 7⟩ ((4, 5, 7), false),
    .plucker ⟨5, 1, 4, 6, 8⟩ ((4, 5, 8), false),
    .plucker ⟨5, 2, 3, 4, 6⟩ ((3, 5, 6), false),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 5, 7⟩ ((1, 6, 7), false),
    .plucker ⟨6, 0, 1, 5, 8⟩ ((1, 6, 8), false),
    .plucker ⟨6, 0, 2, 4, 5⟩ ((2, 4, 6), false),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((2, 6, 9), true),
    .plucker ⟨6, 0, 4, 5, 7⟩ ((4, 6, 7), false),
    .plucker ⟨6, 0, 4, 5, 8⟩ ((4, 6, 8), false),
    .plucker ⟨6, 0, 5, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 5, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 0, 1, 5, 8⟩ ((5, 7, 8), false),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 8, 9⟩ ((7, 8, 9), false)],
   [],
   .geometric (.cap capCDR [5, 6])⟩

theorem RRTmpmmppmppp_checked : RRTmpmmppmppp.check (initial ++ pathAt 64) = true := by
  decide +kernel

theorem RRTmpmmppmppp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 64)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTmpmmppmppp_checked

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
