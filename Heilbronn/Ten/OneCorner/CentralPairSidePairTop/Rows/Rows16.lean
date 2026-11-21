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

def RRTpmpp : Leaf :=
  ⟨[.plucker ⟨0, 1, 3, 5, 7⟩ ((0, 3, 5), false),
    .plucker ⟨0, 1, 3, 5, 9⟩ ((0, 5, 9), true),
    .plucker ⟨0, 1, 4, 5, 7⟩ ((0, 4, 5), false),
    .plucker ⟨0, 1, 5, 7, 8⟩ ((0, 5, 8), true),
    .plucker ⟨1, 0, 3, 7, 9⟩ ((1, 7, 9), true),
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨2, 0, 3, 5, 7⟩ ((2, 5, 7), false),
    .plucker ⟨2, 0, 3, 5, 8⟩ ((2, 5, 8), false),
    .plucker ⟨2, 0, 3, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 3, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 3, 7, 9⟩ ((2, 7, 9), true),
    .plucker ⟨2, 0, 3, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨3, 0, 1, 2, 5⟩ ((1, 3, 5), false),
    .plucker ⟨3, 0, 2, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 0, 2, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 0, 2, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨3, 2, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 2, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 2, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨4, 0, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 0, 3, 7, 9⟩ ((4, 7, 9), true),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨4, 1, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨5, 0, 1, 2, 7⟩ ((1, 5, 7), true),
    .plucker ⟨5, 0, 1, 2, 8⟩ ((1, 5, 8), true),
    .plucker ⟨5, 0, 1, 4, 9⟩ ((1, 5, 9), true),
    .plucker ⟨5, 0, 2, 3, 6⟩ ((3, 5, 6), false),
    .plucker ⟨5, 0, 2, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 2, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 3, 4, 7⟩ ((4, 5, 7), true),
    .plucker ⟨5, 0, 3, 4, 8⟩ ((4, 5, 8), true),
    .plucker ⟨5, 0, 3, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 0, 3, 8, 9⟩ ((5, 8, 9), true),
    .plucker ⟨7, 0, 1, 4, 8⟩ ((1, 7, 8), true),
    .plucker ⟨7, 0, 2, 5, 8⟩ ((5, 7, 8), true),
    .capacity ⟨capOCD,5,6,((0, 3, 6), true)⟩,
    .capacity ⟨capOCP,5,6,((0, 6, 7), false)⟩,
    .capacity ⟨capOCQ,5,6,((0, 6, 8), false)⟩],
   [⟨.leg (0, 2, 3) [5],⟨1,true,93/299⟩⟩, ⟨.leg (0, 2, 7) [5],⟨1,true,15531/31333⟩⟩, ⟨.leg (0, 2, 7) [5],⟨9,true,279/628⟩⟩, ⟨.leg (0, 2, 8) [5],⟨11,true,279/628⟩⟩, ⟨.endpoint,⟨2,true,837/1000⟩⟩, ⟨.pair false true,⟨10,true,32274961/46999500⟩⟩, ⟨.order true true,⟨0,true,837/1000⟩⟩, ⟨.top .f [],⟨3,false,70/163⟩⟩, ⟨.top .x [],⟨12,true,108159/163000⟩⟩, ⟨.top .y [],⟨13,true,852159/907000⟩⟩],
   .polynomial [(837/1000,1), (99/200,157/250), (837/1000,897/1000), (93/1000,43/100), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (111/250,563/1000), (343/500,459/500), (111/250,78/125), (663/1000,1), (939/1000,1)]
    [.triangle (0, 2, 4) true [],
    .triangle (3, 7, 8) false [],
    .triangle (2, 3, 7) false [8],
    .triangle (0, 2, 7) true [5],
    .drop 9 (0, 2, 7) [5],
    .affine 16,
    .affine 18,
    .affine 19,
    .affine 2,
    .affine 3,
    .affine 4,
    .side 7 false,
    .side 7 true]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTpmpp.txt")⟩

theorem RRTpmpp_checked : RRTpmpp.check (initial ++ pathAt 75) = true := by
  decide +kernel

theorem RRTpmpp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 75)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTpmpp_checked

def RRTpp : Leaf :=
  ⟨[.capacity ⟨capDPR,8,1,((1, 7, 9), true)⟩,
    .capacity ⟨capDPR,8,2,((2, 7, 9), true)⟩,
    .capacity ⟨capDPR,8,4,((4, 7, 9), true)⟩,
    .plucker ⟨1, 0, 3, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨2, 0, 3, 5, 7⟩ ((2, 5, 7), false),
    .plucker ⟨2, 0, 3, 5, 8⟩ ((2, 5, 8), false),
    .plucker ⟨2, 0, 3, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 3, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 3, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨3, 2, 4, 5, 7⟩ ((3, 5, 7), true),
    .plucker ⟨3, 2, 4, 5, 8⟩ ((3, 5, 8), true),
    .plucker ⟨3, 2, 4, 5, 9⟩ ((3, 5, 9), false),
    .plucker ⟨3, 2, 4, 6, 7⟩ ((3, 6, 7), true),
    .plucker ⟨3, 2, 4, 6, 8⟩ ((3, 6, 8), true),
    .plucker ⟨3, 2, 4, 6, 9⟩ ((3, 6, 9), false),
    .plucker ⟨4, 0, 3, 8, 9⟩ ((4, 8, 9), true),
    .plucker ⟨4, 1, 3, 5, 9⟩ ((4, 5, 9), true),
    .plucker ⟨4, 1, 3, 6, 9⟩ ((4, 6, 9), true),
    .plucker ⟨7, 0, 1, 4, 8⟩ ((1, 7, 8), true),
    .capacity ⟨capDPR,8,5,((5, 7, 9), true)⟩,
    .capacity ⟨capDPR,8,6,((6, 7, 9), true)⟩,
    .plucker ⟨7, 2, 5, 8, 9⟩ ((5, 7, 8), true),
    .plucker ⟨7, 2, 6, 8, 9⟩ ((6, 7, 8), true),
    .plucker ⟨9, 3, 5, 7, 8⟩ ((5, 8, 9), true),
    .plucker ⟨9, 3, 6, 7, 8⟩ ((6, 8, 9), true)],
   [⟨.leg (0, 2, 7) [],⟨1,true,5177/31333⟩⟩, ⟨.pair false true,⟨10,true,70939883/140998500⟩⟩],
   .polynomial [(347/500,1), (33/200,157/250), (347/500,897/1000), (93/1000,157/250), (93/1000,907/1000), (37/250,907/1000), (93/1000,907/1000), (37/250,907/1000), (851/1000,1), (37/250,563/1000), (503/1000,459/500), (187/1000,78/125), (99/250,1), (199/250,1)]
    [.triangle (4, 7, 8) true [],
    .triangle (0, 2, 4) true [],
    .triangle (0, 2, 7) true [],
    .triangle (0, 3, 9) true [],
    .triangle (7, 8, 9) true [],
    .triangle (2, 3, 8) false [],
    .triangle (3, 4, 9) false [],
    .triangle (3, 7, 8) false [],
    .triangle (1, 4, 9) false [],
    .triangle (0, 1, 3) false [],
    .triangle (0, 1, 4) false [],
    .triangle (3, 7, 9) false [8],
    .affine 0,
    .affine 1,
    .affine 16,
    .affine 17,
    .affine 18,
    .affine 2,
    .affine 20,
    .affine 21,
    .affine 22,
    .affine 24,
    .affine 25,
    .affine 26,
    .affine 27,
    .affine 28,
    .affine 29,
    .affine 3,
    .affine 31,
    .affine 32,
    .affine 33,
    .affine 4,
    .affine 5,
    .affine 6,
    .affine 7,
    .quad (2, 7, 3, 9) [8],
    .quad (0, 7, 3, 1) [8],
    .side 7 false,
    .side 8 false,
    .side 7 true,
    .top false true [],
    .top false false [],
    .top true false []]
    (term_rows% "../../../Data/CentralPairSidePairTop/RRTpp.txt")⟩

theorem RRTpp_checked : RRTpp.check (initial ++ pathAt 76) = true := by
  decide +kernel

theorem RRTpp_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    (ht : AllHold (SFact.Holds (TwoLowerSideTop.physicalPoint
      (TwoLowerSideTop.coordinates h c d f Y Z P Q R))) (pathAt 76)) : False :=
  Leaf.sound S (S.initial_signs.append ht) RRTpp_checked

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
