module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4534341167) 113375000000)),
    .box (0, 3, 9) true ((mkRat (1529819173) 113375000000)),
    .box (0, 4, 5) false ((mkRat (18058139043) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]⟩⟩

def bittt_node_rpmpmmpppmStage0Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmpppmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmStage0Facts0
theorem bittt_node_rpmpmmpppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts0 bittt_node_rpmpmmpppmStage0SignData1 = some bittt_node_rpmpmmpppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmStage0Facts1
theorem bittt_node_rpmpmmpppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts1 bittt_node_rpmpmmpppmStage0SignData2 = some bittt_node_rpmpmmpppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmStage0Facts2
theorem bittt_node_rpmpmmpppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts2 bittt_node_rpmpmmpppmStage0SignData3 = some bittt_node_rpmpmmpppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmStage0Facts3
theorem bittt_node_rpmpmmpppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts3 bittt_node_rpmpmmpppmStage0SignData4 = some bittt_node_rpmpmmpppmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts0 bittt_node_rpmpmmpppmStage0.signs = some bittt_node_rpmpmmpppmStage0Facts4 := by
  let chunks := bittt_node_rpmpmmpppmStage0SignData1 ++ (bittt_node_rpmpmmpppmStage0SignData2 ++ (bittt_node_rpmpmmpppmStage0SignData3 ++ (bittt_node_rpmpmmpppmStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts0 steps = some bittt_node_rpmpmmpppmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmStage0Signs3_checked (bittt_node_rpmpmmpppmStage0Signs4_checked))))

theorem bittt_node_rpmpmmpppmStage0Area_checked : bittt_node_rpmpmmpppmStage0.area.check .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts4 = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmStage0Factors_checked : bittt_node_rpmpmmpppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts4 bittt_node_rpmpmmpppmStage0.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0.coordinate.updates = some bittt_node_rpmpmmpppmStage0.coordinate.final := by
  rfl

theorem bittt_node_rpmpmmpppmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmStage0Input bittt_node_rpmpmmpppmStage0Facts4 bittt_node_rpmpmmpppmStage0.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmStage0Factors_checked bittt_node_rpmpmmpppmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmStage0_checked : bittt_node_rpmpmmpppmStage0.check .bittt bittt_node_rpmpmmpppmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmStage0Signs_checked bittt_node_rpmpmmpppmStage0Area_checked (bittt_node_rpmpmmpppmStage0Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
