module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1910725329) 45350000000)),
    .box (0, 4, 9) false ((mkRat (1742809847) 226750000000)),
    .box (2, 5, 7) false ((mkRat (8475698781) 125000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppmmmmmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpStage0Facts1 : List SFact := bittt_node_rmpppmmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpStage0Facts0
theorem bittt_node_rmpppmmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts0 bittt_node_rmpppmmmmmpStage0SignData1 = some bittt_node_rmpppmmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpStage0Facts2 : List SFact := bittt_node_rmpppmmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpStage0Facts1
theorem bittt_node_rmpppmmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts1 bittt_node_rmpppmmmmmpStage0SignData2 = some bittt_node_rmpppmmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpStage0Facts3 : List SFact := bittt_node_rmpppmmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpStage0Facts2
theorem bittt_node_rmpppmmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts2 bittt_node_rmpppmmmmmpStage0SignData3 = some bittt_node_rmpppmmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpStage0Facts4 : List SFact := bittt_node_rmpppmmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpStage0Facts3
theorem bittt_node_rmpppmmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts3 bittt_node_rmpppmmmmmpStage0SignData4 = some bittt_node_rmpppmmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmmpStage0.signs.drop 32).take 2
def bittt_node_rmpppmmmmmpStage0Facts5 : List SFact := bittt_node_rmpppmmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpStage0Facts4
theorem bittt_node_rmpppmmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts4 bittt_node_rmpppmmmmmpStage0SignData5 = some bittt_node_rmpppmmmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts0 bittt_node_rmpppmmmmmpStage0.signs = some bittt_node_rmpppmmmmmpStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmmpStage0SignData1 ++ (bittt_node_rmpppmmmmmpStage0SignData2 ++ (bittt_node_rmpppmmmmmpStage0SignData3 ++ (bittt_node_rmpppmmmmmpStage0SignData4 ++ (bittt_node_rmpppmmmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts0 steps = some bittt_node_rmpppmmmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmpStage0Signs4_checked (bittt_node_rmpppmmmmmpStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmmpStage0Area_checked : bittt_node_rmpppmmmmmpStage0.area.check .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts5 = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpStage0Factors_checked : bittt_node_rmpppmmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts5 bittt_node_rmpppmmmmmpStage0.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0.coordinate.updates = some bittt_node_rmpppmmmmmpStage0.coordinate.final := by
  rfl

theorem bittt_node_rmpppmmmmmpStage0Coordinate_checked :
    bittt_node_rmpppmmmmmpStage0.coordinate.check .bittt bittt_node_rmpppmmmmmpStage0Input bittt_node_rmpppmmmmmpStage0Facts5 bittt_node_rmpppmmmmmpStage0.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmpStage0Factors_checked bittt_node_rmpppmmmmmpStage0Cuts_checked

theorem bittt_node_rmpppmmmmmpStage0_checked : bittt_node_rmpppmmmmmpStage0.check .bittt bittt_node_rmpppmmmmmpStage0Input (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmpStage0Signs_checked bittt_node_rmpppmmmmmpStage0Area_checked (bittt_node_rmpppmmmmmpStage0Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
