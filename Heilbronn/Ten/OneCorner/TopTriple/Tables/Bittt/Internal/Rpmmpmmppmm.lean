module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmmppmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (731747399) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2291292917) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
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
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (4, 7, 9) false [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 0 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩],
    [⟨0, 13, false, ((mkRat (8819) 10000))⟩,
    ⟨1, 12, true, ((mkRat (18251) 50000))⟩,
    ⟨0, 13, false, ((mkRat (881887) 1000000))⟩,
    ⟨1, 12, true, ((mkRat (36503) 100000))⟩,
    ⟨0, 13, false, ((mkRat (881877) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (731747399) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2300158127) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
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
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]

def bittt_node_rpmmpmmppmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmmpmmppmmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage0Facts0
theorem bittt_node_rpmmpmmppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts0 bittt_node_rpmmpmmppmmStage0SignData1 = some bittt_node_rpmmpmmppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage0Facts1
theorem bittt_node_rpmmpmmppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts1 bittt_node_rpmmpmmppmmStage0SignData2 = some bittt_node_rpmmpmmppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage0Facts2
theorem bittt_node_rpmmpmmppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts2 bittt_node_rpmmpmmppmmStage0SignData3 = some bittt_node_rpmmpmmppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage0Facts3
theorem bittt_node_rpmmpmmppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts3 bittt_node_rpmmpmmppmmStage0SignData4 = some bittt_node_rpmmpmmppmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmStage0.signs.drop 32).take 1
def bittt_node_rpmmpmmppmmStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage0Facts4
theorem bittt_node_rpmmpmmppmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts4 bittt_node_rpmmpmmppmmStage0SignData5 = some bittt_node_rpmmpmmppmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts0 bittt_node_rpmmpmmppmmStage0.signs = some bittt_node_rpmmpmmppmmStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmStage0SignData1 ++ (bittt_node_rpmmpmmppmmStage0SignData2 ++ (bittt_node_rpmmpmmppmmStage0SignData3 ++ (bittt_node_rpmmpmmppmmStage0SignData4 ++ (bittt_node_rpmmpmmppmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts0 steps = some bittt_node_rpmmpmmppmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmStage0Signs4_checked (bittt_node_rpmmpmmppmmStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmStage0Area_checked : bittt_node_rpmmpmmppmmStage0.area.check .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts5 = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmStage0.coordinate.factors (0,2)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts5 bittt_node_rpmmpmmppmmStage0.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmStage0Factors_checked : bittt_node_rpmmpmmppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts5 bittt_node_rpmmpmmppmmStage0.area.records) = true := by
  apply list_all_of_slices [(0, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmStage0Factors0_checked]

def bittt_node_rpmmpmmppmmStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]
theorem bittt_node_rpmmpmmppmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0CutData1 = some bittt_node_rpmmpmmppmmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0.coordinate.updates = some bittt_node_rpmmpmmppmmStage0.coordinate.final := by
  exact bittt_node_rpmmpmmppmmStage0Cut1_checked

theorem bittt_node_rpmmpmmppmmStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmStage0Input bittt_node_rpmmpmmppmmStage0Facts5 bittt_node_rpmmpmmppmmStage0.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmStage0Factors_checked bittt_node_rpmmpmmppmmStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmStage0_checked : bittt_node_rpmmpmmppmmStage0.check .bittt bittt_node_rpmmpmmppmmStage0Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmStage0Signs_checked bittt_node_rpmmpmmppmmStage0Area_checked (bittt_node_rpmmpmmppmmStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36503) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881877) 1000000))]

def bittt_node_rpmmpmmppmmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmmpmmppmmStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmmStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmStage1Facts1 : List SFact := bittt_node_rpmmpmmppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage1Facts0
theorem bittt_node_rpmmpmmppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts0 bittt_node_rpmmpmmppmmStage1SignData1 = some bittt_node_rpmmpmmppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmmStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmStage1Facts2 : List SFact := bittt_node_rpmmpmmppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage1Facts1
theorem bittt_node_rpmmpmmppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts1 bittt_node_rpmmpmmppmmStage1SignData2 = some bittt_node_rpmmpmmppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmmStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmStage1Facts3 : List SFact := bittt_node_rpmmpmmppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage1Facts2
theorem bittt_node_rpmmpmmppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts2 bittt_node_rpmmpmmppmmStage1SignData3 = some bittt_node_rpmmpmmppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmmStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmStage1Facts4 : List SFact := bittt_node_rpmmpmmppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage1Facts3
theorem bittt_node_rpmmpmmppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts3 bittt_node_rpmmpmmppmmStage1SignData4 = some bittt_node_rpmmpmmppmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmmStage1.signs.drop 32).take 1
def bittt_node_rpmmpmmppmmStage1Facts5 : List SFact := bittt_node_rpmmpmmppmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmStage1Facts4
theorem bittt_node_rpmmpmmppmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts4 bittt_node_rpmmpmmppmmStage1SignData5 = some bittt_node_rpmmpmmppmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts0 bittt_node_rpmmpmmppmmStage1.signs = some bittt_node_rpmmpmmppmmStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmmStage1SignData1 ++ (bittt_node_rpmmpmmppmmStage1SignData2 ++ (bittt_node_rpmmpmmppmmStage1SignData3 ++ (bittt_node_rpmmpmmppmmStage1SignData4 ++ (bittt_node_rpmmpmmppmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts0 steps = some bittt_node_rpmmpmmppmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmStage1Signs4_checked (bittt_node_rpmmpmmppmmStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmmStage1Area_checked : bittt_node_rpmmpmmppmmStage1.area.check .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmStage1Factors_checked : bittt_node_rpmmpmmppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts5 bittt_node_rpmmpmmppmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1.coordinate.updates = some bittt_node_rpmmpmmppmmStage1.coordinate.final := by
  rfl

theorem bittt_node_rpmmpmmppmmStage1Coordinate_checked :
    bittt_node_rpmmpmmppmmStage1.coordinate.check .bittt bittt_node_rpmmpmmppmmStage1Input bittt_node_rpmmpmmppmmStage1Facts5 bittt_node_rpmmpmmppmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmStage1Factors_checked bittt_node_rpmmpmmppmmStage1Cuts_checked

theorem bittt_node_rpmmpmmppmmStage1_checked : bittt_node_rpmmpmmppmmStage1.check .bittt bittt_node_rpmmpmmppmmStage1Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmStage1Signs_checked bittt_node_rpmmpmmppmmStage1Area_checked (bittt_node_rpmmpmmppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
