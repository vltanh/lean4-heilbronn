module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (2182945413) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (7520372047) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3059320347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (907) 1000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (25492797) 31250000))),
    (.cap (3, 4, 5) true .box, ((mkRat (342451172421) 453500000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 4, 5, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (127347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 3, 22, 1, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 37, 24, 3, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (7431) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [23, 5, 20, 7, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 38, 0, 3, 14, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [25, 39, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (4764) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [40, 5, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [28, 41, 37, 0, 43, 16, 23], ⟨areaIndex (4, 5, 8), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [30, 18, 9, 0, 8, 17, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [32, 21, 6, 39, 28, 29], ⟨areaIndex (0, 1, 6), false, ((mkRat (20863) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [34, 44, 10, 5, 32, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (368359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [35, 45, 11, 5, 3, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (130299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [47, 26, 24, 21, 3, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (382) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [25, 49, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (3853) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [45, 5, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 11, 50, 5, 35], ⟨areaIndex (0, 3, 5), true, ((mkRat (130681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 52, 24, 3, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (122289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [25, 53, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (308289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 18, 9, 0, 51, 17, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (115853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [35, 55, 11, 5, 3, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (65343) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [13, 56, 15, 1, 14, 3, 28], ⟨areaIndex (2, 4, 5), true, ((mkRat (49371) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [57, 2, 5], ⟨areaIndex (0, 2, 4), true, ((mkRat (142371) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 58 (0, 2, 4) true, [((mkRat (-142371) 500000), []), (1, [1])]⟩],
    [⟨0, 1, true, ((mkRat (142371) 500000))⟩],
    [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (2182945413) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (7520372047) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3059320347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmppStage0Input : Box := [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmmmppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppStage0Facts1 : List SFact := bittt_node_rmmppppmmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage0Facts0
theorem bittt_node_rmmppppmmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts0 bittt_node_rmmppppmmmmppStage0SignData1 = some bittt_node_rmmppppmmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppStage0Facts2 : List SFact := bittt_node_rmmppppmmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage0Facts1
theorem bittt_node_rmmppppmmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts1 bittt_node_rmmppppmmmmppStage0SignData2 = some bittt_node_rmmppppmmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppStage0Facts3 : List SFact := bittt_node_rmmppppmmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage0Facts2
theorem bittt_node_rmmppppmmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts2 bittt_node_rmmppppmmmmppStage0SignData3 = some bittt_node_rmmppppmmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmppStage0.signs.drop 24).take 7
def bittt_node_rmmppppmmmmppStage0Facts4 : List SFact := bittt_node_rmmppppmmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage0Facts3
theorem bittt_node_rmmppppmmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts3 bittt_node_rmmppppmmmmppStage0SignData4 = some bittt_node_rmmppppmmmmppStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts0 bittt_node_rmmppppmmmmppStage0.signs = some bittt_node_rmmppppmmmmppStage0Facts4 := by
  let chunks := bittt_node_rmmppppmmmmppStage0SignData1 ++ (bittt_node_rmmppppmmmmppStage0SignData2 ++ (bittt_node_rmmppppmmmmppStage0SignData3 ++ (bittt_node_rmmppppmmmmppStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts0 steps = some bittt_node_rmmppppmmmmppStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmppStage0Signs3_checked (bittt_node_rmmppppmmmmppStage0Signs4_checked))))

theorem bittt_node_rmmppppmmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmppStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Seeds_checked : bittt_node_rmmppppmmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppStage0Seeds0_checked, bittt_node_rmmppppmmmmppStage0Seeds1_checked, bittt_node_rmmppppmmmmppStage0Seeds2_checked, bittt_node_rmmppppmmmmppStage0Seeds3_checked, bittt_node_rmmppppmmmmppStage0Seeds4_checked]

def bittt_node_rmmppppmmmmppStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (907) 1000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (25492797) 31250000))⟩,
    ⟨345, false, ((mkRat (342451172421) 453500000000))⟩,
    ⟨35, true, ((mkRat (127347) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (7431) 62500))⟩,
    ⟨458, true, ((mkRat (104693) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨39, true, ((mkRat (4764) 15625))⟩,
    ⟨48, true, ((mkRat (290693) 1000000))⟩,
    ⟨458, true, ((mkRat (2027) 15625))⟩,
    ⟨459, true, ((mkRat (112071) 1000000))⟩,
    ⟨16, false, ((mkRat (20863) 25000))⟩,
    ⟨345, false, ((mkRat (368359) 500000))⟩,
    ⟨35, true, ((mkRat (130299) 1000000))⟩,
    ⟨36, true, ((mkRat (382) 3125))⟩,
    ⟨39, true, ((mkRat (3853) 12500))⟩,
    ⟨49, true, ((mkRat (298071) 1000000))⟩,
    ⟨35, true, ((mkRat (130681) 1000000))⟩,
    ⟨36, true, ((mkRat (122289) 1000000))⟩,
    ⟨39, true, ((mkRat (308289) 1000000))⟩,
    ⟨459, true, ((mkRat (115853) 1000000))⟩,
    ⟨35, true, ((mkRat (65343) 500000))⟩,
    ⟨245, true, ((mkRat (49371) 500000))⟩,
    ⟨24, true, ((mkRat (142371) 500000))⟩]
theorem bittt_node_rmmppppmmmmppStage0Records_eq : bittt_node_rmmppppmmmmppStage0Records = bittt_node_rmmppppmmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmppStage0Area0_checked :
    bittt_node_rmmppppmmmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 bittt_node_rmmppppmmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Area1_checked :
    bittt_node_rmmppppmmmmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 bittt_node_rmmppppmmmmppStage0Records (12,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Area_checked :
    bittt_node_rmmppppmmmmppStage0.area.check .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmppStage0Records [(0, 12), (12, 10)] bittt_node_rmmppppmmmmppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppStage0Area0_checked, bittt_node_rmmppppmmmmppStage0Area1_checked]

theorem bittt_node_rmmppppmmmmppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmppStage0.coordinate.factors (0,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 bittt_node_rmmppppmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Factors_checked : bittt_node_rmmppppmmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 bittt_node_rmmppppmmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppStage0Factors0_checked]

def bittt_node_rmmppppmmmmppStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmppStage0.coordinate.updates.drop 0).take 1
def bittt_node_rmmppppmmmmppStage0CutBox1 : Box := [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0CutData1 = some bittt_node_rmmppppmmmmppStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0.coordinate.updates = some bittt_node_rmmppppmmmmppStage0.coordinate.final := by
  exact bittt_node_rmmppppmmmmppStage0Cut1_checked

theorem bittt_node_rmmppppmmmmppStage0Coordinate_checked :
    bittt_node_rmmppppmmmmppStage0.coordinate.check .bittt bittt_node_rmmppppmmmmppStage0Input bittt_node_rmmppppmmmmppStage0Facts4 bittt_node_rmmppppmmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmppStage0Factors_checked bittt_node_rmmppppmmmmppStage0Cuts_checked

theorem bittt_node_rmmppppmmmmppStage0_checked : bittt_node_rmmppppmmmmppStage0.check .bittt bittt_node_rmmppppmmmmppStage0Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmppStage0Signs_checked bittt_node_rmmppppmmmmppStage0Area_checked (bittt_node_rmmppppmmmmppStage0Records_eq ▸ bittt_node_rmmppppmmmmppStage0Coordinate_checked)

def bittt_node_rmmppppmmmmppStage1Input : Box := [((mkRat (327159) 1000000), 1), ((mkRat (142371) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmppStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmmmppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppStage1Facts1 : List SFact := bittt_node_rmmppppmmmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage1Facts0
theorem bittt_node_rmmppppmmmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts0 bittt_node_rmmppppmmmmppStage1SignData1 = some bittt_node_rmmppppmmmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppStage1Facts2 : List SFact := bittt_node_rmmppppmmmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage1Facts1
theorem bittt_node_rmmppppmmmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts1 bittt_node_rmmppppmmmmppStage1SignData2 = some bittt_node_rmmppppmmmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppStage1Facts3 : List SFact := bittt_node_rmmppppmmmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage1Facts2
theorem bittt_node_rmmppppmmmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts2 bittt_node_rmmppppmmmmppStage1SignData3 = some bittt_node_rmmppppmmmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmppStage1.signs.drop 24).take 7
def bittt_node_rmmppppmmmmppStage1Facts4 : List SFact := bittt_node_rmmppppmmmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppStage1Facts3
theorem bittt_node_rmmppppmmmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts3 bittt_node_rmmppppmmmmppStage1SignData4 = some bittt_node_rmmppppmmmmppStage1Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts0 bittt_node_rmmppppmmmmppStage1.signs = some bittt_node_rmmppppmmmmppStage1Facts4 := by
  let chunks := bittt_node_rmmppppmmmmppStage1SignData1 ++ (bittt_node_rmmppppmmmmppStage1SignData2 ++ (bittt_node_rmmppppmmmmppStage1SignData3 ++ (bittt_node_rmmppppmmmmppStage1SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts0 steps = some bittt_node_rmmppppmmmmppStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmppStage1Signs3_checked (bittt_node_rmmppppmmmmppStage1Signs4_checked))))

theorem bittt_node_rmmppppmmmmppStage1Area_checked : bittt_node_rmmppppmmmmppStage1.area.check .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts4 = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage1Factors_checked : bittt_node_rmmppppmmmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts4 bittt_node_rmmppppmmmmppStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1.coordinate.updates = some bittt_node_rmmppppmmmmppStage1.coordinate.final := by
  rfl

theorem bittt_node_rmmppppmmmmppStage1Coordinate_checked :
    bittt_node_rmmppppmmmmppStage1.coordinate.check .bittt bittt_node_rmmppppmmmmppStage1Input bittt_node_rmmppppmmmmppStage1Facts4 bittt_node_rmmppppmmmmppStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmppStage1Factors_checked bittt_node_rmmppppmmmmppStage1Cuts_checked

theorem bittt_node_rmmppppmmmmppStage1_checked : bittt_node_rmmppppmmmmppStage1.check .bittt bittt_node_rmmppppmmmmppStage1Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmppStage1Signs_checked bittt_node_rmmppppmmmmppStage1Area_checked (bittt_node_rmmppppmmmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
