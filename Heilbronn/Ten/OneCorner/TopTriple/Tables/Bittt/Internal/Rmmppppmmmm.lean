module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1805795929) 22675000000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (70844112) 1771484375)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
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
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (907) 1000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (342451172421) 453500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [2, 9, 3, 4, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (15289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 2, 20, 1, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [19, 37, 23, 2, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (29569) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [21, 4, 18, 6, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 12, 38, 0, 2, 11, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [21, 2, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [40, 4, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [28, 41, 37, 0, 43, 13, 21], ⟨areaIndex (4, 5, 8), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [30, 15, 8, 0, 7, 14, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [32, 19, 5, 39, 28, 29], ⟨areaIndex (0, 1, 6), false, ((mkRat (834893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [34, 44, 9, 4, 2, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (31779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [34, 44, 9, 4, 32, 21], ⟨areaIndex (3, 4, 5), false, ((mkRat (368359) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [48, 25, 23, 19, 2, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (121839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [36, 27, 24, 22, 41, 12, 16], ⟨areaIndex (1, 5, 9), true, ((mkRat (46843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [50, 0, 10], ⟨areaIndex (0, 1, 9), true, ((mkRat (139843) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [45, 4, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [46, 15, 8, 0, 52, 14, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (115843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [32, 19, 5, 49, 28, 29], ⟨areaIndex (0, 1, 6), false, ((mkRat (416373) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [53, 4, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (301843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [54, 15, 8, 0, 55, 14, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (116323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [56, 4, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (302323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [54, 15, 8, 0, 57, 14, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [58, 4, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [54, 15, 8, 0, 59, 14, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (58191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [60, 4, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (151191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [54, 15, 8, 0, 61, 14, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (116383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [62, 4, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (302383) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 51 (0, 1, 9) false, [((mkRat (-139843) 500000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 63 (0, 4, 9) false, [((mkRat (-302383) 1000000), []), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 0, true, ((mkRat (327159) 1000000))⟩,
    ⟨1, 12, true, ((mkRat (68301) 200000))⟩],
    [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1805795929) 22675000000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (70844112) 1771484375)),
    .box (0, 4, 9) false ((mkRat (3059320347) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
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
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmStage0Input : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage0Facts0
theorem bittt_node_rmmppppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts0 bittt_node_rmmppppmmmmStage0SignData1 = some bittt_node_rmmppppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage0Facts1
theorem bittt_node_rmmppppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts1 bittt_node_rmmppppmmmmStage0SignData2 = some bittt_node_rmmppppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage0Facts2
theorem bittt_node_rmmppppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts2 bittt_node_rmmppppmmmmStage0SignData3 = some bittt_node_rmmppppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmStage0.signs.drop 24).take 6
def bittt_node_rmmppppmmmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage0Facts3
theorem bittt_node_rmmppppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts3 bittt_node_rmmppppmmmmStage0SignData4 = some bittt_node_rmmppppmmmmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts0 bittt_node_rmmppppmmmmStage0.signs = some bittt_node_rmmppppmmmmStage0Facts4 := by
  let chunks := bittt_node_rmmppppmmmmStage0SignData1 ++ (bittt_node_rmmppppmmmmStage0SignData2 ++ (bittt_node_rmmppppmmmmStage0SignData3 ++ (bittt_node_rmmppppmmmmStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts0 steps = some bittt_node_rmmppppmmmmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmStage0Signs3_checked (bittt_node_rmmppppmmmmStage0Signs4_checked))))

theorem bittt_node_rmmppppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Seeds_checked : bittt_node_rmmppppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmStage0Seeds0_checked, bittt_node_rmmppppmmmmStage0Seeds1_checked, bittt_node_rmmppppmmmmStage0Seeds2_checked, bittt_node_rmmppppmmmmStage0Seeds3_checked, bittt_node_rmmppppmmmmStage0Seeds4_checked]

def bittt_node_rmmppppmmmmStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (907) 1000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (342451172421) 453500000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨35, true, ((mkRat (15289) 125000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (29569) 250000))⟩,
    ⟨458, true, ((mkRat (104693) 1000000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨48, true, ((mkRat (290693) 1000000))⟩,
    ⟨458, true, ((mkRat (2027) 15625))⟩,
    ⟨459, true, ((mkRat (112071) 1000000))⟩,
    ⟨16, false, ((mkRat (834893) 1000000))⟩,
    ⟨35, true, ((mkRat (31779) 250000))⟩,
    ⟨345, false, ((mkRat (368359) 500000))⟩,
    ⟨36, true, ((mkRat (121839) 1000000))⟩,
    ⟨159, true, ((mkRat (46843) 500000))⟩,
    ⟨19, true, ((mkRat (139843) 500000))⟩,
    ⟨49, true, ((mkRat (298071) 1000000))⟩,
    ⟨459, true, ((mkRat (115843) 1000000))⟩,
    ⟨16, false, ((mkRat (416373) 500000))⟩,
    ⟨49, true, ((mkRat (301843) 1000000))⟩,
    ⟨459, true, ((mkRat (116323) 1000000))⟩,
    ⟨49, true, ((mkRat (302323) 1000000))⟩,
    ⟨459, true, ((mkRat (14547) 125000))⟩,
    ⟨49, true, ((mkRat (37797) 125000))⟩,
    ⟨459, true, ((mkRat (58191) 500000))⟩,
    ⟨49, true, ((mkRat (151191) 500000))⟩,
    ⟨459, true, ((mkRat (116383) 1000000))⟩,
    ⟨49, true, ((mkRat (302383) 1000000))⟩]
theorem bittt_node_rmmppppmmmmStage0Records_eq : bittt_node_rmmppppmmmmStage0Records = bittt_node_rmmppppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmStage0Area0_checked :
    bittt_node_rmmppppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 bittt_node_rmmppppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Area1_checked :
    bittt_node_rmmppppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 bittt_node_rmmppppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Area2_checked :
    bittt_node_rmmppppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 bittt_node_rmmppppmmmmStage0Records (24,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Area_checked :
    bittt_node_rmmppppmmmmStage0.area.check .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmStage0Records [(0, 12), (12, 12), (24, 3)] bittt_node_rmmppppmmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmStage0Area0_checked, bittt_node_rmmppppmmmmStage0Area1_checked, bittt_node_rmmppppmmmmStage0Area2_checked]

theorem bittt_node_rmmppppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmStage0.coordinate.factors (0,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 bittt_node_rmmppppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Factors_checked : bittt_node_rmmppppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 bittt_node_rmmppppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmStage0Factors0_checked]

def bittt_node_rmmppppmmmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmStage0.coordinate.updates.drop 0).take 2
def bittt_node_rmmppppmmmmStage0CutBox1 : Box := [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0CutData1 = some bittt_node_rmmppppmmmmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0.coordinate.updates = some bittt_node_rmmppppmmmmStage0.coordinate.final := by
  exact bittt_node_rmmppppmmmmStage0Cut1_checked

theorem bittt_node_rmmppppmmmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmStage0Input bittt_node_rmmppppmmmmStage0Facts4 bittt_node_rmmppppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmStage0Factors_checked bittt_node_rmmppppmmmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmStage0_checked : bittt_node_rmmppppmmmmStage0.check .bittt bittt_node_rmmppppmmmmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmStage0Signs_checked bittt_node_rmmppppmmmmStage0Area_checked (bittt_node_rmmppppmmmmStage0Records_eq ▸ bittt_node_rmmppppmmmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmStage1Input : Box := [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage1Facts0
theorem bittt_node_rmmppppmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts0 bittt_node_rmmppppmmmmStage1SignData1 = some bittt_node_rmmppppmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage1Facts1
theorem bittt_node_rmmppppmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts1 bittt_node_rmmppppmmmmStage1SignData2 = some bittt_node_rmmppppmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage1Facts2
theorem bittt_node_rmmppppmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts2 bittt_node_rmmppppmmmmStage1SignData3 = some bittt_node_rmmppppmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmStage1.signs.drop 24).take 6
def bittt_node_rmmppppmmmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmStage1Facts3
theorem bittt_node_rmmppppmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts3 bittt_node_rmmppppmmmmStage1SignData4 = some bittt_node_rmmppppmmmmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts0 bittt_node_rmmppppmmmmStage1.signs = some bittt_node_rmmppppmmmmStage1Facts4 := by
  let chunks := bittt_node_rmmppppmmmmStage1SignData1 ++ (bittt_node_rmmppppmmmmStage1SignData2 ++ (bittt_node_rmmppppmmmmStage1SignData3 ++ (bittt_node_rmmppppmmmmStage1SignData4)))
  have hSteps : chunks = bittt_node_rmmppppmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts0 steps = some bittt_node_rmmppppmmmmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmStage1Signs3_checked (bittt_node_rmmppppmmmmStage1Signs4_checked))))

theorem bittt_node_rmmppppmmmmStage1Area_checked : bittt_node_rmmppppmmmmStage1.area.check .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts4 = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage1Factors_checked : bittt_node_rmmppppmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts4 bittt_node_rmmppppmmmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1.coordinate.updates = some bittt_node_rmmppppmmmmStage1.coordinate.final := by
  rfl

theorem bittt_node_rmmppppmmmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmStage1Input bittt_node_rmmppppmmmmStage1Facts4 bittt_node_rmmppppmmmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmStage1Factors_checked bittt_node_rmmppppmmmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmStage1_checked : bittt_node_rmmppppmmmmStage1.check .bittt bittt_node_rmmppppmmmmStage1Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmStage1Signs_checked bittt_node_rmmppppmmmmStage1Area_checked (bittt_node_rmmppppmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
