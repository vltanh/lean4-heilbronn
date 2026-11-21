module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4534341167) 113375000000)),
    .box (0, 3, 9) true ((mkRat (1529819173) 113375000000)),
    .box (0, 4, 5) false ((mkRat (18058139043) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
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
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (684904251499) 907000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [2, 6, 3, 5, 26], ⟨areaIndex (0, 4, 5), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [15, 3, 13, 4, 25], ⟨areaIndex (3, 5, 7), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [16, 0, 10, 2, 28], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [14, 30, 19, 2, 29], ⟨areaIndex (0, 4, 6), true, ((mkRat (118701) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [32, 1, 2, 9, 0, 11, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [31, 3, 6], ⟨areaIndex (0, 3, 7), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [20, 33, 7], ⟨areaIndex (0, 4, 7), true, ((mkRat (304701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [24, 34, 30, 1, 35, 12, 15], ⟨areaIndex (3, 5, 7), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [26, 37, 6, 3, 2, 36], ⟨areaIndex (0, 4, 5), true, ((mkRat (8041) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [26, 37, 6, 3, 25, 15], ⟨areaIndex (3, 4, 5), false, ((mkRat (9209) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [39, 19, 17, 14, 2, 38], ⟨areaIndex (0, 4, 6), true, ((mkRat (122033) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [37, 3, 6], ⟨areaIndex (0, 3, 7), true, ((mkRat (19733) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [20, 40, 7], ⟨areaIndex (0, 4, 7), true, ((mkRat (308033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [2, 6, 3, 42, 26], ⟨areaIndex (0, 4, 5), true, ((mkRat (129031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [14, 43, 19, 2, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (763) 6250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [20, 44, 7], ⟨areaIndex (0, 4, 7), true, ((mkRat (3851) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [24, 34, 43, 1, 41, 12, 15], ⟨areaIndex (3, 5, 7), true, ((mkRat (33047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [26, 46, 6, 3, 2, 45], ⟨areaIndex (0, 4, 5), true, ((mkRat (32259) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [39, 19, 17, 14, 2, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (122081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [46, 3, 6], ⟨areaIndex (0, 3, 7), true, ((mkRat (79547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [24, 34, 47, 1, 49, 12, 15], ⟨areaIndex (3, 5, 7), true, ((mkRat (13243) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [50, 3, 6], ⟨areaIndex (0, 3, 7), true, ((mkRat (31843) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [2, 22, 15, 8, 51, 21, 27], ⟨areaIndex (3, 6, 8), true, ((mkRat (69333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [24, 34, 47, 1, 51, 12, 15], ⟨areaIndex (3, 5, 7), true, ((mkRat (66227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [26, 53, 6, 3, 8, 52, 22], ⟨areaIndex (5, 6, 8), true, ((mkRat (98141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [53, 3, 6], ⟨areaIndex (0, 3, 7), true, ((mkRat (159227) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [19, 21, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (284141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [28, 21, 8, 48, 55, 15, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (139323) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 56 (4, 5, 8) true, [((mkRat (-284141) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 57 (3, 6, 7) false, [((mkRat (-139323) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩],
    [⟨0, 5, false, ((mkRat (639943) 1000000))⟩,
    ⟨0, 10, true, ((mkRat (206091) 500000))⟩,
    ⟨1, 6, false, ((mkRat (164691) 200000))⟩],
    [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1504201609) 45350000000)),
    .box (0, 3, 9) true ((mkRat (1529819173) 113375000000)),
    .box (0, 4, 5) false ((mkRat (17463743057) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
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
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmStage0Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (646457) 1000000)), ((mkRat (103303) 500000), (mkRat (26263) 31250)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (406399) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpppmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage0Facts0
theorem bittt_node_rpmpmmpppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts0 bittt_node_rpmpmmpppmmStage0SignData1 = some bittt_node_rpmpmmpppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage0Facts1
theorem bittt_node_rpmpmmpppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts1 bittt_node_rpmpmmpppmmStage0SignData2 = some bittt_node_rpmpmmpppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage0Facts2
theorem bittt_node_rpmpmmpppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts2 bittt_node_rpmpmmpppmmStage0SignData3 = some bittt_node_rpmpmmpppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage0Facts3
theorem bittt_node_rpmpmmpppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts3 bittt_node_rpmpmmpppmmStage0SignData4 = some bittt_node_rpmpmmpppmmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts0 bittt_node_rpmpmmpppmmStage0.signs = some bittt_node_rpmpmmpppmmStage0Facts4 := by
  let chunks := bittt_node_rpmpmmpppmmStage0SignData1 ++ (bittt_node_rpmpmmpppmmStage0SignData2 ++ (bittt_node_rpmpmmpppmmStage0SignData3 ++ (bittt_node_rpmpmmpppmmStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts0 steps = some bittt_node_rpmpmmpppmmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmStage0Signs3_checked (bittt_node_rpmpmmpppmmStage0Signs4_checked))))

theorem bittt_node_rpmpmmpppmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmStage0.area.seeds (24,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Seeds_checked : bittt_node_rpmpmmpppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmStage0Seeds0_checked, bittt_node_rpmpmmpppmmStage0Seeds1_checked, bittt_node_rpmpmmpppmmStage0Seeds2_checked, bittt_node_rpmpmmpppmmStage0Seeds3_checked]

def bittt_node_rpmpmmpppmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (684904251499) 907000000000))⟩,
    ⟨45, true, ((mkRat (62881) 500000))⟩,
    ⟨357, true, ((mkRat (104693) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (118701) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨37, true, ((mkRat (290693) 1000000))⟩,
    ⟨47, true, ((mkRat (304701) 1000000))⟩,
    ⟨357, true, ((mkRat (2027) 15625))⟩,
    ⟨45, true, ((mkRat (8041) 62500))⟩,
    ⟨345, false, ((mkRat (9209) 12500))⟩,
    ⟨46, true, ((mkRat (122033) 1000000))⟩,
    ⟨37, true, ((mkRat (19733) 62500))⟩,
    ⟨47, true, ((mkRat (308033) 1000000))⟩,
    ⟨45, true, ((mkRat (129031) 1000000))⟩,
    ⟨46, true, ((mkRat (763) 6250))⟩,
    ⟨47, true, ((mkRat (3851) 12500))⟩,
    ⟨357, true, ((mkRat (33047) 250000))⟩,
    ⟨45, true, ((mkRat (32259) 250000))⟩,
    ⟨46, true, ((mkRat (122081) 1000000))⟩,
    ⟨37, true, ((mkRat (79547) 250000))⟩,
    ⟨357, true, ((mkRat (13243) 100000))⟩,
    ⟨37, true, ((mkRat (31843) 100000))⟩,
    ⟨368, true, ((mkRat (69333) 500000))⟩,
    ⟨357, true, ((mkRat (66227) 500000))⟩,
    ⟨568, true, ((mkRat (98141) 1000000))⟩,
    ⟨37, true, ((mkRat (159227) 500000))⟩,
    ⟨458, true, ((mkRat (284141) 1000000))⟩,
    ⟨367, true, ((mkRat (139323) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmStage0Records_eq : bittt_node_rpmpmmpppmmStage0Records = bittt_node_rpmpmmpppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmStage0Area0_checked :
    bittt_node_rpmpmmpppmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 bittt_node_rpmpmmpppmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Area1_checked :
    bittt_node_rpmpmmpppmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 bittt_node_rpmpmmpppmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Area2_checked :
    bittt_node_rpmpmmpppmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 bittt_node_rpmpmmpppmmStage0Records (24,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Area_checked :
    bittt_node_rpmpmmpppmmStage0.area.check .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmStage0Records [(0, 12), (12, 12), (24, 4)] bittt_node_rpmpmmpppmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmStage0Area0_checked, bittt_node_rpmpmmpppmmStage0Area1_checked, bittt_node_rpmpmmpppmmStage0Area2_checked]

theorem bittt_node_rpmpmmpppmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmStage0.coordinate.factors (0,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 bittt_node_rpmpmmpppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Factors_checked : bittt_node_rpmpmmpppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 bittt_node_rpmpmmpppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmStage0Factors0_checked]

def bittt_node_rpmpmmpppmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmStage0.coordinate.updates.drop 0).take 3
def bittt_node_rpmpmmpppmmStage0CutBox1 : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0CutData1 = some bittt_node_rpmpmmpppmmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmStage0.coordinate.final := by
  exact bittt_node_rpmpmmpppmmStage0Cut1_checked

theorem bittt_node_rpmpmmpppmmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmStage0Input bittt_node_rpmpmmpppmmStage0Facts4 bittt_node_rpmpmmpppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmStage0Factors_checked bittt_node_rpmpmmpppmmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmStage0_checked : bittt_node_rpmpmmpppmmStage0.check .bittt bittt_node_rpmpmmpppmmStage0Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmStage0Signs_checked bittt_node_rpmpmmpppmmStage0Area_checked (bittt_node_rpmpmmpppmmStage0Records_eq ▸ bittt_node_rpmpmmpppmmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmStage1Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpppmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage1Facts0
theorem bittt_node_rpmpmmpppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts0 bittt_node_rpmpmmpppmmStage1SignData1 = some bittt_node_rpmpmmpppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage1Facts1
theorem bittt_node_rpmpmmpppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts1 bittt_node_rpmpmmpppmmStage1SignData2 = some bittt_node_rpmpmmpppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage1Facts2
theorem bittt_node_rpmpmmpppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts2 bittt_node_rpmpmmpppmmStage1SignData3 = some bittt_node_rpmpmmpppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmStage1Facts3
theorem bittt_node_rpmpmmpppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts3 bittt_node_rpmpmmpppmmStage1SignData4 = some bittt_node_rpmpmmpppmmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts0 bittt_node_rpmpmmpppmmStage1.signs = some bittt_node_rpmpmmpppmmStage1Facts4 := by
  let chunks := bittt_node_rpmpmmpppmmStage1SignData1 ++ (bittt_node_rpmpmmpppmmStage1SignData2 ++ (bittt_node_rpmpmmpppmmStage1SignData3 ++ (bittt_node_rpmpmmpppmmStage1SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts0 steps = some bittt_node_rpmpmmpppmmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmStage1Signs3_checked (bittt_node_rpmpmmpppmmStage1Signs4_checked))))

theorem bittt_node_rpmpmmpppmmStage1Area_checked : bittt_node_rpmpmmpppmmStage1.area.check .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts4 = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage1Factors_checked : bittt_node_rpmpmmpppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts4 bittt_node_rpmpmmpppmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmStage1.coordinate.final := by
  rfl

theorem bittt_node_rpmpmmpppmmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmStage1Input bittt_node_rpmpmmpppmmStage1Facts4 bittt_node_rpmpmmpppmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmStage1Factors_checked bittt_node_rpmpmmpppmmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmStage1_checked : bittt_node_rpmpmmpppmmStage1.check .bittt bittt_node_rpmpmmpppmmStage1Input (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmStage1Signs_checked bittt_node_rpmpmmpppmmStage1Area_checked (bittt_node_rpmpmmpppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
