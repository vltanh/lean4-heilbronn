module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmStage0 : Stage :=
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
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (907) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (815771597) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (684904251499) 907000000000)))], #[⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [2, 10, 3, 7, 32], ⟨areaIndex (0, 4, 5), true, ((mkRat (127347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [20, 3, 18, 5, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (104693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [21, 0, 13, 2, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [19, 35, 24, 2, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (7431) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [37, 1, 2, 12, 0, 14, 26], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [36, 3, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 38, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (4764) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [28, 39, 35, 1, 40, 15, 20], ⟨areaIndex (3, 5, 7), true, ((mkRat (2027) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [29, 17, 8, 1, 6, 16, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [30, 19, 38, 4, 27, 28], ⟨areaIndex (0, 2, 6), false, ((mkRat (20863) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [31, 42, 9, 3, 30, 20], ⟨areaIndex (3, 4, 5), false, ((mkRat (9209) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [32, 43, 10, 3, 2, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (130299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [45, 24, 22, 19, 2, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (382) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [43, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [25, 47, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (3853) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [2, 10, 3, 49, 32], ⟨areaIndex (0, 4, 5), true, ((mkRat (3267) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [19, 50, 24, 2, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (7643) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 51, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (4817) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [44, 17, 8, 1, 48, 16, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (115853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [30, 19, 51, 4, 27, 28], ⟨areaIndex (0, 2, 6), false, ((mkRat (33299) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [32, 53, 10, 3, 2, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (65343) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [45, 24, 22, 19, 2, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (122289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [53, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (301853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [54, 17, 8, 1, 57, 16, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (29083) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [30, 19, 56, 4, 27, 28], ⟨areaIndex (0, 2, 6), false, ((mkRat (416237) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [58, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (75583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 17, 8, 1, 60, 16, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (23277) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [61, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (60477) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 17, 8, 1, 62, 16, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (116391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [63, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (302391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 17, 8, 1, 64, 16, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (14549) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [65, 3, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (37799) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 66 (0, 3, 9) true, [((mkRat (-37799) 125000), []), (-1, [2, 12]), (1, [13])]⟩],
    [⟨0, 13, true, ((mkRat (170757) 500000))⟩],
    [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1504201609) 45350000000)),
    .box (0, 3, 9) true ((mkRat (1528685423) 113375000000)),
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
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmStage0Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpppmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage0Facts0
theorem bittt_node_rpmpmmpppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts0 bittt_node_rpmpmmpppmmmStage0SignData1 = some bittt_node_rpmpmmpppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage0Facts1
theorem bittt_node_rpmpmmpppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts1 bittt_node_rpmpmmpppmmmStage0SignData2 = some bittt_node_rpmpmmpppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage0Facts2
theorem bittt_node_rpmpmmpppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts2 bittt_node_rpmpmmpppmmmStage0SignData3 = some bittt_node_rpmpmmpppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage0Facts3
theorem bittt_node_rpmpmmpppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts3 bittt_node_rpmpmmpppmmmStage0SignData4 = some bittt_node_rpmpmmpppmmmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts0 bittt_node_rpmpmmpppmmmStage0.signs = some bittt_node_rpmpmmpppmmmStage0Facts4 := by
  let chunks := bittt_node_rpmpmmpppmmmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmStage0Signs3_checked (bittt_node_rpmpmmpppmmmStage0Signs4_checked))))

theorem bittt_node_rpmpmmpppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmStage0.area.seeds (32,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Seeds_checked : bittt_node_rpmpmmpppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmStage0Seeds4_checked]

def bittt_node_rpmpmmpppmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (907) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨39, false, ((mkRat (815771597) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (684904251499) 907000000000))⟩,
    ⟨45, true, ((mkRat (127347) 1000000))⟩,
    ⟨357, true, ((mkRat (104693) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (7431) 62500))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨37, true, ((mkRat (290693) 1000000))⟩,
    ⟨49, true, ((mkRat (4764) 15625))⟩,
    ⟨357, true, ((mkRat (2027) 15625))⟩,
    ⟨359, true, ((mkRat (112071) 1000000))⟩,
    ⟨26, false, ((mkRat (20863) 25000))⟩,
    ⟨345, false, ((mkRat (9209) 12500))⟩,
    ⟨45, true, ((mkRat (130299) 1000000))⟩,
    ⟨46, true, ((mkRat (382) 3125))⟩,
    ⟨39, true, ((mkRat (298071) 1000000))⟩,
    ⟨49, true, ((mkRat (3853) 12500))⟩,
    ⟨45, true, ((mkRat (3267) 25000))⟩,
    ⟨46, true, ((mkRat (7643) 62500))⟩,
    ⟨49, true, ((mkRat (4817) 15625))⟩,
    ⟨359, true, ((mkRat (115853) 1000000))⟩,
    ⟨26, false, ((mkRat (33299) 40000))⟩,
    ⟨45, true, ((mkRat (65343) 500000))⟩,
    ⟨46, true, ((mkRat (122289) 1000000))⟩,
    ⟨39, true, ((mkRat (301853) 1000000))⟩,
    ⟨359, true, ((mkRat (29083) 250000))⟩,
    ⟨26, false, ((mkRat (416237) 500000))⟩,
    ⟨39, true, ((mkRat (75583) 250000))⟩,
    ⟨359, true, ((mkRat (23277) 200000))⟩,
    ⟨39, true, ((mkRat (60477) 200000))⟩,
    ⟨359, true, ((mkRat (116391) 1000000))⟩,
    ⟨39, true, ((mkRat (302391) 1000000))⟩,
    ⟨359, true, ((mkRat (14549) 125000))⟩,
    ⟨39, true, ((mkRat (37799) 125000))⟩]
theorem bittt_node_rpmpmmpppmmmStage0Records_eq : bittt_node_rpmpmmpppmmmStage0Records = bittt_node_rpmpmmpppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 bittt_node_rpmpmmpppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 bittt_node_rpmpmmpppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 bittt_node_rpmpmmpppmmmStage0Records (24,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Area_checked :
    bittt_node_rpmpmmpppmmmStage0.area.check .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmStage0Records [(0, 12), (12, 12), (24, 8)] bittt_node_rpmpmmpppmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmStage0Area0_checked, bittt_node_rpmpmmpppmmmStage0Area1_checked, bittt_node_rpmpmmpppmmmStage0Area2_checked]

theorem bittt_node_rpmpmmpppmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmStage0.coordinate.factors (0,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 bittt_node_rpmpmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Factors_checked : bittt_node_rpmpmmpppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 bittt_node_rpmpmmpppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmStage0Factors0_checked]

def bittt_node_rpmpmmpppmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmStage0.coordinate.updates.drop 0).take 1
def bittt_node_rpmpmmpppmmmStage0CutBox1 : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]
theorem bittt_node_rpmpmmpppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0CutData1 = some bittt_node_rpmpmmpppmmmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmStage0.coordinate.final := by
  exact bittt_node_rpmpmmpppmmmStage0Cut1_checked

theorem bittt_node_rpmpmmpppmmmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmStage0Input bittt_node_rpmpmmpppmmmStage0Facts4 bittt_node_rpmpmmpppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmStage0Factors_checked bittt_node_rpmpmmpppmmmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmStage0_checked : bittt_node_rpmpmmpppmmmStage0.check .bittt bittt_node_rpmpmmpppmmmStage0Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmStage0Signs_checked bittt_node_rpmpmmpppmmmStage0Area_checked (bittt_node_rpmpmmpppmmmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmStage1Input : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (170757) 500000), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmmmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpppmmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage1Facts0
theorem bittt_node_rpmpmmpppmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts0 bittt_node_rpmpmmpppmmmStage1SignData1 = some bittt_node_rpmpmmpppmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage1Facts1
theorem bittt_node_rpmpmmpppmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts1 bittt_node_rpmpmmpppmmmStage1SignData2 = some bittt_node_rpmpmmpppmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage1Facts2
theorem bittt_node_rpmpmmpppmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts2 bittt_node_rpmpmmpppmmmStage1SignData3 = some bittt_node_rpmpmmpppmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmStage1Facts3
theorem bittt_node_rpmpmmpppmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts3 bittt_node_rpmpmmpppmmmStage1SignData4 = some bittt_node_rpmpmmpppmmmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts0 bittt_node_rpmpmmpppmmmStage1.signs = some bittt_node_rpmpmmpppmmmStage1Facts4 := by
  let chunks := bittt_node_rpmpmmpppmmmStage1SignData1 ++ (bittt_node_rpmpmmpppmmmStage1SignData2 ++ (bittt_node_rpmpmmpppmmmStage1SignData3 ++ (bittt_node_rpmpmmpppmmmStage1SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts0 steps = some bittt_node_rpmpmmpppmmmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmStage1Signs3_checked (bittt_node_rpmpmmpppmmmStage1Signs4_checked))))

theorem bittt_node_rpmpmmpppmmmStage1Area_checked : bittt_node_rpmpmmpppmmmStage1.area.check .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts4 = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage1Factors_checked : bittt_node_rpmpmmpppmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts4 bittt_node_rpmpmmpppmmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmStage1.coordinate.final := by
  rfl

theorem bittt_node_rpmpmmpppmmmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmStage1Input bittt_node_rpmpmmpppmmmStage1Facts4 bittt_node_rpmpmmpppmmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmStage1Factors_checked bittt_node_rpmpmmpppmmmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmStage1_checked : bittt_node_rpmpmmpppmmmStage1.check .bittt bittt_node_rpmpmmpppmmmStage1Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmStage1Signs_checked bittt_node_rpmpmmpppmmmStage1Area_checked (bittt_node_rpmpmmpppmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
