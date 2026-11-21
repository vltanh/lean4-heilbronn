module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpppmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpppmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (-28595917557) 226750000000)),
    .box (0, 4, 5) false ((mkRat (6413152847) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-20410765609) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 5, 7) true ((mkRat (114231157) 1250000000)),
    .box (1, 5, 8) true ((mkRat (42769540927) 500000000000)),
    .box (4, 5, 7) true ((mkRat (3945174672519) 181400000000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 3, ((3, 4, 5), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (79764347) 125000000)),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 3, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 3, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 3, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 2, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (21189) 50000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (12784234827) 50000000000))),
    (.floor (0, 2, 4) true, ((mkRat (21189) 50000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 3, 5) false .box, ((mkRat (40438621981) 226750000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (13467556051) 25000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (8042061461) 11337500000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (2, 3, 7) true .box, ((mkRat (2458094381) 5000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (79764347) 125000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [32, 24, 10], ⟨areaIndex (0, 3, 9), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (0, 5, 7) 9), [33, 10, 27], ⟨areaIndex (0, 5, 9), false, ((mkRat (352703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [3, 7, 4, 6, 30], ⟨areaIndex (0, 4, 5), true, ((mkRat (72903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 7⟩), [5, 7, 4, 8, 30], ⟨areaIndex (0, 5, 7), true, ((mkRat (5012) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 0, 13, 6, 34], ⟨areaIndex (0, 3, 6), true, ((mkRat (82719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [22, 0, 15, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (112633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [19, 7, 22, 6, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (15153) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [17, 7, 22, 4, 40], ⟨areaIndex (2, 3, 5), true, ((mkRat (12261) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 3⟩), [16, 2, 14, 5, 32], ⟨areaIndex (1, 2, 7), true, ((mkRat (122369) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [21, 10, 8, 27, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (6719) 40000))⟩⟩,
    ⟨.relation (.six 1 7 0 2 3 5), [46, 2, 7, 47, 4, 14, 30], ⟨areaIndex (1, 5, 7), true, ((mkRat (45513) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [12, 4, 6, 11, 1, 46, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (7063) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [42, 19, 27, 6, 10, 45, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (199787) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 19, 28, 6, 10, 18, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (157223) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 9), [42, 23, 27, 43, 10, 20, 40], ⟨areaIndex (3, 6, 7), true, ((mkRat (152723) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 6 9), [13, 27, 23, 49, 15, 25, 38], ⟨areaIndex (1, 6, 9), true, ((mkRat (107281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [14, 32, 0], ⟨areaIndex (0, 1, 7), true, ((mkRat (29173) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [50, 4, 41], ⟨areaIndex (0, 2, 4), true, ((mkRat (24881) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [23, 43, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (415661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [48, 32, 10], ⟨areaIndex (0, 3, 9), false, ((mkRat (22603) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [10, 51, 27], ⟨areaIndex (0, 5, 7), true, ((mkRat (385787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 52, 28], ⟨areaIndex (0, 6, 7), true, ((mkRat (343223) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [23, 13, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (293281) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [20, 53, 25], ⟨areaIndex (3, 5, 7), true, ((mkRat (338723) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [56], ⟨areaIndex (0, 1, 3), true, ((mkRat (24881) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 7, true⟩, [30, 46, 7, 4, 32, 36], ⟨areaIndex (3, 5, 7), false, ((mkRat (557861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 1, true⟩, [32, 48, 10, 57, 63, 55], ⟨areaIndex (0, 1, 9), true, ((mkRat (10141) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 5, false⟩, [32, 48, 10, 57, 7, 59], ⟨areaIndex (0, 5, 9), true, ((mkRat (40919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 9, true⟩, [58, 23, 52, 43, 65, 61], ⟨areaIndex (1, 6, 9), true, ((mkRat (5749) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 0, 3, true⟩, [33, 27, 10, 66, 7, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (524781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 1, 3, true⟩, [33, 27, 10, 66, 63, 44, 35], ⟨areaIndex (1, 3, 9), false, ((mkRat (391887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 5, false⟩, [33, 27, 10, 66, 31, 64], ⟨areaIndex (3, 5, 9), false, ((mkRat (79207) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [33, 27, 10, 66, 8, 62], ⟨areaIndex (3, 7, 9), true, ((mkRat (89143) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 3, false⟩, [69, 23, 67, 13, 63, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (216733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 5, true⟩, [69, 23, 67, 13, 44, 22], ⟨areaIndex (3, 5, 6), true, ((mkRat (119669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [69, 23, 67, 13, 14, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (41401) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 3, true⟩, [70, 26, 23, 73, 7, 68], ⟨areaIndex (0, 3, 6), false, ((mkRat (64119) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [74, 72, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (766961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [23, 72, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (116739) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [68, 23, 72], ⟨areaIndex (0, 6, 9), false, ((mkRat (26881) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [35, 75, 13, 76, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (263401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [23, 63, 13, 77, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (114453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [23, 60, 80, 28, 78], ⟨areaIndex (3, 6, 7), true, ((mkRat (247423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [23, 60, 80, 28, 79], ⟨areaIndex (0, 6, 9), true, ((mkRat (202003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [79, 78, 80, 28, 23], ⟨areaIndex (0, 6, 7), false, ((mkRat (47521) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 9⟩), [81, 10, 76, 28, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (248147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [23, 80, 82], ⟨areaIndex (0, 3, 9), true, ((mkRat (523909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [84, 85, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (27033) 31250))⟩⟩]⟩, .interval 86 32⟩

def bittt_node_rpmpppmmpEndInput : Box := [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]

def bittt_node_rpmpppmmpEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpppmmpEndSignData1 : List SignStep := (bittt_node_rpmpppmmpEnd.signs.drop 0).take 8
def bittt_node_rpmpppmmpEndFacts1 : List SFact := bittt_node_rpmpppmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmpEndFacts0
theorem bittt_node_rpmpppmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts0 bittt_node_rpmpppmmpEndSignData1 = some bittt_node_rpmpppmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpppmmpEndSignData2 : List SignStep := (bittt_node_rpmpppmmpEnd.signs.drop 8).take 8
def bittt_node_rpmpppmmpEndFacts2 : List SFact := bittt_node_rpmpppmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmpEndFacts1
theorem bittt_node_rpmpppmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts1 bittt_node_rpmpppmmpEndSignData2 = some bittt_node_rpmpppmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpppmmpEndSignData3 : List SignStep := (bittt_node_rpmpppmmpEnd.signs.drop 16).take 8
def bittt_node_rpmpppmmpEndFacts3 : List SFact := bittt_node_rpmpppmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmpEndFacts2
theorem bittt_node_rpmpppmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts2 bittt_node_rpmpppmmpEndSignData3 = some bittt_node_rpmpppmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpppmmpEndSignData4 : List SignStep := (bittt_node_rpmpppmmpEnd.signs.drop 24).take 8
def bittt_node_rpmpppmmpEndFacts4 : List SFact := bittt_node_rpmpppmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmpEndFacts3
theorem bittt_node_rpmpppmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts3 bittt_node_rpmpppmmpEndSignData4 = some bittt_node_rpmpppmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpppmmpEndSignData5 : List SignStep := (bittt_node_rpmpppmmpEnd.signs.drop 32).take 8
def bittt_node_rpmpppmmpEndFacts5 : List SFact := bittt_node_rpmpppmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmpEndFacts4
theorem bittt_node_rpmpppmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts4 bittt_node_rpmpppmmpEndSignData5 = some bittt_node_rpmpppmmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmpppmmpEndSignData6 : List SignStep := (bittt_node_rpmpppmmpEnd.signs.drop 40).take 3
def bittt_node_rpmpppmmpEndFacts6 : List SFact := bittt_node_rpmpppmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmpEndFacts5
theorem bittt_node_rpmpppmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts5 bittt_node_rpmpppmmpEndSignData6 = some bittt_node_rpmpppmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts0 bittt_node_rpmpppmmpEnd.signs = some bittt_node_rpmpppmmpEndFacts6 := by
  let chunks := bittt_node_rpmpppmmpEndSignData1 ++ (bittt_node_rpmpppmmpEndSignData2 ++ (bittt_node_rpmpppmmpEndSignData3 ++ (bittt_node_rpmpppmmpEndSignData4 ++ (bittt_node_rpmpppmmpEndSignData5 ++ (bittt_node_rpmpppmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts0 steps = some bittt_node_rpmpppmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpppmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpppmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpppmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpppmmpEndSigns4_checked (replaySigns_compose bittt_node_rpmpppmmpEndSigns5_checked (bittt_node_rpmpppmmpEndSigns6_checked))))))

theorem bittt_node_rpmpppmmpEndSeeds0_checked :
    (listSlice bittt_node_rpmpppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndSeeds1_checked :
    (listSlice bittt_node_rpmpppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndSeeds2_checked :
    (listSlice bittt_node_rpmpppmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndSeeds3_checked :
    (listSlice bittt_node_rpmpppmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndSeeds4_checked :
    (listSlice bittt_node_rpmpppmmpEnd.area.seeds (32,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndSeeds_checked : bittt_node_rpmpppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmmpEndSeeds0_checked, bittt_node_rpmpppmmpEndSeeds1_checked, bittt_node_rpmpppmmpEndSeeds2_checked, bittt_node_rpmpppmmpEndSeeds3_checked, bittt_node_rpmpppmmpEndSeeds4_checked]

def bittt_node_rpmpppmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (21189) 50000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (12784234827) 50000000000))⟩,
    ⟨24, true, ((mkRat (21189) 50000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨35, false, ((mkRat (40438621981) 226750000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨57, false, ((mkRat (13467556051) 25000000000))⟩,
    ⟨134, false, ((mkRat (8042061461) 11337500000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨237, false, ((mkRat (2458094381) 5000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (79764347) 125000000))⟩,
    ⟨39, false, ((mkRat (12801) 20000))⟩,
    ⟨59, false, ((mkRat (352703) 1000000))⟩,
    ⟨45, true, ((mkRat (72903) 250000))⟩,
    ⟨57, true, ((mkRat (5012) 15625))⟩,
    ⟨36, true, ((mkRat (82719) 500000))⟩,
    ⟨135, true, ((mkRat (112633) 500000))⟩,
    ⟨345, true, ((mkRat (15153) 40000))⟩,
    ⟨235, true, ((mkRat (12261) 125000))⟩,
    ⟨127, true, ((mkRat (122369) 200000))⟩,
    ⟨379, true, ((mkRat (6719) 40000))⟩,
    ⟨157, true, ((mkRat (45513) 125000))⟩,
    ⟨245, true, ((mkRat (7063) 62500))⟩,
    ⟨59, true, ((mkRat (199787) 1000000))⟩,
    ⟨69, true, ((mkRat (157223) 1000000))⟩,
    ⟨367, true, ((mkRat (152723) 1000000))⟩,
    ⟨169, true, ((mkRat (107281) 1000000))⟩,
    ⟨17, true, ((mkRat (29173) 100000))⟩,
    ⟨24, true, ((mkRat (24881) 50000))⟩,
    ⟨39, true, ((mkRat (415661) 1000000))⟩,
    ⟨39, false, ((mkRat (22603) 40000))⟩,
    ⟨57, true, ((mkRat (385787) 1000000))⟩,
    ⟨67, true, ((mkRat (343223) 1000000))⟩,
    ⟨139, true, ((mkRat (293281) 1000000))⟩,
    ⟨357, true, ((mkRat (338723) 1000000))⟩,
    ⟨13, true, ((mkRat (24881) 50000))⟩,
    ⟨357, false, ((mkRat (557861) 1000000))⟩,
    ⟨19, true, ((mkRat (10141) 50000))⟩,
    ⟨59, true, ((mkRat (40919) 200000))⟩,
    ⟨169, true, ((mkRat (5749) 50000))⟩,
    ⟨39, false, ((mkRat (524781) 1000000))⟩,
    ⟨139, false, ((mkRat (391887) 1000000))⟩,
    ⟨359, false, ((mkRat (79207) 200000))⟩,
    ⟨379, true, ((mkRat (89143) 500000))⟩,
    ⟨36, true, ((mkRat (216733) 1000000))⟩,
    ⟨356, true, ((mkRat (119669) 1000000))⟩,
    ⟨367, true, ((mkRat (41401) 200000))⟩,
    ⟨36, false, ((mkRat (64119) 250000))⟩,
    ⟨37, true, ((mkRat (766961) 1000000))⟩,
    ⟨39, true, ((mkRat (116739) 250000))⟩,
    ⟨69, false, ((mkRat (26881) 125000))⟩,
    ⟨367, false, ((mkRat (263401) 1000000))⟩,
    ⟨36, true, ((mkRat (114453) 500000))⟩,
    ⟨367, true, ((mkRat (247423) 1000000))⟩,
    ⟨69, true, ((mkRat (202003) 1000000))⟩,
    ⟨67, false, ((mkRat (47521) 125000))⟩,
    ⟨379, true, ((mkRat (248147) 1000000))⟩,
    ⟨39, true, ((mkRat (523909) 1000000))⟩,
    ⟨37, true, ((mkRat (27033) 31250))⟩]
theorem bittt_node_rpmpppmmpEndRecords_eq : bittt_node_rpmpppmmpEndRecords = bittt_node_rpmpppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpppmmpEndArea0_checked :
    bittt_node_rpmpppmmpEnd.area.checkSlice .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 bittt_node_rpmpppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndArea1_checked :
    bittt_node_rpmpppmmpEnd.area.checkSlice .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 bittt_node_rpmpppmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndArea2_checked :
    bittt_node_rpmpppmmpEnd.area.checkSlice .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 bittt_node_rpmpppmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndArea3_checked :
    bittt_node_rpmpppmmpEnd.area.checkSlice .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 bittt_node_rpmpppmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmpEndArea_checked :
    bittt_node_rpmpppmmpEnd.area.check .bittt bittt_node_rpmpppmmpEndInput bittt_node_rpmpppmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpppmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12)] bittt_node_rpmpppmmpEndRecords_eq (by decide +kernel) bittt_node_rpmpppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmmpEndArea0_checked, bittt_node_rpmpppmmpEndArea1_checked, bittt_node_rpmpppmmpEndArea2_checked, bittt_node_rpmpppmmpEndArea3_checked]

theorem bittt_node_rpmpppmmpEnd_checked : bittt_node_rpmpppmmpEnd.check .bittt bittt_node_rpmpppmmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpppmmpEndSigns_checked bittt_node_rpmpppmmpEndArea_checked
  rw [← bittt_node_rpmpppmmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmpppmmp : Branch :=
  .area bittt_node_rpmpppmmpEnd

theorem bittt_node_rpmpppmmp_checked : bittt_node_rpmpppmmp.check .bittt [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmpppmmpEnd.check .bittt bittt_node_rpmpppmmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true
  rw [bittt_node_rpmpppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
