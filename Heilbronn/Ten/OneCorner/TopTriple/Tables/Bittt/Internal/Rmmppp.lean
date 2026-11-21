module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (822649) 1000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 5, 13, 2, 26], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [12, 6, 16, 5, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (21051) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 9, 30, 0, 5, 8, 25], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [32, 6, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [14, 5, 27], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [24, 32, 6, 0, 34, 10, 14], ⟨areaIndex (4, 5, 8), true, ((mkRat (29081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [28, 20, 16, 12, 2, 3, 4], ⟨areaIndex (0, 2, 6), true, ((mkRat (114027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [29, 23, 18, 16, 14, 35, 21], ⟨areaIndex (4, 6, 8), true, ((mkRat (120197) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 33 (0, 1, 3) false, [((mkRat (-71071) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 17 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 36 (0, 2, 6) true, [((mkRat (-114027) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 19 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 15 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 7 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 31 (0, 3, 6) true, [((mkRat (-21051) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 37 (4, 6, 8) true, [((mkRat (-120197) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩],
    [⟨0, 0, true, ((mkRat (71071) 250000))⟩,
    ⟨1, 4, false, ((mkRat (674269) 1000000))⟩,
    ⟨2, 7, true, ((mkRat (114027) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (307607) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (279) 1000))⟩,
    ⟨4, 12, false, ((mkRat (8989) 10000))⟩,
    ⟨5, 13, false, ((mkRat (449457) 500000))⟩,
    ⟨6, 12, true, ((mkRat (296621) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (59327) 200000))⟩,
    ⟨7, 5, true, ((mkRat (114227) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (65601) 500000))⟩,
    ⟨1, 4, false, ((mkRat (328359) 500000))⟩,
    ⟨9, 7, false, ((mkRat (851499) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (893611) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (893621) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (150957) 500000))⟩,
    ⟨6, 13, true, ((mkRat (75481) 250000))⟩,
    ⟨7, 5, true, ((mkRat (28997) 250000))⟩,
    ⟨1, 4, false, ((mkRat (327631) 500000))⟩,
    ⟨4, 12, false, ((mkRat (444619) 500000))⟩,
    ⟨5, 13, false, ((mkRat (177849) 200000))⟩,
    ⟨6, 12, true, ((mkRat (30629) 100000))⟩,
    ⟨6, 13, true, ((mkRat (306297) 1000000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (327631) 500000)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (65601) 500000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]⟩⟩

def bittt_node_rmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (1461154189) 28343750000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (2338291901) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true)],
   ⟨[(.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (3, 4, 5) true .box, ((mkRat (91710381881) 113375000000)))], #[⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [3, 1, 5, 0, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (53521) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 4 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-53521) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 2 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 6 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩],
    [⟨0, 12, false, ((mkRat (442811) 500000))⟩,
    ⟨1, 13, false, ((mkRat (885627) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (77477) 250000))⟩,
    ⟨2, 13, true, ((mkRat (309913) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (132989) 1000000))⟩,
    ⟨0, 12, false, ((mkRat (110329) 125000))⟩,
    ⟨1, 13, false, ((mkRat (176527) 200000))⟩,
    ⟨2, 12, true, ((mkRat (3129) 10000))⟩,
    ⟨2, 13, true, ((mkRat (312903) 1000000))⟩,
    ⟨4, 5, true, ((mkRat (116171) 1000000))⟩,
    ⟨5, 4, false, ((mkRat (655111) 1000000))⟩,
    ⟨0, 12, false, ((mkRat (441077) 500000))⟩,
    ⟨1, 13, false, ((mkRat (882153) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (156691) 500000))⟩,
    ⟨2, 13, true, ((mkRat (313381) 1000000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmpppStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmmpppStage0Facts0 : List SFact := (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmmpppStage0SignData1 : List SignStep := (bittt_node_rmmpppStage0.signs.drop 0).take 8
def bittt_node_rmmpppStage0Facts1 : List SFact := bittt_node_rmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage0Facts0
theorem bittt_node_rmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts0 bittt_node_rmmpppStage0SignData1 = some bittt_node_rmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpppStage0SignData2 : List SignStep := (bittt_node_rmmpppStage0.signs.drop 8).take 8
def bittt_node_rmmpppStage0Facts2 : List SFact := bittt_node_rmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage0Facts1
theorem bittt_node_rmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts1 bittt_node_rmmpppStage0SignData2 = some bittt_node_rmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpppStage0SignData3 : List SignStep := (bittt_node_rmmpppStage0.signs.drop 16).take 8
def bittt_node_rmmpppStage0Facts3 : List SFact := bittt_node_rmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage0Facts2
theorem bittt_node_rmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts2 bittt_node_rmmpppStage0SignData3 = some bittt_node_rmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpppStage0SignData4 : List SignStep := (bittt_node_rmmpppStage0.signs.drop 24).take 4
def bittt_node_rmmpppStage0Facts4 : List SFact := bittt_node_rmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage0Facts3
theorem bittt_node_rmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts3 bittt_node_rmmpppStage0SignData4 = some bittt_node_rmmpppStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts0 bittt_node_rmmpppStage0.signs = some bittt_node_rmmpppStage0Facts4 := by
  let chunks := bittt_node_rmmpppStage0SignData1 ++ (bittt_node_rmmpppStage0SignData2 ++ (bittt_node_rmmpppStage0SignData3 ++ (bittt_node_rmmpppStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts0 steps = some bittt_node_rmmpppStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmmpppStage0Signs3_checked (bittt_node_rmmpppStage0Signs4_checked))))

theorem bittt_node_rmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmmpppStage0.area.seeds (24,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage0Seeds_checked : bittt_node_rmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppStage0Seeds0_checked, bittt_node_rmmpppStage0Seeds1_checked, bittt_node_rmmpppStage0Seeds2_checked, bittt_node_rmmpppStage0Seeds3_checked]

def bittt_node_rmmpppStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨345, false, ((mkRat (822649) 1000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨36, true, ((mkRat (21051) 200000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨13, true, ((mkRat (71071) 250000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨458, true, ((mkRat (29081) 250000))⟩,
    ⟨26, true, ((mkRat (114027) 1000000))⟩,
    ⟨468, true, ((mkRat (120197) 1000000))⟩]
theorem bittt_node_rmmpppStage0Records_eq : bittt_node_rmmpppStage0Records = bittt_node_rmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppStage0Area0_checked :
    bittt_node_rmmpppStage0.area.checkSlice .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 bittt_node_rmmpppStage0Records (0,8) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage0Area_checked :
    bittt_node_rmmpppStage0.area.check .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppStage0Records [(0, 8)] bittt_node_rmmpppStage0Records_eq (by decide +kernel) bittt_node_rmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppStage0Area0_checked]

theorem bittt_node_rmmpppStage0Factors0_checked :
    (listSlice bittt_node_rmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 bittt_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage0Factors1_checked :
    (listSlice bittt_node_rmmpppStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 bittt_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage0Factors_checked : bittt_node_rmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 bittt_node_rmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppStage0Factors0_checked, bittt_node_rmmpppStage0Factors1_checked]

def bittt_node_rmmpppStage0CutData1 : List Cut := (bittt_node_rmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppStage0CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (114027) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0CutData1 = some bittt_node_rmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpppStage0CutData2 : List Cut := (bittt_node_rmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppStage0CutBox2 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (674269) 1000000)), ((mkRat (114227) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (114027) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0CutBox1 bittt_node_rmmpppStage0CutData2 = some bittt_node_rmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpppStage0CutData3 : List Cut := (bittt_node_rmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppStage0CutBox3 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (328359) 500000)), ((mkRat (114227) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (65601) 500000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (893611) 1000000)), ((mkRat (59327) 200000), (mkRat (893621) 1000000))]
theorem bittt_node_rmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0CutBox2 bittt_node_rmmpppStage0CutData3 = some bittt_node_rmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpppStage0CutData4 : List Cut := (bittt_node_rmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpppStage0CutBox4 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (327631) 500000)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (65601) 500000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (150957) 500000), (mkRat (444619) 500000)), ((mkRat (75481) 250000), (mkRat (893621) 1000000))]
theorem bittt_node_rmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0CutBox3 bittt_node_rmmpppStage0CutData4 = some bittt_node_rmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpppStage0CutData5 : List Cut := (bittt_node_rmmpppStage0.coordinate.updates.drop 20).take 3
def bittt_node_rmmpppStage0CutBox5 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (327631) 500000)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (65601) 500000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]
theorem bittt_node_rmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0CutBox4 bittt_node_rmmpppStage0CutData5 = some bittt_node_rmmpppStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0.coordinate.updates = some bittt_node_rmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmmpppStage0CutData1 ++ (bittt_node_rmmpppStage0CutData2 ++ (bittt_node_rmmpppStage0CutData3 ++ (bittt_node_rmmpppStage0CutData4 ++ (bittt_node_rmmpppStage0CutData5))))
  have hUpdates : chunks = bittt_node_rmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppStage0CutBox5 = bittt_node_rmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0Input updates = some bittt_node_rmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpppStage0Cut4_checked (bittt_node_rmmpppStage0Cut5_checked))))))

theorem bittt_node_rmmpppStage0Coordinate_checked :
    bittt_node_rmmpppStage0.coordinate.check .bittt bittt_node_rmmpppStage0Input bittt_node_rmmpppStage0Facts4 bittt_node_rmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppStage0Factors_checked bittt_node_rmmpppStage0Cuts_checked

theorem bittt_node_rmmpppStage0_checked : bittt_node_rmmpppStage0.check .bittt bittt_node_rmmpppStage0Input (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppStage0Signs_checked bittt_node_rmmpppStage0Area_checked (bittt_node_rmmpppStage0Records_eq ▸ bittt_node_rmmpppStage0Coordinate_checked)

def bittt_node_rmmpppStage1Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (327631) 500000)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (65601) 500000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]

def bittt_node_rmmpppStage1Facts0 : List SFact := (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmmpppStage1SignData1 : List SignStep := (bittt_node_rmmpppStage1.signs.drop 0).take 8
def bittt_node_rmmpppStage1Facts1 : List SFact := bittt_node_rmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage1Facts0
theorem bittt_node_rmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts0 bittt_node_rmmpppStage1SignData1 = some bittt_node_rmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmpppStage1SignData2 : List SignStep := (bittt_node_rmmpppStage1.signs.drop 8).take 8
def bittt_node_rmmpppStage1Facts2 : List SFact := bittt_node_rmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage1Facts1
theorem bittt_node_rmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts1 bittt_node_rmmpppStage1SignData2 = some bittt_node_rmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmpppStage1SignData3 : List SignStep := (bittt_node_rmmpppStage1.signs.drop 16).take 8
def bittt_node_rmmpppStage1Facts3 : List SFact := bittt_node_rmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage1Facts2
theorem bittt_node_rmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts2 bittt_node_rmmpppStage1SignData3 = some bittt_node_rmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmpppStage1SignData4 : List SignStep := (bittt_node_rmmpppStage1.signs.drop 24).take 5
def bittt_node_rmmpppStage1Facts4 : List SFact := bittt_node_rmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpppStage1Facts3
theorem bittt_node_rmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts3 bittt_node_rmmpppStage1SignData4 = some bittt_node_rmmpppStage1Facts4 := by
  decide +kernel

theorem bittt_node_rmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts0 bittt_node_rmmpppStage1.signs = some bittt_node_rmmpppStage1Facts4 := by
  let chunks := bittt_node_rmmpppStage1SignData1 ++ (bittt_node_rmmpppStage1SignData2 ++ (bittt_node_rmmpppStage1SignData3 ++ (bittt_node_rmmpppStage1SignData4)))
  have hSteps : chunks = bittt_node_rmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts0 steps = some bittt_node_rmmpppStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rmmpppStage1Signs3_checked (bittt_node_rmmpppStage1Signs4_checked))))

theorem bittt_node_rmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rmmpppStage1.area.seeds (8,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage1Seeds_checked : bittt_node_rmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppStage1Seeds0_checked, bittt_node_rmmpppStage1Seeds1_checked]

def bittt_node_rmmpppStage1Records : Array Endpoint := #[⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨345, false, ((mkRat (91710381881) 113375000000))⟩,
    ⟨36, true, ((mkRat (53521) 500000))⟩]
theorem bittt_node_rmmpppStage1Records_eq : bittt_node_rmmpppStage1Records = bittt_node_rmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpppStage1Area0_checked :
    bittt_node_rmmpppStage1.area.checkSlice .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 bittt_node_rmmpppStage1Records (0,1) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage1Area_checked :
    bittt_node_rmmpppStage1.area.check .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpppStage1Records [(0, 1)] bittt_node_rmmpppStage1Records_eq (by decide +kernel) bittt_node_rmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppStage1Area0_checked]

theorem bittt_node_rmmpppStage1Factors0_checked :
    (listSlice bittt_node_rmmpppStage1.coordinate.factors (0,6)).all (CoordinateFactor.check .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 bittt_node_rmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpppStage1Factors_checked : bittt_node_rmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 bittt_node_rmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpppStage1Factors0_checked]

def bittt_node_rmmpppStage1CutData1 : List Cut := (bittt_node_rmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmpppStage1CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (327631) 500000)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (77477) 250000), (mkRat (442811) 500000)), ((mkRat (309913) 1000000), (mkRat (885627) 1000000))]
theorem bittt_node_rmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1CutData1 = some bittt_node_rmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmpppStage1CutData2 : List Cut := (bittt_node_rmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmpppStage1CutBox2 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (327631) 500000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (3129) 10000), (mkRat (110329) 125000)), ((mkRat (312903) 1000000), (mkRat (176527) 200000))]
theorem bittt_node_rmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage1CutBox1 bittt_node_rmmpppStage1CutData2 = some bittt_node_rmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmpppStage1CutData3 : List Cut := (bittt_node_rmmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmpppStage1CutBox3 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage1CutBox2 bittt_node_rmmpppStage1CutData3 = some bittt_node_rmmpppStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1.coordinate.updates = some bittt_node_rmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rmmpppStage1CutData1 ++ (bittt_node_rmmpppStage1CutData2 ++ (bittt_node_rmmpppStage1CutData3))
  have hUpdates : chunks = bittt_node_rmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpppStage1CutBox3 = bittt_node_rmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage1Input updates = some bittt_node_rmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmpppStage1Cut2_checked (bittt_node_rmmpppStage1Cut3_checked))))

theorem bittt_node_rmmpppStage1Coordinate_checked :
    bittt_node_rmmpppStage1.coordinate.check .bittt bittt_node_rmmpppStage1Input bittt_node_rmmpppStage1Facts4 bittt_node_rmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpppStage1Factors_checked bittt_node_rmmpppStage1Cuts_checked

theorem bittt_node_rmmpppStage1_checked : bittt_node_rmmpppStage1.check .bittt bittt_node_rmmpppStage1Input (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpppStage1Signs_checked bittt_node_rmmpppStage1Area_checked (bittt_node_rmmpppStage1Records_eq ▸ bittt_node_rmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
