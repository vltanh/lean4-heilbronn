module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmStage0 : Stage :=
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
    .plucker ⟨5, 0, 1, 6, 7⟩ ((0, 5, 7), false),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (822649) 1000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (822649) 1000000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 5, 13, 2, 23], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [2, 10, 27, 0, 5, 9, 22], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [7, 13, 20, 5, 8, 12, 25], ⟨areaIndex (0, 6, 7), true, ((mkRat (34199) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [28, 6, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 5, 24], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [26, 20, 18, 17, 5, 6, 31], ⟨areaIndex (0, 3, 6), true, ((mkRat (184159) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [5, 20, 13, 7, 31, 17, 24], ⟨areaIndex (3, 5, 6), true, ((mkRat (122813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [33, 15, 21], ⟨areaIndex (3, 5, 8), true, ((mkRat (308813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [25, 17, 33, 12, 2, 3, 4], ⟨areaIndex (0, 2, 6), true, ((mkRat (120767) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 30 (0, 1, 3) false, [((mkRat (-71071) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 35 (0, 2, 6) true, [((mkRat (-120767) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 16 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 19 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 14 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 7 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 34 (3, 5, 8) false, [((mkRat (-308813) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 8 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 32 (0, 3, 6) true, [((mkRat (-184159) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 29 (0, 6, 7) false, [((mkRat (-34199) 250000), []), (-1, [6, 9]), (1, [7, 8])]⟩],
    [⟨0, 0, true, ((mkRat (71071) 250000))⟩,
    ⟨1, 7, true, ((mkRat (120767) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (307607) 1000000))⟩,
    ⟨2, 6, true, ((mkRat (279) 1000))⟩,
    ⟨3, 12, false, ((mkRat (8989) 10000))⟩,
    ⟨4, 13, false, ((mkRat (449457) 500000))⟩,
    ⟨5, 12, true, ((mkRat (296621) 1000000))⟩,
    ⟨5, 13, true, ((mkRat (59327) 200000))⟩,
    ⟨6, 5, true, ((mkRat (57459) 500000))⟩,
    ⟨7, 4, false, ((mkRat (771603) 1000000))⟩,
    ⟨8, 5, true, ((mkRat (8141) 62500))⟩,
    ⟨9, 7, true, ((mkRat (105053) 500000))⟩,
    ⟨10, 7, true, ((mkRat (49713) 200000))⟩,
    ⟨3, 12, false, ((mkRat (893611) 1000000))⟩,
    ⟨4, 13, false, ((mkRat (893621) 1000000))⟩,
    ⟨5, 12, true, ((mkRat (150957) 500000))⟩,
    ⟨5, 13, true, ((mkRat (75481) 250000))⟩,
    ⟨7, 4, false, ((mkRat (378109) 500000))⟩,
    ⟨3, 12, false, ((mkRat (444619) 500000))⟩,
    ⟨4, 13, false, ((mkRat (177849) 200000))⟩,
    ⟨5, 12, true, ((mkRat (30629) 100000))⟩,
    ⟨5, 13, true, ((mkRat (306297) 1000000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (49713) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]⟩⟩

def bittt_node_rmmppmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (1461154189) 28343750000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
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
    .plucker ⟨5, 0, 1, 6, 7⟩ ((0, 5, 7), false),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false)],
   ⟨[(.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cap (3, 4, 5) true .box, ((mkRat (90743717747) 113375000000)))], #[⟨.relation (.six 3 4 0 5 6 7), [1, 4, 8, 0, 2, 3, 9], ⟨areaIndex (0, 6, 7), true, ((mkRat (140601) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 5 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 10 (0, 6, 7) false, [((mkRat (-140601) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩],
    [⟨0, 12, false, ((mkRat (442811) 500000))⟩,
    ⟨1, 13, false, ((mkRat (885627) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (77477) 250000))⟩,
    ⟨2, 13, true, ((mkRat (309913) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (25237) 100000))⟩,
    ⟨0, 12, false, ((mkRat (110329) 125000))⟩,
    ⟨1, 13, false, ((mkRat (176527) 200000))⟩,
    ⟨2, 12, true, ((mkRat (3129) 10000))⟩,
    ⟨2, 13, true, ((mkRat (312903) 1000000))⟩,
    ⟨0, 12, false, ((mkRat (441077) 500000))⟩,
    ⟨1, 13, false, ((mkRat (882153) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (156691) 500000))⟩,
    ⟨2, 13, true, ((mkRat (313381) 1000000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppmStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmmppmStage0Facts0 : List SFact := (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmmppmStage0SignData1 : List SignStep := (bittt_node_rmmppmStage0.signs.drop 0).take 8
def bittt_node_rmmppmStage0Facts1 : List SFact := bittt_node_rmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage0Facts0
theorem bittt_node_rmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts0 bittt_node_rmmppmStage0SignData1 = some bittt_node_rmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmStage0SignData2 : List SignStep := (bittt_node_rmmppmStage0.signs.drop 8).take 8
def bittt_node_rmmppmStage0Facts2 : List SFact := bittt_node_rmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage0Facts1
theorem bittt_node_rmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts1 bittt_node_rmmppmStage0SignData2 = some bittt_node_rmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmStage0SignData3 : List SignStep := (bittt_node_rmmppmStage0.signs.drop 16).take 8
def bittt_node_rmmppmStage0Facts3 : List SFact := bittt_node_rmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage0Facts2
theorem bittt_node_rmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts2 bittt_node_rmmppmStage0SignData3 = some bittt_node_rmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmStage0SignData4 : List SignStep := (bittt_node_rmmppmStage0.signs.drop 24).take 6
def bittt_node_rmmppmStage0Facts4 : List SFact := bittt_node_rmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage0Facts3
theorem bittt_node_rmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts3 bittt_node_rmmppmStage0SignData4 = some bittt_node_rmmppmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts0 bittt_node_rmmppmStage0.signs = some bittt_node_rmmppmStage0Facts4 := by
  let chunks := bittt_node_rmmppmStage0SignData1 ++ (bittt_node_rmmppmStage0SignData2 ++ (bittt_node_rmmppmStage0SignData3 ++ (bittt_node_rmmppmStage0SignData4)))
  have hSteps : chunks = bittt_node_rmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts0 steps = some bittt_node_rmmppmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmStage0Signs3_checked (bittt_node_rmmppmStage0Signs4_checked))))

theorem bittt_node_rmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmStage0.area.seeds (24,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage0Seeds_checked : bittt_node_rmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmStage0Seeds0_checked, bittt_node_rmmppmStage0Seeds1_checked, bittt_node_rmmppmStage0Seeds2_checked, bittt_node_rmmppmStage0Seeds3_checked]

def bittt_node_rmmppmStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨24, false, (1)⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨345, false, ((mkRat (822649) 1000000))⟩,
    ⟨457, false, ((mkRat (822649) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨67, true, ((mkRat (34199) 250000))⟩,
    ⟨13, true, ((mkRat (71071) 250000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨36, true, ((mkRat (184159) 1000000))⟩,
    ⟨356, true, ((mkRat (122813) 1000000))⟩,
    ⟨358, true, ((mkRat (308813) 1000000))⟩,
    ⟨26, true, ((mkRat (120767) 1000000))⟩]
theorem bittt_node_rmmppmStage0Records_eq : bittt_node_rmmppmStage0Records = bittt_node_rmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmStage0Area0_checked :
    bittt_node_rmmppmStage0.area.checkSlice .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 bittt_node_rmmppmStage0Records (0,9) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage0Area_checked :
    bittt_node_rmmppmStage0.area.check .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmStage0Records [(0, 9)] bittt_node_rmmppmStage0Records_eq (by decide +kernel) bittt_node_rmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmStage0Area0_checked]

theorem bittt_node_rmmppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 bittt_node_rmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppmStage0.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 bittt_node_rmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage0Factors_checked : bittt_node_rmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 bittt_node_rmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmStage0Factors0_checked, bittt_node_rmmppmStage0Factors1_checked]

def bittt_node_rmmppmStage0CutData1 : List Cut := (bittt_node_rmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmStage0CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (120767) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (8989) 10000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0CutData1 = some bittt_node_rmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmStage0CutData2 : List Cut := (bittt_node_rmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmStage0CutBox2 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (771603) 1000000)), ((mkRat (57459) 500000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (120767) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0CutBox1 bittt_node_rmmppmStage0CutData2 = some bittt_node_rmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmStage0CutData3 : List Cut := (bittt_node_rmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppmStage0CutBox3 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (771603) 1000000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (49713) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (893611) 1000000)), ((mkRat (59327) 200000), (mkRat (893621) 1000000))]
theorem bittt_node_rmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0CutBox2 bittt_node_rmmppmStage0CutData3 = some bittt_node_rmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppmStage0CutData4 : List Cut := (bittt_node_rmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppmStage0CutBox4 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (49713) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (150957) 500000), (mkRat (444619) 500000)), ((mkRat (75481) 250000), (mkRat (177849) 200000))]
theorem bittt_node_rmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0CutBox3 bittt_node_rmmppmStage0CutData4 = some bittt_node_rmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppmStage0CutData5 : List Cut := (bittt_node_rmmppmStage0.coordinate.updates.drop 20).take 2
def bittt_node_rmmppmStage0CutBox5 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (49713) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]
theorem bittt_node_rmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0CutBox4 bittt_node_rmmppmStage0CutData5 = some bittt_node_rmmppmStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0.coordinate.updates = some bittt_node_rmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmStage0CutData1 ++ (bittt_node_rmmppmStage0CutData2 ++ (bittt_node_rmmppmStage0CutData3 ++ (bittt_node_rmmppmStage0CutData4 ++ (bittt_node_rmmppmStage0CutData5))))
  have hUpdates : chunks = bittt_node_rmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmStage0CutBox5 = bittt_node_rmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0Input updates = some bittt_node_rmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppmStage0Cut4_checked (bittt_node_rmmppmStage0Cut5_checked))))))

theorem bittt_node_rmmppmStage0Coordinate_checked :
    bittt_node_rmmppmStage0.coordinate.check .bittt bittt_node_rmmppmStage0Input bittt_node_rmmppmStage0Facts4 bittt_node_rmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmStage0Factors_checked bittt_node_rmmppmStage0Cuts_checked

theorem bittt_node_rmmppmStage0_checked : bittt_node_rmmppmStage0.check .bittt bittt_node_rmmppmStage0Input (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmStage0Signs_checked bittt_node_rmmppmStage0Area_checked (bittt_node_rmmppmStage0Records_eq ▸ bittt_node_rmmppmStage0Coordinate_checked)

def bittt_node_rmmppmStage1Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (49713) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]

def bittt_node_rmmppmStage1Facts0 : List SFact := (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmmppmStage1SignData1 : List SignStep := (bittt_node_rmmppmStage1.signs.drop 0).take 8
def bittt_node_rmmppmStage1Facts1 : List SFact := bittt_node_rmmppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage1Facts0
theorem bittt_node_rmmppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts0 bittt_node_rmmppmStage1SignData1 = some bittt_node_rmmppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppmStage1SignData2 : List SignStep := (bittt_node_rmmppmStage1.signs.drop 8).take 8
def bittt_node_rmmppmStage1Facts2 : List SFact := bittt_node_rmmppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage1Facts1
theorem bittt_node_rmmppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts1 bittt_node_rmmppmStage1SignData2 = some bittt_node_rmmppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppmStage1SignData3 : List SignStep := (bittt_node_rmmppmStage1.signs.drop 16).take 8
def bittt_node_rmmppmStage1Facts3 : List SFact := bittt_node_rmmppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage1Facts2
theorem bittt_node_rmmppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts2 bittt_node_rmmppmStage1SignData3 = some bittt_node_rmmppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppmStage1SignData4 : List SignStep := (bittt_node_rmmppmStage1.signs.drop 24).take 7
def bittt_node_rmmppmStage1Facts4 : List SFact := bittt_node_rmmppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmStage1Facts3
theorem bittt_node_rmmppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts3 bittt_node_rmmppmStage1SignData4 = some bittt_node_rmmppmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rmmppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts0 bittt_node_rmmppmStage1.signs = some bittt_node_rmmppmStage1Facts4 := by
  let chunks := bittt_node_rmmppmStage1SignData1 ++ (bittt_node_rmmppmStage1SignData2 ++ (bittt_node_rmmppmStage1SignData3 ++ (bittt_node_rmmppmStage1SignData4)))
  have hSteps : chunks = bittt_node_rmmppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts0 steps = some bittt_node_rmmppmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rmmppmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppmStage1Signs3_checked (bittt_node_rmmppmStage1Signs4_checked))))

theorem bittt_node_rmmppmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppmStage1.area.seeds (8,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage1Seeds_checked : bittt_node_rmmppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmStage1Seeds0_checked, bittt_node_rmmppmStage1Seeds1_checked]

def bittt_node_rmmppmStage1Records : Array Endpoint := #[⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨345, false, ((mkRat (90743717747) 113375000000))⟩,
    ⟨67, true, ((mkRat (140601) 1000000))⟩]
theorem bittt_node_rmmppmStage1Records_eq : bittt_node_rmmppmStage1Records = bittt_node_rmmppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmStage1Area0_checked :
    bittt_node_rmmppmStage1.area.checkSlice .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 bittt_node_rmmppmStage1Records (0,1) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage1Area_checked :
    bittt_node_rmmppmStage1.area.check .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmStage1Records [(0, 1)] bittt_node_rmmppmStage1Records_eq (by decide +kernel) bittt_node_rmmppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmStage1Area0_checked]

theorem bittt_node_rmmppmStage1Factors0_checked :
    (listSlice bittt_node_rmmppmStage1.coordinate.factors (0,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 bittt_node_rmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmStage1Factors_checked : bittt_node_rmmppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 bittt_node_rmmppmStage1Records) = true := by
  apply list_all_of_slices [(0, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmStage1Factors0_checked]

def bittt_node_rmmppmStage1CutData1 : List Cut := (bittt_node_rmmppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmStage1CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (77477) 250000), (mkRat (442811) 500000)), ((mkRat (309913) 1000000), (mkRat (885627) 1000000))]
theorem bittt_node_rmmppmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1CutData1 = some bittt_node_rmmppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppmStage1CutData2 : List Cut := (bittt_node_rmmppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmStage1CutBox2 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (3129) 10000), (mkRat (441077) 500000)), ((mkRat (312903) 1000000), (mkRat (176527) 200000))]
theorem bittt_node_rmmppmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage1CutBox1 bittt_node_rmmppmStage1CutData2 = some bittt_node_rmmppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppmStage1CutData3 : List Cut := (bittt_node_rmmppmStage1.coordinate.updates.drop 10).take 3
def bittt_node_rmmppmStage1CutBox3 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (378109) 500000)), ((mkRat (8141) 62500), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (25237) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage1CutBox2 bittt_node_rmmppmStage1CutData3 = some bittt_node_rmmppmStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rmmppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1.coordinate.updates = some bittt_node_rmmppmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppmStage1CutData1 ++ (bittt_node_rmmppmStage1CutData2 ++ (bittt_node_rmmppmStage1CutData3))
  have hUpdates : chunks = bittt_node_rmmppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmStage1CutBox3 = bittt_node_rmmppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage1Input updates = some bittt_node_rmmppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppmStage1Cut2_checked (bittt_node_rmmppmStage1Cut3_checked))))

theorem bittt_node_rmmppmStage1Coordinate_checked :
    bittt_node_rmmppmStage1.coordinate.check .bittt bittt_node_rmmppmStage1Input bittt_node_rmmppmStage1Facts4 bittt_node_rmmppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmStage1Factors_checked bittt_node_rmmppmStage1Cuts_checked

theorem bittt_node_rmmppmStage1_checked : bittt_node_rmmppmStage1.check .bittt bittt_node_rmmppmStage1Input (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmStage1Signs_checked bittt_node_rmmppmStage1Area_checked (bittt_node_rmmppmStage1Records_eq ▸ bittt_node_rmmppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
