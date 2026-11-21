module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmmmpmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmpmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-24575564671) 125000000000)),
    .box (0, 3, 6) true ((mkRat (-9441334399) 31250000000)),
    .box (0, 3, 9) true ((mkRat (-79832999) 488281250)),
    .box (0, 4, 6) false ((mkRat (-31473111213) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-30755317747) 62500000000)),
    .box (0, 5, 7) false ((mkRat (-13467945273) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-25210310689) 500000000000)),
    .box (0, 6, 9) false ((mkRat (11969032631) 250000000000)),
    .box (0, 8, 9) false ((mkRat (-134263966971) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-648176797) 4000000000)),
    .box (1, 3, 9) true ((mkRat (24760296893) 500000000000)),
    .box (1, 5, 6) true ((mkRat (9593911659) 500000000000)),
    .box (1, 5, 7) true ((mkRat (3851418819) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-36231669623) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (823718861) 20000000000)),
    .box (1, 6, 8) true ((mkRat (-368037351) 40000000000)),
    .box (1, 7, 9) false ((mkRat (35104306677) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-182750119079) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-18098490563) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-2170487933) 250000000000)),
    .box (2, 5, 6) false ((mkRat (-44928542099) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-55102252443) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-6251935423) 25000000000)),
    .box (2, 5, 9) false ((mkRat (-37538146117) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-23641949829) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (1149406933) 12500000000)),
    .box (2, 6, 9) false ((mkRat (955123253) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-368911208673) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-55147642933) 125000000000)),
    .box (3, 5, 9) false ((mkRat (-32437574651) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-99114165451) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (16107618079) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-119146726939) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-7723180589) 31250000000)),
    .box (4, 6, 7) true ((mkRat (-3737591889) 125000000000)),
    .box (5, 8, 9) false ((mkRat (-26631718727) 250000000000)),
    .box (6, 7, 9) false ((mkRat (15853872397) 250000000000)),
    .box (6, 8, 9) false ((mkRat (-14609864707) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), false)⟩ 4 1 true],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (233599) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (114685378137) 125000000000))),
    (.floor (0, 3, 8) true, ((mkRat (11340242539) 15625000000))),
    (.floor (0, 3, 9) true, ((mkRat (79832999) 488281250))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (573312811) 4000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 5) true, ((mkRat (97255973721) 1000000000000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (368911208673) 1000000000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 4) true .box, ((mkRat (3569) 4000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989138816911) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (473051706651) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (187782745307) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (525969118333) 1000000000000))),
    (.cap (0, 6, 7) false .box, ((mkRat (13641787573) 31250000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (4214083957) 6250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (676157353159) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (53256457399) 62500000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (261787000759) 500000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (50897483399) 100000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (48090120483) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (694632240001) 1000000000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (514606189229) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (261282234939) 500000000000))),
    (.cap (5, 8, 9) false .box, ((mkRat (259141644899) 500000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [37, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (349497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [44, 35, 15], ⟨areaIndex (0, 3, 6), false, ((mkRat (283457) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [51, 39, 26], ⟨areaIndex (1, 4, 6), false, ((mkRat (12919) 40000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 6), [52, 24, 25], ⟨areaIndex (6, 7, 8), false, ((mkRat (147451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [8, 1, 12, 0, 42], ⟨areaIndex (0, 1, 9), true, ((mkRat (343167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 7, 9, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (323057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 25, 21, 24, 52], ⟨areaIndex (1, 3, 6), true, ((mkRat (37633) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [30, 0, 63, 6, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (95291) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [30, 0, 63, 6, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (319581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [48, 58, 30, 0, 6], ⟨areaIndex (1, 3, 6), false, ((mkRat (185221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [34, 0, 63, 57, 58], ⟨areaIndex (1, 3, 7), true, ((mkRat (345927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [28, 6, 32, 5, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (17867) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [32, 7, 38, 6, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (58111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [32, 7, 38, 6, 53], ⟨areaIndex (0, 3, 9), true, ((mkRat (44001) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [33, 63, 35, 19, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (91851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [38, 71, 33, 36, 54], ⟨areaIndex (3, 5, 9), true, ((mkRat (79309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [31, 10, 30, 11, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (71973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [29, 14, 33, 9, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (208963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [34, 3, 24, 65, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (123199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [34, 3, 24, 65, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (290361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [35, 3, 75, 15, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (177727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 7⟩), [73, 3, 24, 10, 46], ⟨areaIndex (1, 4, 6), true, ((mkRat (151437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [30, 76, 34, 10, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (184939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [34, 77, 35, 24, 60], ⟨areaIndex (1, 3, 6), true, ((mkRat (4002) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [34, 77, 35, 24, 66], ⟨areaIndex (6, 7, 8), true, ((mkRat (203899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [33, 15, 35, 14, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (12047) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 7), [78, 57, 79, 0, 24, 6, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (198139) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 6 7 8), [24, 7, 81, 0, 77, 57, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (198331) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 6 7 8), [24, 7, 81, 0, 77, 57, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (58451) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [17, 9, 27, 1, 18, 6, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (60353) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [86, 62, 33, 1, 21, 9, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (42481) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 6), [64, 13, 30, 2, 80, 9, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (105143) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [34, 2, 24, 88, 67, 13, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (209681) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 6 8), [30, 14, 35, 9, 69, 13, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (26051) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 8 9), [56, 58, 38, 13, 72, 15, 33], ⟨areaIndex (0, 6, 9), false, ((mkRat (389657) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [34, 4, 24, 7, 67, 15, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (263267) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 7), [92, 16, 34, 61, 24, 70, 91], ⟨areaIndex (1, 3, 7), true, ((mkRat (72211) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 22, 68, 2, 6, 18, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (61973) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 7), [34, 2, 76, 94, 57, 23, 58], ⟨areaIndex (1, 5, 7), true, ((mkRat (20823) 125000))⟩⟩,
    ⟨.relation (.six 1 7 4 5 6 8), [82, 83, 90, 95, 74, 24, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (164947) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [24, 38, 84, 36, 77, 37, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (210467) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 1 3 6 7), [34, 87, 24, 33, 93, 82, 55], ⟨areaIndex (1, 3, 6), true, ((mkRat (140411) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 6), [0, 40, 98, 16, 3, 37, 58], ⟨areaIndex (1, 7, 9), true, ((mkRat (84239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [95, 2, 89], ⟨areaIndex (0, 1, 7), true, ((mkRat (93853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [96, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (350947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 97, 99], ⟨areaIndex (1, 3, 7), true, ((mkRat (94389) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 7, true⟩, [42, 30, 101, 85, 100, 102, 50], ⟨areaIndex (1, 6, 7), false, ((mkRat (9627) 125000))⟩⟩]⟩, .interval 24 103⟩

def bittt_node_rmmppmmmmpmpmEndInput : Box := [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]

def bittt_node_rmmppmmmmpmpmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppmmmmpmpmEndSignData1 : List SignStep := (bittt_node_rmmppmmmmpmpmEnd.signs.drop 0).take 8
def bittt_node_rmmppmmmmpmpmEndFacts1 : List SFact := bittt_node_rmmppmmmmpmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpmEndFacts0
theorem bittt_node_rmmppmmmmpmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts0 bittt_node_rmmppmmmmpmpmEndSignData1 = some bittt_node_rmmppmmmmpmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpmEndSignData2 : List SignStep := (bittt_node_rmmppmmmmpmpmEnd.signs.drop 8).take 8
def bittt_node_rmmppmmmmpmpmEndFacts2 : List SFact := bittt_node_rmmppmmmmpmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpmEndFacts1
theorem bittt_node_rmmppmmmmpmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts1 bittt_node_rmmppmmmmpmpmEndSignData2 = some bittt_node_rmmppmmmmpmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpmEndSignData3 : List SignStep := (bittt_node_rmmppmmmmpmpmEnd.signs.drop 16).take 8
def bittt_node_rmmppmmmmpmpmEndFacts3 : List SFact := bittt_node_rmmppmmmmpmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpmEndFacts2
theorem bittt_node_rmmppmmmmpmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts2 bittt_node_rmmppmmmmpmpmEndSignData3 = some bittt_node_rmmppmmmmpmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpmEndSignData4 : List SignStep := (bittt_node_rmmppmmmmpmpmEnd.signs.drop 24).take 8
def bittt_node_rmmppmmmmpmpmEndFacts4 : List SFact := bittt_node_rmmppmmmmpmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpmEndFacts3
theorem bittt_node_rmmppmmmmpmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts3 bittt_node_rmmppmmmmpmpmEndSignData4 = some bittt_node_rmmppmmmmpmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpmEndSignData5 : List SignStep := (bittt_node_rmmppmmmmpmpmEnd.signs.drop 32).take 8
def bittt_node_rmmppmmmmpmpmEndFacts5 : List SFact := bittt_node_rmmppmmmmpmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpmEndFacts4
theorem bittt_node_rmmppmmmmpmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts4 bittt_node_rmmppmmmmpmpmEndSignData5 = some bittt_node_rmmppmmmmpmpmEndFacts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmpmEndSignData6 : List SignStep := (bittt_node_rmmppmmmmpmpmEnd.signs.drop 40).take 3
def bittt_node_rmmppmmmmpmpmEndFacts6 : List SFact := bittt_node_rmmppmmmmpmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmpmEndFacts5
theorem bittt_node_rmmppmmmmpmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts5 bittt_node_rmmppmmmmpmpmEndSignData6 = some bittt_node_rmmppmmmmpmpmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts0 bittt_node_rmmppmmmmpmpmEnd.signs = some bittt_node_rmmppmmmmpmpmEndFacts6 := by
  let chunks := bittt_node_rmmppmmmmpmpmEndSignData1 ++ (bittt_node_rmmppmmmmpmpmEndSignData2 ++ (bittt_node_rmmppmmmmpmpmEndSignData3 ++ (bittt_node_rmmppmmmmpmpmEndSignData4 ++ (bittt_node_rmmppmmmmpmpmEndSignData5 ++ (bittt_node_rmmppmmmmpmpmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts0 steps = some bittt_node_rmmppmmmmpmpmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpmpmEndSigns1_checked (replaySigns_compose bittt_node_rmmppmmmmpmpmEndSigns2_checked (replaySigns_compose bittt_node_rmmppmmmmpmpmEndSigns3_checked (replaySigns_compose bittt_node_rmmppmmmmpmpmEndSigns4_checked (replaySigns_compose bittt_node_rmmppmmmmpmpmEndSigns5_checked (bittt_node_rmmppmmmmpmpmEndSigns6_checked))))))

theorem bittt_node_rmmppmmmmpmpmEndSeeds0_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds1_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds2_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds3_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds4_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds5_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds6_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds7_checked :
    (listSlice bittt_node_rmmppmmmmpmpmEnd.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndSeeds_checked : bittt_node_rmmppmmmmpmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpmEndSeeds0_checked, bittt_node_rmmppmmmmpmpmEndSeeds1_checked, bittt_node_rmmppmmmmpmpmEndSeeds2_checked, bittt_node_rmmppmmmmpmpmEndSeeds3_checked, bittt_node_rmmppmmmmpmpmEndSeeds4_checked, bittt_node_rmmppmmmmpmpmEndSeeds5_checked, bittt_node_rmmppmmmmpmpmEndSeeds6_checked, bittt_node_rmmppmmmmpmpmEndSeeds7_checked]

def bittt_node_rmmppmmmmpmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (233599) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (114685378137) 125000000000))⟩,
    ⟨38, true, ((mkRat (11340242539) 15625000000))⟩,
    ⟨39, true, ((mkRat (79832999) 488281250))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (573312811) 4000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (97255973721) 1000000000000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (368911208673) 1000000000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨24, false, ((mkRat (3569) 4000))⟩,
    ⟨34, false, ((mkRat (989138816911) 1000000000000))⟩,
    ⟨35, false, ((mkRat (473051706651) 1000000000000))⟩,
    ⟨38, false, ((mkRat (187782745307) 200000000000))⟩,
    ⟨39, false, ((mkRat (525969118333) 1000000000000))⟩,
    ⟨67, false, ((mkRat (13641787573) 31250000000))⟩,
    ⟨78, false, ((mkRat (4214083957) 6250000000))⟩,
    ⟨134, false, ((mkRat (676157353159) 1000000000000))⟩,
    ⟨138, false, ((mkRat (53256457399) 62500000000))⟩,
    ⟨147, false, ((mkRat (261787000759) 500000000000))⟩,
    ⟨149, false, ((mkRat (50897483399) 100000000000))⟩,
    ⟨178, false, ((mkRat (48090120483) 100000000000))⟩,
    ⟨348, false, ((mkRat (694632240001) 1000000000000))⟩,
    ⟨368, false, ((mkRat (514606189229) 1000000000000))⟩,
    ⟨578, false, ((mkRat (261282234939) 500000000000))⟩,
    ⟨589, false, ((mkRat (259141644899) 500000000000))⟩,
    ⟨37, true, ((mkRat (349497) 1000000))⟩,
    ⟨36, false, ((mkRat (283457) 500000))⟩,
    ⟨146, false, ((mkRat (12919) 40000))⟩,
    ⟨678, false, ((mkRat (147451) 500000))⟩,
    ⟨19, true, ((mkRat (343167) 1000000))⟩,
    ⟨48, true, ((mkRat (323057) 1000000))⟩,
    ⟨136, true, ((mkRat (37633) 200000))⟩,
    ⟨134, true, ((mkRat (95291) 250000))⟩,
    ⟨36, true, ((mkRat (319581) 1000000))⟩,
    ⟨136, false, ((mkRat (185221) 500000))⟩,
    ⟨137, true, ((mkRat (345927) 1000000))⟩,
    ⟨234, true, ((mkRat (17867) 100000))⟩,
    ⟨348, true, ((mkRat (58111) 200000))⟩,
    ⟨39, true, ((mkRat (44001) 200000))⟩,
    ⟨356, true, ((mkRat (91851) 500000))⟩,
    ⟨359, true, ((mkRat (79309) 500000))⟩,
    ⟨467, true, ((mkRat (71973) 500000))⟩,
    ⟨458, true, ((mkRat (208963) 1000000))⟩,
    ⟨136, true, ((mkRat (123199) 500000))⟩,
    ⟨67, true, ((mkRat (290361) 1000000))⟩,
    ⟨168, true, ((mkRat (177727) 1000000))⟩,
    ⟨146, true, ((mkRat (151437) 1000000))⟩,
    ⟨467, true, ((mkRat (184939) 1000000))⟩,
    ⟨136, true, ((mkRat (4002) 15625))⟩,
    ⟨678, true, ((mkRat (203899) 1000000))⟩,
    ⟨568, true, ((mkRat (12047) 125000))⟩,
    ⟨147, true, ((mkRat (198139) 500000))⟩,
    ⟨178, true, ((mkRat (198331) 500000))⟩,
    ⟨36, true, ((mkRat (58451) 125000))⟩,
    ⟨135, true, ((mkRat (60353) 500000))⟩,
    ⟨158, true, ((mkRat (42481) 250000))⟩,
    ⟨35, true, ((mkRat (105143) 500000))⟩,
    ⟨57, true, ((mkRat (209681) 1000000))⟩,
    ⟨468, true, ((mkRat (26051) 200000))⟩,
    ⟨69, false, ((mkRat (389657) 1000000))⟩,
    ⟨136, true, ((mkRat (263267) 1000000))⟩,
    ⟨137, true, ((mkRat (72211) 200000))⟩,
    ⟨135, true, ((mkRat (61973) 500000))⟩,
    ⟨157, true, ((mkRat (20823) 125000))⟩,
    ⟨456, true, ((mkRat (164947) 1000000))⟩,
    ⟨139, true, ((mkRat (210467) 1000000))⟩,
    ⟨136, true, ((mkRat (140411) 500000))⟩,
    ⟨179, true, ((mkRat (84239) 500000))⟩,
    ⟨17, true, ((mkRat (93853) 200000))⟩,
    ⟨46, true, ((mkRat (350947) 1000000))⟩,
    ⟨137, true, ((mkRat (94389) 200000))⟩,
    ⟨167, false, ((mkRat (9627) 125000))⟩]
theorem bittt_node_rmmppmmmmpmpmEndRecords_eq : bittt_node_rmmppmmmmpmpmEndRecords = bittt_node_rmmppmmmmpmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpmpmEndArea0_checked :
    bittt_node_rmmppmmmmpmpmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 bittt_node_rmmppmmmmpmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndArea1_checked :
    bittt_node_rmmppmmmmpmpmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 bittt_node_rmmppmmmmpmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndArea2_checked :
    bittt_node_rmmppmmmmpmpmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 bittt_node_rmmppmmmmpmpmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndArea3_checked :
    bittt_node_rmmppmmmmpmpmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 bittt_node_rmmppmmmmpmpmEndRecords (36,11) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmpmEndArea_checked :
    bittt_node_rmmppmmmmpmpmEnd.area.check .bittt bittt_node_rmmppmmmmpmpmEndInput bittt_node_rmmppmmmmpmpmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 11)] bittt_node_rmmppmmmmpmpmEndRecords_eq (by decide +kernel) bittt_node_rmmppmmmmpmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmpmEndArea0_checked, bittt_node_rmmppmmmmpmpmEndArea1_checked, bittt_node_rmmppmmmmpmpmEndArea2_checked, bittt_node_rmmppmmmmpmpmEndArea3_checked]

theorem bittt_node_rmmppmmmmpmpmEnd_checked : bittt_node_rmmppmmmmpmpmEnd.check .bittt bittt_node_rmmppmmmmpmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppmmmmpmpmEndSigns_checked bittt_node_rmmppmmmmpmpmEndArea_checked
  rw [← bittt_node_rmmppmmmmpmpmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppmmmmpmpm : Branch :=
  .area bittt_node_rmmppmmmmpmpmEnd

theorem bittt_node_rmmppmmmmpmpm_checked : bittt_node_rmmppmmmmpmpm.check .bittt [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmmppmmmmpmpmEnd.check .bittt bittt_node_rmmppmmmmpmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmmppmmmmpmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
