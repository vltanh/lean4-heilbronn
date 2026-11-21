module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmmmpmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmpmppStage0 : Stage :=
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
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (114685378137) 125000000000))),
    (.floor (0, 3, 5) true, ((mkRat (24575564671) 125000000000))),
    (.floor (0, 3, 6) true, ((mkRat (9441334399) 31250000000))),
    (.floor (0, 3, 8) true, ((mkRat (11340242539) 15625000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (573312811) 4000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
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
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 6) false .box, ((mkRat (532683957) 1000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (3569) 4000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989138816911) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (473051706651) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (792109516953) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (187782745307) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (525969118333) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (27626296569) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (29440063361) 31250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (207029025349) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (4214083957) 6250000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (285879498971) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (53256457399) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (694632240001) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (773760316629) 1000000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (3197526501) 10000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (339610755957) 500000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (286015803299) 500000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (261282234939) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [52, 5, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (139907) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 38, 15], ⟨areaIndex (0, 3, 6), false, ((mkRat (283457) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [64, 38, 46], ⟨areaIndex (3, 5, 6), false, ((mkRat (401761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 7⟩), [2, 12, 1, 14, 50], ⟨areaIndex (0, 5, 7), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 6, 8, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (205281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 13, 7, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (323057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 16, 57], ⟨areaIndex (0, 5, 9), true, ((mkRat (66233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 4, 35, 3, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (17867) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 7, 42, 4, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (58111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 7, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (44001) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 7, 8⟩), [36, 23, 65, 61, 62], ⟨areaIndex (3, 5, 7), true, ((mkRat (175339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [32, 13, 36, 8, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (208963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [79, 46, 36, 45, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (185919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 46, 38, 45, 71], ⟨areaIndex (6, 7, 8), true, ((mkRat (64583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [36, 15, 38, 13, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (12047) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 18, 42, 11, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (86021) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [19, 8, 30, 0, 20, 4, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (60353) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [85, 74, 36, 0, 24, 8, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (42481) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [32, 15, 81, 74, 33, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (54861) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [45, 7, 37, 13, 79, 15, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (93479) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 25, 76, 1, 4, 20, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (61973) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 34, 45, 4, 72, 33, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (177333) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 42, 17, 77, 11, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (166261) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 5 7 9), [72, 42, 17, 36, 75, 40, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (95471) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 4 6 9), [9, 92, 43, 72, 11, 45, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (38263) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [86, 1, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (88981) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [52, 73, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (345429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 78, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (81201) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [87, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (147861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [80, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (394963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 93, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (84763) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 41, 91], ⟨areaIndex (3, 4, 7), true, ((mkRat (352261) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (179021) 500000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [45, 83, 82], ⟨areaIndex (5, 7, 8), true, ((mkRat (159271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 7, false⟩, [50, 27, 12, 1, 2, 90], ⟨areaIndex (0, 5, 7), true, ((mkRat (152123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [50, 27, 12, 1, 96, 23, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (373627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [52, 33, 97, 6, 10, 100], ⟨areaIndex (4, 6, 7), true, ((mkRat (34113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [52, 33, 97, 6, 11, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (46527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 6, true⟩, [54, 41, 17, 78, 12, 88, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (104031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 99, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (253431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [57, 87, 12, 8, 11, 93], ⟨areaIndex (0, 5, 9), true, ((mkRat (71287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [57, 87, 12, 8, 70, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (360417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 83, 38, 88, 21, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (116167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [66, 45, 105, 87, 11, 109, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (93869) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 3, false⟩, [67, 107, 106, 87, 4, 73, 78], ⟨areaIndex (0, 3, 6), true, ((mkRat (337627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [67, 107, 106, 87, 44, 102, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (129689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [68, 114, 83, 45, 104, 36], ⟨areaIndex (3, 5, 6), true, ((mkRat (192417) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [59, 106, 112], ⟨areaIndex (0, 4, 6), false, ((mkRat (21893) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [90, 15, 114], ⟨areaIndex (0, 7, 8), true, ((mkRat (200011) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 112, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (186869) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 111], ⟨areaIndex (1, 3, 4), true, ((mkRat (302167) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [33, 115, 87], ⟨areaIndex (3, 4, 5), true, ((mkRat (395139) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [87, 105, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (373287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 113, 8, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (13329) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 112, 116], ⟨areaIndex (0, 5, 9), true, ((mkRat (74911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [31, 4, 35, 3, 108], ⟨areaIndex (2, 3, 4), true, ((mkRat (37081) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [120, 13, 36, 8, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (5353) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 83, 38, 45, 110], ⟨areaIndex (6, 7, 8), true, ((mkRat (36649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 118, 42, 11, 108], ⟨areaIndex (4, 8, 9), true, ((mkRat (19591) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [89, 98, 36, 0, 24, 8, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (179993) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 5 6 7), [45, 94, 29, 13, 28, 15, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (50201) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [33, 117, 37, 98, 100, 15, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (95939) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [45, 98, 130, 13, 121, 15, 60], ⟨areaIndex (4, 5, 6), true, ((mkRat (13243) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 25, 124, 1, 4, 20, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (15581) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 100, 45, 4, 103, 33, 95], ⟨areaIndex (0, 6, 7), true, ((mkRat (47851) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 35, 118, 33, 112, 101, 52], ⟨areaIndex (6, 8, 9), true, ((mkRat (111839) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [10, 42, 17, 101, 11, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (86473) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [128, 1, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (365993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [52, 122, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (5463) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [131, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (31843) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [125, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (10003) 25000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [133, 15, 126], ⟨areaIndex (0, 7, 8), true, ((mkRat (431) 1000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 112, 134], ⟨areaIndex (0, 8, 9), true, ((mkRat (392577) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [129, 29, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (143201) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 41, 135], ⟨areaIndex (3, 4, 7), true, ((mkRat (179473) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (38191) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 134], ⟨areaIndex (3, 6, 8), true, ((mkRat (297839) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [131, 130, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (104327) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [50, 129, 12, 1, 96, 23, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (11731) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [52, 33, 138, 113, 11, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (95189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 145, 15, 113, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (21923) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 145, 15, 113, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (49121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 141, 78, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (453337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 42, 141, 78, 139, 144], ⟨areaIndex (4, 8, 9), true, ((mkRat (39863) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [116, 131, 12, 8, 149, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (173009) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 150, 145, 115, 119, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (119557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [66, 45, 130, 131, 4, 122, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (173633) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [66, 45, 130, 131, 11, 123, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (191341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [68, 126, 150, 45, 147, 36], ⟨areaIndex (3, 5, 6), true, ((mkRat (194083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [145, 155, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (147621) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [59, 148, 156], ⟨areaIndex (0, 4, 6), false, ((mkRat (541587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 156, 134], ⟨areaIndex (0, 8, 9), true, ((mkRat (19809) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 154], ⟨areaIndex (1, 3, 4), true, ((mkRat (305557) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [33, 157, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (419513) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 42, 152], ⟨areaIndex (3, 4, 8), true, ((mkRat (77063) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 155, 8, 159], ⟨areaIndex (0, 3, 5), true, ((mkRat (217179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 156, 159], ⟨areaIndex (0, 5, 9), true, ((mkRat (38007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 158, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (27707) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [162, 13, 36, 8, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (6841) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [147, 12, 164, 45, 153], ⟨areaIndex (0, 5, 7), true, ((mkRat (79633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 150, 145, 45, 153], ⟨areaIndex (6, 7, 8), true, ((mkRat (4977) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 160, 42, 11, 151], ⟨areaIndex (4, 8, 9), true, ((mkRat (44729) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [132, 139, 36, 0, 24, 8, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (180923) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 5 6 7), [45, 136, 29, 13, 142, 15, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (25703) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [33, 140, 37, 139, 143, 15, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (197141) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [45, 139, 173, 13, 146, 15, 60], ⟨areaIndex (4, 5, 6), true, ((mkRat (139939) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 143, 45, 4, 168, 33, 137], ⟨areaIndex (0, 6, 7), true, ((mkRat (7821) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 35, 160, 33, 156, 163, 52], ⟨areaIndex (6, 8, 9), true, ((mkRat (120529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [171, 1, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (366923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [52, 164, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (8487) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 166, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (50957) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [174, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (325939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [167, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (25307) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 156, 176], ⟨areaIndex (0, 8, 9), true, ((mkRat (40487) 100000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [172, 29, 45], ⟨areaIndex (1, 5, 7), true, ((mkRat (72203) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (81929) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 176], ⟨areaIndex (3, 6, 8), true, ((mkRat (306529) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [174, 173, 45], ⟨areaIndex (4, 5, 7), true, ((mkRat (1344) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [50, 172, 12, 1, 179, 23, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (75257) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [52, 33, 180, 155, 11, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (19179) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 185, 15, 155, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (107877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 185, 15, 155, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (99103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 182, 166, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (110261) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [159, 174, 12, 8, 189, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (84543) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 190, 185, 157, 161, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (3757) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [66, 45, 173, 174, 4, 164, 179], ⟨areaIndex (0, 3, 6), true, ((mkRat (352309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [66, 45, 173, 174, 11, 165, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (96211) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [68, 169, 190, 45, 187, 36], ⟨areaIndex (3, 5, 6), true, ((mkRat (194871) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [185, 194, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (375919) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [59, 188, 195], ⟨areaIndex (0, 4, 6), false, ((mkRat (2699) 5000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 195, 176], ⟨areaIndex (0, 8, 9), true, ((mkRat (405951) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 193], ⟨areaIndex (1, 3, 4), true, ((mkRat (19139) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 194, 8, 198], ⟨areaIndex (0, 3, 5), true, ((mkRat (218767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [11, 12, 8, 195, 198], ⟨areaIndex (0, 5, 9), true, ((mkRat (76359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 197, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (44699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [184, 23, 40, 200, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (367059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [187, 12, 201, 45, 192], ⟨areaIndex (0, 5, 7), true, ((mkRat (40911) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [33, 175, 37, 180, 189], ⟨areaIndex (4, 6, 7), true, ((mkRat (40461) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 190, 185, 45, 192], ⟨areaIndex (6, 7, 8), true, ((mkRat (8303) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 199, 42, 11, 191], ⟨areaIndex (4, 8, 9), true, ((mkRat (231939) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 5 6 7), [45, 177, 29, 13, 183, 15, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (103273) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [45, 181, 206, 13, 186, 15, 60], ⟨areaIndex (4, 5, 6), true, ((mkRat (71537) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 204, 45, 4, 205, 33, 178], ⟨areaIndex (0, 6, 7), true, ((mkRat (49591) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 35, 199, 33, 195, 184, 52], ⟨areaIndex (6, 8, 9), true, ((mkRat (63301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [52, 201, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (169343) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 203, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (81899) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [210, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (164537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [206, 215, 211], ⟨areaIndex (0, 4, 7), true, ((mkRat (729743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 195, 212], ⟨areaIndex (0, 8, 9), true, ((mkRat (51503) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 208], ⟨areaIndex (3, 4, 8), true, ((mkRat (417939) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 212], ⟨areaIndex (3, 6, 8), true, ((mkRat (156301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [50, 209, 12, 1, 214, 23, 37], ⟨areaIndex (3, 5, 7), true, ((mkRat (376753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [52, 33, 215, 194, 11, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (9619) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 219, 15, 194, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (8333) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [55, 219, 15, 194, 214, 60], ⟨areaIndex (0, 6, 7), false, ((mkRat (171211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 219, 15, 194, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (12463) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 217, 203, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (43389) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [198, 210, 12, 8, 222, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (13341) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 224, 219, 196, 200, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (4819) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [66, 45, 206, 210, 4, 201, 214], ⟨areaIndex (0, 3, 6), true, ((mkRat (354611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [66, 45, 206, 210, 11, 202, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (48269) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [68, 207, 224, 45, 220, 36], ⟨areaIndex (3, 5, 6), true, ((mkRat (195393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [68, 207, 224, 45, 64, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (11767) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [219, 228, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (760213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [59, 221, 229], ⟨areaIndex (0, 4, 6), false, ((mkRat (538851) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 229, 212], ⟨areaIndex (0, 8, 9), true, ((mkRat (206339) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 227], ⟨areaIndex (1, 3, 4), true, ((mkRat (12259) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 228, 8, 233], ⟨areaIndex (0, 3, 5), true, ((mkRat (4391) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 232, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (28077) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [218, 23, 40, 235, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (373841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 6, 8, 9⟩), [42, 230, 36, 39, 231], ⟨areaIndex (3, 5, 9), true, ((mkRat (43933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [220, 12, 236, 45, 226], ⟨areaIndex (0, 5, 7), true, ((mkRat (2598) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [33, 211, 37, 215, 222], ⟨areaIndex (4, 6, 7), true, ((mkRat (25843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [241, 12, 215, 45, 223], ⟨areaIndex (4, 5, 6), true, ((mkRat (5821) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 224, 219, 45, 226], ⟨areaIndex (6, 7, 8), true, ((mkRat (17057) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 234, 42, 11, 225], ⟨areaIndex (4, 8, 9), true, ((mkRat (47441) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [42, 229, 39, 234, 225], ⟨areaIndex (6, 8, 9), true, ((mkRat (129837) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 238, 45, 4, 240, 33, 213], ⟨areaIndex (0, 6, 7), true, ((mkRat (200121) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [216, 42, 17, 218, 11, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (182419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 237, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (51327) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [242, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (13261) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [241, 58, 246], ⟨areaIndex (0, 4, 6), false, ((mkRat (267609) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [241, 249, 246], ⟨areaIndex (0, 4, 7), true, ((mkRat (73839) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 229, 245], ⟨areaIndex (0, 8, 9), true, ((mkRat (415913) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 244], ⟨areaIndex (3, 4, 8), true, ((mkRat (84641) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 245], ⟨areaIndex (3, 6, 8), true, ((mkRat (315837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 254, 15, 228, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (530077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [55, 254, 15, 228, 248, 60], ⟨areaIndex (0, 6, 7), false, ((mkRat (84997) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 254, 15, 228, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (12503) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 252, 237, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (430001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [250, 242, 12, 8, 4, 228], ⟨areaIndex (0, 3, 5), true, ((mkRat (2763) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [250, 242, 12, 8, 11, 229], ⟨areaIndex (0, 5, 9), true, ((mkRat (154139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [250, 242, 12, 8, 255, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (41213) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [250, 242, 12, 8, 17, 247, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (108537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 257, 254, 230, 235, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (24119) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [66, 45, 241, 242, 4, 259, 248], ⟨areaIndex (0, 3, 6), true, ((mkRat (71403) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [66, 45, 241, 242, 11, 260, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (193899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [68, 243, 257, 45, 64, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (470149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [52, 259, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (675099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [254, 264, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (191463) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 265, 245], ⟨areaIndex (0, 8, 9), true, ((mkRat (13023) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 263], ⟨areaIndex (1, 3, 4), true, ((mkRat (61319) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 239, 262], ⟨areaIndex (3, 5, 7), true, ((mkRat (377269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 264, 8, 250], ⟨areaIndex (0, 3, 5), true, ((mkRat (110729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 268, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (225371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [253, 23, 40, 270, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (378143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [271, 12, 272, 45, 261], ⟨areaIndex (0, 5, 7), true, ((mkRat (168883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [33, 246, 37, 249, 255], ⟨areaIndex (4, 6, 7), true, ((mkRat (52401) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [276, 12, 249, 45, 256], ⟨areaIndex (4, 5, 6), true, ((mkRat (148019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 257, 254, 45, 261], ⟨areaIndex (6, 7, 8), true, ((mkRat (17373) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 269, 42, 11, 258], ⟨areaIndex (4, 8, 9), true, ((mkRat (60057) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [42, 265, 39, 269, 258], ⟨areaIndex (6, 8, 9), true, ((mkRat (132067) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [45, 268, 37, 13, 271, 15, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (196153) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 274, 45, 4, 275, 33, 267], ⟨areaIndex (0, 6, 7), true, ((mkRat (201747) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [251, 42, 17, 253, 11, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (183797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 273, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (411371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [277, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (334019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [276, 58, 282], ⟨areaIndex (0, 4, 6), false, ((mkRat (132683) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [276, 285, 282], ⟨areaIndex (0, 4, 7), true, ((mkRat (74537) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 265, 280], ⟨areaIndex (0, 8, 9), true, ((mkRat (209483) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 279], ⟨areaIndex (3, 4, 8), true, ((mkRat (106557) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 280], ⟨areaIndex (3, 6, 8), true, ((mkRat (318067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 290, 15, 264, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (527847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [55, 290, 15, 264, 284, 60], ⟨areaIndex (0, 6, 7), false, ((mkRat (42289) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 290, 15, 264, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (20049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 288, 273, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (106737) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [286, 277, 12, 8, 4, 264], ⟨areaIndex (0, 3, 5), true, ((mkRat (223329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [286, 277, 12, 8, 11, 265], ⟨areaIndex (0, 5, 9), true, ((mkRat (77793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [286, 277, 12, 8, 291, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (163281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [286, 277, 12, 8, 17, 283, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (10891) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 293, 290, 281, 270, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (3771) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [266, 280, 42, 39, 281, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (2201) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [66, 45, 276, 277, 4, 295, 284], ⟨areaIndex (0, 3, 6), true, ((mkRat (44919) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [66, 45, 276, 277, 11, 296, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (194603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [68, 278, 293, 45, 64, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (469783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [52, 295, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (67281) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [290, 301, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (770419) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 302, 280], ⟨areaIndex (0, 8, 9), true, ((mkRat (41967) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 299], ⟨areaIndex (1, 3, 4), true, ((mkRat (19167) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 300, 298], ⟨areaIndex (3, 5, 7), true, ((mkRat (37799) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 301, 8, 286], ⟨areaIndex (0, 3, 5), true, ((mkRat (223739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 305, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (112991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [289, 23, 40, 307, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (190307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [308, 12, 309, 45, 297], ⟨areaIndex (0, 5, 7), true, ((mkRat (171363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [33, 282, 37, 285, 291], ⟨areaIndex (4, 6, 7), true, ((mkRat (42419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [313, 12, 285, 45, 292], ⟨areaIndex (4, 5, 6), true, ((mkRat (150123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 293, 290, 45, 297], ⟨areaIndex (6, 7, 8), true, ((mkRat (7049) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 306, 42, 11, 294], ⟨areaIndex (4, 8, 9), true, ((mkRat (48517) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [42, 302, 39, 306, 294], ⟨areaIndex (6, 8, 9), true, ((mkRat (33451) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [45, 305, 37, 13, 308, 15, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (98441) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 311, 45, 4, 312, 33, 304], ⟨areaIndex (0, 6, 7), true, ((mkRat (203117) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [287, 42, 17, 289, 11, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (46197) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 310, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (205991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [314, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (336123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [58, 8, 312], ⟨areaIndex (4, 5, 7), false, ((mkRat (16943) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [313, 58, 319], ⟨areaIndex (0, 4, 6), false, ((mkRat (526871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [313, 322, 319], ⟨areaIndex (0, 4, 7), true, ((mkRat (150267) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 302, 317], ⟨areaIndex (0, 8, 9), true, ((mkRat (421407) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 316], ⟨areaIndex (3, 4, 8), true, ((mkRat (85717) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 317], ⟨areaIndex (3, 6, 8), true, ((mkRat (79951) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 328, 15, 301, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (52611) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [55, 328, 15, 301, 321, 60], ⟨areaIndex (0, 6, 7), false, ((mkRat (84251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 328, 15, 301, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (100417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 326, 310, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (424507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [324, 314, 12, 8, 4, 301], ⟨areaIndex (0, 3, 5), true, ((mkRat (112689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [324, 314, 12, 8, 11, 302], ⟨areaIndex (0, 5, 9), true, ((mkRat (3137) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [324, 314, 12, 8, 329, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (323963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [324, 314, 12, 8, 17, 320, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (109201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 331, 328, 318, 307, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (120729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [303, 317, 42, 39, 318, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (88181) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [323, 45, 313, 314, 4, 333, 321], ⟨areaIndex (0, 3, 6), true, ((mkRat (180843) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [323, 45, 313, 314, 11, 334, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (97727) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [68, 315, 331, 45, 64, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (234749) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [52, 333, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (670761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [328, 339, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (77449) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 340, 317], ⟨areaIndex (0, 8, 9), true, ((mkRat (211129) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 337], ⟨areaIndex (1, 3, 4), true, ((mkRat (306729) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 338, 336], ⟨areaIndex (3, 5, 7), true, ((mkRat (378563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 339, 8, 324], ⟨areaIndex (0, 3, 5), true, ((mkRat (22579) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 343, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (226527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [327, 23, 40, 345, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (19127) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [346, 12, 347, 45, 335], ⟨areaIndex (0, 5, 7), true, ((mkRat (173491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [33, 319, 37, 322, 329], ⟨areaIndex (4, 6, 7), true, ((mkRat (214153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [351, 12, 322, 45, 330], ⟨areaIndex (4, 5, 6), true, ((mkRat (75927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 331, 328, 45, 335], ⟨areaIndex (6, 7, 8), true, ((mkRat (89143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 344, 42, 11, 332], ⟨areaIndex (4, 8, 9), true, ((mkRat (244547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [42, 340, 39, 344, 332], ⟨areaIndex (6, 8, 9), true, ((mkRat (67663) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [45, 343, 37, 13, 346, 15, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (197523) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 349, 45, 4, 350, 33, 342], ⟨areaIndex (0, 6, 7), true, ((mkRat (2043) 10000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [325, 42, 17, 327, 11, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (46403) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 348, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (412527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [352, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (168927) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [58, 8, 350], ⟨areaIndex (4, 5, 7), false, ((mkRat (84449) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [351, 58, 357], ⟨areaIndex (0, 4, 6), false, ((mkRat (52363) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [351, 360, 357], ⟨areaIndex (0, 4, 7), true, ((mkRat (756307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 340, 355], ⟨areaIndex (0, 8, 9), true, ((mkRat (21189) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 354], ⟨areaIndex (3, 4, 8), true, ((mkRat (430547) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 355], ⟨areaIndex (3, 6, 8), true, ((mkRat (160663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 366, 15, 339, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (131147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [55, 366, 15, 339, 359, 60], ⟨areaIndex (0, 6, 7), false, ((mkRat (335857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 366, 15, 339, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (12571) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 364, 348, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (211067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [362, 352, 12, 8, 4, 339], ⟨areaIndex (0, 3, 5), true, ((mkRat (56797) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [362, 352, 12, 8, 11, 340], ⟨areaIndex (0, 5, 9), true, ((mkRat (39493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [362, 352, 12, 8, 367, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (321731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [362, 352, 12, 8, 17, 358, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (13681) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 369, 366, 356, 345, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (120779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [341, 355, 42, 39, 356, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (44149) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [361, 45, 351, 352, 4, 371, 359], ⟨areaIndex (0, 3, 6), true, ((mkRat (36387) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [361, 45, 351, 352, 11, 372, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (196327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [68, 353, 369, 45, 64, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (469247) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [52, 371, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (668951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [366, 377, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (194549) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 378, 355], ⟨areaIndex (0, 8, 9), true, ((mkRat (424653) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 375], ⟨areaIndex (1, 3, 4), true, ((mkRat (306779) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 376, 374], ⟨areaIndex (3, 5, 7), true, ((mkRat (94761) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 377, 8, 362], ⟨areaIndex (0, 3, 5), true, ((mkRat (28447) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [35, 381, 42, 4, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (227023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [365, 23, 40, 383, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (384143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [384, 12, 385, 45, 373], ⟨areaIndex (0, 5, 7), true, ((mkRat (3507) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [33, 357, 37, 360, 367], ⟨areaIndex (4, 6, 7), true, ((mkRat (6747) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [389, 12, 360, 45, 368], ⟨areaIndex (4, 5, 6), true, ((mkRat (153337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 382, 42, 11, 370], ⟨areaIndex (4, 8, 9), true, ((mkRat (246449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [42, 378, 39, 382, 370], ⟨areaIndex (6, 8, 9), true, ((mkRat (136807) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [45, 381, 37, 13, 384, 15, 60], ⟨areaIndex (3, 5, 6), true, ((mkRat (198101) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 387, 45, 4, 388, 33, 380], ⟨areaIndex (0, 6, 7), true, ((mkRat (102667) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [363, 42, 17, 365, 11, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (186299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [41, 386, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (413023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [390, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (339337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [58, 8, 388], ⟨areaIndex (4, 5, 7), false, ((mkRat (673733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [389, 58, 394], ⟨areaIndex (0, 4, 6), false, ((mkRat (104169) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [15, 378, 392], ⟨areaIndex (0, 8, 9), true, ((mkRat (213067) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 391], ⟨areaIndex (3, 4, 8), true, ((mkRat (432449) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [42, 39, 392], ⟨areaIndex (3, 6, 8), true, ((mkRat (322807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 402, 15, 377, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (523107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [55, 402, 15, 377, 396, 60], ⟨areaIndex (0, 6, 7), false, ((mkRat (41843) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 5, 8, true⟩, [55, 402, 15, 377, 13, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (20143) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 42, 400, 386, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (20989) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [399, 390, 12, 8, 4, 377], ⟨areaIndex (0, 3, 5), true, ((mkRat (228793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 9, false⟩, [399, 390, 12, 8, 11, 378], ⟨areaIndex (0, 5, 9), true, ((mkRat (158973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [399, 390, 12, 8, 403, 33], ⟨areaIndex (3, 5, 6), false, ((mkRat (159847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [399, 390, 12, 8, 17, 395, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (109659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 405, 402, 393, 383, 25, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (60413) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [379, 392, 42, 39, 393, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (35361) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [398, 45, 389, 390, 4, 407, 396], ⟨areaIndex (0, 3, 6), true, ((mkRat (365787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 9, false⟩, [398, 45, 389, 390, 11, 408, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (197101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [52, 407, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (333673) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [15, 414, 392], ⟨areaIndex (0, 8, 9), true, ((mkRat (106727) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [33, 22, 411], ⟨areaIndex (1, 3, 4), true, ((mkRat (153413) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [41, 412, 410], ⟨areaIndex (3, 5, 7), true, ((mkRat (47433) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 12, 413, 8, 399], ⟨areaIndex (0, 3, 5), true, ((mkRat (45827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [401, 23, 40, 417, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (385697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [418, 12, 419, 45, 409], ⟨areaIndex (0, 5, 7), true, ((mkRat (177043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [33, 394, 37, 397, 403], ⟨areaIndex (4, 6, 7), true, ((mkRat (217491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [422, 12, 397, 45, 404], ⟨areaIndex (4, 5, 6), true, ((mkRat (1547) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [37, 405, 402, 45, 409], ⟨areaIndex (6, 7, 8), true, ((mkRat (909) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [35, 416, 42, 11, 406], ⟨areaIndex (4, 8, 9), true, ((mkRat (248331) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [12, 420, 45, 4, 421, 33, 415], ⟨areaIndex (0, 6, 7), true, ((mkRat (5157) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [423, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (3407) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [422, 427, 426], ⟨areaIndex (0, 4, 7), true, ((mkRat (764471) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 42, 425], ⟨areaIndex (3, 4, 8), true, ((mkRat (434331) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [45, 405, 424], ⟨areaIndex (5, 7, 8), true, ((mkRat (75103) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 428 (0, 4, 7) false, [((mkRat (-764471) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 2 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 23 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 429 (3, 4, 8) false, [((mkRat (-1434331) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 24 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 44 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 430 (5, 7, 8) true, [((mkRat (-75103) 200000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (55639) 125000))⟩,
    ⟨0, 2, true, ((mkRat (10423) 100000))⟩,
    ⟨1, 8, true, ((mkRat (205597) 250000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 3, true, ((mkRat (10423) 100000))⟩,
    ⟨4, 10, false, ((mkRat (879629) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (182837) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (173343) 200000))⟩,
    ⟨5, 9, true, ((mkRat (79823) 100000))⟩,
    ⟨6, 3, false, ((mkRat (394761) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (294549) 500000))⟩,
    ⟨7, 10, true, ((mkRat (657883) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (458391) 500000))⟩,
    ⟨9, 0, false, ((mkRat (891249) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (891249) 1000000)), ((mkRat (55639) 125000), (mkRat (3569) 4000)), ((mkRat (10423) 100000), (mkRat (182837) 1000000)), ((mkRat (10423) 100000), (mkRat (394761) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (173343) 200000), 1), ((mkRat (79823) 100000), (mkRat (876837) 1000000)), ((mkRat (657883) 1000000), (mkRat (879629) 1000000)), ((mkRat (458391) 500000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]⟩⟩

def bittt_node_rmmppmmmmpmppEnd : CoordinateLeaf := ⟨bittt_node_rmmppmmmmpmppStage0, 10⟩

def bittt_node_rmmppmmmmpmppStage0Input : Box := [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]

def bittt_node_rmmppmmmmpmppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppmmmmpmppStage0SignData1 : List SignStep := (bittt_node_rmmppmmmmpmppStage0.signs.drop 0).take 8
def bittt_node_rmmppmmmmpmppStage0Facts1 : List SFact := bittt_node_rmmppmmmmpmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmppStage0Facts0
theorem bittt_node_rmmppmmmmpmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts0 bittt_node_rmmppmmmmpmppStage0SignData1 = some bittt_node_rmmppmmmmpmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmppStage0SignData2 : List SignStep := (bittt_node_rmmppmmmmpmppStage0.signs.drop 8).take 8
def bittt_node_rmmppmmmmpmppStage0Facts2 : List SFact := bittt_node_rmmppmmmmpmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmppStage0Facts1
theorem bittt_node_rmmppmmmmpmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts1 bittt_node_rmmppmmmmpmppStage0SignData2 = some bittt_node_rmmppmmmmpmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmppStage0SignData3 : List SignStep := (bittt_node_rmmppmmmmpmppStage0.signs.drop 16).take 8
def bittt_node_rmmppmmmmpmppStage0Facts3 : List SFact := bittt_node_rmmppmmmmpmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmppStage0Facts2
theorem bittt_node_rmmppmmmmpmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts2 bittt_node_rmmppmmmmpmppStage0SignData3 = some bittt_node_rmmppmmmmpmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppmmmmpmppStage0SignData4 : List SignStep := (bittt_node_rmmppmmmmpmppStage0.signs.drop 24).take 8
def bittt_node_rmmppmmmmpmppStage0Facts4 : List SFact := bittt_node_rmmppmmmmpmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmppStage0Facts3
theorem bittt_node_rmmppmmmmpmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts3 bittt_node_rmmppmmmmpmppStage0SignData4 = some bittt_node_rmmppmmmmpmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppmmmmpmppStage0SignData5 : List SignStep := (bittt_node_rmmppmmmmpmppStage0.signs.drop 32).take 8
def bittt_node_rmmppmmmmpmppStage0Facts5 : List SFact := bittt_node_rmmppmmmmpmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmppStage0Facts4
theorem bittt_node_rmmppmmmmpmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts4 bittt_node_rmmppmmmmpmppStage0SignData5 = some bittt_node_rmmppmmmmpmppStage0Facts5 := by
  decide +kernel

def bittt_node_rmmppmmmmpmppStage0SignData6 : List SignStep := (bittt_node_rmmppmmmmpmppStage0.signs.drop 40).take 2
def bittt_node_rmmppmmmmpmppStage0Facts6 : List SFact := bittt_node_rmmppmmmmpmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmpmppStage0Facts5
theorem bittt_node_rmmppmmmmpmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts5 bittt_node_rmmppmmmmpmppStage0SignData6 = some bittt_node_rmmppmmmmpmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts0 bittt_node_rmmppmmmmpmppStage0.signs = some bittt_node_rmmppmmmmpmppStage0Facts6 := by
  let chunks := bittt_node_rmmppmmmmpmppStage0SignData1 ++ (bittt_node_rmmppmmmmpmppStage0SignData2 ++ (bittt_node_rmmppmmmmpmppStage0SignData3 ++ (bittt_node_rmmppmmmmpmppStage0SignData4 ++ (bittt_node_rmmppmmmmpmppStage0SignData5 ++ (bittt_node_rmmppmmmmpmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmpmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts0 steps = some bittt_node_rmmppmmmmpmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmpmppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppmmmmpmppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppmmmmpmppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppmmmmpmppStage0Signs4_checked (replaySigns_compose bittt_node_rmmppmmmmpmppStage0Signs5_checked (bittt_node_rmmppmmmmpmppStage0Signs6_checked))))))

theorem bittt_node_rmmppmmmmpmppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds8_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Seeds_checked : bittt_node_rmmppmmmmpmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmppStage0Seeds0_checked, bittt_node_rmmppmmmmpmppStage0Seeds1_checked, bittt_node_rmmppmmmmpmppStage0Seeds2_checked, bittt_node_rmmppmmmmpmppStage0Seeds3_checked, bittt_node_rmmppmmmmpmppStage0Seeds4_checked, bittt_node_rmmppmmmmpmppStage0Seeds5_checked, bittt_node_rmmppmmmmpmppStage0Seeds6_checked, bittt_node_rmmppmmmmpmppStage0Seeds7_checked, bittt_node_rmmppmmmmpmppStage0Seeds8_checked]

def bittt_node_rmmppmmmmpmppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (114685378137) 125000000000))⟩,
    ⟨35, true, ((mkRat (24575564671) 125000000000))⟩,
    ⟨36, true, ((mkRat (9441334399) 31250000000))⟩,
    ⟨38, true, ((mkRat (11340242539) 15625000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (573312811) 4000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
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
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨16, false, ((mkRat (532683957) 1000000000))⟩,
    ⟨24, false, ((mkRat (3569) 4000))⟩,
    ⟨34, false, ((mkRat (989138816911) 1000000000000))⟩,
    ⟨35, false, ((mkRat (473051706651) 1000000000000))⟩,
    ⟨37, false, ((mkRat (792109516953) 1000000000000))⟩,
    ⟨38, false, ((mkRat (187782745307) 200000000000))⟩,
    ⟨39, false, ((mkRat (525969118333) 1000000000000))⟩,
    ⟨46, false, ((mkRat (27626296569) 50000000000))⟩,
    ⟨47, false, ((mkRat (29440063361) 31250000000))⟩,
    ⟨49, false, ((mkRat (207029025349) 250000000000))⟩,
    ⟨78, false, ((mkRat (4214083957) 6250000000))⟩,
    ⟨135, false, ((mkRat (285879498971) 500000000000))⟩,
    ⟨138, false, ((mkRat (53256457399) 62500000000))⟩,
    ⟨348, false, ((mkRat (694632240001) 1000000000000))⟩,
    ⟨358, false, ((mkRat (773760316629) 1000000000000))⟩,
    ⟨378, false, ((mkRat (3197526501) 10000000000))⟩,
    ⟨457, false, ((mkRat (339610755957) 500000000000))⟩,
    ⟨459, false, ((mkRat (286015803299) 500000000000))⟩,
    ⟨578, false, ((mkRat (261282234939) 500000000000))⟩,
    ⟨345, false, ((mkRat (139907) 200000))⟩,
    ⟨36, false, ((mkRat (283457) 500000))⟩,
    ⟨356, false, ((mkRat (401761) 1000000))⟩,
    ⟨57, true, ((mkRat (687) 5000))⟩,
    ⟨35, true, ((mkRat (205281) 1000000))⟩,
    ⟨48, true, ((mkRat (323057) 1000000))⟩,
    ⟨59, true, ((mkRat (66233) 500000))⟩,
    ⟨234, true, ((mkRat (17867) 100000))⟩,
    ⟨348, true, ((mkRat (58111) 200000))⟩,
    ⟨39, true, ((mkRat (44001) 200000))⟩,
    ⟨357, true, ((mkRat (175339) 500000))⟩,
    ⟨458, true, ((mkRat (208963) 1000000))⟩,
    ⟨356, true, ((mkRat (185919) 1000000))⟩,
    ⟨678, true, ((mkRat (64583) 500000))⟩,
    ⟨568, true, ((mkRat (12047) 125000))⟩,
    ⟨489, true, ((mkRat (86021) 500000))⟩,
    ⟨135, true, ((mkRat (60353) 500000))⟩,
    ⟨158, true, ((mkRat (42481) 250000))⟩,
    ⟨456, true, ((mkRat (54861) 500000))⟩,
    ⟨356, true, ((mkRat (93479) 500000))⟩,
    ⟨135, true, ((mkRat (61973) 500000))⟩,
    ⟨67, true, ((mkRat (177333) 1000000))⟩,
    ⟨479, true, ((mkRat (166261) 1000000))⟩,
    ⟨579, true, ((mkRat (95471) 1000000))⟩,
    ⟨69, true, ((mkRat (38263) 250000))⟩,
    ⟨18, true, ((mkRat (88981) 250000))⟩,
    ⟨345, false, ((mkRat (345429) 500000))⟩,
    ⟨37, true, ((mkRat (81201) 200000))⟩,
    ⟨46, true, ((mkRat (147861) 500000))⟩,
    ⟨48, true, ((mkRat (394963) 1000000))⟩,
    ⟨89, true, ((mkRat (84763) 250000))⟩,
    ⟨347, true, ((mkRat (352261) 1000000))⟩,
    ⟨348, true, ((mkRat (179021) 500000))⟩,
    ⟨578, true, ((mkRat (159271) 500000))⟩,
    ⟨57, true, ((mkRat (152123) 1000000))⟩,
    ⟨357, true, ((mkRat (373627) 1000000))⟩,
    ⟨467, true, ((mkRat (34113) 200000))⟩,
    ⟨469, true, ((mkRat (46527) 500000))⟩,
    ⟨569, true, ((mkRat (104031) 1000000))⟩,
    ⟨39, false, ((mkRat (253431) 500000))⟩,
    ⟨59, true, ((mkRat (71287) 500000))⟩,
    ⟨356, false, ((mkRat (360417) 1000000))⟩,
    ⟨146, true, ((mkRat (116167) 1000000))⟩,
    ⟨69, true, ((mkRat (93869) 500000))⟩,
    ⟨36, true, ((mkRat (337627) 1000000))⟩,
    ⟨678, true, ((mkRat (129689) 1000000))⟩,
    ⟨356, true, ((mkRat (192417) 1000000))⟩,
    ⟨46, false, ((mkRat (21893) 40000))⟩,
    ⟨78, true, ((mkRat (200011) 500000))⟩,
    ⟨89, true, ((mkRat (186869) 500000))⟩,
    ⟨134, true, ((mkRat (302167) 1000000))⟩,
    ⟨345, true, ((mkRat (395139) 1000000))⟩,
    ⟨457, true, ((mkRat (373287) 1000000))⟩,
    ⟨35, true, ((mkRat (13329) 62500))⟩,
    ⟨59, true, ((mkRat (74911) 500000))⟩,
    ⟨234, true, ((mkRat (37081) 200000))⟩,
    ⟨458, true, ((mkRat (5353) 25000))⟩,
    ⟨678, true, ((mkRat (36649) 250000))⟩,
    ⟨489, true, ((mkRat (19591) 100000))⟩,
    ⟨158, true, ((mkRat (179993) 1000000))⟩,
    ⟨156, true, ((mkRat (50201) 500000))⟩,
    ⟨467, true, ((mkRat (95939) 500000))⟩,
    ⟨456, true, ((mkRat (13243) 100000))⟩,
    ⟨135, true, ((mkRat (15581) 125000))⟩,
    ⟨67, true, ((mkRat (47851) 250000))⟩,
    ⟨689, true, ((mkRat (111839) 1000000))⟩,
    ⟨479, true, ((mkRat (86473) 500000))⟩,
    ⟨18, true, ((mkRat (365993) 1000000))⟩,
    ⟨345, false, ((mkRat (5463) 8000))⟩,
    ⟨46, true, ((mkRat (31843) 100000))⟩,
    ⟨48, true, ((mkRat (10003) 25000))⟩,
    ⟨78, true, ((mkRat (431) 1000))⟩,
    ⟨89, true, ((mkRat (392577) 1000000))⟩,
    ⟨157, true, ((mkRat (143201) 500000))⟩,
    ⟨347, true, ((mkRat (179473) 500000))⟩,
    ⟨348, true, ((mkRat (38191) 100000))⟩,
    ⟨368, true, ((mkRat (297839) 1000000))⟩,
    ⟨457, true, ((mkRat (104327) 250000))⟩,
    ⟨357, true, ((mkRat (11731) 31250))⟩,
    ⟨469, true, ((mkRat (95189) 1000000))⟩,
    ⟨36, false, ((mkRat (21923) 40000))⟩,
    ⟨568, true, ((mkRat (49121) 500000))⟩,
    ⟨39, false, ((mkRat (453337) 1000000))⟩,
    ⟨489, true, ((mkRat (39863) 200000))⟩,
    ⟨356, false, ((mkRat (173009) 500000))⟩,
    ⟨146, true, ((mkRat (119557) 1000000))⟩,
    ⟨36, true, ((mkRat (173633) 500000))⟩,
    ⟨69, true, ((mkRat (191341) 1000000))⟩,
    ⟨356, true, ((mkRat (194083) 1000000))⟩,
    ⟨38, true, ((mkRat (147621) 200000))⟩,
    ⟨46, false, ((mkRat (541587) 1000000))⟩,
    ⟨89, true, ((mkRat (19809) 50000))⟩,
    ⟨134, true, ((mkRat (305557) 1000000))⟩,
    ⟨345, true, ((mkRat (419513) 1000000))⟩,
    ⟨348, true, ((mkRat (77063) 200000))⟩,
    ⟨35, true, ((mkRat (217179) 1000000))⟩,
    ⟨59, true, ((mkRat (38007) 250000))⟩,
    ⟨39, true, ((mkRat (27707) 125000))⟩,
    ⟨458, true, ((mkRat (6841) 31250))⟩,
    ⟨57, true, ((mkRat (79633) 500000))⟩,
    ⟨678, true, ((mkRat (4977) 31250))⟩,
    ⟨489, true, ((mkRat (44729) 200000))⟩,
    ⟨158, true, ((mkRat (180923) 1000000))⟩,
    ⟨156, true, ((mkRat (25703) 250000))⟩,
    ⟨467, true, ((mkRat (197141) 1000000))⟩,
    ⟨456, true, ((mkRat (139939) 1000000))⟩,
    ⟨67, true, ((mkRat (7821) 40000))⟩,
    ⟨689, true, ((mkRat (120529) 1000000))⟩,
    ⟨18, true, ((mkRat (366923) 1000000))⟩,
    ⟨345, false, ((mkRat (8487) 12500))⟩,
    ⟨37, true, ((mkRat (50957) 125000))⟩,
    ⟨46, true, ((mkRat (325939) 1000000))⟩,
    ⟨48, true, ((mkRat (25307) 62500))⟩,
    ⟨89, true, ((mkRat (40487) 100000))⟩,
    ⟨157, true, ((mkRat (72203) 250000))⟩,
    ⟨348, true, ((mkRat (81929) 200000))⟩,
    ⟨368, true, ((mkRat (306529) 1000000))⟩,
    ⟨457, true, ((mkRat (1344) 3125))⟩,
    ⟨357, true, ((mkRat (75257) 200000))⟩,
    ⟨469, true, ((mkRat (19179) 200000))⟩,
    ⟨36, false, ((mkRat (107877) 200000))⟩,
    ⟨568, true, ((mkRat (99103) 1000000))⟩,
    ⟨39, false, ((mkRat (110261) 250000))⟩,
    ⟨356, false, ((mkRat (84543) 250000))⟩,
    ⟨146, true, ((mkRat (3757) 31250))⟩,
    ⟨36, true, ((mkRat (352309) 1000000))⟩,
    ⟨69, true, ((mkRat (96211) 500000))⟩,
    ⟨356, true, ((mkRat (194871) 1000000))⟩,
    ⟨38, true, ((mkRat (375919) 500000))⟩,
    ⟨46, false, ((mkRat (2699) 5000))⟩,
    ⟨89, true, ((mkRat (405951) 1000000))⟩,
    ⟨134, true, ((mkRat (19139) 62500))⟩,
    ⟨35, true, ((mkRat (218767) 1000000))⟩,
    ⟨59, true, ((mkRat (76359) 500000))⟩,
    ⟨39, true, ((mkRat (44699) 200000))⟩,
    ⟨347, true, ((mkRat (367059) 1000000))⟩,
    ⟨57, true, ((mkRat (40911) 250000))⟩,
    ⟨467, true, ((mkRat (40461) 200000))⟩,
    ⟨678, true, ((mkRat (8303) 50000))⟩,
    ⟨489, true, ((mkRat (231939) 1000000))⟩,
    ⟨156, true, ((mkRat (103273) 1000000))⟩,
    ⟨456, true, ((mkRat (71537) 500000))⟩,
    ⟨67, true, ((mkRat (49591) 250000))⟩,
    ⟨689, true, ((mkRat (63301) 500000))⟩,
    ⟨345, false, ((mkRat (169343) 250000))⟩,
    ⟨37, true, ((mkRat (81899) 200000))⟩,
    ⟨46, true, ((mkRat (164537) 500000))⟩,
    ⟨47, true, ((mkRat (729743) 1000000))⟩,
    ⟨89, true, ((mkRat (51503) 125000))⟩,
    ⟨348, true, ((mkRat (417939) 1000000))⟩,
    ⟨368, true, ((mkRat (156301) 500000))⟩,
    ⟨357, true, ((mkRat (376753) 1000000))⟩,
    ⟨469, true, ((mkRat (9619) 100000))⟩,
    ⟨36, false, ((mkRat (8333) 15625))⟩,
    ⟨67, false, ((mkRat (171211) 500000))⟩,
    ⟨568, true, ((mkRat (12463) 125000))⟩,
    ⟨39, false, ((mkRat (43389) 100000))⟩,
    ⟨356, false, ((mkRat (13341) 40000))⟩,
    ⟨146, true, ((mkRat (4819) 40000))⟩,
    ⟨36, true, ((mkRat (354611) 1000000))⟩,
    ⟨69, true, ((mkRat (48269) 250000))⟩,
    ⟨356, true, ((mkRat (195393) 1000000))⟩,
    ⟨368, false, ((mkRat (11767) 25000))⟩,
    ⟨38, true, ((mkRat (760213) 1000000))⟩,
    ⟨46, false, ((mkRat (538851) 1000000))⟩,
    ⟨89, true, ((mkRat (206339) 500000))⟩,
    ⟨134, true, ((mkRat (12259) 40000))⟩,
    ⟨35, true, ((mkRat (4391) 20000))⟩,
    ⟨39, true, ((mkRat (28077) 125000))⟩,
    ⟨347, true, ((mkRat (373841) 1000000))⟩,
    ⟨359, true, ((mkRat (43933) 250000))⟩,
    ⟨57, true, ((mkRat (2598) 15625))⟩,
    ⟨467, true, ((mkRat (25843) 125000))⟩,
    ⟨456, true, ((mkRat (5821) 40000))⟩,
    ⟨678, true, ((mkRat (17057) 100000))⟩,
    ⟨489, true, ((mkRat (47441) 200000))⟩,
    ⟨689, true, ((mkRat (129837) 1000000))⟩,
    ⟨67, true, ((mkRat (200121) 1000000))⟩,
    ⟨479, true, ((mkRat (182419) 1000000))⟩,
    ⟨37, true, ((mkRat (51327) 125000))⟩,
    ⟨46, true, ((mkRat (13261) 40000))⟩,
    ⟨46, false, ((mkRat (267609) 500000))⟩,
    ⟨47, true, ((mkRat (73839) 100000))⟩,
    ⟨89, true, ((mkRat (415913) 1000000))⟩,
    ⟨348, true, ((mkRat (84641) 200000))⟩,
    ⟨368, true, ((mkRat (315837) 1000000))⟩,
    ⟨36, false, ((mkRat (530077) 1000000))⟩,
    ⟨67, false, ((mkRat (84997) 250000))⟩,
    ⟨568, true, ((mkRat (12503) 125000))⟩,
    ⟨39, false, ((mkRat (430001) 1000000))⟩,
    ⟨35, true, ((mkRat (2763) 12500))⟩,
    ⟨59, true, ((mkRat (154139) 1000000))⟩,
    ⟨356, false, ((mkRat (41213) 125000))⟩,
    ⟨579, true, ((mkRat (108537) 1000000))⟩,
    ⟨146, true, ((mkRat (24119) 200000))⟩,
    ⟨36, true, ((mkRat (71403) 200000))⟩,
    ⟨69, true, ((mkRat (193899) 1000000))⟩,
    ⟨368, false, ((mkRat (470149) 1000000))⟩,
    ⟨345, false, ((mkRat (675099) 1000000))⟩,
    ⟨38, true, ((mkRat (191463) 250000))⟩,
    ⟨89, true, ((mkRat (13023) 31250))⟩,
    ⟨134, true, ((mkRat (61319) 200000))⟩,
    ⟨357, true, ((mkRat (377269) 1000000))⟩,
    ⟨35, true, ((mkRat (110729) 500000))⟩,
    ⟨39, true, ((mkRat (225371) 1000000))⟩,
    ⟨347, true, ((mkRat (378143) 1000000))⟩,
    ⟨57, true, ((mkRat (168883) 1000000))⟩,
    ⟨467, true, ((mkRat (52401) 250000))⟩,
    ⟨456, true, ((mkRat (148019) 1000000))⟩,
    ⟨678, true, ((mkRat (17373) 100000))⟩,
    ⟨489, true, ((mkRat (60057) 250000))⟩,
    ⟨689, true, ((mkRat (132067) 1000000))⟩,
    ⟨356, true, ((mkRat (196153) 1000000))⟩,
    ⟨67, true, ((mkRat (201747) 1000000))⟩,
    ⟨479, true, ((mkRat (183797) 1000000))⟩,
    ⟨37, true, ((mkRat (411371) 1000000))⟩,
    ⟨46, true, ((mkRat (334019) 1000000))⟩,
    ⟨46, false, ((mkRat (132683) 250000))⟩,
    ⟨47, true, ((mkRat (74537) 100000))⟩,
    ⟨89, true, ((mkRat (209483) 500000))⟩,
    ⟨348, true, ((mkRat (106557) 250000))⟩,
    ⟨368, true, ((mkRat (318067) 1000000))⟩,
    ⟨36, false, ((mkRat (527847) 1000000))⟩,
    ⟨67, false, ((mkRat (42289) 125000))⟩,
    ⟨568, true, ((mkRat (20049) 200000))⟩,
    ⟨39, false, ((mkRat (106737) 250000))⟩,
    ⟨35, true, ((mkRat (223329) 1000000))⟩,
    ⟨59, true, ((mkRat (77793) 500000))⟩,
    ⟨356, false, ((mkRat (163281) 500000))⟩,
    ⟨579, true, ((mkRat (10891) 100000))⟩,
    ⟨146, true, ((mkRat (3771) 31250))⟩,
    ⟨359, true, ((mkRat (2201) 12500))⟩,
    ⟨36, true, ((mkRat (44919) 125000))⟩,
    ⟨69, true, ((mkRat (194603) 1000000))⟩,
    ⟨368, false, ((mkRat (469783) 1000000))⟩,
    ⟨345, false, ((mkRat (67281) 100000))⟩,
    ⟨38, true, ((mkRat (770419) 1000000))⟩,
    ⟨89, true, ((mkRat (41967) 100000))⟩,
    ⟨134, true, ((mkRat (19167) 62500))⟩,
    ⟨357, true, ((mkRat (37799) 100000))⟩,
    ⟨35, true, ((mkRat (223739) 1000000))⟩,
    ⟨39, true, ((mkRat (112991) 500000))⟩,
    ⟨347, true, ((mkRat (190307) 500000))⟩,
    ⟨57, true, ((mkRat (171363) 1000000))⟩,
    ⟨467, true, ((mkRat (42419) 200000))⟩,
    ⟨456, true, ((mkRat (150123) 1000000))⟩,
    ⟨678, true, ((mkRat (7049) 40000))⟩,
    ⟨489, true, ((mkRat (48517) 200000))⟩,
    ⟨689, true, ((mkRat (33451) 250000))⟩,
    ⟨356, true, ((mkRat (98441) 500000))⟩,
    ⟨67, true, ((mkRat (203117) 1000000))⟩,
    ⟨479, true, ((mkRat (46197) 250000))⟩,
    ⟨37, true, ((mkRat (205991) 500000))⟩,
    ⟨46, true, ((mkRat (336123) 1000000))⟩,
    ⟨457, false, ((mkRat (16943) 25000))⟩,
    ⟨46, false, ((mkRat (526871) 1000000))⟩,
    ⟨47, true, ((mkRat (150267) 200000))⟩,
    ⟨89, true, ((mkRat (421407) 1000000))⟩,
    ⟨348, true, ((mkRat (85717) 200000))⟩,
    ⟨368, true, ((mkRat (79951) 250000))⟩,
    ⟨36, false, ((mkRat (52611) 100000))⟩,
    ⟨67, false, ((mkRat (84251) 250000))⟩,
    ⟨568, true, ((mkRat (100417) 1000000))⟩,
    ⟨39, false, ((mkRat (424507) 1000000))⟩,
    ⟨35, true, ((mkRat (112689) 500000))⟩,
    ⟨59, true, ((mkRat (3137) 20000))⟩,
    ⟨356, false, ((mkRat (323963) 1000000))⟩,
    ⟨579, true, ((mkRat (109201) 1000000))⟩,
    ⟨146, true, ((mkRat (120729) 1000000))⟩,
    ⟨359, true, ((mkRat (88181) 500000))⟩,
    ⟨36, true, ((mkRat (180843) 500000))⟩,
    ⟨69, true, ((mkRat (97727) 500000))⟩,
    ⟨368, false, ((mkRat (234749) 500000))⟩,
    ⟨345, false, ((mkRat (670761) 1000000))⟩,
    ⟨38, true, ((mkRat (77449) 100000))⟩,
    ⟨89, true, ((mkRat (211129) 500000))⟩,
    ⟨134, true, ((mkRat (306729) 1000000))⟩,
    ⟨357, true, ((mkRat (378563) 1000000))⟩,
    ⟨35, true, ((mkRat (22579) 100000))⟩,
    ⟨39, true, ((mkRat (226527) 1000000))⟩,
    ⟨347, true, ((mkRat (19127) 50000))⟩,
    ⟨57, true, ((mkRat (173491) 1000000))⟩,
    ⟨467, true, ((mkRat (214153) 1000000))⟩,
    ⟨456, true, ((mkRat (75927) 500000))⟩,
    ⟨678, true, ((mkRat (89143) 500000))⟩,
    ⟨489, true, ((mkRat (244547) 1000000))⟩,
    ⟨689, true, ((mkRat (67663) 500000))⟩,
    ⟨356, true, ((mkRat (197523) 1000000))⟩,
    ⟨67, true, ((mkRat (2043) 10000))⟩,
    ⟨479, true, ((mkRat (46403) 250000))⟩,
    ⟨37, true, ((mkRat (412527) 1000000))⟩,
    ⟨46, true, ((mkRat (168927) 500000))⟩,
    ⟨457, false, ((mkRat (84449) 125000))⟩,
    ⟨46, false, ((mkRat (52363) 100000))⟩,
    ⟨47, true, ((mkRat (756307) 1000000))⟩,
    ⟨89, true, ((mkRat (21189) 50000))⟩,
    ⟨348, true, ((mkRat (430547) 1000000))⟩,
    ⟨368, true, ((mkRat (160663) 500000))⟩,
    ⟨36, false, ((mkRat (131147) 250000))⟩,
    ⟨67, false, ((mkRat (335857) 1000000))⟩,
    ⟨568, true, ((mkRat (12571) 125000))⟩,
    ⟨39, false, ((mkRat (211067) 500000))⟩,
    ⟨35, true, ((mkRat (56797) 250000))⟩,
    ⟨59, true, ((mkRat (39493) 250000))⟩,
    ⟨356, false, ((mkRat (321731) 1000000))⟩,
    ⟨579, true, ((mkRat (13681) 125000))⟩,
    ⟨146, true, ((mkRat (120779) 1000000))⟩,
    ⟨359, true, ((mkRat (44149) 250000))⟩,
    ⟨36, true, ((mkRat (36387) 100000))⟩,
    ⟨69, true, ((mkRat (196327) 1000000))⟩,
    ⟨368, false, ((mkRat (469247) 1000000))⟩,
    ⟨345, false, ((mkRat (668951) 1000000))⟩,
    ⟨38, true, ((mkRat (194549) 250000))⟩,
    ⟨89, true, ((mkRat (424653) 1000000))⟩,
    ⟨134, true, ((mkRat (306779) 1000000))⟩,
    ⟨357, true, ((mkRat (94761) 250000))⟩,
    ⟨35, true, ((mkRat (28447) 125000))⟩,
    ⟨39, true, ((mkRat (227023) 1000000))⟩,
    ⟨347, true, ((mkRat (384143) 1000000))⟩,
    ⟨57, true, ((mkRat (3507) 20000))⟩,
    ⟨467, true, ((mkRat (6747) 31250))⟩,
    ⟨456, true, ((mkRat (153337) 1000000))⟩,
    ⟨489, true, ((mkRat (246449) 1000000))⟩,
    ⟨689, true, ((mkRat (136807) 1000000))⟩,
    ⟨356, true, ((mkRat (198101) 1000000))⟩,
    ⟨67, true, ((mkRat (102667) 500000))⟩,
    ⟨479, true, ((mkRat (186299) 1000000))⟩,
    ⟨37, true, ((mkRat (413023) 1000000))⟩,
    ⟨46, true, ((mkRat (339337) 1000000))⟩,
    ⟨457, false, ((mkRat (673733) 1000000))⟩,
    ⟨46, false, ((mkRat (104169) 200000))⟩,
    ⟨89, true, ((mkRat (213067) 500000))⟩,
    ⟨348, true, ((mkRat (432449) 1000000))⟩,
    ⟨368, true, ((mkRat (322807) 1000000))⟩,
    ⟨36, false, ((mkRat (523107) 1000000))⟩,
    ⟨67, false, ((mkRat (41843) 125000))⟩,
    ⟨568, true, ((mkRat (20143) 200000))⟩,
    ⟨39, false, ((mkRat (20989) 50000))⟩,
    ⟨35, true, ((mkRat (228793) 1000000))⟩,
    ⟨59, true, ((mkRat (158973) 1000000))⟩,
    ⟨356, false, ((mkRat (159847) 500000))⟩,
    ⟨579, true, ((mkRat (109659) 1000000))⟩,
    ⟨146, true, ((mkRat (60413) 500000))⟩,
    ⟨359, true, ((mkRat (35361) 200000))⟩,
    ⟨36, true, ((mkRat (365787) 1000000))⟩,
    ⟨69, true, ((mkRat (197101) 1000000))⟩,
    ⟨345, false, ((mkRat (333673) 500000))⟩,
    ⟨89, true, ((mkRat (106727) 250000))⟩,
    ⟨134, true, ((mkRat (153413) 500000))⟩,
    ⟨357, true, ((mkRat (47433) 125000))⟩,
    ⟨35, true, ((mkRat (45827) 200000))⟩,
    ⟨347, true, ((mkRat (385697) 1000000))⟩,
    ⟨57, true, ((mkRat (177043) 1000000))⟩,
    ⟨467, true, ((mkRat (217491) 1000000))⟩,
    ⟨456, true, ((mkRat (1547) 10000))⟩,
    ⟨678, true, ((mkRat (909) 5000))⟩,
    ⟨489, true, ((mkRat (248331) 1000000))⟩,
    ⟨67, true, ((mkRat (5157) 25000))⟩,
    ⟨46, true, ((mkRat (3407) 10000))⟩,
    ⟨47, true, ((mkRat (764471) 1000000))⟩,
    ⟨348, true, ((mkRat (434331) 1000000))⟩,
    ⟨578, true, ((mkRat (75103) 200000))⟩]
theorem bittt_node_rmmppmmmmpmppStage0Records_eq : bittt_node_rmmppmmmmpmppStage0Records = bittt_node_rmmppmmmmpmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmpmppStage0Area0_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area1_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area2_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area3_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area4_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area5_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area6_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area7_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area8_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area9_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area10_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area11_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area12_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area13_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area14_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area15_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area16_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area17_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area18_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area19_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area20_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area21_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area22_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area23_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area24_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area25_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area26_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area27_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area28_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area29_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area30_checked :
    bittt_node_rmmppmmmmpmppStage0.area.checkSlice .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records (360,2) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Area_checked :
    bittt_node_rmmppmmmmpmppStage0.area.check .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmpmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 2)] bittt_node_rmmppmmmmpmppStage0Records_eq (by decide +kernel) bittt_node_rmmppmmmmpmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmppStage0Area0_checked, bittt_node_rmmppmmmmpmppStage0Area1_checked, bittt_node_rmmppmmmmpmppStage0Area2_checked, bittt_node_rmmppmmmmpmppStage0Area3_checked, bittt_node_rmmppmmmmpmppStage0Area4_checked, bittt_node_rmmppmmmmpmppStage0Area5_checked, bittt_node_rmmppmmmmpmppStage0Area6_checked, bittt_node_rmmppmmmmpmppStage0Area7_checked, bittt_node_rmmppmmmmpmppStage0Area8_checked, bittt_node_rmmppmmmmpmppStage0Area9_checked, bittt_node_rmmppmmmmpmppStage0Area10_checked, bittt_node_rmmppmmmmpmppStage0Area11_checked, bittt_node_rmmppmmmmpmppStage0Area12_checked, bittt_node_rmmppmmmmpmppStage0Area13_checked, bittt_node_rmmppmmmmpmppStage0Area14_checked, bittt_node_rmmppmmmmpmppStage0Area15_checked, bittt_node_rmmppmmmmpmppStage0Area16_checked, bittt_node_rmmppmmmmpmppStage0Area17_checked, bittt_node_rmmppmmmmpmppStage0Area18_checked, bittt_node_rmmppmmmmpmppStage0Area19_checked, bittt_node_rmmppmmmmpmppStage0Area20_checked, bittt_node_rmmppmmmmpmppStage0Area21_checked, bittt_node_rmmppmmmmpmppStage0Area22_checked, bittt_node_rmmppmmmmpmppStage0Area23_checked, bittt_node_rmmppmmmmpmppStage0Area24_checked, bittt_node_rmmppmmmmpmppStage0Area25_checked, bittt_node_rmmppmmmmpmppStage0Area26_checked, bittt_node_rmmppmmmmpmppStage0Area27_checked, bittt_node_rmmppmmmmpmppStage0Area28_checked, bittt_node_rmmppmmmmpmppStage0Area29_checked, bittt_node_rmmppmmmmpmppStage0Area30_checked]

theorem bittt_node_rmmppmmmmpmppStage0Factors0_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Factors1_checked :
    (listSlice bittt_node_rmmppmmmmpmppStage0.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Factors_checked : bittt_node_rmmppmmmmpmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmpmppStage0Factors0_checked, bittt_node_rmmppmmmmpmppStage0Factors1_checked]

def bittt_node_rmmppmmmmpmppStage0CutData1 : List Cut := (bittt_node_rmmppmmmmpmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppmmmmpmppStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (3569) 4000)), ((mkRat (55639) 125000), (mkRat (3569) 4000)), ((mkRat (10423) 100000), (mkRat (26117) 125000)), ((mkRat (10423) 100000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (205597) 250000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]
theorem bittt_node_rmmppmmmmpmppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0CutData1 = some bittt_node_rmmppmmmmpmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppmmmmpmppStage0CutData2 : List Cut := (bittt_node_rmmppmmmmpmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppmmmmpmppStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (3569) 4000)), ((mkRat (55639) 125000), (mkRat (3569) 4000)), ((mkRat (10423) 100000), (mkRat (182837) 1000000)), ((mkRat (10423) 100000), (mkRat (394761) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (173343) 200000), 1), ((mkRat (79823) 100000), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (879629) 1000000)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]
theorem bittt_node_rmmppmmmmpmppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmppStage0CutBox1 bittt_node_rmmppmmmmpmppStage0CutData2 = some bittt_node_rmmppmmmmpmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppmmmmpmppStage0CutData3 : List Cut := (bittt_node_rmmppmmmmpmppStage0.coordinate.updates.drop 10).take 4
def bittt_node_rmmppmmmmpmppStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (891249) 1000000)), ((mkRat (55639) 125000), (mkRat (3569) 4000)), ((mkRat (10423) 100000), (mkRat (182837) 1000000)), ((mkRat (10423) 100000), (mkRat (394761) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (173343) 200000), 1), ((mkRat (79823) 100000), (mkRat (876837) 1000000)), ((mkRat (657883) 1000000), (mkRat (879629) 1000000)), ((mkRat (458391) 500000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))]
theorem bittt_node_rmmppmmmmpmppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmppStage0CutBox2 bittt_node_rmmppmmmmpmppStage0CutData3 = some bittt_node_rmmppmmmmpmppStage0CutBox3 := by
  decide +kernel

theorem bittt_node_rmmppmmmmpmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0.coordinate.updates = some bittt_node_rmmppmmmmpmppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppmmmmpmppStage0CutData1 ++ (bittt_node_rmmppmmmmpmppStage0CutData2 ++ (bittt_node_rmmppmmmmpmppStage0CutData3))
  have hUpdates : chunks = bittt_node_rmmppmmmmpmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppmmmmpmppStage0CutBox3 = bittt_node_rmmppmmmmpmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmppStage0Input updates = some bittt_node_rmmppmmmmpmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppmmmmpmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppmmmmpmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppmmmmpmppStage0Cut2_checked (bittt_node_rmmppmmmmpmppStage0Cut3_checked))))

theorem bittt_node_rmmppmmmmpmppStage0Coordinate_checked :
    bittt_node_rmmppmmmmpmppStage0.coordinate.check .bittt bittt_node_rmmppmmmmpmppStage0Input bittt_node_rmmppmmmmpmppStage0Facts6 bittt_node_rmmppmmmmpmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppmmmmpmppStage0Factors_checked bittt_node_rmmppmmmmpmppStage0Cuts_checked

theorem bittt_node_rmmppmmmmpmppStage0_checked : bittt_node_rmmppmmmmpmppStage0.check .bittt bittt_node_rmmppmmmmpmppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppmmmmpmppStage0Signs_checked bittt_node_rmmppmmmmpmppStage0Area_checked (bittt_node_rmmppmmmmpmppStage0Records_eq ▸ bittt_node_rmmppmmmmpmppStage0Coordinate_checked)

theorem bittt_node_rmmppmmmmpmppEnd_checked : bittt_node_rmmppmmmmpmppEnd.check .bittt [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmppmmmmpmppStage0_checked
  decide +kernel

def bittt_node_rmmppmmmmpmpp : Branch :=
  .coordinateEnd bittt_node_rmmppmmmmpmppEnd

theorem bittt_node_rmmppmmmmpmpp_checked : bittt_node_rmmppmmmmpmpp.check .bittt [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmmppmmmmpmppEnd.check .bittt [((mkRat (233599) 500000), (mkRat (3569) 4000)), ((mkRat (444669) 1000000), (mkRat (3569) 4000)), ((mkRat (104217) 1000000), (mkRat (26117) 125000)), ((mkRat (104217) 1000000), (mkRat (394939) 1000000)), ((mkRat (117997) 1000000), (mkRat (207037) 1000000)), ((mkRat (119931) 500000), (mkRat (485349) 1000000)), ((mkRat (382181) 1000000), (mkRat (149253) 250000)), ((mkRat (21343) 50000), (mkRat (162233) 250000)), ((mkRat (812991) 1000000), 1), ((mkRat (17367) 31250), (mkRat (876837) 1000000)), ((mkRat (117229) 200000), (mkRat (54979) 62500)), ((mkRat (909569) 1000000), 1), ((mkRat (729851) 1000000), (mkRat (26999) 31250)), ((mkRat (86003) 250000), (mkRat (37627) 62500))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmmppmmmmpmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
