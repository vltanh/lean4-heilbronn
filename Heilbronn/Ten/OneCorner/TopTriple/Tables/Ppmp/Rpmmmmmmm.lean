module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmmmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (779778553) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-228909601669) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-17623094037) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-4465426211) 15625000000)),
    .box (0, 6, 8) true ((mkRat (51759077219) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-74387629351) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-206132164963) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-881868803) 15625000000)),
    .box (1, 6, 7) true ((mkRat (463291349) 12500000000)),
    .box (1, 6, 8) true ((mkRat (-126679414883) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (17156249) 1953125000)),
    .box (2, 4, 9) false ((mkRat (-5623965059) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-10134141037) 250000000000)),
    .box (3, 6, 8) false ((mkRat (147426587) 100000000000)),
    .box (3, 6, 9) false ((mkRat (172889121) 1953125000)),
    .box (4, 6, 7) true ((mkRat (-12239519319) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (38891437) 488281250)),
    .box (6, 7, 9) true ((mkRat (-61238817) 31250000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
    ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (458919) 1000000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (390389084649) 1000000000000))),
    (.floor (0, 2, 9) true, ((mkRat (290836703817) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (29669907431) 31250000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (228909601669) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (22609164909) 31250000000))),
    (.floor (0, 4, 8) false, ((mkRat (193377) 500000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (4, 6, 8) true, ((mkRat (11788633989) 100000000000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (96258265749) 500000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (256984085861) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (846353) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233385638761) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953550533519) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (362867189717) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (77750879219) 125000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (262349939243) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (94641510691) 125000000000))),
    (.cap (2, 4, 9) false .box, ((mkRat (38980412439) 62500000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (473477160271) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (158224652169) 250000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (195250217493) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [35, 25, 9], ⟨areaIndex (0, 8, 9), false, ((mkRat (95681) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [39, 20, 25], ⟨areaIndex (2, 3, 9), false, ((mkRat (3387) 10000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [40, 14, 16], ⟨areaIndex (4, 6, 7), false, ((mkRat (571133) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [14, 17, 26], ⟨areaIndex (2, 4, 8), true, ((mkRat (151943) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 9), [42, 20, 31], ⟨areaIndex (2, 7, 9), false, ((mkRat (143739) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [44, 28, 31], ⟨areaIndex (4, 8, 9), false, ((mkRat (204501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [14, 4, 18, 1, 41], ⟨areaIndex (0, 2, 6), true, ((mkRat (55899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [21, 7, 23, 5, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (35593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [52, 11, 27, 5, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (349977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [23, 10, 27, 7, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (199971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [27, 12, 10, 29, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (313891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [27, 12, 10, 29, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (398859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [28, 56, 10, 31, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (133647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 6, 8, 9⟩), [28, 29, 55, 31, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (353) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [20, 8, 25, 3, 39], ⟨areaIndex (0, 8, 9), true, ((mkRat (192201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [27, 59, 11, 31, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (2469) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [27, 59, 11, 31, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (438101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [48, 25, 20, 53, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (148677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [20, 9, 25, 4, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (41113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [49, 50, 20, 28, 31], ⟨areaIndex (2, 4, 9), false, ((mkRat (269573) 500000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [31, 5, 60, 7, 28, 8, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (95919) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [14, 61, 17, 10, 48, 12, 33], ⟨areaIndex (4, 6, 8), true, ((mkRat (265171) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [54, 63, 28, 8, 24, 11, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (3049) 15625))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [12, 48, 29, 1, 61, 14, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (260249) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 9), [12, 15, 58, 1, 57, 14, 40], ⟨areaIndex (0, 6, 9), true, ((mkRat (152687) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [5, 19, 53, 2, 11, 13, 35], ⟨areaIndex (2, 4, 7), true, ((mkRat (426873) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [6, 19, 12, 62, 7, 17, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (93989) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [62, 28, 25, 70, 20, 54, 44], ⟨areaIndex (2, 3, 9), true, ((mkRat (220103) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 6 8 9), [22, 28, 30, 54, 25, 55, 44], ⟨areaIndex (3, 6, 9), true, ((mkRat (23603) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [5, 29, 53, 12, 11, 71, 35], ⟨areaIndex (4, 6, 7), true, ((mkRat (357553) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [5, 30, 53, 69, 11, 73, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (230051) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 11, 24, 8, 28, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (149161) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [0, 60, 5, 20, 1, 25, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (229029) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 6 7), [6, 31, 12, 25, 7, 30, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (3531) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [78, 6, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (18687) 62500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [76, 77, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (620351) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [72, 20, 25], ⟨areaIndex (2, 3, 8), true, ((mkRat (406103) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [14, 17, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (451171) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [64, 49, 28], ⟨areaIndex (2, 4, 7), false, ((mkRat (91703) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [64, 20, 50], ⟨areaIndex (2, 4, 8), false, ((mkRat (650647) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [67, 25, 60], ⟨areaIndex (3, 4, 8), true, ((mkRat (205793) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [25, 73, 30], ⟨areaIndex (3, 6, 8), true, ((mkRat (46853) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 60, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (6189) 20000))⟩⟩,
    ⟨.relation (.affine (6, 7, 8, 9)), [31, 58, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (409) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 8, true⟩, [33, 16, 12, 51, 11, 82, 87], ⟨areaIndex (4, 6, 8), true, ((mkRat (349081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 3, 7, false⟩, [35, 86, 68, 6, 79, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (4041) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [37, 31, 77, 76, 0, 13, 81], ⟨areaIndex (2, 3, 9), true, ((mkRat (27713) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [39, 25, 20, 91, 0, 35], ⟨areaIndex (0, 3, 9), false, ((mkRat (586129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 2, 4, false⟩, [39, 25, 20, 91, 38, 84], ⟨areaIndex (2, 4, 9), false, ((mkRat (66281) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [39, 25, 20, 91, 82, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (76459) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 7, 8, true⟩, [84, 89, 17, 14, 42, 44], ⟨areaIndex (6, 7, 8), false, ((mkRat (393941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [93, 75, 18, 14, 32, 5, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (125651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 7, false⟩, [93, 75, 18, 14, 83, 28], ⟨areaIndex (4, 6, 7), false, ((mkRat (459973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 7, false⟩, [44, 31, 94, 28, 10, 80], ⟨areaIndex (0, 7, 9), true, ((mkRat (80011) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 6, 7, false⟩, [44, 31, 94, 28, 74, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (163077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 7, true⟩, [95, 31, 30, 99, 12, 37], ⟨areaIndex (0, 7, 9), false, ((mkRat (361123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 4, 8, true⟩, [95, 31, 30, 99, 89, 87], ⟨areaIndex (4, 8, 9), true, ((mkRat (155463) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (29669907431) 31250000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (3190730847) 3906250000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (4465426211) 15625000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (119929334199) 250000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (8894412131) 6250000000)⟩, [5, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (6807) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [90, 96, 12], ⟨areaIndex (0, 3, 7), true, ((mkRat (347963) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 101, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (341463) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [31, 99, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (349077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [5, 98, 103, 102, 92], ⟨areaIndex (0, 4, 7), true, ((mkRat (420853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [104, 12, 106, 105, 97], ⟨areaIndex (0, 7, 8), true, ((mkRat (88477) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [28, 107, 106, 31, 100], ⟨areaIndex (4, 7, 8), true, ((mkRat (49881) 125000))⟩⟩]⟩, .interval 108 44⟩

def ppmp_node_rpmmmmmmmEndInput : Box := [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]

def ppmp_node_rpmmmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))))

def ppmp_node_rpmmmmmmmEndSignData1 : List SignStep := (ppmp_node_rpmmmmmmmEnd.signs.drop 0).take 8
def ppmp_node_rpmmmmmmmEndFacts1 : List SFact := ppmp_node_rpmmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmmmEndFacts0
theorem ppmp_node_rpmmmmmmmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts0 ppmp_node_rpmmmmmmmEndSignData1 = some ppmp_node_rpmmmmmmmEndFacts1 := by
  decide +kernel

def ppmp_node_rpmmmmmmmEndSignData2 : List SignStep := (ppmp_node_rpmmmmmmmEnd.signs.drop 8).take 8
def ppmp_node_rpmmmmmmmEndFacts2 : List SFact := ppmp_node_rpmmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmmmEndFacts1
theorem ppmp_node_rpmmmmmmmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts1 ppmp_node_rpmmmmmmmEndSignData2 = some ppmp_node_rpmmmmmmmEndFacts2 := by
  decide +kernel

def ppmp_node_rpmmmmmmmEndSignData3 : List SignStep := (ppmp_node_rpmmmmmmmEnd.signs.drop 16).take 6
def ppmp_node_rpmmmmmmmEndFacts3 : List SFact := ppmp_node_rpmmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmmmEndFacts2
theorem ppmp_node_rpmmmmmmmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts2 ppmp_node_rpmmmmmmmEndSignData3 = some ppmp_node_rpmmmmmmmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts0 ppmp_node_rpmmmmmmmEnd.signs = some ppmp_node_rpmmmmmmmEndFacts3 := by
  let chunks := ppmp_node_rpmmmmmmmEndSignData1 ++ (ppmp_node_rpmmmmmmmEndSignData2 ++ (ppmp_node_rpmmmmmmmEndSignData3))
  have hSteps : chunks = ppmp_node_rpmmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts0 steps = some ppmp_node_rpmmmmmmmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rpmmmmmmmEndSigns1_checked (replaySigns_compose ppmp_node_rpmmmmmmmEndSigns2_checked (ppmp_node_rpmmmmmmmEndSigns3_checked)))

theorem ppmp_node_rpmmmmmmmEndSeeds0_checked :
    (listSlice ppmp_node_rpmmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndSeeds1_checked :
    (listSlice ppmp_node_rpmmmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndSeeds2_checked :
    (listSlice ppmp_node_rpmmmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndSeeds3_checked :
    (listSlice ppmp_node_rpmmmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndSeeds4_checked :
    (listSlice ppmp_node_rpmmmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndSeeds5_checked :
    (listSlice ppmp_node_rpmmmmmmmEnd.area.seeds (40,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndSeeds_checked : ppmp_node_rpmmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmmmmEndSeeds0_checked, ppmp_node_rpmmmmmmmEndSeeds1_checked, ppmp_node_rpmmmmmmmEndSeeds2_checked, ppmp_node_rpmmmmmmmEndSeeds3_checked, ppmp_node_rpmmmmmmmEndSeeds4_checked, ppmp_node_rpmmmmmmmEndSeeds5_checked]

def ppmp_node_rpmmmmmmmEndRecords : Array Endpoint := #[⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (458919) 1000000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (390389084649) 1000000000000))⟩,
    ⟨29, true, ((mkRat (290836703817) 1000000000000))⟩,
    ⟨34, true, ((mkRat (29669907431) 31250000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (228909601669) 500000000000))⟩,
    ⟨47, true, ((mkRat (22609164909) 31250000000))⟩,
    ⟨48, true, ((mkRat (193377) 500000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (11788633989) 100000000000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (96258265749) 500000000000))⟩,
    ⟨27, false, ((mkRat (256984085861) 500000000000))⟩,
    ⟨28, false, ((mkRat (846353) 1000000))⟩,
    ⟨38, false, ((mkRat (233385638761) 250000000000))⟩,
    ⟨47, false, ((mkRat (953550533519) 1000000000000))⟩,
    ⟨78, false, ((mkRat (362867189717) 500000000000))⟩,
    ⟨234, false, ((mkRat (77750879219) 125000000000))⟩,
    ⟨238, false, ((mkRat (262349939243) 500000000000))⟩,
    ⟨247, false, ((mkRat (94641510691) 125000000000))⟩,
    ⟨249, false, ((mkRat (38980412439) 62500000000))⟩,
    ⟨278, false, ((mkRat (473477160271) 1000000000000))⟩,
    ⟨348, false, ((mkRat (158224652169) 250000000000))⟩,
    ⟨478, false, ((mkRat (195250217493) 500000000000))⟩,
    ⟨89, false, ((mkRat (95681) 250000))⟩,
    ⟨239, false, ((mkRat (3387) 10000))⟩,
    ⟨467, false, ((mkRat (571133) 1000000))⟩,
    ⟨248, true, ((mkRat (151943) 500000))⟩,
    ⟨279, false, ((mkRat (143739) 500000))⟩,
    ⟨489, false, ((mkRat (204501) 1000000))⟩,
    ⟨26, true, ((mkRat (55899) 500000))⟩,
    ⟨347, true, ((mkRat (35593) 200000))⟩,
    ⟨348, true, ((mkRat (349977) 1000000))⟩,
    ⟨347, true, ((mkRat (199971) 1000000))⟩,
    ⟨467, true, ((mkRat (313891) 1000000))⟩,
    ⟨78, true, ((mkRat (398859) 1000000))⟩,
    ⟨79, true, ((mkRat (133647) 500000))⟩,
    ⟨679, true, ((mkRat (353) 2500))⟩,
    ⟨89, true, ((mkRat (192201) 1000000))⟩,
    ⟨489, true, ((mkRat (2469) 20000))⟩,
    ⟨78, true, ((mkRat (438101) 1000000))⟩,
    ⟨238, true, ((mkRat (148677) 500000))⟩,
    ⟨89, true, ((mkRat (41113) 200000))⟩,
    ⟨249, false, ((mkRat (269573) 500000))⟩,
    ⟨39, true, ((mkRat (95919) 200000))⟩,
    ⟨468, true, ((mkRat (265171) 1000000))⟩,
    ⟨349, true, ((mkRat (3049) 15625))⟩,
    ⟨68, true, ((mkRat (260249) 1000000))⟩,
    ⟨69, true, ((mkRat (152687) 1000000))⟩,
    ⟨247, true, ((mkRat (426873) 1000000))⟩,
    ⟨367, true, ((mkRat (93989) 1000000))⟩,
    ⟨239, true, ((mkRat (220103) 1000000))⟩,
    ⟨369, true, ((mkRat (23603) 125000))⟩,
    ⟨467, true, ((mkRat (357553) 1000000))⟩,
    ⟨469, true, ((mkRat (230051) 1000000))⟩,
    ⟨79, true, ((mkRat (149161) 500000))⟩,
    ⟨89, true, ((mkRat (229029) 1000000))⟩,
    ⟨367, true, ((mkRat (3531) 31250))⟩,
    ⟨37, true, ((mkRat (18687) 62500))⟩,
    ⟨78, true, ((mkRat (620351) 1000000))⟩,
    ⟨238, true, ((mkRat (406103) 1000000))⟩,
    ⟨248, true, ((mkRat (451171) 1000000))⟩,
    ⟨247, false, ((mkRat (91703) 125000))⟩,
    ⟨248, false, ((mkRat (650647) 1000000))⟩,
    ⟨348, true, ((mkRat (205793) 500000))⟩,
    ⟨368, true, ((mkRat (46853) 125000))⟩,
    ⟨478, true, ((mkRat (6189) 20000))⟩,
    ⟨678, true, ((mkRat (409) 1250))⟩,
    ⟨468, true, ((mkRat (349081) 1000000))⟩,
    ⟨367, true, ((mkRat (4041) 31250))⟩,
    ⟨239, true, ((mkRat (27713) 125000))⟩,
    ⟨39, false, ((mkRat (586129) 1000000))⟩,
    ⟨249, false, ((mkRat (66281) 125000))⟩,
    ⟨489, true, ((mkRat (76459) 500000))⟩,
    ⟨678, false, ((mkRat (393941) 1000000))⟩,
    ⟨36, true, ((mkRat (125651) 1000000))⟩,
    ⟨467, false, ((mkRat (459973) 1000000))⟩,
    ⟨79, true, ((mkRat (80011) 250000))⟩,
    ⟨679, true, ((mkRat (163077) 1000000))⟩,
    ⟨79, false, ((mkRat (361123) 1000000))⟩,
    ⟨489, true, ((mkRat (155463) 1000000))⟩,
    ⟨49, true, ((mkRat (6807) 12500))⟩,
    ⟨37, true, ((mkRat (347963) 1000000))⟩,
    ⟨478, true, ((mkRat (341463) 1000000))⟩,
    ⟨678, true, ((mkRat (349077) 1000000))⟩,
    ⟨47, true, ((mkRat (420853) 500000))⟩,
    ⟨78, true, ((mkRat (88477) 125000))⟩,
    ⟨478, true, ((mkRat (49881) 125000))⟩]
theorem ppmp_node_rpmmmmmmmEndRecords_eq : ppmp_node_rpmmmmmmmEndRecords = ppmp_node_rpmmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmmmmmmEndArea0_checked :
    ppmp_node_rpmmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 ppmp_node_rpmmmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndArea1_checked :
    ppmp_node_rpmmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 ppmp_node_rpmmmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndArea2_checked :
    ppmp_node_rpmmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 ppmp_node_rpmmmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndArea3_checked :
    ppmp_node_rpmmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 ppmp_node_rpmmmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndArea4_checked :
    ppmp_node_rpmmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 ppmp_node_rpmmmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndArea5_checked :
    ppmp_node_rpmmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 ppmp_node_rpmmmmmmmEndRecords (60,4) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmmEndArea_checked :
    ppmp_node_rpmmmmmmmEnd.area.check .ppmp ppmp_node_rpmmmmmmmEndInput ppmp_node_rpmmmmmmmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 4)] ppmp_node_rpmmmmmmmEndRecords_eq (by decide +kernel) ppmp_node_rpmmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmmmmEndArea0_checked, ppmp_node_rpmmmmmmmEndArea1_checked, ppmp_node_rpmmmmmmmEndArea2_checked, ppmp_node_rpmmmmmmmEndArea3_checked, ppmp_node_rpmmmmmmmEndArea4_checked, ppmp_node_rpmmmmmmmEndArea5_checked]

theorem ppmp_node_rpmmmmmmmEnd_checked : ppmp_node_rpmmmmmmmEnd.check .ppmp ppmp_node_rpmmmmmmmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmmmmmmmEndSigns_checked ppmp_node_rpmmmmmmmEndArea_checked
  rw [← ppmp_node_rpmmmmmmmEndRecords_eq]
  decide +kernel

def ppmp_node_rpmmmmmmm : Branch :=
  .area ppmp_node_rpmmmmmmmEnd

theorem ppmp_node_rpmmmmmmm_checked : ppmp_node_rpmmmmmmm.check .ppmp [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rpmmmmmmmEnd.check .ppmp ppmp_node_rpmmmmmmmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rpmmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
