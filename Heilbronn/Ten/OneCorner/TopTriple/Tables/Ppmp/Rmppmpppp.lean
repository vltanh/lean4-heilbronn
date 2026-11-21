module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmpppp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-13330778583) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-23028064821) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-3237391373) 20000000000)),
    .box (0, 4, 9) false ((mkRat (-26617779221) 100000000000)),
    .box (0, 7, 9) true ((mkRat (-170871503631) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-208726634067) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-65283742909) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (7104786681) 250000000000)),
    .box (1, 7, 9) true ((mkRat (3845170673) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-19041571557) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (26162062407) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-45345348039) 500000000000)),
    .box (3, 6, 8) false ((mkRat (10751982067) 200000000000)),
    .box (6, 7, 9) true ((mkRat (92327044131) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 7), true)⟩ true ((mkRat (597156316357) 1000000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (429841) 1000000))),
    (.floor (0, 1, 7) false, ((mkRat (395188508103) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (245446518297) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 6) true, ((mkRat (14621016879) 125000000000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (47603717517) 50000000000))),
    (.floor (0, 3, 7) true, ((mkRat (86681) 500000))),
    (.floor (0, 3, 9) true, ((mkRat (23028064821) 50000000000))),
    (.floor (0, 4, 7) false, ((mkRat (16069263563) 20000000000))),
    (.floor (0, 4, 8) false, ((mkRat (354787) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (178494909603) 1000000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (183644108353) 500000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (66735213651) 250000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 9) true, ((mkRat (129990764397) 1000000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (87360370901) 250000000000))),
    (.floor (2, 4, 8) false, ((mkRat (307654190333) 1000000000000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (88754433301) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (800881) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (800881) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233439935983) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239151511393) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (673960341769) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (193611500233) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (549574029509) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (420091) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (813370435357) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (597156316357) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (6287269681) 15625000000)))], #[⟨.relation (.fan (0, 2, 4) 6), [43, 29, 4], ⟨areaIndex (0, 4, 6), false, ((mkRat (590913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [44, 33, 14], ⟨areaIndex (0, 2, 9), false, ((mkRat (614881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [45, 36, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (9347) 12500))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [48, 14, 41], ⟨areaIndex (0, 7, 9), false, ((mkRat (588447) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [49, 29, 16], ⟨areaIndex (1, 4, 6), false, ((mkRat (14543) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [51, 19, 25], ⟨areaIndex (3, 6, 8), false, ((mkRat (441371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 6, 42, 47, 45], ⟨areaIndex (0, 2, 4), true, ((mkRat (579491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 8⟩), [60, 12, 4, 10, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (253691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 7, 61, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (69267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [6, 12, 62, 10, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (84277) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [45, 54, 62, 10, 6], ⟨areaIndex (0, 6, 8), false, ((mkRat (263961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 7, 10, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (755009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [6, 14, 8, 10, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (33727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [54, 57, 66, 11, 9], ⟨areaIndex (0, 6, 9), false, ((mkRat (401547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [19, 1, 24, 0, 50], ⟨areaIndex (0, 1, 6), true, ((mkRat (36529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 8⟩), [15, 25, 18, 19, 51], ⟨areaIndex (1, 2, 6), true, ((mkRat (70289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [26, 69, 29, 15, 49], ⟨areaIndex (2, 3, 6), true, ((mkRat (98487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [30, 69, 29, 17, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (75769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [31, 69, 29, 18, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (24517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 21, 34, 15, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (193153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [26, 63, 29, 6, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (111459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [30, 63, 29, 9, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (240387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 9, 38, 7, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (158939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [38, 11, 75, 13, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (2519) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [39, 13, 9, 41, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (21631) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [53, 57, 39, 13, 9], ⟨areaIndex (7, 8, 9), false, ((mkRat (214373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 6, 8, 9⟩), [39, 77, 75, 41, 53], ⟨areaIndex (6, 7, 9), true, ((mkRat (51067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [33, 2, 18, 14, 44], ⟨areaIndex (1, 8, 9), true, ((mkRat (10909) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [73, 13, 34, 5, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (106339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 7⟩), [82, 12, 72, 13, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (4881) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [72, 14, 5, 40, 64], ⟨areaIndex (2, 8, 9), true, ((mkRat (19601) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [44, 79, 82, 14, 13], ⟨areaIndex (2, 8, 9), false, ((mkRat (27361) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [45, 79, 34, 14, 13], ⟨areaIndex (3, 8, 9), false, ((mkRat (68993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [37, 14, 10, 40, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (111649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [13, 40, 14, 83, 79], ⟨areaIndex (0, 6, 8), true, ((mkRat (406947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [13, 40, 14, 83, 64], ⟨areaIndex (7, 8, 9), true, ((mkRat (165249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [82, 23, 38, 18, 52], ⟨areaIndex (2, 4, 8), true, ((mkRat (44671) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [72, 81, 18, 40, 85], ⟨areaIndex (1, 6, 8), true, ((mkRat (392613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 6, 7, 8⟩), [78, 40, 14, 80, 79], ⟨areaIndex (0, 6, 9), true, ((mkRat (48613) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 7, 8⟩), [28, 89, 84, 35, 86], ⟨areaIndex (2, 7, 9), true, ((mkRat (130679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 6, 7, 8⟩), [93, 40, 32, 89, 85], ⟨areaIndex (6, 7, 9), true, ((mkRat (31433) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [82, 8, 89, 3, 84, 7, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (150471) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [89, 6, 87, 7, 39, 65, 56], ⟨areaIndex (4, 7, 8), true, ((mkRat (330187) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [89, 6, 87, 7, 39, 65, 53], ⟨areaIndex (0, 3, 9), true, ((mkRat (613593) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [15, 88, 70, 2, 19, 5, 45], ⟨areaIndex (1, 2, 6), true, ((mkRat (172799) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [58, 44, 29, 2, 98, 10, 88], ⟨areaIndex (1, 2, 4), false, ((mkRat (254391) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [58, 45, 74, 2, 19, 10, 88], ⟨areaIndex (1, 3, 4), false, ((mkRat (61871) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [26, 88, 29, 65, 70, 10, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (266941) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [26, 13, 76, 5, 27, 10, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (351863) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 7), [29, 13, 71, 10, 102, 88, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (326509) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 7 9), [102, 14, 39, 5, 95, 10, 48], ⟨areaIndex (2, 4, 9), true, ((mkRat (97263) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [103, 14, 94, 10, 39, 88, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (145677) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 6 8), [59, 55, 70, 14, 73, 92, 97], ⟨areaIndex (2, 6, 8), false, ((mkRat (366159) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 9), [29, 22, 105, 15, 104, 19, 100], ⟨areaIndex (2, 6, 9), true, ((mkRat (28301) 250000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 8 9), [40, 15, 84, 19, 107, 21, 106], ⟨areaIndex (1, 3, 9), true, ((mkRat (74931) 250000))⟩⟩,
    ⟨.relation (.six 1 3 2 7 8 9), [82, 108, 89, 15, 84, 20, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (84211) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [102, 81, 39, 18, 109, 23, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (198591) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 0 6 7 8), [11, 73, 83, 3, 88, 27, 48], ⟨areaIndex (2, 3, 6), true, ((mkRat (10137) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 29, 19, 60, 68, 26, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (140161) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [112, 90, 88, 26, 65, 29, 59], ⟨areaIndex (0, 2, 4), true, ((mkRat (632177) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [88, 110, 40, 113, 14, 29, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (73843) 200000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 7), [19, 102, 24, 26, 20, 29, 99], ⟨areaIndex (3, 6, 7), true, ((mkRat (164109) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [19, 114, 91, 26, 21, 29, 59], ⟨areaIndex (1, 2, 4), true, ((mkRat (230739) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 4 7 9), [9, 84, 39, 5, 66, 82, 57], ⟨areaIndex (2, 4, 8), true, ((mkRat (52663) 125000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 7 8), [96, 111, 82, 101, 117, 115, 59], ⟨areaIndex (2, 4, 7), true, ((mkRat (361109) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 2 8 9), [55, 53, 5, 39, 14, 118, 9], ⟨areaIndex (2, 8, 9), false, ((mkRat (92907) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 6), [58, 119, 29, 81, 98, 87, 40], ⟨areaIndex (1, 2, 4), false, ((mkRat (102471) 250000))⟩⟩]⟩, .interval 116 120⟩

def ppmp_node_rmppmppppEndInput : Box := [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))]

def ppmp_node_rmppmppppEndFacts0 : List SFact := (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppmppppEndSignData1 : List SignStep := (ppmp_node_rmppmppppEnd.signs.drop 0).take 8
def ppmp_node_rmppmppppEndFacts1 : List SFact := ppmp_node_rmppmppppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmppppEndFacts0
theorem ppmp_node_rmppmppppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts0 ppmp_node_rmppmppppEndSignData1 = some ppmp_node_rmppmppppEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmppppEndSignData2 : List SignStep := (ppmp_node_rmppmppppEnd.signs.drop 8).take 8
def ppmp_node_rmppmppppEndFacts2 : List SFact := ppmp_node_rmppmppppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmppppEndFacts1
theorem ppmp_node_rmppmppppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts1 ppmp_node_rmppmppppEndSignData2 = some ppmp_node_rmppmppppEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmppppEndSignData3 : List SignStep := (ppmp_node_rmppmppppEnd.signs.drop 16).take 6
def ppmp_node_rmppmppppEndFacts3 : List SFact := ppmp_node_rmppmppppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmppppEndFacts2
theorem ppmp_node_rmppmppppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts2 ppmp_node_rmppmppppEndSignData3 = some ppmp_node_rmppmppppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts0 ppmp_node_rmppmppppEnd.signs = some ppmp_node_rmppmppppEndFacts3 := by
  let chunks := ppmp_node_rmppmppppEndSignData1 ++ (ppmp_node_rmppmppppEndSignData2 ++ (ppmp_node_rmppmppppEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts0 steps = some ppmp_node_rmppmppppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmppppEndSigns1_checked (replaySigns_compose ppmp_node_rmppmppppEndSigns2_checked (ppmp_node_rmppmppppEndSigns3_checked)))

theorem ppmp_node_rmppmppppEndSeeds0_checked :
    (listSlice ppmp_node_rmppmppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSeeds1_checked :
    (listSlice ppmp_node_rmppmppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSeeds2_checked :
    (listSlice ppmp_node_rmppmppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSeeds3_checked :
    (listSlice ppmp_node_rmppmppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSeeds4_checked :
    (listSlice ppmp_node_rmppmppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSeeds5_checked :
    (listSlice ppmp_node_rmppmppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSeeds6_checked :
    (listSlice ppmp_node_rmppmppppEnd.area.seeds (48,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndSeeds_checked : ppmp_node_rmppmppppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmppppEndSeeds0_checked, ppmp_node_rmppmppppEndSeeds1_checked, ppmp_node_rmppmppppEndSeeds2_checked, ppmp_node_rmppmppppEndSeeds3_checked, ppmp_node_rmppmppppEndSeeds4_checked, ppmp_node_rmppmppppEndSeeds5_checked, ppmp_node_rmppmppppEndSeeds6_checked]

def ppmp_node_rmppmppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (429841) 1000000))⟩,
    ⟨17, true, ((mkRat (395188508103) 1000000000000))⟩,
    ⟨18, true, ((mkRat (245446518297) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (14621016879) 125000000000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (47603717517) 50000000000))⟩,
    ⟨37, true, ((mkRat (86681) 500000))⟩,
    ⟨39, true, ((mkRat (23028064821) 50000000000))⟩,
    ⟨47, true, ((mkRat (16069263563) 20000000000))⟩,
    ⟨48, true, ((mkRat (354787) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (178494909603) 1000000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (183644108353) 500000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (66735213651) 250000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (129990764397) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (87360370901) 250000000000))⟩,
    ⟨248, true, ((mkRat (307654190333) 1000000000000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (88754433301) 500000000000))⟩,
    ⟨24, false, ((mkRat (800881) 1000000))⟩,
    ⟨28, false, ((mkRat (800881) 1000000))⟩,
    ⟨38, false, ((mkRat (233439935983) 250000000000))⟩,
    ⟨47, false, ((mkRat (239151511393) 250000000000))⟩,
    ⟨48, false, ((mkRat (673960341769) 1000000000000))⟩,
    ⟨78, false, ((mkRat (193611500233) 250000000000))⟩,
    ⟨124, false, ((mkRat (549574029509) 1000000000000))⟩,
    ⟨137, false, ((mkRat (420091) 1000000))⟩,
    ⟨138, false, ((mkRat (813370435357) 1000000000000))⟩,
    ⟨178, false, ((mkRat (597156316357) 1000000000000))⟩,
    ⟨478, false, ((mkRat (6287269681) 15625000000))⟩,
    ⟨46, false, ((mkRat (590913) 1000000))⟩,
    ⟨29, false, ((mkRat (614881) 1000000))⟩,
    ⟨39, false, ((mkRat (9347) 12500))⟩,
    ⟨79, false, ((mkRat (588447) 1000000))⟩,
    ⟨146, false, ((mkRat (14543) 40000))⟩,
    ⟨368, false, ((mkRat (441371) 1000000))⟩,
    ⟨24, true, ((mkRat (579491) 1000000))⟩,
    ⟨46, true, ((mkRat (253691) 1000000))⟩,
    ⟨36, true, ((mkRat (69267) 500000))⟩,
    ⟨46, true, ((mkRat (84277) 250000))⟩,
    ⟨68, false, ((mkRat (263961) 500000))⟩,
    ⟨38, true, ((mkRat (755009) 1000000))⟩,
    ⟨49, true, ((mkRat (33727) 125000))⟩,
    ⟨69, false, ((mkRat (401547) 1000000))⟩,
    ⟨16, true, ((mkRat (36529) 200000))⟩,
    ⟨126, true, ((mkRat (70289) 500000))⟩,
    ⟨236, true, ((mkRat (98487) 1000000))⟩,
    ⟨267, true, ((mkRat (75769) 500000))⟩,
    ⟨268, true, ((mkRat (24517) 125000))⟩,
    ⟨238, true, ((mkRat (193153) 1000000))⟩,
    ⟨346, true, ((mkRat (111459) 500000))⟩,
    ⟨467, true, ((mkRat (240387) 1000000))⟩,
    ⟨347, true, ((mkRat (158939) 1000000))⟩,
    ⟨678, true, ((mkRat (2519) 12500))⟩,
    ⟨79, true, ((mkRat (21631) 62500))⟩,
    ⟨789, false, ((mkRat (214373) 1000000))⟩,
    ⟨679, true, ((mkRat (51067) 500000))⟩,
    ⟨189, true, ((mkRat (10909) 100000))⟩,
    ⟨278, true, ((mkRat (106339) 500000))⟩,
    ⟨678, true, ((mkRat (4881) 20000))⟩,
    ⟨289, true, ((mkRat (19601) 125000))⟩,
    ⟨289, false, ((mkRat (27361) 125000))⟩,
    ⟨389, false, ((mkRat (68993) 250000))⟩,
    ⟨489, true, ((mkRat (111649) 1000000))⟩,
    ⟨68, true, ((mkRat (406947) 1000000))⟩,
    ⟨789, true, ((mkRat (165249) 1000000))⟩,
    ⟨248, true, ((mkRat (44671) 125000))⟩,
    ⟨168, true, ((mkRat (392613) 1000000))⟩,
    ⟨69, true, ((mkRat (48613) 250000))⟩,
    ⟨279, true, ((mkRat (130679) 1000000))⟩,
    ⟨679, true, ((mkRat (31433) 250000))⟩,
    ⟨279, true, ((mkRat (150471) 1000000))⟩,
    ⟨478, true, ((mkRat (330187) 1000000))⟩,
    ⟨39, true, ((mkRat (613593) 1000000))⟩,
    ⟨126, true, ((mkRat (172799) 1000000))⟩,
    ⟨124, false, ((mkRat (254391) 500000))⟩,
    ⟨134, false, ((mkRat (61871) 100000))⟩,
    ⟨346, true, ((mkRat (266941) 1000000))⟩,
    ⟨247, true, ((mkRat (351863) 1000000))⟩,
    ⟨467, true, ((mkRat (326509) 1000000))⟩,
    ⟨249, true, ((mkRat (97263) 500000))⟩,
    ⟨469, true, ((mkRat (145677) 1000000))⟩,
    ⟨268, false, ((mkRat (366159) 1000000))⟩,
    ⟨269, true, ((mkRat (28301) 250000))⟩,
    ⟨139, true, ((mkRat (74931) 250000))⟩,
    ⟨279, true, ((mkRat (84211) 500000))⟩,
    ⟨249, true, ((mkRat (198591) 1000000))⟩,
    ⟨236, true, ((mkRat (10137) 100000))⟩,
    ⟨36, true, ((mkRat (140161) 500000))⟩,
    ⟨24, true, ((mkRat (632177) 1000000))⟩,
    ⟨248, true, ((mkRat (73843) 200000))⟩,
    ⟨367, true, ((mkRat (164109) 1000000))⟩,
    ⟨124, true, ((mkRat (230739) 500000))⟩,
    ⟨248, true, ((mkRat (52663) 125000))⟩,
    ⟨247, true, ((mkRat (361109) 1000000))⟩,
    ⟨289, false, ((mkRat (92907) 500000))⟩,
    ⟨124, false, ((mkRat (102471) 250000))⟩]
theorem ppmp_node_rmppmppppEndRecords_eq : ppmp_node_rmppmppppEndRecords = ppmp_node_rmppmppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmppppEndArea0_checked :
    ppmp_node_rmppmppppEnd.area.checkSlice .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 ppmp_node_rmppmppppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndArea1_checked :
    ppmp_node_rmppmppppEnd.area.checkSlice .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 ppmp_node_rmppmppppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndArea2_checked :
    ppmp_node_rmppmppppEnd.area.checkSlice .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 ppmp_node_rmppmppppEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndArea3_checked :
    ppmp_node_rmppmppppEnd.area.checkSlice .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 ppmp_node_rmppmppppEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndArea4_checked :
    ppmp_node_rmppmppppEnd.area.checkSlice .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 ppmp_node_rmppmppppEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndArea5_checked :
    ppmp_node_rmppmppppEnd.area.checkSlice .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 ppmp_node_rmppmppppEndRecords (60,7) = true := by
  decide +kernel

theorem ppmp_node_rmppmppppEndArea_checked :
    ppmp_node_rmppmppppEnd.area.check .ppmp ppmp_node_rmppmppppEndInput ppmp_node_rmppmppppEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 7)] ppmp_node_rmppmppppEndRecords_eq (by decide +kernel) ppmp_node_rmppmppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmppppEndArea0_checked, ppmp_node_rmppmppppEndArea1_checked, ppmp_node_rmppmppppEndArea2_checked, ppmp_node_rmppmppppEndArea3_checked, ppmp_node_rmppmppppEndArea4_checked, ppmp_node_rmppmppppEndArea5_checked]

theorem ppmp_node_rmppmppppEnd_checked : ppmp_node_rmppmppppEnd.check .ppmp ppmp_node_rmppmppppEndInput (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmppppEndSigns_checked ppmp_node_rmppmppppEndArea_checked
  rw [← ppmp_node_rmppmppppEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmpppp : Branch :=
  .area ppmp_node_rmppmppppEnd

theorem ppmp_node_rmppmpppp_checked : ppmp_node_rmppmpppp.check .ppmp [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))] (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppmppppEnd.check .ppmp ppmp_node_rmppmppppEndInput (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
