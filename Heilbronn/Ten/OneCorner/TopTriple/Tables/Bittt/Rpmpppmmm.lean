module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpppmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpppmmmStage0 : Stage :=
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
    .support ⟨(3, 5, 7), [], 0, ((0, 5, 7), true)⟩ 0 2 true,
    .support ⟨(3, 5, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (79764347) 125000000)),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 5, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 1, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 2, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 5, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (21189) 50000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (12784234827) 50000000000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (21189) 50000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) false .box, ((mkRat (40438621981) 226750000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (13467556051) 25000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (8042061461) 11337500000))),
    (.cap (2, 3, 4) true .box, ((mkRat (8042061461) 11337500000))),
    (.cap (2, 3, 7) true .box, ((mkRat (2458094381) 5000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (3464047247) 4535000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [45, 31, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (0, 5, 7) 9), [48, 16, 37], ⟨areaIndex (0, 5, 9), false, ((mkRat (352703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [6, 1, 9, 0, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (162413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [10, 3, 1, 15, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (85959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 9, 6, 8, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (72903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 7⟩), [7, 9, 6, 11, 41], ⟨areaIndex (0, 5, 7), true, ((mkRat (5012) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 16, 13, 14, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (17823) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [25, 9, 28, 8, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (15153) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [25, 9, 28, 8, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (79357) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 11, 30, 8, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 2, 19, 8, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (18307) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [22, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (12261) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 7, 9⟩), [22, 59, 6, 37, 55], ⟨areaIndex (2, 5, 7), true, ((mkRat (109101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 5, 9⟩), [67, 16, 7, 37, 48], ⟨areaIndex (2, 7, 9), true, ((mkRat (27729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 14, 33, 11, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (61219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [27, 16, 11, 37, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (6719) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [64, 6, 8, 17, 2, 66, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (98757) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [63, 6, 14, 66, 11, 71, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (120169) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [59, 25, 37, 8, 16, 61, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (199787) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [59, 25, 37, 8, 16, 61, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (101361) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [15, 25, 38, 8, 16, 23, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (157223) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [69, 25, 39, 8, 16, 24, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (20131) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 9), [59, 29, 37, 10, 16, 26, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (133623) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [70, 65, 16, 24, 62, 33, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (96929) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 7), [4, 34, 21, 60, 7, 25, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (12961) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 24, 16, 65, 70, 46], ⟨areaIndex (4, 7, 9), true, ((mkRat (133459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 6, 56], ⟨areaIndex (0, 1, 2), true, ((mkRat (348413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [66, 6, 9], ⟨areaIndex (0, 2, 3), true, ((mkRat (35511) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [71, 6, 58], ⟨areaIndex (0, 2, 4), true, ((mkRat (483369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [74, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (104363) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [24, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 8, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (291007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 10, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (343223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [70, 45, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (22603) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 73, 37], ⟨areaIndex (0, 5, 7), true, ((mkRat (385787) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [79, 68, 80], ⟨areaIndex (2, 4, 7), true, ((mkRat (200857) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 32, 78], ⟨areaIndex (3, 4, 8), true, ((mkRat (282929) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 77, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (319623) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5, 6, 9] true), [42], ⟨areaIndex (2, 3, 7), true, ((mkRat (69909) 500000))⟩⟩,
    ⟨.relation (.contact 0), [83], ⟨areaIndex (0, 1, 3), true, ((mkRat (483369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 18, 10, 57, 86, 20, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (55707) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [41, 66, 9, 6, 81, 94], ⟨areaIndex (0, 1, 5), true, ((mkRat (7689) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 66, 9, 6, 83, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (305383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 4, true⟩, [41, 66, 9, 6, 43, 50], ⟨areaIndex (3, 4, 5), false, ((mkRat (348537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 7, true⟩, [41, 66, 9, 6, 45, 51], ⟨areaIndex (3, 5, 7), false, ((mkRat (557861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 7, true⟩, [41, 66, 9, 6, 84, 90, 74], ⟨areaIndex (4, 5, 7), true, ((mkRat (101603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 70, 16, 87, 85, 91, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (2537) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [46, 32, 76, 87, 2, 64, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (1231) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 7, false⟩, [88, 29, 75, 10, 11, 70], ⟨areaIndex (3, 6, 7), true, ((mkRat (141863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 0, 3, true⟩, [48, 37, 16, 73, 9, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (524781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 5, false⟩, [48, 37, 16, 73, 44, 99], ⟨areaIndex (3, 5, 9), false, ((mkRat (79207) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [48, 37, 16, 73, 11, 92], ⟨areaIndex (3, 7, 9), true, ((mkRat (43747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 4, 7, true⟩, [48, 37, 16, 73, 84, 100], ⟨areaIndex (4, 7, 9), true, ((mkRat (142229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [53, 107, 106, 25, 94, 2, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (191707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 107, 106, 25, 66, 71, 72], ⟨areaIndex (2, 5, 9), true, ((mkRat (316) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 1, true⟩, [105, 36, 29, 26, 94, 96, 108], ⟨areaIndex (0, 1, 6), true, ((mkRat (130159) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 6, 96], ⟨areaIndex (0, 1, 2), true, ((mkRat (15129) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [71, 6, 97], ⟨areaIndex (0, 2, 4), true, ((mkRat (24857) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 106, 107], ⟨areaIndex (3, 4, 7), true, ((mkRat (410217) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 32, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (6257) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [26, 103, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (327863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [6, 94, 9, 111, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (39823) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 2, 84, 94, 43], ⟨areaIndex (0, 1, 7), true, ((mkRat (33581) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [112, 9, 6, 8, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (61713) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [50, 104, 25, 82, 8], ⟨areaIndex (2, 3, 9), false, ((mkRat (8253) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [25, 9, 28, 8, 104], ⟨areaIndex (3, 4, 5), true, ((mkRat (231017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 6, 7, 9⟩), [106, 10, 29, 11, 104], ⟨areaIndex (3, 6, 7), true, ((mkRat (153999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [114, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (64787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [109, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (100229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 84, 33, 11, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (144411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [115, 16, 11, 37, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (176411) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 9), [120, 16, 28, 84, 25, 89, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (118223) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [122, 6, 8, 17, 2, 123, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (9931) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [113, 6, 84, 123, 11, 127, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (150211) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [89, 25, 37, 8, 16, 120, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (109523) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [89, 25, 37, 8, 16, 120, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (27783) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [124, 25, 39, 8, 16, 114, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (168301) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [8, 36, 118, 29, 9, 95, 98], ⟨areaIndex (0, 6, 9), true, ((mkRat (1049) 6250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 6, 116], ⟨areaIndex (0, 1, 2), true, ((mkRat (77023) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [123, 6, 9], ⟨areaIndex (0, 2, 3), true, ((mkRat (286229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [127, 6, 118], ⟨areaIndex (0, 2, 4), true, ((mkRat (4007) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [130, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (57067) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [114, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (188163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 8, 104], ⟨areaIndex (0, 4, 9), true, ((mkRat (101569) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 10, 132], ⟨areaIndex (0, 3, 9), true, ((mkRat (4423) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 129, 37], ⟨areaIndex (0, 5, 7), true, ((mkRat (202523) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 121, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (339999) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [107, 126, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (18867) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 1, 4, 9, 3) false)) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (1023) 1000)⟩, [94, 104], ⟨areaIndex (0, 1, 9), true, ((mkRat (235409) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [135], ⟨areaIndex (0, 1, 3), true, ((mkRat (4007) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 18, 10, 110, 138, 102, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (30661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 123, 9, 6, 135, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (77357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [41, 123, 9, 6, 104, 119], ⟨areaIndex (3, 5, 9), false, ((mkRat (37759) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 0, 1, true⟩, [42, 128, 140, 6, 133, 117], ⟨areaIndex (0, 1, 5), true, ((mkRat (51287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 125, 16, 139, 137, 114, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (69037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [46, 32, 131, 139, 2, 122, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (99393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 7, false⟩, [104, 29, 132, 10, 11, 125], ⟨areaIndex (3, 6, 7), true, ((mkRat (154251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [48, 37, 16, 129, 11, 141], ⟨areaIndex (3, 7, 9), true, ((mkRat (89253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 4, 7, true⟩, [48, 37, 16, 129, 136, 142], ⟨areaIndex (4, 7, 9), true, ((mkRat (160243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 153, 152, 25, 123, 127, 128], ⟨areaIndex (2, 5, 9), true, ((mkRat (106129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 1, true⟩, [147, 36, 29, 26, 144, 148, 143], ⟨areaIndex (0, 1, 6), true, ((mkRat (142719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 6, 148], ⟨areaIndex (0, 1, 2), true, ((mkRat (97787) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [127, 6, 146], ⟨areaIndex (0, 2, 4), true, ((mkRat (250869) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 32, 149], ⟨areaIndex (3, 4, 8), true, ((mkRat (162037) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [26, 151, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (340251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [6, 117, 156, 140, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (103959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 2, 136, 144, 43], ⟨areaIndex (0, 1, 7), true, ((mkRat (295767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [157, 9, 6, 8, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (77407) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [50, 104, 25, 134, 8], ⟨areaIndex (2, 3, 9), false, ((mkRat (412413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [158, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (65419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [154, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (2031) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 136, 33, 11, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (149489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [159, 16, 11, 37, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (3571) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [25, 129, 28, 138, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (50963) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [168, 16, 138, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (34863) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [164, 6, 8, 17, 2, 165, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99551) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [130, 6, 136, 165, 11, 170, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (79079) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [140, 25, 37, 8, 16, 120, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (221549) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [140, 25, 37, 8, 16, 120, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (449607) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [166, 25, 39, 8, 16, 158, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (170419) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 9), [140, 29, 37, 10, 16, 26, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (31169) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [8, 36, 162, 29, 9, 145, 98], ⟨areaIndex (0, 6, 9), true, ((mkRat (4237) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 6, 160], ⟨areaIndex (0, 1, 2), true, ((mkRat (196959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [165, 6, 9], ⟨areaIndex (0, 2, 3), true, ((mkRat (5751) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [170, 6, 162], ⟨areaIndex (0, 2, 4), true, ((mkRat (502179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [173, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (92323) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [158, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (199387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 10, 176], ⟨areaIndex (0, 3, 9), true, ((mkRat (8887) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 172, 37], ⟨areaIndex (0, 5, 7), true, ((mkRat (407549) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 175, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (68369) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 1, 4, 9, 3) false)) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (1023) 1000)⟩, [144, 104], ⟨areaIndex (0, 1, 9), true, ((mkRat (121967) 500000))⟩⟩,
    ⟨.relation (.contact 0), [179], ⟨areaIndex (0, 1, 3), true, ((mkRat (502179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 18, 10, 155, 138, 150, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (122729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 165, 9, 6, 179, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (30973) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [41, 165, 9, 6, 104, 163], ⟨areaIndex (3, 5, 9), false, ((mkRat (5899) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 0, 1, true⟩, [42, 171, 183, 6, 177, 161], ⟨areaIndex (0, 1, 5), true, ((mkRat (106583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 167, 16, 182, 181, 158, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (14201) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [46, 32, 174, 182, 2, 164, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (99697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [48, 37, 16, 172, 11, 184], ⟨areaIndex (3, 7, 9), true, ((mkRat (7153) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 169, 193, 25, 165, 170, 171], ⟨areaIndex (2, 5, 9), true, ((mkRat (26913) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 1, true⟩, [189, 36, 29, 26, 186, 190, 185], ⟨areaIndex (0, 1, 6), true, ((mkRat (145969) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 6, 190], ⟨areaIndex (0, 1, 2), true, ((mkRat (199583) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [170, 6, 188], ⟨areaIndex (0, 2, 4), true, ((mkRat (502281) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 32, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (32801) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [6, 161, 196, 183, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (215591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 2, 180, 186, 43], ⟨areaIndex (0, 1, 7), true, ((mkRat (14947) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [197, 9, 6, 8, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (309753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [50, 104, 25, 178, 8], ⟨areaIndex (2, 3, 9), false, ((mkRat (206133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [198, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (131281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [194, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (101951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 180, 33, 11, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (150149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [25, 172, 28, 138, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (127629) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [206, 16, 138, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (174431) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [203, 6, 8, 17, 2, 204, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99629) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [173, 6, 180, 204, 11, 208, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (39849) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [183, 25, 37, 8, 16, 120, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (110937) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [183, 25, 37, 8, 16, 120, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (450267) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [205, 25, 39, 8, 16, 198, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (21377) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 9), [183, 29, 37, 10, 16, 26, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (31301) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [8, 36, 201, 29, 9, 187, 98], ⟨areaIndex (0, 6, 9), true, ((mkRat (42377) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 6, 199], ⟨areaIndex (0, 1, 2), true, ((mkRat (401591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [204, 6, 9], ⟨areaIndex (0, 2, 3), true, ((mkRat (287951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [208, 6, 201], ⟨areaIndex (0, 2, 4), true, ((mkRat (251191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [211, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (18491) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [198, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (203323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 10, 214], ⟨areaIndex (0, 3, 9), true, ((mkRat (88877) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 210, 37], ⟨areaIndex (0, 5, 7), true, ((mkRat (203937) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 213, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (68501) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 1, 4, 9, 3) false)) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (1023) 1000)⟩, [186, 104], ⟨areaIndex (0, 1, 9), true, ((mkRat (24457) 100000))⟩⟩,
    ⟨.relation (.contact 0), [217], ⟨areaIndex (0, 1, 3), true, ((mkRat (251191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 18, 10, 195, 138, 192, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (122757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 204, 9, 6, 217, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (309777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [41, 204, 9, 6, 104, 202], ⟨areaIndex (3, 5, 9), false, ((mkRat (188751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 0, 1, true⟩, [42, 209, 221, 6, 215, 200], ⟨areaIndex (0, 1, 5), true, ((mkRat (108597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 193, 16, 220, 219, 198, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (143341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [46, 32, 212, 220, 2, 203, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (499) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [48, 37, 16, 210, 11, 222], ⟨areaIndex (3, 7, 9), true, ((mkRat (178939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 207, 231, 25, 204, 208, 209], ⟨areaIndex (2, 5, 9), true, ((mkRat (2699) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 1, true⟩, [227, 36, 29, 26, 224, 228, 223], ⟨areaIndex (0, 1, 6), true, ((mkRat (73549) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 6, 228], ⟨areaIndex (0, 1, 2), true, ((mkRat (201597) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [208, 6, 226], ⟨areaIndex (0, 2, 4), true, ((mkRat (251203) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 32, 229], ⟨areaIndex (3, 4, 8), true, ((mkRat (329341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 7⟩), [6, 200, 234, 221, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (43587) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [11, 2, 218, 224, 43], ⟨areaIndex (0, 1, 7), true, ((mkRat (299369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [235, 9, 6, 8, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (154891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [50, 104, 25, 216, 8], ⟨areaIndex (2, 3, 9), false, ((mkRat (206111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [236, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (131431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [232, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (6377) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 218, 33, 11, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (30047) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [25, 210, 28, 138, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (63829) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [244, 16, 138, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (174447) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [241, 6, 8, 17, 2, 242, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99651) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [211, 6, 218, 242, 11, 246, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (159579) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [221, 25, 37, 8, 16, 120, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (55479) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [221, 25, 37, 8, 16, 120, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (28147) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [243, 25, 39, 8, 16, 236, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (107) 625))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 9), [221, 29, 37, 10, 16, 26, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (156591) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [8, 36, 239, 29, 9, 225, 98], ⟨areaIndex (0, 6, 9), true, ((mkRat (42379) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 6, 237], ⟨areaIndex (0, 1, 2), true, ((mkRat (80787) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [246, 6, 239], ⟨areaIndex (0, 2, 4), true, ((mkRat (502433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [249, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (11559) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [236, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (102327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 10, 252], ⟨areaIndex (0, 3, 9), true, ((mkRat (88879) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 248, 37], ⟨areaIndex (0, 5, 7), true, ((mkRat (101979) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 251, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (342591) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 1, 4, 9, 3) false)) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (1023) 1000)⟩, [224, 104], ⟨areaIndex (0, 1, 9), true, ((mkRat (61167) 250000))⟩⟩,
    ⟨.relation (.contact 0), [254], ⟨areaIndex (0, 1, 3), true, ((mkRat (502433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 18, 10, 233, 138, 230, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (122767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 242, 9, 6, 254, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (77447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 9, true⟩, [41, 242, 9, 6, 104, 240], ⟨areaIndex (3, 5, 9), false, ((mkRat (377491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 0, 1, true⟩, [42, 247, 258, 6, 253, 238], ⟨areaIndex (0, 1, 5), true, ((mkRat (109171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 231, 16, 257, 256, 236, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (71897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [46, 32, 250, 257, 2, 241, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (99833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [48, 37, 16, 248, 11, 259], ⟨areaIndex (3, 7, 9), true, ((mkRat (89477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 245, 268, 25, 242, 246, 247], ⟨areaIndex (2, 5, 9), true, ((mkRat (108017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 1, true⟩, [264, 36, 29, 26, 261, 265, 260], ⟨areaIndex (0, 1, 6), true, ((mkRat (294817) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [246, 6, 263], ⟨areaIndex (0, 2, 4), true, ((mkRat (502439) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 32, 266], ⟨areaIndex (3, 4, 8), true, ((mkRat (164897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [271, 9, 6, 8, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (30979) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [272, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (65741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [269, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (102047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 255, 33, 11, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (75123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [25, 248, 28, 138, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (63831) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 7⟩), [277, 16, 138, 37, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (174449) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [274, 6, 8, 17, 2, 275, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99657) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [249, 6, 255, 275, 11, 279, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (159607) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [258, 25, 37, 8, 16, 120, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (221921) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [258, 25, 37, 8, 16, 120, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (450363) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 9), [258, 29, 37, 10, 16, 26, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (78301) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [8, 36, 273, 29, 9, 262, 98], ⟨areaIndex (0, 6, 9), true, ((mkRat (84759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [279, 6, 273], ⟨areaIndex (0, 2, 4), true, ((mkRat (502447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [282, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (462371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [272, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (205107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 10, 284], ⟨areaIndex (0, 3, 9), true, ((mkRat (177759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 281, 37], ⟨areaIndex (0, 5, 7), true, ((mkRat (407921) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 283, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (171301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 18, 10, 270, 138, 267, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (12277) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 275, 9, 6, 285, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (9681) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 2, 7, true⟩, [42, 280, 289, 6, 42], ⟨areaIndex (2, 5, 7), false, ((mkRat (381239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 268, 16, 288, 287, 272, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (28789) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 2, 5, false⟩, [48, 37, 16, 281, 6, 293], ⟨areaIndex (2, 5, 9), false, ((mkRat (14597) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [48, 37, 16, 281, 11, 290], ⟨areaIndex (3, 7, 9), true, ((mkRat (35791) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 278, 296, 25, 275, 279, 280], ⟨areaIndex (2, 5, 9), true, ((mkRat (27007) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 32, 294], ⟨areaIndex (3, 4, 8), true, ((mkRat (65989) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [298, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (131499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [297, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (2041) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [93, 276, 30, 7, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (25891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 286, 33, 11, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (150247) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [299, 6, 8, 17, 2, 300, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (99659) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [282, 6, 286, 300, 11, 303, 43], ⟨areaIndex (2, 5, 7), true, ((mkRat (39903) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [289, 25, 37, 8, 16, 120, 53], ⟨areaIndex (0, 5, 9), true, ((mkRat (110961) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [289, 25, 37, 8, 16, 120, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (90073) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 5 7 9), [289, 29, 37, 10, 16, 26, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (156603) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [8, 36, 292, 29, 9, 291, 98], ⟨areaIndex (0, 6, 9), true, ((mkRat (169519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [300, 6, 9], ⟨areaIndex (0, 2, 3), true, ((mkRat (5761) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [303, 6, 292], ⟨areaIndex (0, 2, 4), true, ((mkRat (502451) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [306, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (462373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [298, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (102629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [29, 10, 308], ⟨areaIndex (0, 3, 9), true, ((mkRat (355519) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [26, 307, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (342603) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [295], ⟨areaIndex (2, 3, 9), true, ((mkRat (26931) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [41, 300, 9, 6, 310, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (309793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [45, 296, 16, 313, 312, 298, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (28799) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 2, 7, false⟩, [48, 37, 16, 305, 7, 304], ⟨areaIndex (2, 7, 9), true, ((mkRat (29473) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 9, 3, 7, false⟩, [48, 37, 16, 305, 11, 314], ⟨areaIndex (3, 7, 9), true, ((mkRat (44739) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [53, 278, 319, 25, 300, 303, 304], ⟨areaIndex (2, 5, 9), true, ((mkRat (108031) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 32, 317], ⟨areaIndex (3, 4, 8), true, ((mkRat (65999) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [315, 8, 25, 309, 104], ⟨areaIndex (2, 3, 4), true, ((mkRat (39511) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [321, 2, 19, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (26301) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [320, 9, 28, 6, 55], ⟨areaIndex (2, 3, 5), true, ((mkRat (102051) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [322, 16, 25, 7, 315, 311, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (243211) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [323, 6, 8, 17, 2, 324, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (4983) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [322, 41, 43], ⟨areaIndex (0, 2, 4), false, ((mkRat (998663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [324, 6, 9], ⟨areaIndex (0, 2, 3), true, ((mkRat (288051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [326, 6, 316], ⟨areaIndex (0, 2, 4), true, ((mkRat (502453) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [325, 318, 278], ⟨areaIndex (2, 4, 7), true, ((mkRat (22601) 40000))⟩⟩,
    ⟨.relation (.contact 0), [329], ⟨areaIndex (0, 1, 3), true, ((mkRat (502453) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 328 (0, 2, 3) true, [((mkRat (-288051) 1000000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 327 (0, 2, 4) true, [((mkRat (998663) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 11 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 331 (0, 1, 3) false, [((mkRat (-502453) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 302 (0, 7, 8) true, [((mkRat (-150247) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 311 (0, 4, 7) false, [((mkRat (-462373) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 93 (2, 3, 7) true, [((mkRat (-69909) 500000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 322 (2, 3, 4) true, [((mkRat (60489) 100000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 301 (2, 7, 8) true, [((mkRat (-25891) 250000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 330 (2, 4, 7) false, [((mkRat (-22601) 40000), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (357897) 500000))⟩,
    ⟨0, 2, true, ((mkRat (288051) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (157341) 200000))⟩,
    ⟨1, 9, true, ((mkRat (347) 500))⟩,
    ⟨2, 1, false, ((mkRat (998663) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨3, 8, false, ((mkRat (326609) 500000))⟩,
    ⟨3, 9, true, ((mkRat (867793) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (161879) 200000))⟩,
    ⟨5, 0, true, ((mkRat (502453) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (289799) 500000))⟩,
    ⟨7, 3, false, ((mkRat (2749) 12500))⟩,
    ⟨8, 1, false, ((mkRat (971743) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (836879) 1000000))⟩,
    ⟨9, 3, false, ((mkRat (203709) 1000000))⟩,
    ⟨10, 10, false, ((mkRat (55097) 100000))⟩],
    [((mkRat (502453) 1000000), 1), ((mkRat (157341) 200000), (mkRat (836879) 1000000)), ((mkRat (288051) 1000000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (203709) 1000000)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), (mkRat (326609) 500000)), ((mkRat (867793) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (55097) 100000)), ((mkRat (161879) 200000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rpmpppmmmEnd : CoordinateLeaf := ⟨bittt_node_rpmpppmmmStage0, 11⟩

def bittt_node_rpmpppmmmStage0Input : Box := [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]

def bittt_node_rpmpppmmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpppmmmStage0SignData1 : List SignStep := (bittt_node_rpmpppmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpppmmmStage0Facts1 : List SFact := bittt_node_rpmpppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmmStage0Facts0
theorem bittt_node_rpmpppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts0 bittt_node_rpmpppmmmStage0SignData1 = some bittt_node_rpmpppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0SignData2 : List SignStep := (bittt_node_rpmpppmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpppmmmStage0Facts2 : List SFact := bittt_node_rpmpppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmmStage0Facts1
theorem bittt_node_rpmpppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts1 bittt_node_rpmpppmmmStage0SignData2 = some bittt_node_rpmpppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0SignData3 : List SignStep := (bittt_node_rpmpppmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpppmmmStage0Facts3 : List SFact := bittt_node_rpmpppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmmStage0Facts2
theorem bittt_node_rpmpppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts2 bittt_node_rpmpppmmmStage0SignData3 = some bittt_node_rpmpppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0SignData4 : List SignStep := (bittt_node_rpmpppmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpppmmmStage0Facts4 : List SFact := bittt_node_rpmpppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmmStage0Facts3
theorem bittt_node_rpmpppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts3 bittt_node_rpmpppmmmStage0SignData4 = some bittt_node_rpmpppmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0SignData5 : List SignStep := (bittt_node_rpmpppmmmStage0.signs.drop 32).take 8
def bittt_node_rpmpppmmmStage0Facts5 : List SFact := bittt_node_rpmpppmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmmStage0Facts4
theorem bittt_node_rpmpppmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts4 bittt_node_rpmpppmmmStage0SignData5 = some bittt_node_rpmpppmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0SignData6 : List SignStep := (bittt_node_rpmpppmmmStage0.signs.drop 40).take 3
def bittt_node_rpmpppmmmStage0Facts6 : List SFact := bittt_node_rpmpppmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmmmStage0Facts5
theorem bittt_node_rpmpppmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts5 bittt_node_rpmpppmmmStage0SignData6 = some bittt_node_rpmpppmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts0 bittt_node_rpmpppmmmStage0.signs = some bittt_node_rpmpppmmmStage0Facts6 := by
  let chunks := bittt_node_rpmpppmmmStage0SignData1 ++ (bittt_node_rpmpppmmmStage0SignData2 ++ (bittt_node_rpmpppmmmStage0SignData3 ++ (bittt_node_rpmpppmmmStage0SignData4 ++ (bittt_node_rpmpppmmmStage0SignData5 ++ (bittt_node_rpmpppmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts0 steps = some bittt_node_rpmpppmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpppmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpppmmmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpppmmmStage0Signs5_checked (bittt_node_rpmpppmmmStage0Signs6_checked))))))

theorem bittt_node_rpmpppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpppmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpppmmmStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Seeds_checked : bittt_node_rpmpppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmmmStage0Seeds0_checked, bittt_node_rpmpppmmmStage0Seeds1_checked, bittt_node_rpmpppmmmStage0Seeds2_checked, bittt_node_rpmpppmmmStage0Seeds3_checked, bittt_node_rpmpppmmmStage0Seeds4_checked, bittt_node_rpmpppmmmStage0Seeds5_checked, bittt_node_rpmpppmmmStage0Seeds6_checked]

def bittt_node_rpmpppmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (21189) 50000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (12784234827) 50000000000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (21189) 50000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (40438621981) 226750000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨57, false, ((mkRat (13467556051) 25000000000))⟩,
    ⟨134, false, ((mkRat (8042061461) 11337500000))⟩,
    ⟨234, false, ((mkRat (8042061461) 11337500000))⟩,
    ⟨237, false, ((mkRat (2458094381) 5000000000))⟩,
    ⟨345, false, ((mkRat (3464047247) 4535000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨39, false, ((mkRat (12801) 20000))⟩,
    ⟨59, false, ((mkRat (352703) 1000000))⟩,
    ⟨15, true, ((mkRat (162413) 1000000))⟩,
    ⟨16, true, ((mkRat (85959) 500000))⟩,
    ⟨45, true, ((mkRat (72903) 250000))⟩,
    ⟨57, true, ((mkRat (5012) 15625))⟩,
    ⟨49, true, ((mkRat (17823) 100000))⟩,
    ⟨345, true, ((mkRat (15153) 40000))⟩,
    ⟨39, true, ((mkRat (79357) 250000))⟩,
    ⟨347, true, ((mkRat (141037) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨48, true, ((mkRat (18307) 125000))⟩,
    ⟨235, true, ((mkRat (12261) 125000))⟩,
    ⟨257, true, ((mkRat (109101) 1000000))⟩,
    ⟨279, true, ((mkRat (27729) 200000))⟩,
    ⟨78, true, ((mkRat (61219) 500000))⟩,
    ⟨379, true, ((mkRat (6719) 40000))⟩,
    ⟨245, true, ((mkRat (98757) 1000000))⟩,
    ⟨257, true, ((mkRat (120169) 1000000))⟩,
    ⟨59, true, ((mkRat (199787) 1000000))⟩,
    ⟨347, true, ((mkRat (101361) 250000))⟩,
    ⟨69, true, ((mkRat (157223) 1000000))⟩,
    ⟨89, true, ((mkRat (20131) 125000))⟩,
    ⟨367, true, ((mkRat (133623) 1000000))⟩,
    ⟨489, true, ((mkRat (96929) 1000000))⟩,
    ⟨249, true, ((mkRat (12961) 100000))⟩,
    ⟨479, true, ((mkRat (133459) 1000000))⟩,
    ⟨12, true, ((mkRat (348413) 1000000))⟩,
    ⟨23, true, ((mkRat (35511) 125000))⟩,
    ⟨24, true, ((mkRat (483369) 1000000))⟩,
    ⟨47, true, ((mkRat (104363) 250000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨49, true, ((mkRat (291007) 1000000))⟩,
    ⟨39, true, ((mkRat (343223) 1000000))⟩,
    ⟨39, false, ((mkRat (22603) 40000))⟩,
    ⟨57, true, ((mkRat (385787) 1000000))⟩,
    ⟨247, true, ((mkRat (200857) 500000))⟩,
    ⟨348, true, ((mkRat (282929) 1000000))⟩,
    ⟨357, true, ((mkRat (319623) 1000000))⟩,
    ⟨237, true, ((mkRat (69909) 500000))⟩,
    ⟨13, true, ((mkRat (483369) 1000000))⟩,
    ⟨469, true, ((mkRat (55707) 500000))⟩,
    ⟨15, true, ((mkRat (7689) 40000))⟩,
    ⟨45, true, ((mkRat (305383) 1000000))⟩,
    ⟨345, false, ((mkRat (348537) 500000))⟩,
    ⟨357, false, ((mkRat (557861) 1000000))⟩,
    ⟨457, true, ((mkRat (101603) 250000))⟩,
    ⟨489, true, ((mkRat (2537) 20000))⟩,
    ⟨149, true, ((mkRat (1231) 12500))⟩,
    ⟨367, true, ((mkRat (141863) 1000000))⟩,
    ⟨39, false, ((mkRat (524781) 1000000))⟩,
    ⟨359, false, ((mkRat (79207) 200000))⟩,
    ⟨379, true, ((mkRat (43747) 250000))⟩,
    ⟨479, true, ((mkRat (142229) 1000000))⟩,
    ⟨19, true, ((mkRat (191707) 1000000))⟩,
    ⟨259, true, ((mkRat (316) 3125))⟩,
    ⟨16, true, ((mkRat (130159) 500000))⟩,
    ⟨12, true, ((mkRat (15129) 40000))⟩,
    ⟨24, true, ((mkRat (24857) 50000))⟩,
    ⟨347, true, ((mkRat (410217) 1000000))⟩,
    ⟨348, true, ((mkRat (6257) 20000))⟩,
    ⟨357, true, ((mkRat (327863) 1000000))⟩,
    ⟨15, true, ((mkRat (39823) 200000))⟩,
    ⟨17, true, ((mkRat (33581) 125000))⟩,
    ⟨45, true, ((mkRat (61713) 200000))⟩,
    ⟨239, false, ((mkRat (8253) 20000))⟩,
    ⟨345, true, ((mkRat (231017) 500000))⟩,
    ⟨367, true, ((mkRat (153999) 1000000))⟩,
    ⟨134, true, ((mkRat (64787) 500000))⟩,
    ⟨235, true, ((mkRat (100229) 1000000))⟩,
    ⟨78, true, ((mkRat (144411) 1000000))⟩,
    ⟨379, true, ((mkRat (176411) 1000000))⟩,
    ⟨459, true, ((mkRat (118223) 500000))⟩,
    ⟨245, true, ((mkRat (9931) 100000))⟩,
    ⟨257, true, ((mkRat (150211) 1000000))⟩,
    ⟨59, true, ((mkRat (109523) 500000))⟩,
    ⟨347, true, ((mkRat (27783) 62500))⟩,
    ⟨89, true, ((mkRat (168301) 1000000))⟩,
    ⟨69, true, ((mkRat (1049) 6250))⟩,
    ⟨12, true, ((mkRat (77023) 200000))⟩,
    ⟨23, true, ((mkRat (286229) 1000000))⟩,
    ⟨24, true, ((mkRat (4007) 8000))⟩,
    ⟨47, true, ((mkRat (57067) 125000))⟩,
    ⟨48, true, ((mkRat (188163) 1000000))⟩,
    ⟨49, true, ((mkRat (101569) 250000))⟩,
    ⟨39, true, ((mkRat (4423) 12500))⟩,
    ⟨57, true, ((mkRat (202523) 500000))⟩,
    ⟨357, true, ((mkRat (339999) 1000000))⟩,
    ⟨457, true, ((mkRat (18867) 40000))⟩,
    ⟨19, true, ((mkRat (235409) 1000000))⟩,
    ⟨13, true, ((mkRat (4007) 8000))⟩,
    ⟨469, true, ((mkRat (30661) 250000))⟩,
    ⟨45, true, ((mkRat (77357) 250000))⟩,
    ⟨359, false, ((mkRat (37759) 100000))⟩,
    ⟨15, true, ((mkRat (51287) 250000))⟩,
    ⟨489, true, ((mkRat (69037) 500000))⟩,
    ⟨149, true, ((mkRat (99393) 1000000))⟩,
    ⟨367, true, ((mkRat (154251) 1000000))⟩,
    ⟨379, true, ((mkRat (89253) 500000))⟩,
    ⟨479, true, ((mkRat (160243) 1000000))⟩,
    ⟨259, true, ((mkRat (106129) 1000000))⟩,
    ⟨16, true, ((mkRat (142719) 500000))⟩,
    ⟨12, true, ((mkRat (97787) 250000))⟩,
    ⟨24, true, ((mkRat (250869) 500000))⟩,
    ⟨348, true, ((mkRat (162037) 500000))⟩,
    ⟨357, true, ((mkRat (340251) 1000000))⟩,
    ⟨15, true, ((mkRat (103959) 500000))⟩,
    ⟨17, true, ((mkRat (295767) 1000000))⟩,
    ⟨45, true, ((mkRat (77407) 250000))⟩,
    ⟨239, false, ((mkRat (412413) 1000000))⟩,
    ⟨134, true, ((mkRat (65419) 500000))⟩,
    ⟨235, true, ((mkRat (2031) 20000))⟩,
    ⟨78, true, ((mkRat (149489) 1000000))⟩,
    ⟨379, true, ((mkRat (3571) 20000))⟩,
    ⟨459, true, ((mkRat (50963) 200000))⟩,
    ⟨479, true, ((mkRat (34863) 200000))⟩,
    ⟨245, true, ((mkRat (99551) 1000000))⟩,
    ⟨257, true, ((mkRat (79079) 500000))⟩,
    ⟨59, true, ((mkRat (221549) 1000000))⟩,
    ⟨347, true, ((mkRat (449607) 1000000))⟩,
    ⟨89, true, ((mkRat (170419) 1000000))⟩,
    ⟨367, true, ((mkRat (31169) 200000))⟩,
    ⟨69, true, ((mkRat (4237) 25000))⟩,
    ⟨12, true, ((mkRat (196959) 500000))⟩,
    ⟨23, true, ((mkRat (5751) 20000))⟩,
    ⟨24, true, ((mkRat (502179) 1000000))⟩,
    ⟨47, true, ((mkRat (92323) 200000))⟩,
    ⟨48, true, ((mkRat (199387) 1000000))⟩,
    ⟨39, true, ((mkRat (8887) 25000))⟩,
    ⟨57, true, ((mkRat (407549) 1000000))⟩,
    ⟨357, true, ((mkRat (68369) 200000))⟩,
    ⟨19, true, ((mkRat (121967) 500000))⟩,
    ⟨13, true, ((mkRat (502179) 1000000))⟩,
    ⟨469, true, ((mkRat (122729) 1000000))⟩,
    ⟨45, true, ((mkRat (30973) 100000))⟩,
    ⟨359, false, ((mkRat (5899) 15625))⟩,
    ⟨15, true, ((mkRat (106583) 500000))⟩,
    ⟨489, true, ((mkRat (14201) 100000))⟩,
    ⟨149, true, ((mkRat (99697) 1000000))⟩,
    ⟨379, true, ((mkRat (7153) 40000))⟩,
    ⟨259, true, ((mkRat (26913) 250000))⟩,
    ⟨16, true, ((mkRat (145969) 500000))⟩,
    ⟨12, true, ((mkRat (199583) 500000))⟩,
    ⟨24, true, ((mkRat (502281) 1000000))⟩,
    ⟨348, true, ((mkRat (32801) 100000))⟩,
    ⟨15, true, ((mkRat (215591) 1000000))⟩,
    ⟨17, true, ((mkRat (14947) 50000))⟩,
    ⟨45, true, ((mkRat (309753) 1000000))⟩,
    ⟨239, false, ((mkRat (206133) 500000))⟩,
    ⟨134, true, ((mkRat (131281) 1000000))⟩,
    ⟨235, true, ((mkRat (101951) 1000000))⟩,
    ⟨78, true, ((mkRat (150149) 1000000))⟩,
    ⟨459, true, ((mkRat (127629) 500000))⟩,
    ⟨479, true, ((mkRat (174431) 1000000))⟩,
    ⟨245, true, ((mkRat (99629) 1000000))⟩,
    ⟨257, true, ((mkRat (39849) 250000))⟩,
    ⟨59, true, ((mkRat (110937) 500000))⟩,
    ⟨347, true, ((mkRat (450267) 1000000))⟩,
    ⟨89, true, ((mkRat (21377) 125000))⟩,
    ⟨367, true, ((mkRat (31301) 200000))⟩,
    ⟨69, true, ((mkRat (42377) 250000))⟩,
    ⟨12, true, ((mkRat (401591) 1000000))⟩,
    ⟨23, true, ((mkRat (287951) 1000000))⟩,
    ⟨24, true, ((mkRat (251191) 500000))⟩,
    ⟨47, true, ((mkRat (18491) 40000))⟩,
    ⟨48, true, ((mkRat (203323) 1000000))⟩,
    ⟨39, true, ((mkRat (88877) 250000))⟩,
    ⟨57, true, ((mkRat (203937) 500000))⟩,
    ⟨357, true, ((mkRat (68501) 200000))⟩,
    ⟨19, true, ((mkRat (24457) 100000))⟩,
    ⟨13, true, ((mkRat (251191) 500000))⟩,
    ⟨469, true, ((mkRat (122757) 1000000))⟩,
    ⟨45, true, ((mkRat (309777) 1000000))⟩,
    ⟨359, false, ((mkRat (188751) 500000))⟩,
    ⟨15, true, ((mkRat (108597) 500000))⟩,
    ⟨489, true, ((mkRat (143341) 1000000))⟩,
    ⟨149, true, ((mkRat (499) 5000))⟩,
    ⟨379, true, ((mkRat (178939) 1000000))⟩,
    ⟨259, true, ((mkRat (2699) 25000))⟩,
    ⟨16, true, ((mkRat (73549) 250000))⟩,
    ⟨12, true, ((mkRat (201597) 500000))⟩,
    ⟨24, true, ((mkRat (251203) 500000))⟩,
    ⟨348, true, ((mkRat (329341) 1000000))⟩,
    ⟨15, true, ((mkRat (43587) 200000))⟩,
    ⟨17, true, ((mkRat (299369) 1000000))⟩,
    ⟨45, true, ((mkRat (154891) 500000))⟩,
    ⟨239, false, ((mkRat (206111) 500000))⟩,
    ⟨134, true, ((mkRat (131431) 1000000))⟩,
    ⟨235, true, ((mkRat (6377) 62500))⟩,
    ⟨78, true, ((mkRat (30047) 200000))⟩,
    ⟨459, true, ((mkRat (63829) 250000))⟩,
    ⟨479, true, ((mkRat (174447) 1000000))⟩,
    ⟨245, true, ((mkRat (99651) 1000000))⟩,
    ⟨257, true, ((mkRat (159579) 1000000))⟩,
    ⟨59, true, ((mkRat (55479) 250000))⟩,
    ⟨347, true, ((mkRat (28147) 62500))⟩,
    ⟨89, true, ((mkRat (107) 625))⟩,
    ⟨367, true, ((mkRat (156591) 1000000))⟩,
    ⟨69, true, ((mkRat (42379) 250000))⟩,
    ⟨12, true, ((mkRat (80787) 200000))⟩,
    ⟨24, true, ((mkRat (502433) 1000000))⟩,
    ⟨47, true, ((mkRat (11559) 25000))⟩,
    ⟨48, true, ((mkRat (102327) 500000))⟩,
    ⟨39, true, ((mkRat (88879) 250000))⟩,
    ⟨57, true, ((mkRat (101979) 250000))⟩,
    ⟨357, true, ((mkRat (342591) 1000000))⟩,
    ⟨19, true, ((mkRat (61167) 250000))⟩,
    ⟨13, true, ((mkRat (502433) 1000000))⟩,
    ⟨469, true, ((mkRat (122767) 1000000))⟩,
    ⟨45, true, ((mkRat (77447) 250000))⟩,
    ⟨359, false, ((mkRat (377491) 1000000))⟩,
    ⟨15, true, ((mkRat (109171) 500000))⟩,
    ⟨489, true, ((mkRat (71897) 500000))⟩,
    ⟨149, true, ((mkRat (99833) 1000000))⟩,
    ⟨379, true, ((mkRat (89477) 500000))⟩,
    ⟨259, true, ((mkRat (108017) 1000000))⟩,
    ⟨16, true, ((mkRat (294817) 1000000))⟩,
    ⟨24, true, ((mkRat (502439) 1000000))⟩,
    ⟨348, true, ((mkRat (164897) 500000))⟩,
    ⟨45, true, ((mkRat (30979) 100000))⟩,
    ⟨134, true, ((mkRat (65741) 500000))⟩,
    ⟨235, true, ((mkRat (102047) 1000000))⟩,
    ⟨78, true, ((mkRat (75123) 500000))⟩,
    ⟨459, true, ((mkRat (63831) 250000))⟩,
    ⟨479, true, ((mkRat (174449) 1000000))⟩,
    ⟨245, true, ((mkRat (99657) 1000000))⟩,
    ⟨257, true, ((mkRat (159607) 1000000))⟩,
    ⟨59, true, ((mkRat (221921) 1000000))⟩,
    ⟨347, true, ((mkRat (450363) 1000000))⟩,
    ⟨367, true, ((mkRat (78301) 500000))⟩,
    ⟨69, true, ((mkRat (84759) 500000))⟩,
    ⟨24, true, ((mkRat (502447) 1000000))⟩,
    ⟨47, true, ((mkRat (462371) 1000000))⟩,
    ⟨48, true, ((mkRat (205107) 1000000))⟩,
    ⟨39, true, ((mkRat (177759) 500000))⟩,
    ⟨57, true, ((mkRat (407921) 1000000))⟩,
    ⟨357, true, ((mkRat (171301) 500000))⟩,
    ⟨469, true, ((mkRat (12277) 100000))⟩,
    ⟨45, true, ((mkRat (9681) 31250))⟩,
    ⟨257, false, ((mkRat (381239) 1000000))⟩,
    ⟨489, true, ((mkRat (28789) 200000))⟩,
    ⟨259, false, ((mkRat (14597) 62500))⟩,
    ⟨379, true, ((mkRat (35791) 200000))⟩,
    ⟨259, true, ((mkRat (27007) 250000))⟩,
    ⟨348, true, ((mkRat (65989) 200000))⟩,
    ⟨134, true, ((mkRat (131499) 1000000))⟩,
    ⟨235, true, ((mkRat (2041) 20000))⟩,
    ⟨278, true, ((mkRat (25891) 250000))⟩,
    ⟨78, true, ((mkRat (150247) 1000000))⟩,
    ⟨245, true, ((mkRat (99659) 1000000))⟩,
    ⟨257, true, ((mkRat (39903) 250000))⟩,
    ⟨59, true, ((mkRat (110961) 500000))⟩,
    ⟨347, true, ((mkRat (90073) 200000))⟩,
    ⟨367, true, ((mkRat (156603) 1000000))⟩,
    ⟨69, true, ((mkRat (169519) 1000000))⟩,
    ⟨23, true, ((mkRat (5761) 20000))⟩,
    ⟨24, true, ((mkRat (502451) 1000000))⟩,
    ⟨47, true, ((mkRat (462373) 1000000))⟩,
    ⟨48, true, ((mkRat (102629) 500000))⟩,
    ⟨39, true, ((mkRat (355519) 1000000))⟩,
    ⟨357, true, ((mkRat (342603) 1000000))⟩,
    ⟨239, true, ((mkRat (26931) 125000))⟩,
    ⟨45, true, ((mkRat (309793) 1000000))⟩,
    ⟨489, true, ((mkRat (28799) 200000))⟩,
    ⟨279, true, ((mkRat (29473) 200000))⟩,
    ⟨379, true, ((mkRat (44739) 250000))⟩,
    ⟨259, true, ((mkRat (108031) 1000000))⟩,
    ⟨348, true, ((mkRat (65999) 200000))⟩,
    ⟨234, true, ((mkRat (39511) 100000))⟩,
    ⟨134, true, ((mkRat (26301) 200000))⟩,
    ⟨235, true, ((mkRat (102051) 1000000))⟩,
    ⟨249, true, ((mkRat (243211) 1000000))⟩,
    ⟨245, true, ((mkRat (4983) 50000))⟩,
    ⟨24, false, ((mkRat (998663) 1000000))⟩,
    ⟨23, true, ((mkRat (288051) 1000000))⟩,
    ⟨24, true, ((mkRat (502453) 1000000))⟩,
    ⟨247, true, ((mkRat (22601) 40000))⟩,
    ⟨13, true, ((mkRat (502453) 1000000))⟩]
theorem bittt_node_rpmpppmmmStage0Records_eq : bittt_node_rpmpppmmmStage0Records = bittt_node_rpmpppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpppmmmStage0Area0_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area1_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area2_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area3_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area4_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area5_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area6_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area7_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area8_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area9_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area10_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area11_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area12_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area13_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area14_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area15_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area16_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area17_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area18_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area19_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area20_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area21_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area22_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area23_checked :
    bittt_node_rpmpppmmmStage0.area.checkSlice .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records (276,2) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Area_checked :
    bittt_node_rpmpppmmmStage0.area.check .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 2)] bittt_node_rpmpppmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmmmStage0Area0_checked, bittt_node_rpmpppmmmStage0Area1_checked, bittt_node_rpmpppmmmStage0Area2_checked, bittt_node_rpmpppmmmStage0Area3_checked, bittt_node_rpmpppmmmStage0Area4_checked, bittt_node_rpmpppmmmStage0Area5_checked, bittt_node_rpmpppmmmStage0Area6_checked, bittt_node_rpmpppmmmStage0Area7_checked, bittt_node_rpmpppmmmStage0Area8_checked, bittt_node_rpmpppmmmStage0Area9_checked, bittt_node_rpmpppmmmStage0Area10_checked, bittt_node_rpmpppmmmStage0Area11_checked, bittt_node_rpmpppmmmStage0Area12_checked, bittt_node_rpmpppmmmStage0Area13_checked, bittt_node_rpmpppmmmStage0Area14_checked, bittt_node_rpmpppmmmStage0Area15_checked, bittt_node_rpmpppmmmStage0Area16_checked, bittt_node_rpmpppmmmStage0Area17_checked, bittt_node_rpmpppmmmStage0Area18_checked, bittt_node_rpmpppmmmStage0Area19_checked, bittt_node_rpmpppmmmStage0Area20_checked, bittt_node_rpmpppmmmStage0Area21_checked, bittt_node_rpmpppmmmStage0Area22_checked, bittt_node_rpmpppmmmStage0Area23_checked]

theorem bittt_node_rpmpppmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpppmmmStage0.coordinate.factors (8,4)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Factors_checked : bittt_node_rpmpppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmmmStage0Factors0_checked, bittt_node_rpmpppmmmStage0Factors1_checked]

def bittt_node_rpmpppmmmStage0CutData1 : List Cut := (bittt_node_rpmpppmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpppmmmStage0CutBox1 : Box := [((mkRat (21189) 50000), 1), ((mkRat (157341) 200000), (mkRat (998663) 1000000)), ((mkRat (288051) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (347) 500), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0CutData1 = some bittt_node_rpmpppmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0CutData2 : List Cut := (bittt_node_rpmpppmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpppmmmStage0CutBox2 : Box := [((mkRat (502453) 1000000), 1), ((mkRat (157341) 200000), (mkRat (998663) 1000000)), ((mkRat (288051) 1000000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), (mkRat (326609) 500000)), ((mkRat (867793) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (161879) 200000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmmmStage0CutBox1 bittt_node_rpmpppmmmStage0CutData2 = some bittt_node_rpmpppmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0CutData3 : List Cut := (bittt_node_rpmpppmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpppmmmStage0CutBox3 : Box := [((mkRat (502453) 1000000), 1), ((mkRat (157341) 200000), (mkRat (836879) 1000000)), ((mkRat (288051) 1000000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (203709) 1000000)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), (mkRat (326609) 500000)), ((mkRat (867793) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (289799) 500000)), ((mkRat (161879) 200000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmmmStage0CutBox2 bittt_node_rpmpppmmmStage0CutData3 = some bittt_node_rpmpppmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpppmmmStage0CutData4 : List Cut := (bittt_node_rpmpppmmmStage0.coordinate.updates.drop 15).take 1
def bittt_node_rpmpppmmmStage0CutBox4 : Box := [((mkRat (502453) 1000000), 1), ((mkRat (157341) 200000), (mkRat (836879) 1000000)), ((mkRat (288051) 1000000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (203709) 1000000)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), (mkRat (326609) 500000)), ((mkRat (867793) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (55097) 100000)), ((mkRat (161879) 200000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmmmStage0CutBox3 bittt_node_rpmpppmmmStage0CutData4 = some bittt_node_rpmpppmmmStage0CutBox4 := by
  decide +kernel

theorem bittt_node_rpmpppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0.coordinate.updates = some bittt_node_rpmpppmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpppmmmStage0CutData1 ++ (bittt_node_rpmpppmmmStage0CutData2 ++ (bittt_node_rpmpppmmmStage0CutData3 ++ (bittt_node_rpmpppmmmStage0CutData4)))
  have hUpdates : chunks = bittt_node_rpmpppmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpppmmmStage0CutBox4 = bittt_node_rpmpppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmmmStage0Input updates = some bittt_node_rpmpppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpppmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpppmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpppmmmStage0Cut3_checked (bittt_node_rpmpppmmmStage0Cut4_checked)))))

theorem bittt_node_rpmpppmmmStage0Coordinate_checked :
    bittt_node_rpmpppmmmStage0.coordinate.check .bittt bittt_node_rpmpppmmmStage0Input bittt_node_rpmpppmmmStage0Facts6 bittt_node_rpmpppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpppmmmStage0Factors_checked bittt_node_rpmpppmmmStage0Cuts_checked

theorem bittt_node_rpmpppmmmStage0_checked : bittt_node_rpmpppmmmStage0.check .bittt bittt_node_rpmpppmmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpppmmmStage0Signs_checked bittt_node_rpmpppmmmStage0Area_checked (bittt_node_rpmpppmmmStage0Records_eq ▸ bittt_node_rpmpppmmmStage0Coordinate_checked)

theorem bittt_node_rpmpppmmmEnd_checked : bittt_node_rpmpppmmmEnd.check .bittt [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmpppmmmStage0_checked
  decide +kernel

def bittt_node_rpmpppmmm : Branch :=
  .coordinateEnd bittt_node_rpmpppmmmEnd

theorem bittt_node_rpmpppmmm_checked : bittt_node_rpmpppmmm.check .bittt [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmpppmmmEnd.check .bittt [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true
  rw [bittt_node_rpmpppmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
