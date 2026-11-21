module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3153864091) 31250000000)),
    .box (0, 3, 9) true ((mkRat (-13590937397) 500000000000)),
    .box (0, 4, 5) false ((mkRat (-35828798087) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-18438282979) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-6653513747) 20000000000)),
    .box (0, 5, 8) true ((mkRat (2461225453) 125000000000)),
    .box (1, 2, 9) true ((mkRat (13079184313) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-18389820801) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-4800653917) 15625000000)),
    .box (1, 5, 8) true ((mkRat (-32893447169) 125000000000)),
    .box (1, 5, 9) true ((mkRat (-51139587423) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (822480201) 100000000000)),
    .box (2, 5, 7) false ((mkRat (59950961071) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (23983868803) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-36358919787) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-43538302041) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-180474913) 40000000000)),
    .box (3, 6, 8) false ((mkRat (6935759019) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-354994247283) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-1761050391) 125000000000)),
    .box (4, 6, 7) true ((mkRat (8152745329) 125000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (79895231523) 125000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (172632481861) 250000000000)),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (5304589) 31250000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (436003) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (183016832007) 200000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (35828798087) 200000000000))),
    (.floor (0, 4, 7) false, ((mkRat (142691836833) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (308971) 1000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (7039147163) 62500000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (36358919787) 125000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (52550551263) 62500000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (470491) 500000))),
    (.cap (0, 1, 5) false .box, ((mkRat (66514724143) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (470491) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (207086143159) 250000000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (79895231523) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30928567451) 31250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (9840120927) 12500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236417666519) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (29794532021) 31250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (25198107649) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (776923) 1000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (861043639487) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (43758634129) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (175033926879) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346621541153) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (781337700253) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (172632481861) 250000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [61, 28, 2], ⟨areaIndex (0, 3, 6), false, ((mkRat (169559) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [33, 2, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (177873) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [66, 8, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (717571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [8, 3, 0, 16, 67], ⟨areaIndex (0, 1, 5), true, ((mkRat (20497) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 14, 5, 11, 66], ⟨areaIndex (0, 2, 8), true, ((mkRat (334763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 16, 8, 13, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (96197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [11, 16, 8, 20, 67], ⟨areaIndex (0, 5, 8), true, ((mkRat (114949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [26, 9, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (61917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [41, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (3443) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [85, 83, 48, 7, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (759) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 29, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (13249) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [27, 16, 32, 8, 62], ⟨areaIndex (3, 5, 7), true, ((mkRat (85027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 7⟩), [48, 32, 29, 54, 76], ⟨areaIndex (1, 5, 6), true, ((mkRat (93673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 5, 8⟩), [51, 32, 88, 56, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (30113) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 10, 32, 4, 25, 8, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (82377) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [22, 18, 28, 82, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (5873) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [86, 18, 30, 11, 28, 14, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (128067) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [39, 18, 48, 11, 94, 84, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (131847) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [41, 2, 14, 28, 11, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (142097) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [49, 28, 89, 30, 40, 90, 80], ⟨areaIndex (1, 6, 7), true, ((mkRat (29681) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [86, 6, 7, 23, 1, 35, 61], ⟨areaIndex (2, 4, 5), true, ((mkRat (113243) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 6, 18, 35, 11, 38, 78], ⟨areaIndex (2, 5, 8), true, ((mkRat (14617) 100000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [98, 46, 49, 37, 92, 42, 72], ⟨areaIndex (3, 5, 9), true, ((mkRat (104983) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [28, 14, 9, 31, 2, 41, 61], ⟨areaIndex (4, 6, 8), true, ((mkRat (2711) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 16, 53, 13, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (11889) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 6, 81], ⟨areaIndex (0, 1, 2), true, ((mkRat (43747) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [66, 8, 83], ⟨areaIndex (3, 4, 5), false, ((mkRat (704321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [95, 8, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (317847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [89, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (178027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [100, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (290983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [101, 87, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (8831) 25000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 102, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (30489) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [93, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (13313) 40000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [90, 33, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (279673) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [94, 95, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (176457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 105, 2, 7, 86], ⟨areaIndex (3, 4, 6), true, ((mkRat (136959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 105, 2, 108, 31, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (152273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [61, 28, 105, 2, 109, 91, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (61607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [63, 34, 21, 79, 1, 69], ⟨areaIndex (0, 4, 9), false, ((mkRat (30231) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [63, 34, 21, 79, 4, 110, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (58351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [63, 34, 21, 79, 108, 31, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (371) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 96, 18, 2, 16, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (198591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 38, 15, 6, 107, 117, 44], ⟨areaIndex (3, 5, 9), true, ((mkRat (25051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 112, 83, 8, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (543801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 112, 83, 8, 61, 86], ⟨areaIndex (1, 3, 5), false, ((mkRat (6567) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 89, 16, 8, 11, 109], ⟨areaIndex (0, 5, 8), true, ((mkRat (118007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 89, 16, 8, 1, 86, 88], ⟨areaIndex (1, 4, 5), true, ((mkRat (49909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [67, 89, 16, 8, 63, 71], ⟨areaIndex (1, 5, 7), false, ((mkRat (405217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 89, 16, 8, 18, 43, 115], ⟨areaIndex (5, 6, 8), true, ((mkRat (118543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 47, 102, 107, 1, 86, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (49311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 114, 18, 87, 17, 50, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (28613) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [122, 95, 90, 28, 88, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (106971) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [122, 95, 90, 28, 127, 42, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (120469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 2, 3, false⟩, [125, 119, 97, 90, 110, 35, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (151767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 111, 110, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (3013) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [125, 57, 34, 111, 124, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (295281) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [104, 48, 95, 113, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (93079) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [104, 48, 95, 113, 7, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (158241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [73, 52, 46, 42, 28, 30, 97], ⟨areaIndex (1, 6, 9), true, ((mkRat (100359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 120, 86, 124, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (99913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 119, 129, 48, 7, 8, 106], ⟨areaIndex (0, 3, 6), true, ((mkRat (333257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 119, 129, 48, 124, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (4319) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [133, 128, 130, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (65471) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 134], ⟨areaIndex (0, 3, 6), false, ((mkRat (10341) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [99, 6, 123], ⟨areaIndex (0, 2, 8), true, ((mkRat (357177) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [114, 135, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (201757) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [131, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (337767) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [139, 136, 128], ⟨areaIndex (1, 5, 9), true, ((mkRat (161393) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [113, 95, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (180903) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 118], ⟨areaIndex (3, 4, 8), true, ((mkRat (3809) 12500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 114, 126], ⟨areaIndex (4, 5, 8), true, ((mkRat (45477) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 130, 128], ⟨areaIndex (4, 5, 9), true, ((mkRat (327921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [86, 138, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (27843) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [147, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (140687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [150, 83, 48, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (158857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 124, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (10691) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [146, 16, 49, 8, 121], ⟨areaIndex (3, 5, 7), true, ((mkRat (90281) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 106, 32, 4, 25, 8, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (172369) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [144, 18, 28, 142, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (155939) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [146, 18, 48, 11, 150, 123, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (71073) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [147, 134, 143, 28, 11, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (32089) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [151, 6, 7, 23, 1, 35, 61], ⟨areaIndex (2, 4, 5), true, ((mkRat (1774) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 6, 18, 35, 11, 38, 141], ⟨areaIndex (2, 5, 8), true, ((mkRat (29959) 200000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [159, 46, 49, 132, 155, 42, 72], ⟨areaIndex (3, 5, 9), true, ((mkRat (128019) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [151, 57, 42, 32, 137, 154, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (122439) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 16, 118, 13, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (121951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [155, 6, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (358369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [154, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (183281) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [161, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (314019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [114, 152, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (40413) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 163, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (307951) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [156, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (341939) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [157, 28, 139], ⟨areaIndex (1, 3, 5), true, ((mkRat (343121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [150, 157, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (374361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 166, 162, 132], ⟨areaIndex (3, 5, 9), true, ((mkRat (71067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 170, 8, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (504861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 138, 134, 7, 151], ⟨areaIndex (3, 4, 6), true, ((mkRat (28053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 138, 134, 167, 31, 147], ⟨areaIndex (4, 6, 8), true, ((mkRat (33127) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 158, 18, 134, 16, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (50569) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 171, 83, 8, 61, 151], ⟨areaIndex (1, 3, 5), false, ((mkRat (656421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 154, 16, 8, 11, 168], ⟨areaIndex (0, 5, 8), true, ((mkRat (118369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 154, 16, 8, 1, 151, 153], ⟨areaIndex (1, 4, 5), true, ((mkRat (25069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 154, 16, 8, 18, 43, 140], ⟨areaIndex (5, 6, 8), true, ((mkRat (3733) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 175, 18, 152, 17, 149, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (60047) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [177, 157, 139, 28, 153, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (109197) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [177, 157, 139, 28, 31, 147, 148], ⟨areaIndex (4, 6, 8), true, ((mkRat (83097) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [177, 157, 139, 28, 137, 42, 149], ⟨areaIndex (4, 6, 9), true, ((mkRat (127779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 145, 169, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (60783) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [125, 57, 34, 145, 179, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (590509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [125, 57, 34, 145, 31, 148, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (124077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [104, 48, 157, 174, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (46623) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [104, 48, 157, 174, 7, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (19893) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 187, 47, 42, 28, 30, 158], ⟨areaIndex (1, 6, 9), true, ((mkRat (50979) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 172, 151, 179, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 176, 182, 48, 7, 8, 165], ⟨areaIndex (0, 3, 6), true, ((mkRat (67677) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 176, 182, 48, 179, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (27141) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [186, 181, 184, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (2082) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 188], ⟨areaIndex (0, 3, 6), false, ((mkRat (66149) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [160, 6, 178], ⟨areaIndex (0, 2, 8), true, ((mkRat (90291) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [172, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (164067) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [183, 189, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (209169) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [157, 28, 193], ⟨areaIndex (1, 3, 5), true, ((mkRat (34371) 100000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [193, 190, 181], ⟨areaIndex (1, 5, 9), true, ((mkRat (41327) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [174, 157, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (375411) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 187], ⟨areaIndex (3, 4, 8), true, ((mkRat (310077) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 183, 180], ⟨areaIndex (4, 5, 8), true, ((mkRat (7573) 20000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 184, 181], ⟨areaIndex (4, 5, 9), true, ((mkRat (340873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [151, 192, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (17629) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [202, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (28261) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [205, 83, 48, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (79677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 179, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (26743) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [199, 16, 32, 8, 173], ⟨areaIndex (3, 5, 7), true, ((mkRat (38231) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 165, 32, 4, 25, 8, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (5419) 31250))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [169, 18, 28, 196, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (31371) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [201, 18, 48, 11, 205, 178, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (36011) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [202, 188, 198, 28, 11, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (3259) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 6, 18, 35, 11, 38, 195], ⟨areaIndex (2, 5, 8), true, ((mkRat (14987) 100000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [206, 57, 42, 32, 191, 209, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (123979) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 7), [103, 194, 25, 18, 164, 213, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (180207) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 16, 187, 13, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (122589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [210, 6, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (22463) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [209, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (75431) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [183, 207, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (104637) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 217, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (308589) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [211, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (68571) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [216, 24, 213], ⟨areaIndex (1, 2, 8), true, ((mkRat (436157) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [212, 28, 193], ⟨areaIndex (1, 3, 5), true, ((mkRat (43201) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [205, 212, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (94519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 197, 215, 185], ⟨areaIndex (3, 5, 9), true, ((mkRat (3617) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 224, 8, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (251187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 192, 188, 7, 206], ⟨areaIndex (3, 4, 6), true, ((mkRat (70627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 192, 188, 220, 31, 202], ⟨areaIndex (4, 6, 8), true, ((mkRat (168197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 213, 18, 188, 16, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (202351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 225, 83, 8, 61, 206], ⟨areaIndex (1, 3, 5), false, ((mkRat (656363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 209, 16, 8, 11, 221], ⟨areaIndex (0, 5, 8), true, ((mkRat (29611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 209, 16, 8, 1, 206, 208], ⟨areaIndex (1, 4, 5), true, ((mkRat (100357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 209, 16, 8, 18, 43, 194], ⟨areaIndex (5, 6, 8), true, ((mkRat (7483) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 229, 18, 207, 17, 204, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (30397) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [231, 212, 193, 28, 208, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (218601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [231, 212, 193, 28, 31, 202, 203], ⟨areaIndex (4, 6, 8), true, ((mkRat (84689) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [231, 212, 193, 28, 191, 42, 204], ⟨areaIndex (4, 6, 9), true, ((mkRat (129739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 200, 222, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [125, 57, 34, 200, 233, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (1181) 2000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [125, 57, 34, 200, 31, 203, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (125779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [104, 48, 212, 228, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (186591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [104, 48, 212, 228, 7, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (79707) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 241, 47, 42, 28, 30, 213], ⟨areaIndex (1, 6, 9), true, ((mkRat (102291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 226, 206, 233, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 230, 236, 48, 7, 8, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (13589) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 230, 236, 48, 233, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (54297) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [240, 235, 238, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (66933) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [214, 6, 232], ⟨areaIndex (0, 2, 8), true, ((mkRat (180657) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [226, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (8267) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [237, 243, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (13181) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [212, 28, 247], ⟨areaIndex (1, 3, 5), true, ((mkRat (172819) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [247, 213, 234], ⟨areaIndex (1, 5, 8), true, ((mkRat (48909) 125000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [247, 244, 235], ⟨areaIndex (1, 5, 9), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [228, 212, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (189149) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 241], ⟨areaIndex (3, 4, 8), true, ((mkRat (311779) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 237, 234], ⟨areaIndex (4, 5, 8), true, ((mkRat (191053) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 238, 235], ⟨areaIndex (4, 5, 9), true, ((mkRat (344327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [206, 246, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (8841) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [256, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (141501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [259, 83, 48, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (15947) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 233, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (106983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [252, 16, 32, 8, 227], ⟨areaIndex (3, 5, 7), true, ((mkRat (96229) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 219, 32, 4, 25, 8, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (34891) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 11, 253, 4, 223, 8, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (150367) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [222, 18, 28, 249, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (6279) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [255, 18, 48, 11, 259, 232, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (144453) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [256, 242, 251, 28, 11, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (81813) 500000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [260, 57, 42, 32, 245, 263, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (124193) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 7), [103, 248, 25, 18, 218, 268, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (1447) 8000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 16, 241, 13, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (122791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [264, 6, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (72091) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [263, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (189229) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 271, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (308791) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [266, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (13719) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [270, 24, 268], ⟨areaIndex (1, 2, 8), true, ((mkRat (437501) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [259, 267, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (378909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 250, 269, 239], ⟨areaIndex (3, 5, 9), true, ((mkRat (145067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 246, 242, 7, 260], ⟨areaIndex (3, 4, 6), true, ((mkRat (70763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 268, 18, 242, 16, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (202373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 277, 83, 8, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (258903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 277, 83, 8, 61, 260], ⟨areaIndex (1, 3, 5), false, ((mkRat (131269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 263, 16, 8, 11, 274], ⟨areaIndex (0, 5, 8), true, ((mkRat (29617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 263, 16, 8, 1, 260, 262], ⟨areaIndex (1, 4, 5), true, ((mkRat (100381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 263, 16, 8, 18, 43, 248], ⟨areaIndex (5, 6, 8), true, ((mkRat (119801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 237, 18, 261, 17, 258, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (121987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [282, 267, 247, 28, 262, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (10931) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [282, 267, 247, 28, 31, 256, 257], ⟨areaIndex (4, 6, 8), true, ((mkRat (85081) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [282, 267, 247, 28, 245, 42, 258], ⟨areaIndex (4, 6, 9), true, ((mkRat (65127) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 254, 275, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (24337) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [125, 57, 34, 254, 284, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (590497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [125, 57, 34, 254, 31, 257, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (5047) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [104, 48, 267, 279, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (186619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [104, 48, 267, 279, 7, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (159489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 292, 47, 42, 28, 30, 268], ⟨areaIndex (1, 6, 9), true, ((mkRat (102381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 278, 260, 284, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (6281) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 280, 287, 48, 7, 8, 273], ⟨areaIndex (0, 3, 6), true, ((mkRat (339903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 280, 287, 48, 284, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (27151) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [291, 286, 289, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (33507) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [265, 6, 283], ⟨areaIndex (0, 2, 8), true, ((mkRat (72367) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [278, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (331067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [288, 294, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (422651) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [298, 268, 285], ⟨areaIndex (1, 5, 8), true, ((mkRat (392031) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [298, 295, 286], ⟨areaIndex (1, 5, 9), true, ((mkRat (83243) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [279, 267, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (378979) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 292], ⟨areaIndex (3, 4, 8), true, ((mkRat (12487) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 288, 285], ⟨areaIndex (4, 5, 8), true, ((mkRat (382963) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 289, 286], ⟨areaIndex (4, 5, 9), true, ((mkRat (345241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [260, 297, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (141553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [306, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (141547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [309, 83, 48, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (19937) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 284, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (53493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [305, 16, 49, 8, 281], ⟨areaIndex (3, 5, 7), true, ((mkRat (192711) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 273, 32, 4, 25, 8, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (21823) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 11, 303, 4, 276, 8, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (6023) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [275, 18, 28, 300, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (157047) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [305, 18, 48, 11, 309, 283, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (2891) 20000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [306, 293, 302, 28, 11, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (163791) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [310, 57, 42, 32, 296, 313, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (62119) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 7), [103, 299, 25, 18, 272, 318, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (9059) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 16, 292, 13, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (61419) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [314, 6, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (45073) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [313, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (378711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 321, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (154419) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [316, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (343047) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [320, 24, 318], ⟨areaIndex (1, 2, 8), true, ((mkRat (437971) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [309, 317, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 301, 319, 290], ⟨areaIndex (3, 5, 9), true, ((mkRat (72563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 297, 293, 7, 310], ⟨areaIndex (3, 4, 6), true, ((mkRat (14157) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 318, 18, 293, 16, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (202379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 327, 83, 8, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (129403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 327, 83, 8, 61, 310], ⟨areaIndex (1, 3, 5), false, ((mkRat (32817) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 313, 16, 8, 11, 324], ⟨areaIndex (0, 5, 8), true, ((mkRat (59237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 313, 16, 8, 1, 310, 312], ⟨areaIndex (1, 4, 5), true, ((mkRat (100387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 313, 16, 8, 18, 43, 299], ⟨areaIndex (5, 6, 8), true, ((mkRat (5991) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 288, 18, 311, 17, 308, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (30523) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [332, 317, 298, 28, 312, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (1749) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [332, 317, 298, 28, 31, 306, 307], ⟨areaIndex (4, 6, 8), true, ((mkRat (10647) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [332, 317, 298, 28, 296, 42, 308], ⟨areaIndex (4, 6, 9), true, ((mkRat (16299) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 304, 325, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [125, 57, 34, 304, 334, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (18453) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [125, 57, 34, 304, 31, 307, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (63137) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [104, 48, 317, 329, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (186623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [104, 48, 317, 329, 7, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (159501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 342, 47, 42, 28, 30, 318], ⟨areaIndex (1, 6, 9), true, ((mkRat (102403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 328, 310, 334, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 330, 337, 48, 7, 8, 323], ⟨areaIndex (0, 3, 6), true, ((mkRat (16997) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 330, 337, 48, 334, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (54303) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [341, 336, 339, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (16759) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [315, 6, 333], ⟨areaIndex (0, 2, 8), true, ((mkRat (362049) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [328, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (165563) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [338, 344, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (422853) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [348, 318, 335], ⟨areaIndex (1, 5, 8), true, ((mkRat (392217) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [348, 345, 336], ⟨areaIndex (1, 5, 9), true, ((mkRat (333101) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [329, 317, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (4739) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 342], ⟨areaIndex (3, 4, 8), true, ((mkRat (156137) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 338, 335], ⟨areaIndex (4, 5, 8), true, ((mkRat (95793) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 339, 336], ⟨areaIndex (4, 5, 9), true, ((mkRat (86371) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [310, 347, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (5663) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [356, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (70779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [359, 83, 48, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (79751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 334, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (106987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [355, 16, 49, 8, 331], ⟨areaIndex (3, 5, 7), true, ((mkRat (24101) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 11, 353, 4, 326, 8, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (150639) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [325, 18, 28, 350, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (157079) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [355, 18, 48, 11, 359, 333, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (14457) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [356, 343, 352, 28, 11, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (163829) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [360, 57, 42, 32, 346, 363, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (62127) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 7), [103, 349, 25, 18, 322, 367, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (90617) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 16, 342, 13, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (2457) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [363, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (47351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 370, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (6177) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [365, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (343079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [369, 24, 367], ⟨areaIndex (1, 2, 8), true, ((mkRat (438063) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [359, 366, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (75829) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 351, 368, 340], ⟨areaIndex (3, 5, 9), true, ((mkRat (145141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 347, 343, 7, 360], ⟨areaIndex (3, 4, 6), true, ((mkRat (141579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 367, 18, 343, 16, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (10119) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 375, 83, 8, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (51757) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 375, 83, 8, 61, 360], ⟨areaIndex (1, 3, 5), false, ((mkRat (656339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 363, 16, 8, 11, 372], ⟨areaIndex (0, 5, 8), true, ((mkRat (4739) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 363, 16, 8, 1, 360, 362], ⟨areaIndex (1, 4, 5), true, ((mkRat (25097) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 363, 16, 8, 18, 43, 349], ⟨areaIndex (5, 6, 8), true, ((mkRat (59913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 338, 18, 361, 17, 358, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (3053) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [380, 366, 348, 28, 362, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (218627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [380, 366, 348, 28, 31, 356, 357], ⟨areaIndex (4, 6, 8), true, ((mkRat (170399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [380, 366, 348, 28, 346, 42, 358], ⟨areaIndex (4, 6, 9), true, ((mkRat (32607) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 354, 373, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [125, 57, 34, 354, 31, 357, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (63149) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [104, 48, 366, 377, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (2916) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [104, 48, 366, 377, 7, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (159503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 389, 47, 42, 28, 30, 367], ⟨areaIndex (1, 6, 9), true, ((mkRat (12801) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 376, 360, 382, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (20101) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 378, 385, 48, 7, 8, 371], ⟨areaIndex (0, 3, 6), true, ((mkRat (21247) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [341, 384, 387, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (134083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [364, 6, 381], ⟨areaIndex (0, 2, 8), true, ((mkRat (181057) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [376, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (331141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [386, 391, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (211451) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [348, 367, 383], ⟨areaIndex (1, 5, 8), true, ((mkRat (392261) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [348, 392, 384], ⟨areaIndex (1, 5, 9), true, ((mkRat (166567) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [377, 366, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379149) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 389], ⟨areaIndex (3, 4, 8), true, ((mkRat (156149) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 386, 383], ⟨areaIndex (4, 5, 8), true, ((mkRat (15329) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 387, 384], ⟨areaIndex (4, 5, 9), true, ((mkRat (86387) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [360, 394, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (141581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [402, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (141561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [405, 83, 48, 7, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (9969) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [401, 16, 49, 8, 379], ⟨areaIndex (3, 5, 7), true, ((mkRat (192829) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 11, 399, 4, 374, 8, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (150653) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [373, 18, 28, 396, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (15709) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [401, 18, 48, 11, 405, 381, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (5783) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [402, 390, 398, 28, 11, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (163839) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [406, 57, 42, 32, 393, 408, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (124257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [409, 6, 381], ⟨areaIndex (0, 2, 8), true, ((mkRat (22633) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [408, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (378829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [410, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (34309) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [405, 411, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (94789) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 397, 413, 388], ⟨areaIndex (3, 5, 9), true, ((mkRat (72573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 394, 390, 7, 406], ⟨areaIndex (3, 4, 6), true, ((mkRat (70791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 417, 83, 8, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (517559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 408, 16, 8, 18, 43, 395], ⟨areaIndex (5, 6, 8), true, ((mkRat (119827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 386, 18, 407, 17, 404, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (122127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [380, 411, 348, 28, 31, 402, 403], ⟨areaIndex (4, 6, 8), true, ((mkRat (170411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [380, 411, 348, 28, 393, 42, 404], ⟨areaIndex (4, 6, 9), true, ((mkRat (130437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 400, 416, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (60849) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [125, 57, 34, 400, 31, 403, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (3947) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 426, 47, 42, 28, 30, 412], ⟨areaIndex (1, 6, 9), true, ((mkRat (102409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [75, 58, 47, 418, 394, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (126129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 378, 385, 48, 7, 8, 415], ⟨areaIndex (0, 3, 6), true, ((mkRat (67991) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [418, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (165573) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [348, 427, 422], ⟨areaIndex (1, 5, 9), true, ((mkRat (166571) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [419, 411, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379157) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 426], ⟨areaIndex (3, 4, 8), true, ((mkRat (19519) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 423, 421], ⟨areaIndex (4, 5, 8), true, ((mkRat (191619) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 424, 422], ⟨areaIndex (4, 5, 9), true, ((mkRat (86391) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [406, 429, 28, 7, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (141583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [433, 1, 31, 7, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (70781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [432, 16, 49, 8, 420], ⟨areaIndex (3, 5, 7), true, ((mkRat (38567) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [416, 18, 28, 414, 24, 11, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (157093) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [432, 18, 48, 11, 436, 381, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (2259) 15625))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [437, 57, 42, 32, 393, 438, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (62129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [438, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (75767) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [439, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (343093) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [436, 440, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 430, 441, 425], ⟨areaIndex (3, 5, 9), true, ((mkRat (145147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 444, 83, 8, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (129389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 423, 18, 407, 17, 435, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (122129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [380, 440, 348, 28, 31, 433, 434], ⟨areaIndex (4, 6, 8), true, ((mkRat (85207) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [380, 440, 348, 28, 393, 42, 435], ⟨areaIndex (4, 6, 9), true, ((mkRat (3261) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [125, 57, 34, 431, 443, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 378, 385, 48, 7, 8, 442], ⟨areaIndex (0, 3, 6), true, ((mkRat (84989) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [445, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (331147) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [116, 449, 428], ⟨areaIndex (0, 4, 6), false, ((mkRat (249603) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [348, 427, 447], ⟨areaIndex (1, 5, 9), true, ((mkRat (41643) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 448, 421], ⟨areaIndex (4, 5, 8), true, ((mkRat (383241) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 449, 447], ⟨areaIndex (4, 5, 9), true, ((mkRat (345569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [444, 16, 49, 8, 446], ⟨areaIndex (3, 5, 7), true, ((mkRat (48209) 250000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [437, 57, 42, 32, 393, 457, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (124259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [457, 8, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (94709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 6, 81, 452, 458, 450], ⟨areaIndex (3, 5, 9), true, ((mkRat (36287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 448, 18, 407, 17, 456, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (12213) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [125, 57, 34, 454, 31, 455, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (63153) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [460, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (82787) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 449, 461], ⟨areaIndex (4, 5, 9), true, ((mkRat (34557) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 459 (0, 3, 7) true, [((mkRat (-94709) 250000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 6 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 455 (4, 5, 8) true, [((mkRat (-383241) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 462 (4, 8, 9) false, [((mkRat (-63153) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 47 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 451 (0, 3, 6) true, [((mkRat (-84989) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 463 (0, 3, 9) true, [((mkRat (-82787) 250000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 446 (0, 4, 5) false, [((mkRat (129389) 250000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 453 (0, 4, 6) false, [((mkRat (249603) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 32 (1, 5, 7) true, [((mkRat (-347) 500), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 464 (4, 5, 9) true, [((mkRat (-34557) 100000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 31 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 28 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 48 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 49 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 9, true, ((mkRat (472623) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (10901) 25000))⟩,
    ⟨2, 10, true, ((mkRat (266271) 500000))⟩,
    ⟨3, 13, false, ((mkRat (419187) 500000))⟩,
    ⟨4, 12, false, ((mkRat (108213) 125000))⟩,
    ⟨5, 13, false, ((mkRat (817263) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (365411) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (192223) 500000))⟩,
    ⟨8, 4, false, ((mkRat (281499) 500000))⟩,
    ⟨9, 6, false, ((mkRat (651607) 1000000))⟩,
    ⟨10, 0, true, ((mkRat (71937) 100000))⟩,
    ⟨11, 12, true, ((mkRat (128979) 250000))⟩,
    ⟨12, 11, true, ((mkRat (749423) 1000000))⟩,
    ⟨13, 0, false, ((mkRat (117579) 125000))⟩,
    ⟨4, 12, false, ((mkRat (429369) 500000))⟩,
    ⟨14, 7, false, ((mkRat (715047) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (408433) 500000))⟩,
    ⟨7, 13, true, ((mkRat (384841) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (651551) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (128993) 250000))⟩,
    ⟨15, 3, true, ((mkRat (98869) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (532579) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (171737) 200000))⟩,
    ⟨16, 6, true, ((mkRat (15291) 62500))⟩,
    ⟨14, 7, false, ((mkRat (178753) 250000))⟩,
    ⟨17, 5, false, ((mkRat (42651) 200000))⟩,
    ⟨17, 8, true, ((mkRat (112649) 125000))⟩,
    ⟨11, 12, true, ((mkRat (516001) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (39853) 100000))⟩],
    [((mkRat (71937) 100000), (mkRat (117579) 125000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651551) 1000000)), ((mkRat (365411) 1000000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (532579) 1000000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (516001) 1000000), (mkRat (171737) 200000)), ((mkRat (384841) 1000000), (mkRat (408433) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-10574837997) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-852585339) 20000000000)),
    .box (0, 4, 5) false ((mkRat (-7165998239) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-4615955917) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-34196361437) 100000000000)),
    .box (0, 5, 8) true ((mkRat (3883757107) 200000000000)),
    .box (1, 2, 9) true ((mkRat (175885323) 15625000000)),
    .box (1, 3, 5) false ((mkRat (-2495384103) 15625000000)),
    .box (1, 5, 7) true ((mkRat (-158594360787) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-27629567359) 100000000000)),
    .box (1, 5, 9) true ((mkRat (-62418037959) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (4421941179) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (28860869747) 500000000000)),
    .box (2, 6, 7) false ((mkRat (3978577399) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-293135070141) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-43879682709) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-1556748069) 100000000000)),
    .box (3, 6, 8) false ((mkRat (60694037197) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-178418227277) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-23070664833) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (6281934799) 100000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (19965458829) 31250000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (345248616493) 500000000000)),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (71937) 100000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (1099988667) 6250000000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (37119563937) 100000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (10901) 25000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (18301823817) 20000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (7165998239) 40000000000))),
    (.floor (0, 4, 7) false, ((mkRat (142698236833) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (79881) 250000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (56482541319) 500000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (293135070141) 1000000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (13132751247) 15625000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (117579) 125000))),
    (.cap (0, 1, 5) false .box, ((mkRat (33098370921) 62500000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (117579) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (51752279271) 62500000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (19965458829) 31250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494855153847) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (49200396487) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (472286186577) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953272236613) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (806203297413) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (776923) 1000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (861006639487) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (700109399913) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (350051279127) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346621541153) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (390654704453) 500000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (345248616493) 500000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [61, 28, 2], ⟨areaIndex (0, 3, 6), false, ((mkRat (335817) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [66, 9, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (717561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [9, 3, 0, 17, 67], ⟨areaIndex (0, 1, 5), true, ((mkRat (83487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 15, 6, 12, 66], ⟨areaIndex (0, 2, 8), true, ((mkRat (167891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [8, 17, 9, 14, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (192399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [12, 17, 9, 20, 67], ⟨areaIndex (0, 5, 8), true, ((mkRat (114949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [26, 10, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (123981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [41, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (27549) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [84, 82, 48, 8, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (151843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 29, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (105997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [27, 17, 32, 9, 62], ⟨areaIndex (3, 5, 7), true, ((mkRat (170871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 7⟩), [48, 32, 29, 54, 76], ⟨areaIndex (1, 5, 6), true, ((mkRat (93677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 5, 8⟩), [51, 32, 87, 56, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (60229) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 11, 32, 5, 25, 9, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (32963) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [22, 19, 28, 81, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (73497) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [85, 19, 30, 12, 28, 15, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (129303) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [39, 19, 48, 12, 93, 83, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (132307) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [41, 2, 15, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (144851) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [49, 28, 88, 30, 40, 89, 79], ⟨areaIndex (1, 6, 7), true, ((mkRat (29703) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [85, 7, 8, 23, 1, 35, 61], ⟨areaIndex (2, 4, 5), true, ((mkRat (14161) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 78], ⟨areaIndex (2, 5, 8), true, ((mkRat (147607) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [97, 46, 49, 37, 91, 42, 72], ⟨areaIndex (3, 5, 9), true, ((mkRat (104999) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [28, 15, 10, 31, 2, 41, 61], ⟨areaIndex (4, 6, 8), true, ((mkRat (55689) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [82, 59, 17, 53, 14, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (59449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 7, 80], ⟨areaIndex (0, 1, 2), true, ((mkRat (176487) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [66, 9, 82], ⟨areaIndex (3, 4, 5), false, ((mkRat (88039) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [94, 9, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (318307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [88, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (356871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [99, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (290999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [100, 86, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (356221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 101, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (152449) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [92, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (166497) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [89, 33, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (279677) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [93, 94, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (35461) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 104, 2, 8, 85], ⟨areaIndex (3, 4, 6), true, ((mkRat (137087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 104, 2, 107, 31, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (76913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [61, 28, 104, 2, 108, 90, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [63, 34, 21, 4, 1, 69], ⟨areaIndex (0, 4, 9), false, ((mkRat (377789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [63, 34, 21, 4, 5, 109, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (14591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [63, 34, 21, 4, 107, 31, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (7439) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 95, 19, 2, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (100017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 38, 16, 7, 106, 116, 44], ⟨areaIndex (3, 5, 9), true, ((mkRat (5011) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 111, 82, 9, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (542101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 111, 82, 9, 61, 85], ⟨areaIndex (1, 3, 5), false, ((mkRat (656443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 88, 17, 9, 12, 108], ⟨areaIndex (0, 5, 8), true, ((mkRat (118009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 88, 17, 9, 1, 85, 87], ⟨areaIndex (1, 4, 5), true, ((mkRat (99821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [67, 88, 17, 9, 63, 71], ⟨areaIndex (1, 5, 7), false, ((mkRat (405083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 88, 17, 9, 19, 43, 114], ⟨areaIndex (5, 6, 8), true, ((mkRat (59273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 47, 101, 106, 1, 85, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (12329) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 113, 19, 86, 18, 50, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (14307) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [121, 94, 89, 28, 87, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (213989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [121, 94, 89, 28, 126, 42, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (60243) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 2, 3, false⟩, [124, 118, 96, 89, 109, 35, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (30451) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 110, 109, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (120549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [124, 57, 34, 110, 123, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (147619) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 94, 112, 0, 1, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (95053) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 94, 112, 8, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (3957) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [73, 52, 46, 42, 28, 30, 96], ⟨areaIndex (1, 6, 9), true, ((mkRat (50187) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 119, 85, 123, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (99917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 118, 128, 48, 8, 9, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (334883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 118, 128, 48, 123, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (27041) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [132, 127, 129, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (130953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 133], ⟨areaIndex (0, 3, 6), false, ((mkRat (328763) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [98, 7, 122], ⟨areaIndex (0, 2, 8), true, ((mkRat (44827) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [113, 134, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (202553) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [130, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (67651) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [138, 135, 127], ⟨areaIndex (1, 5, 9), true, ((mkRat (161497) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [112, 94, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (181197) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (4766) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 113, 125], ⟨areaIndex (4, 5, 8), true, ((mkRat (91343) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 129, 127], ⟨areaIndex (4, 5, 9), true, ((mkRat (163971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [85, 137, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (69757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [146, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (140747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [149, 82, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (158943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 123, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (26729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [145, 17, 49, 9, 120], ⟨areaIndex (3, 5, 7), true, ((mkRat (181229) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 105, 32, 5, 25, 9, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (86257) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [143, 19, 28, 141, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (78107) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [145, 19, 48, 12, 149, 122, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (71141) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [146, 133, 142, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (161869) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [150, 7, 8, 23, 1, 35, 61], ⟨areaIndex (2, 4, 5), true, ((mkRat (22717) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 140], ⟨areaIndex (2, 5, 8), true, ((mkRat (75387) 500000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [158, 46, 49, 131, 154, 42, 72], ⟨areaIndex (3, 5, 9), true, ((mkRat (32017) 250000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [150, 57, 42, 32, 136, 153, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (122537) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [82, 59, 17, 117, 14, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (30499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [153, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (367229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [160, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (78517) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [113, 151, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (405769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 162, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (76999) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [155, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (171107) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [156, 28, 138], ⟨areaIndex (1, 3, 5), true, ((mkRat (171723) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [149, 156, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (93699) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 164, 161, 131], ⟨areaIndex (3, 5, 9), true, ((mkRat (142181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 168, 9, 80, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (252093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 137, 133, 8, 150], ⟨areaIndex (3, 4, 6), true, ((mkRat (140583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 137, 133, 165, 31, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (83387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 157, 19, 133, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (203203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 169, 82, 9, 61, 150], ⟨areaIndex (1, 3, 5), false, ((mkRat (4101) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 153, 17, 9, 12, 166], ⟨areaIndex (0, 5, 8), true, ((mkRat (947) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 153, 17, 9, 1, 150, 152], ⟨areaIndex (1, 4, 5), true, ((mkRat (25071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 153, 17, 9, 19, 43, 139], ⟨areaIndex (5, 6, 8), true, ((mkRat (119457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 173, 19, 151, 18, 148, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (120101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [175, 156, 138, 28, 152, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (54623) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [175, 156, 138, 28, 136, 42, 148], ⟨areaIndex (4, 6, 9), true, ((mkRat (127799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 144, 167, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [124, 57, 34, 144, 177, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (590423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [124, 57, 34, 144, 31, 147, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (24853) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 156, 172, 0, 1, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (190473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 156, 172, 8, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (31847) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 184, 47, 42, 28, 30, 157], ⟨areaIndex (1, 6, 9), true, ((mkRat (25537) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 170, 150, 177, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (50191) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 174, 180, 48, 8, 9, 163], ⟨areaIndex (0, 3, 6), true, ((mkRat (339451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 174, 180, 48, 177, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (108689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [183, 179, 181, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (6663) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 185], ⟨areaIndex (0, 3, 6), false, ((mkRat (657159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [159, 7, 176], ⟨areaIndex (0, 2, 8), true, ((mkRat (362149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [170, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (328181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [173, 186, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (419009) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [156, 28, 190], ⟨areaIndex (1, 3, 5), true, ((mkRat (343971) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [190, 187, 179], ⟨areaIndex (1, 5, 9), true, ((mkRat (165469) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [172, 156, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (75173) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 184], ⟨areaIndex (3, 4, 8), true, ((mkRat (62053) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 173, 178], ⟨areaIndex (4, 5, 8), true, ((mkRat (379231) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 181, 179], ⟨areaIndex (4, 5, 9), true, ((mkRat (3409) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [150, 189, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (70633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [199, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (141351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [202, 82, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (79711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 177, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (53489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [196, 17, 32, 9, 171], ⟨areaIndex (3, 5, 7), true, ((mkRat (191459) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 163, 32, 5, 25, 9, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (86769) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [167, 19, 28, 193, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (31411) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [198, 19, 48, 12, 202, 176, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (36039) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [199, 185, 195, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (164297) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 192], ⟨areaIndex (2, 5, 8), true, ((mkRat (75429) 500000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [203, 57, 42, 32, 188, 206, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (124031) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [82, 59, 17, 184, 14, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (6131) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [207, 7, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (179769) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [206, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (377459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [173, 204, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (104799) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 213, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (15431) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [208, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (68611) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [209, 28, 190], ⟨areaIndex (1, 3, 5), true, ((mkRat (69169) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [202, 209, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (189211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 194, 212, 182], ⟨areaIndex (3, 5, 9), true, ((mkRat (36183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 219, 9, 80, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (501787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 189, 185, 8, 203], ⟨areaIndex (3, 4, 6), true, ((mkRat (35371) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 189, 185, 216, 31, 199], ⟨areaIndex (4, 6, 8), true, ((mkRat (33849) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 210, 19, 185, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (101643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 220, 82, 9, 61, 203], ⟨areaIndex (1, 3, 5), false, ((mkRat (82013) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 206, 17, 9, 12, 217], ⟨areaIndex (0, 5, 8), true, ((mkRat (7403) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 206, 17, 9, 1, 203, 205], ⟨areaIndex (1, 4, 5), true, ((mkRat (100363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 206, 17, 9, 19, 43, 191], ⟨areaIndex (5, 6, 8), true, ((mkRat (11973) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 224, 19, 204, 18, 201, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (30399) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [226, 209, 190, 28, 205, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (109341) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [226, 209, 190, 28, 31, 199, 200], ⟨areaIndex (4, 6, 8), true, ((mkRat (169563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [226, 209, 190, 28, 188, 42, 201], ⟨areaIndex (4, 6, 9), true, ((mkRat (811) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 197, 218, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (15213) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [124, 57, 34, 197, 228, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (295207) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [124, 57, 34, 197, 31, 200, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (3933) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 209, 223, 0, 1, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (23821) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 209, 223, 8, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (159481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 236, 47, 42, 28, 30, 210], ⟨areaIndex (1, 6, 9), true, ((mkRat (10247) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 221, 203, 228, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (50237) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 225, 231, 48, 8, 9, 215], ⟨areaIndex (0, 3, 6), true, ((mkRat (85189) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 225, 231, 48, 228, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (1359) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [235, 230, 233, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (66939) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 237], ⟨areaIndex (0, 3, 6), false, ((mkRat (82133) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [211, 7, 227], ⟨areaIndex (0, 2, 8), true, ((mkRat (181153) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [221, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (82683) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [232, 238, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (105511) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [209, 28, 242], ⟨areaIndex (1, 3, 5), true, ((mkRat (86469) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [242, 239, 230], ⟨areaIndex (1, 5, 9), true, ((mkRat (166393) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [223, 209, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (4733) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (19491) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 232, 229], ⟨areaIndex (4, 5, 8), true, ((mkRat (382293) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 233, 230], ⟨areaIndex (4, 5, 9), true, ((mkRat (86089) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [203, 241, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (1771) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [251, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (28307) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [254, 82, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (31907) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 228, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (106989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [248, 17, 32, 9, 222], ⟨areaIndex (3, 5, 7), true, ((mkRat (24091) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 215, 32, 5, 25, 9, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (3491) 20000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [218, 19, 28, 245, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (157167) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [250, 19, 48, 12, 254, 227, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (2891) 20000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [251, 237, 247, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (82459) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 244], ⟨areaIndex (2, 5, 8), true, ((mkRat (943) 6250))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [255, 57, 42, 32, 240, 258, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (62119) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 7), [102, 243, 25, 19, 214, 262, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (18189) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [82, 59, 17, 236, 14, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (122809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [259, 7, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (7211) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [258, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (47341) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [232, 256, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (211049) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 266, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (308809) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [260, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (343167) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [265, 24, 262], ⟨areaIndex (1, 2, 8), true, ((mkRat (6872) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [261, 28, 242], ⟨areaIndex (1, 3, 5), true, ((mkRat (34627) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [254, 261, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (37923) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 246, 264, 234], ⟨areaIndex (3, 5, 9), true, ((mkRat (145113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 273, 9, 80, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (250681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 241, 237, 8, 255], ⟨areaIndex (3, 4, 6), true, ((mkRat (141747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 241, 237, 269, 31, 251], ⟨areaIndex (4, 6, 8), true, ((mkRat (169877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 262, 19, 237, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (203307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 274, 82, 9, 61, 255], ⟨areaIndex (1, 3, 5), false, ((mkRat (328043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 258, 17, 9, 12, 270], ⟨areaIndex (0, 5, 8), true, ((mkRat (118471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 258, 17, 9, 1, 255, 257], ⟨areaIndex (1, 4, 5), true, ((mkRat (50193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 258, 17, 9, 19, 43, 243], ⟨areaIndex (5, 6, 8), true, ((mkRat (119803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 278, 19, 256, 18, 253, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (24399) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [280, 261, 242, 28, 257, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (218701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [280, 261, 242, 28, 31, 251, 252], ⟨areaIndex (4, 6, 8), true, ((mkRat (170273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [280, 261, 242, 28, 240, 42, 253], ⟨areaIndex (4, 6, 9), true, ((mkRat (32569) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 249, 271, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (30429) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [124, 57, 34, 249, 282, 76], ⟨areaIndex (4, 5, 9), false, ((mkRat (590411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [124, 57, 34, 249, 31, 252, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (1972) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 261, 277, 0, 1, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (38119) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 261, 277, 8, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (159553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 290, 47, 42, 28, 30, 262], ⟨areaIndex (1, 6, 9), true, ((mkRat (102553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 275, 255, 282, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 279, 285, 48, 8, 9, 268], ⟨areaIndex (0, 3, 6), true, ((mkRat (340929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 279, 285, 48, 282, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (108729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [289, 284, 287, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (134041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [263, 7, 281], ⟨areaIndex (0, 2, 8), true, ((mkRat (362351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [275, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (331113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [286, 292, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (211413) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [261, 28, 296], ⟨areaIndex (1, 3, 5), true, ((mkRat (346279) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [296, 262, 283], ⟨areaIndex (1, 5, 8), true, ((mkRat (7869) 20000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [296, 293, 284], ⟨areaIndex (1, 5, 9), true, ((mkRat (333277) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [277, 261, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379297) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (19513) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 286, 283], ⟨areaIndex (4, 5, 8), true, ((mkRat (95769) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 287, 284], ⟨areaIndex (4, 5, 9), true, ((mkRat (345271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [255, 295, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (141773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [305, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (5663) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [308, 82, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (3989) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 282, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (6687) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [301, 17, 32, 9, 276], ⟨areaIndex (3, 5, 7), true, ((mkRat (96483) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 268, 32, 5, 25, 9, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (6987) 40000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 12, 302, 5, 272, 9, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (150999) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [271, 19, 28, 298, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (31437) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [304, 19, 48, 12, 308, 281, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (36161) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [305, 291, 300, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (41267) 250000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [309, 57, 42, 32, 294, 312, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (3107) 25000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 7), [102, 297, 25, 19, 267, 317, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (91093) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [82, 59, 17, 290, 14, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (122851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [313, 7, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (14427) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [312, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (189483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 320, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (308851) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [315, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (68637) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [319, 24, 317], ⟨areaIndex (1, 2, 8), true, ((mkRat (220127) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [316, 28, 296], ⟨areaIndex (1, 3, 5), true, ((mkRat (346373) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [308, 316, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 299, 318, 288], ⟨areaIndex (3, 5, 9), true, ((mkRat (145169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 326, 9, 80, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (501259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 295, 291, 8, 309], ⟨areaIndex (3, 4, 6), true, ((mkRat (35447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 317, 19, 291, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (203313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 327, 82, 9, 61, 309], ⟨areaIndex (1, 3, 5), false, ((mkRat (656083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 312, 17, 9, 12, 323], ⟨areaIndex (0, 5, 8), true, ((mkRat (29619) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 312, 17, 9, 1, 309, 311], ⟨areaIndex (1, 4, 5), true, ((mkRat (100391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 312, 17, 9, 19, 43, 297], ⟨areaIndex (5, 6, 8), true, ((mkRat (59911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 286, 19, 310, 18, 307, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (1221) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [332, 316, 296, 28, 311, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (109353) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [332, 316, 296, 28, 31, 305, 306], ⟨areaIndex (4, 6, 8), true, ((mkRat (85223) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [332, 316, 296, 28, 294, 42, 307], ⟨areaIndex (4, 6, 9), true, ((mkRat (130413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 303, 324, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [124, 57, 34, 303, 31, 306, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (63149) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 316, 330, 0, 1, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (953) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 316, 330, 8, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (39891) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 341, 47, 42, 28, 30, 317], ⟨areaIndex (1, 6, 9), true, ((mkRat (102573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 328, 309, 334, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 331, 337, 48, 8, 9, 322], ⟨areaIndex (0, 3, 6), true, ((mkRat (85241) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [76, 331, 337, 48, 334, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (108731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [289, 336, 339, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (33521) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [314, 7, 333], ⟨areaIndex (0, 2, 8), true, ((mkRat (14499) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [328, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (331169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [338, 343, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (42301) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [316, 28, 347], ⟨areaIndex (1, 3, 5), true, ((mkRat (2771) 8000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [347, 317, 335], ⟨areaIndex (1, 5, 8), true, ((mkRat (393621) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [347, 344, 336], ⟨areaIndex (1, 5, 9), true, ((mkRat (83351) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [330, 316, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (47429) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 341], ⟨areaIndex (3, 4, 8), true, ((mkRat (156149) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 338, 335], ⟨areaIndex (4, 5, 8), true, ((mkRat (95817) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 339, 336], ⟨areaIndex (4, 5, 9), true, ((mkRat (345513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [309, 346, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (141793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [356, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (70793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [359, 82, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (79783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [352, 17, 32, 9, 329], ⟨areaIndex (3, 5, 7), true, ((mkRat (193023) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 12, 353, 5, 325, 9, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (7553) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [324, 19, 28, 349, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (157201) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [355, 19, 48, 12, 359, 333, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (144663) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [356, 342, 351, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (10319) 62500))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [360, 57, 42, 32, 345, 362, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (12429) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 7), [102, 348, 25, 19, 321, 366, 63], ⟨areaIndex (2, 6, 8), true, ((mkRat (91119) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [82, 59, 17, 341, 14, 58, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (61431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [362, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (379023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 369, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (154431) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [364, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (343201) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [368, 24, 366], ⟨areaIndex (1, 2, 8), true, ((mkRat (220171) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [365, 28, 347], ⟨areaIndex (1, 3, 5), true, ((mkRat (173197) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [359, 365, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (5929) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 350, 367, 340], ⟨areaIndex (3, 5, 9), true, ((mkRat (72589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 374, 9, 80, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (250619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 346, 342, 8, 360], ⟨areaIndex (3, 4, 6), true, ((mkRat (141797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 366, 19, 342, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (101657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 375, 82, 9, 61, 360], ⟨areaIndex (1, 3, 5), false, ((mkRat (328041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 362, 17, 9, 12, 371], ⟨areaIndex (0, 5, 8), true, ((mkRat (118477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 362, 17, 9, 1, 360, 311], ⟨areaIndex (1, 4, 5), true, ((mkRat (12549) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 362, 17, 9, 19, 43, 348], ⟨areaIndex (5, 6, 8), true, ((mkRat (119827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 338, 19, 361, 18, 358, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (7633) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [380, 365, 347, 28, 311, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (218707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [380, 365, 347, 28, 31, 356, 357], ⟨areaIndex (4, 6, 8), true, ((mkRat (170489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [380, 365, 347, 28, 345, 42, 358], ⟨areaIndex (4, 6, 9), true, ((mkRat (130449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 354, 372, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (3043) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [124, 57, 34, 354, 31, 357, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (1579) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 365, 378, 0, 1, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (190601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 365, 378, 8, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (159567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 389, 47, 42, 28, 30, 366], ⟨areaIndex (1, 6, 9), true, ((mkRat (51289) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 376, 360, 382, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 379, 385, 48, 8, 9, 370], ⟨areaIndex (0, 3, 6), true, ((mkRat (340971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [289, 384, 387, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (26819) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [363, 7, 381], ⟨areaIndex (0, 2, 8), true, ((mkRat (362537) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [376, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (165589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [386, 391, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (26441) 62500))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [347, 366, 383], ⟨areaIndex (1, 5, 8), true, ((mkRat (196831) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [347, 392, 384], ⟨areaIndex (1, 5, 9), true, ((mkRat (333437) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [378, 365, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (18973) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 389], ⟨areaIndex (3, 4, 8), true, ((mkRat (976) 3125))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 386, 383], ⟨areaIndex (4, 5, 8), true, ((mkRat (95829) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 387, 384], ⟨areaIndex (4, 5, 9), true, ((mkRat (345577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [360, 394, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (70899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [402, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (35397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 382, 49, 31, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (106993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [374, 17, 32, 9, 377], ⟨areaIndex (3, 5, 7), true, ((mkRat (38607) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [23, 12, 399, 5, 373, 9, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (151073) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [372, 19, 28, 396, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (15721) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [401, 19, 48, 12, 405, 381, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (144667) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [402, 390, 398, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (165113) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [406, 57, 42, 32, 393, 408, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (124293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [409, 7, 381], ⟨areaIndex (0, 2, 8), true, ((mkRat (7251) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [408, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (75807) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [410, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (34321) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [411, 28, 347], ⟨areaIndex (1, 3, 5), true, ((mkRat (173199) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [405, 411, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (75893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 397, 413, 388], ⟨areaIndex (3, 5, 9), true, ((mkRat (145181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 417, 9, 80, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (250617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 394, 390, 8, 406], ⟨areaIndex (3, 4, 6), true, ((mkRat (141799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 418, 82, 9, 61, 406], ⟨areaIndex (1, 3, 5), false, ((mkRat (656081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 408, 17, 9, 1, 406, 407], ⟨areaIndex (1, 4, 5), true, ((mkRat (100393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 408, 17, 9, 19, 43, 395], ⟨areaIndex (5, 6, 8), true, ((mkRat (29957) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 386, 19, 391, 18, 404, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (15267) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [422, 411, 347, 28, 407, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (54677) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [422, 411, 347, 28, 31, 402, 403], ⟨areaIndex (4, 6, 8), true, ((mkRat (170499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [422, 411, 347, 28, 393, 42, 404], ⟨areaIndex (4, 6, 9), true, ((mkRat (65229) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 400, 416, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [124, 57, 34, 400, 31, 403, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (5053) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [74, 430, 47, 42, 28, 30, 412], ⟨areaIndex (1, 6, 9), true, ((mkRat (102579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [76, 379, 426, 48, 8, 9, 415], ⟨areaIndex (0, 3, 6), true, ((mkRat (340973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [289, 425, 428, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (67049) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [419, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (331181) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [347, 431, 425], ⟨areaIndex (1, 5, 9), true, ((mkRat (166723) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [421, 411, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (189733) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 430], ⟨areaIndex (3, 4, 8), true, ((mkRat (12493) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 427, 424], ⟨areaIndex (4, 5, 8), true, ((mkRat (383327) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 428, 425], ⟨areaIndex (4, 5, 9), true, ((mkRat (172797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [437, 1, 31, 8, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (141589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [417, 17, 32, 9, 420], ⟨areaIndex (3, 5, 7), true, ((mkRat (193037) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [416, 19, 28, 414, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (39303) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [436, 19, 48, 12, 421, 381, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (36167) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [442, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (85803) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [443, 28, 347], ⟨areaIndex (1, 3, 5), true, ((mkRat (346399) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [421, 443, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 434, 413, 429], ⟨areaIndex (3, 5, 9), true, ((mkRat (72591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 445, 9, 80, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (501233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 446, 82, 9, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (129311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 441, 17, 9, 19, 43, 433], ⟨areaIndex (5, 6, 8), true, ((mkRat (119829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [70, 427, 19, 391, 18, 439, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (61069) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [422, 443, 347, 28, 31, 437, 438], ⟨areaIndex (4, 6, 8), true, ((mkRat (85251) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [422, 443, 347, 28, 393, 42, 439], ⟨areaIndex (4, 6, 9), true, ((mkRat (130461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [124, 57, 34, 435, 444, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (60861) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [124, 57, 34, 435, 31, 438, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (126327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [75, 58, 47, 447, 432, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (63133) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [75, 58, 47, 447, 440, 423, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (10051) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [447, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (165591) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 455], ⟨areaIndex (3, 4, 8), true, ((mkRat (312327) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 452, 450], ⟨areaIndex (4, 5, 8), true, ((mkRat (383331) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 453, 451], ⟨areaIndex (4, 5, 9), true, ((mkRat (345599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [445, 17, 32, 9, 448], ⟨areaIndex (3, 5, 7), true, ((mkRat (96519) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [462, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (189519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 80, 458, 413, 454], ⟨areaIndex (3, 5, 9), true, ((mkRat (145183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [422, 443, 347, 28, 31, 459, 460], ⟨areaIndex (4, 6, 8), true, ((mkRat (170503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [422, 443, 347, 28, 457, 42, 461], ⟨areaIndex (4, 6, 9), true, ((mkRat (65231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [464, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (331183) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [115, 466, 456], ⟨areaIndex (0, 4, 6), false, ((mkRat (9977) 20000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 465, 450], ⟨areaIndex (4, 5, 8), true, ((mkRat (95833) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 466, 451], ⟨areaIndex (4, 5, 9), true, ((mkRat (216) 625))⟩⟩]⟩,
   ⟨[⟨.endpoint 463 (0, 3, 7) true, [((mkRat (-189519) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 36 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 7 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 469 (4, 5, 8) true, [((mkRat (-95833) 250000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 432 (0, 3, 6) true, [((mkRat (-340973) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 467 (0, 3, 9) true, [((mkRat (-331183) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 449 (0, 4, 5) false, [((mkRat (129311) 250000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 468 (0, 4, 6) false, [((mkRat (9977) 20000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 32 (1, 5, 7) true, [((mkRat (-347) 500), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 470 (4, 5, 9) true, [((mkRat (-216) 625), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 9, true, ((mkRat (118207) 250000))⟩,
    ⟨1, 1, false, ((mkRat (446767) 500000))⟩,
    ⟨2, 1, true, ((mkRat (436097) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (266341) 500000))⟩,
    ⟨4, 4, true, ((mkRat (44919) 200000))⟩,
    ⟨5, 7, true, ((mkRat (73287) 200000))⟩,
    ⟨6, 13, true, ((mkRat (76977) 200000))⟩,
    ⟨7, 4, false, ((mkRat (14067) 25000))⟩,
    ⟨8, 6, false, ((mkRat (651187) 1000000))⟩,
    ⟨9, 0, true, ((mkRat (11242) 15625))⟩,
    ⟨10, 12, true, ((mkRat (516037) 1000000))⟩,
    ⟨11, 11, true, ((mkRat (374719) 500000))⟩],
    [((mkRat (11242) 15625), (mkRat (117579) 125000)), ((mkRat (436097) 1000000), (mkRat (446767) 500000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44919) 200000), (mkRat (14067) 25000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651187) 1000000)), ((mkRat (73287) 200000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (118207) 250000), (mkRat (880997) 1000000)), ((mkRat (266341) 500000), (mkRat (440149) 500000)), ((mkRat (374719) 500000), 1), ((mkRat (516037) 1000000), (mkRat (171737) 200000)), ((mkRat (76977) 200000), (mkRat (408433) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmpmmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-10691744489) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-853465339) 20000000000)),
    .box (0, 4, 5) false ((mkRat (-7166398239) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-4615955917) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-34199961437) 100000000000)),
    .box (0, 5, 8) true ((mkRat (970396119) 50000000000)),
    .box (1, 2, 9) true ((mkRat (5588962257) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-1999398131) 12500000000)),
    .box (1, 5, 7) true ((mkRat (-39677810117) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-69096956789) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-62645722989) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (2159667219) 500000000000)),
    .box (2, 5, 7) false ((mkRat (57397998481) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (3813311681) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-293419974609) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-17563687461) 100000000000)),
    .box (3, 5, 9) false ((mkRat (-78008677) 5000000000)),
    .box (3, 6, 8) false ((mkRat (7548871419) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-71415166713) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-4661998343) 200000000000)),
    .box (4, 6, 7) true ((mkRat (15628539393) 250000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (79860941551) 125000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (345248616493) 500000000000)),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)], ⟨[(.floor (0, 1, 3) false, ((mkRat (11242) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (85950711) 488281250))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (2900643977) 7812500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (436097) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (18301823817) 20000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 5) false, ((mkRat (7166398239) 40000000000))),
    (.floor (0, 4, 7) false, ((mkRat (142698236833) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (319627) 1000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (56482541319) 500000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (293419974609) 1000000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (52530417093) 62500000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (117579) 125000))),
    (.cap (0, 1, 5) false .box, ((mkRat (1653983793) 3125000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (117579) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (51752279271) 62500000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (79860941551) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494855153847) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (49200396487) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236140413383) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (403100907189) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (776923) 1000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (121986513013) 500000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (12441157617) 25000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (215249964079) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (700109399913) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (350051279127) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346617061523) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (195327054719) 250000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (345248616493) 500000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [61, 28, 2], ⟨areaIndex (0, 3, 6), false, ((mkRat (134321) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [66, 9, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (717551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [9, 3, 0, 17, 67], ⟨areaIndex (0, 1, 5), true, ((mkRat (41747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 15, 6, 12, 66], ⟨areaIndex (0, 2, 8), true, ((mkRat (41979) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [8, 17, 9, 14, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (192399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [12, 17, 9, 20, 67], ⟨areaIndex (0, 5, 8), true, ((mkRat (114949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [26, 10, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (123981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [41, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (27549) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [85, 83, 48, 8, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (75923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 29, 49, 31, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (105997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [27, 17, 32, 9, 62], ⟨areaIndex (3, 5, 7), true, ((mkRat (170967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 7⟩), [48, 32, 29, 54, 77], ⟨areaIndex (1, 5, 6), true, ((mkRat (93677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 5, 8⟩), [51, 32, 88, 56, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (60229) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 11, 32, 5, 25, 9, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (32963) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [22, 19, 28, 82, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (147) 1000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [86, 19, 30, 12, 28, 15, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (25863) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [39, 19, 48, 12, 94, 84, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (66171) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [41, 2, 15, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (144869) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [49, 28, 89, 30, 40, 90, 80], ⟨areaIndex (1, 6, 7), true, ((mkRat (148529) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [86, 7, 8, 23, 1, 35, 61], ⟨areaIndex (2, 4, 5), true, ((mkRat (14161) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 79], ⟨areaIndex (2, 5, 8), true, ((mkRat (147613) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [98, 46, 49, 37, 92, 42, 73], ⟨areaIndex (3, 5, 9), true, ((mkRat (21) 200))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [28, 15, 10, 31, 2, 41, 61], ⟨areaIndex (4, 6, 8), true, ((mkRat (111397) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 17, 53, 14, 58, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (118899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [66, 9, 83], ⟨areaIndex (3, 4, 5), false, ((mkRat (88039) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [95, 9, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (159171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [89, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (356967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [100, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (291) 1000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [101, 87, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (356243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 102, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (304899) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [93, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (333) 1000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [90, 33, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (279677) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [94, 95, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (354657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 104, 2, 8, 86], ⟨areaIndex (3, 4, 6), true, ((mkRat (34273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 104, 2, 107, 31, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (76917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [61, 28, 104, 2, 108, 91, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [63, 34, 21, 4, 5, 109, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (14591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [63, 34, 21, 4, 107, 31, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (59513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 96, 19, 2, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (200041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [65, 38, 16, 7, 106, 115, 44], ⟨areaIndex (3, 5, 9), true, ((mkRat (5011) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 111, 83, 9, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (271027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 111, 83, 9, 61, 86], ⟨areaIndex (1, 3, 5), false, ((mkRat (656443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 89, 17, 9, 12, 108], ⟨areaIndex (0, 5, 8), true, ((mkRat (118009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 89, 17, 9, 1, 86, 88], ⟨areaIndex (1, 4, 5), true, ((mkRat (99821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [67, 89, 17, 9, 63, 70], ⟨areaIndex (1, 5, 7), false, ((mkRat (405083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 89, 17, 9, 19, 43, 114], ⟨areaIndex (5, 6, 8), true, ((mkRat (59273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 47, 102, 106, 1, 86, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (12329) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [69, 113, 19, 87, 18, 50, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (14307) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [120, 95, 90, 28, 88, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (213989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [120, 95, 90, 28, 125, 42, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (60243) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 2, 3, false⟩, [123, 117, 97, 90, 109, 35, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (152259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [123, 57, 34, 110, 109, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (120549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [123, 57, 34, 110, 122, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (23619) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 95, 112, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (1521) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 95, 112, 8, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (158281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [74, 52, 46, 42, 28, 30, 97], ⟨areaIndex (1, 6, 9), true, ((mkRat (12547) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 58, 47, 118, 86, 122, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (99917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [77, 117, 127, 48, 8, 9, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (334903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [77, 117, 127, 48, 122, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (21633) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [131, 126, 128, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (130953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 132], ⟨areaIndex (0, 3, 6), false, ((mkRat (657507) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [99, 7, 121], ⟨areaIndex (0, 2, 8), true, ((mkRat (179311) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [113, 133, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (81023) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [129, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (338259) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [137, 134, 126], ⟨areaIndex (1, 5, 9), true, ((mkRat (322997) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [112, 95, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (181217) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 116], ⟨areaIndex (3, 4, 8), true, ((mkRat (152513) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 113, 124], ⟨areaIndex (4, 5, 8), true, ((mkRat (18269) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 128, 126], ⟨areaIndex (4, 5, 9), true, ((mkRat (163971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [86, 136, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (139517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [145, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (140747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [148, 83, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (4967) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 122, 49, 31, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (26729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [144, 17, 49, 9, 119], ⟨areaIndex (3, 5, 7), true, ((mkRat (181251) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [23, 105, 32, 5, 25, 9, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (43131) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [142, 19, 28, 140, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (31243) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [144, 19, 48, 12, 148, 121, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (142287) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [145, 132, 141, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (40469) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [149, 7, 8, 23, 1, 35, 61], ⟨areaIndex (2, 4, 5), true, ((mkRat (22717) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 139], ⟨areaIndex (2, 5, 8), true, ((mkRat (75389) 500000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [157, 46, 49, 130, 153, 42, 73], ⟨areaIndex (3, 5, 9), true, ((mkRat (128071) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [149, 57, 42, 32, 135, 152, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (6127) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 17, 116, 14, 58, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (30499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [152, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (367251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [159, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (314071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [113, 150, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (202889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 161, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (76999) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [154, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (68443) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [155, 28, 137], ⟨areaIndex (1, 3, 5), true, ((mkRat (85863) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [148, 155, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (93701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 81, 163, 160, 130], ⟨areaIndex (3, 5, 9), true, ((mkRat (71091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 167, 9, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (25209) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 136, 132, 8, 149], ⟨areaIndex (3, 4, 6), true, ((mkRat (70293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 136, 132, 164, 31, 145], ⟨areaIndex (4, 6, 8), true, ((mkRat (166779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 156, 19, 132, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (25401) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 168, 83, 9, 61, 149], ⟨areaIndex (1, 3, 5), false, ((mkRat (4101) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 152, 17, 9, 12, 165], ⟨areaIndex (0, 5, 8), true, ((mkRat (947) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 152, 17, 9, 1, 149, 151], ⟨areaIndex (1, 4, 5), true, ((mkRat (25071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 152, 17, 9, 19, 43, 138], ⟨areaIndex (5, 6, 8), true, ((mkRat (119457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [69, 172, 19, 150, 18, 147, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (120101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [174, 155, 137, 28, 151, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (54623) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [174, 155, 137, 28, 135, 42, 147], ⟨areaIndex (4, 6, 9), true, ((mkRat (127799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [123, 57, 34, 143, 166, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [123, 57, 34, 143, 176, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (295211) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [123, 57, 34, 143, 31, 146, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (62133) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 155, 171, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (47623) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 155, 171, 8, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (39809) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 183, 47, 42, 28, 30, 156], ⟨areaIndex (1, 6, 9), true, ((mkRat (102149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 58, 47, 169, 149, 176, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (50191) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [77, 173, 179, 48, 8, 9, 162], ⟨areaIndex (0, 3, 6), true, ((mkRat (339459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [77, 173, 179, 48, 176, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (10869) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [182, 178, 180, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (6663) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 184], ⟨areaIndex (0, 3, 6), false, ((mkRat (32857) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [158, 7, 175], ⟨areaIndex (0, 2, 8), true, ((mkRat (362153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [169, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (164091) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [172, 185, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (83803) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [155, 28, 189], ⟨areaIndex (1, 3, 5), true, ((mkRat (343977) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [189, 186, 178], ⟨areaIndex (1, 5, 9), true, ((mkRat (16547) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [171, 155, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (375873) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 183], ⟨areaIndex (3, 4, 8), true, ((mkRat (155133) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 172, 177], ⟨areaIndex (4, 5, 8), true, ((mkRat (94809) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 180, 178], ⟨areaIndex (4, 5, 9), true, ((mkRat (3409) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [149, 188, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (35317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [198, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (141351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [201, 83, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (79711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 176, 49, 31, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (53489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [195, 17, 32, 9, 170], ⟨areaIndex (3, 5, 7), true, ((mkRat (191463) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [166, 19, 28, 192, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (2454) 15625))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [197, 19, 48, 12, 201, 175, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (72079) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [198, 184, 194, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (10269) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 191], ⟨areaIndex (2, 5, 8), true, ((mkRat (75431) 500000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [202, 57, 42, 32, 187, 205, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (124031) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 17, 183, 14, 58, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (6131) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [205, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (377463) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [172, 203, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (419201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 211, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (15431) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [206, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (21441) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [207, 28, 189], ⟨areaIndex (1, 3, 5), true, ((mkRat (43231) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [201, 207, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (189213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 81, 193, 210, 181], ⟨areaIndex (3, 5, 9), true, ((mkRat (36183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 216, 9, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (62723) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 188, 184, 8, 202], ⟨areaIndex (3, 4, 6), true, ((mkRat (70743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 188, 184, 213, 31, 198], ⟨areaIndex (4, 6, 8), true, ((mkRat (677) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 208, 19, 184, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (20329) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 217, 83, 9, 61, 202], ⟨areaIndex (1, 3, 5), false, ((mkRat (82013) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 205, 17, 9, 12, 214], ⟨areaIndex (0, 5, 8), true, ((mkRat (7403) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 205, 17, 9, 1, 202, 204], ⟨areaIndex (1, 4, 5), true, ((mkRat (100363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 205, 17, 9, 19, 43, 190], ⟨areaIndex (5, 6, 8), true, ((mkRat (11973) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [69, 221, 19, 203, 18, 200, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (30399) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [223, 207, 189, 28, 204, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (218683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [223, 207, 189, 28, 31, 198, 199], ⟨areaIndex (4, 6, 8), true, ((mkRat (42391) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [223, 207, 189, 28, 187, 42, 200], ⟨areaIndex (4, 6, 9), true, ((mkRat (811) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [123, 57, 34, 196, 215, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (15213) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [123, 57, 34, 196, 225, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (590413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [123, 57, 34, 196, 31, 199, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (125857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 207, 220, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (95293) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 207, 220, 8, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (79741) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 233, 47, 42, 28, 30, 208], ⟨areaIndex (1, 6, 9), true, ((mkRat (102471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 58, 47, 218, 202, 225, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (50237) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [77, 222, 228, 48, 8, 9, 212], ⟨areaIndex (0, 3, 6), true, ((mkRat (340761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [77, 222, 228, 48, 225, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (108721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [232, 227, 230, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (66939) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [61, 28, 234], ⟨areaIndex (0, 3, 6), false, ((mkRat (328523) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [209, 7, 224], ⟨areaIndex (0, 2, 8), true, ((mkRat (36231) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [218, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (82683) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [229, 235, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (211023) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [207, 28, 239], ⟨areaIndex (1, 3, 5), true, ((mkRat (345879) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [239, 236, 227], ⟨areaIndex (1, 5, 9), true, ((mkRat (83197) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [220, 207, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (94661) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 233], ⟨areaIndex (3, 4, 8), true, ((mkRat (311857) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 229, 226], ⟨areaIndex (4, 5, 8), true, ((mkRat (191147) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 230, 227], ⟨areaIndex (4, 5, 9), true, ((mkRat (86089) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [202, 238, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (141681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [248, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (28307) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [251, 83, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (31907) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 225, 49, 31, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (106989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [245, 17, 32, 9, 219], ⟨areaIndex (3, 5, 7), true, ((mkRat (192729) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [215, 19, 28, 242, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (9823) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [247, 19, 48, 12, 251, 224, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (144551) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [248, 234, 244, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (41231) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [43, 7, 19, 35, 12, 38, 241], ⟨areaIndex (2, 5, 8), true, ((mkRat (37721) 250000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [252, 57, 42, 32, 237, 255, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (124239) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 17, 233, 14, 58, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (12281) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [255, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (378729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [229, 253, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (422099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 261, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (30881) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [256, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (5362) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [257, 28, 239], ⟨areaIndex (1, 3, 5), true, ((mkRat (10821) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [251, 257, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (11851) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 81, 243, 260, 231], ⟨areaIndex (3, 5, 9), true, ((mkRat (145113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 266, 9, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (6267) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 238, 234, 8, 252], ⟨areaIndex (3, 4, 6), true, ((mkRat (35437) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [61, 28, 238, 234, 263, 31, 248], ⟨areaIndex (4, 6, 8), true, ((mkRat (169881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 258, 19, 234, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (203311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 267, 83, 9, 61, 252], ⟨areaIndex (1, 3, 5), false, ((mkRat (328043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 255, 17, 9, 12, 264], ⟨areaIndex (0, 5, 8), true, ((mkRat (118471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 255, 17, 9, 1, 252, 254], ⟨areaIndex (1, 4, 5), true, ((mkRat (50193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 255, 17, 9, 19, 43, 240], ⟨areaIndex (5, 6, 8), true, ((mkRat (119803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [69, 271, 19, 253, 18, 250, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (24399) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [273, 257, 239, 28, 254, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (218701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [273, 257, 239, 28, 31, 248, 249], ⟨areaIndex (4, 6, 8), true, ((mkRat (85137) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [273, 257, 239, 28, 237, 42, 250], ⟨areaIndex (4, 6, 9), true, ((mkRat (32569) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [123, 57, 34, 246, 265, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [123, 57, 34, 246, 275, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (590411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [123, 57, 34, 246, 31, 249, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (1972) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 257, 270, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (95307) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 257, 270, 8, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (159553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 283, 47, 42, 28, 30, 258], ⟨areaIndex (1, 6, 9), true, ((mkRat (51277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 58, 47, 268, 252, 275, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (50251) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [77, 272, 278, 48, 8, 9, 262], ⟨areaIndex (0, 3, 6), true, ((mkRat (170467) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [77, 272, 278, 48, 275, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (108729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [282, 277, 280, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (134041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [259, 7, 274], ⟨areaIndex (0, 2, 8), true, ((mkRat (72471) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [268, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (331113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [279, 285, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (422827) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [257, 28, 289], ⟨areaIndex (1, 3, 5), true, ((mkRat (8657) 25000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [289, 286, 277], ⟨areaIndex (1, 5, 9), true, ((mkRat (166639) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [270, 257, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379299) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 283], ⟨areaIndex (3, 4, 8), true, ((mkRat (19513) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 279, 276], ⟨areaIndex (4, 5, 8), true, ((mkRat (383077) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 280, 277], ⟨areaIndex (4, 5, 9), true, ((mkRat (345271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [252, 288, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (70887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [297, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (5663) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [300, 83, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (3989) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 275, 49, 31, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (6687) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [294, 17, 32, 9, 269], ⟨areaIndex (3, 5, 7), true, ((mkRat (192967) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [265, 19, 28, 291, 24, 12, 64], ⟨areaIndex (2, 3, 6), true, ((mkRat (31437) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [296, 19, 48, 12, 300, 274, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (36161) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [297, 284, 293, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (82537) 500000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [301, 57, 42, 32, 287, 304, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (124281) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 17, 283, 14, 58, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (122851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [304, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (378967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 309, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (308851) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [305, 24, 28], ⟨areaIndex (1, 2, 3), true, ((mkRat (68637) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [306, 28, 289], ⟨areaIndex (1, 3, 5), true, ((mkRat (346373) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [300, 306, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (189709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 81, 292, 308, 281], ⟨areaIndex (3, 5, 9), true, ((mkRat (14517) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 313, 9, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (501259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 288, 284, 8, 301], ⟨areaIndex (3, 4, 6), true, ((mkRat (35447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 307, 19, 284, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (203317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 314, 83, 9, 61, 301], ⟨areaIndex (1, 3, 5), false, ((mkRat (656083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 304, 17, 9, 12, 311], ⟨areaIndex (0, 5, 8), true, ((mkRat (29619) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 304, 17, 9, 1, 301, 303], ⟨areaIndex (1, 4, 5), true, ((mkRat (100391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 304, 17, 9, 19, 43, 290], ⟨areaIndex (5, 6, 8), true, ((mkRat (59911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [69, 279, 19, 302, 18, 299, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (1221) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [319, 306, 289, 28, 303, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (109353) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [319, 306, 289, 28, 31, 297, 298], ⟨areaIndex (4, 6, 8), true, ((mkRat (85223) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [319, 306, 289, 28, 287, 42, 299], ⟨areaIndex (4, 6, 9), true, ((mkRat (130413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [123, 57, 34, 295, 312, 35, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (121719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 5, true⟩, [123, 57, 34, 295, 321, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (59041) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [123, 57, 34, 295, 31, 298, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (63149) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 306, 317, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (95309) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 306, 317, 8, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (39891) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 329, 47, 42, 28, 30, 307], ⟨areaIndex (1, 6, 9), true, ((mkRat (51287) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 58, 47, 315, 301, 321, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (25127) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [77, 318, 324, 48, 8, 9, 310], ⟨areaIndex (0, 3, 6), true, ((mkRat (42621) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [77, 318, 324, 48, 321, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (108731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [328, 323, 326, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (33521) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [315, 9, 18], ⟨areaIndex (0, 3, 9), true, ((mkRat (33117) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [325, 331, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (42301) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [306, 28, 335], ⟨areaIndex (1, 3, 5), true, ((mkRat (2771) 8000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [335, 332, 323], ⟨areaIndex (1, 5, 9), true, ((mkRat (66681) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [317, 306, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (47429) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 329], ⟨areaIndex (3, 4, 8), true, ((mkRat (156149) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 325, 322], ⟨areaIndex (4, 5, 8), true, ((mkRat (95817) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 326, 323], ⟨areaIndex (4, 5, 9), true, ((mkRat (345513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [301, 334, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (70897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [342, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (70793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [345, 83, 48, 8, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (79783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [339, 17, 32, 9, 316], ⟨areaIndex (3, 5, 7), true, ((mkRat (193023) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [341, 19, 48, 12, 345, 320, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (144663) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [342, 330, 338, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (16511) 100000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 9), [346, 57, 42, 32, 333, 348, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (124291) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 17, 329, 14, 58, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (61431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [348, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (379023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 352, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (154431) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [349, 28, 335], ⟨areaIndex (1, 3, 5), true, ((mkRat (173197) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [345, 349, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [60, 23, 7, 81, 337, 351, 327], ⟨areaIndex (3, 5, 9), true, ((mkRat (145179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 355, 9, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (250619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [61, 28, 334, 330, 8, 346], ⟨areaIndex (3, 4, 6), true, ((mkRat (70899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [64, 350, 19, 330, 17, 32, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (101659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 356, 83, 9, 61, 346], ⟨areaIndex (1, 3, 5), false, ((mkRat (328041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [67, 348, 17, 9, 12, 354], ⟨areaIndex (0, 5, 8), true, ((mkRat (118477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [67, 348, 17, 9, 1, 346, 303], ⟨areaIndex (1, 4, 5), true, ((mkRat (12549) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 348, 17, 9, 19, 43, 336], ⟨areaIndex (5, 6, 8), true, ((mkRat (119827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [69, 325, 19, 347, 18, 344, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (7633) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [361, 349, 335, 28, 303, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (218707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [361, 349, 335, 28, 31, 342, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (170489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [361, 349, 335, 28, 333, 42, 344], ⟨areaIndex (4, 6, 9), true, ((mkRat (130449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [123, 57, 34, 340, 31, 343, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (1579) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [103, 48, 349, 359, 0, 1, 81], ⟨areaIndex (0, 1, 6), true, ((mkRat (190619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 48, 349, 359, 8, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (159567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 369, 47, 42, 28, 30, 350], ⟨areaIndex (1, 6, 9), true, ((mkRat (51289) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 58, 47, 357, 346, 363, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (100509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [77, 360, 366, 48, 8, 9, 353], ⟨areaIndex (0, 3, 6), true, ((mkRat (21311) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 1, 5, false⟩, [77, 360, 366, 48, 363, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (27183) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [328, 365, 368, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (8381) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [367, 371, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (26441) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [349, 28, 375], ⟨areaIndex (1, 3, 5), true, ((mkRat (69279) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [375, 372, 365], ⟨areaIndex (1, 5, 9), true, ((mkRat (166719) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [359, 349, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379461) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 369], ⟨areaIndex (3, 4, 8), true, ((mkRat (976) 3125))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 367, 364], ⟨areaIndex (4, 5, 8), true, ((mkRat (95829) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 368, 365], ⟨areaIndex (4, 5, 9), true, ((mkRat (345577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [346, 374, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (141799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [381, 1, 31, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (35397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [51, 363, 49, 31, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (106993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [378, 17, 32, 9, 358], ⟨areaIndex (3, 5, 7), true, ((mkRat (38607) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [380, 19, 48, 12, 384, 362, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (36167) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [381, 370, 377, 28, 12, 30, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (165119) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [83, 59, 17, 369, 14, 58, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (24573) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [387, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (75807) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [21, 390, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (61773) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [388, 28, 375], ⟨areaIndex (1, 3, 5), true, ((mkRat (433) 1250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [384, 388, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (379467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 393, 9, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (31327) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [66, 394, 83, 9, 61, 385], ⟨areaIndex (1, 3, 5), false, ((mkRat (656081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 387, 17, 9, 19, 43, 376], ⟨areaIndex (5, 6, 8), true, ((mkRat (29957) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [69, 367, 19, 371, 18, 383, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (15267) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 7, true⟩, [396, 388, 375, 28, 386, 40, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (54677) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [396, 388, 375, 28, 31, 381, 382], ⟨areaIndex (4, 6, 8), true, ((mkRat (341) 2000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [396, 388, 375, 28, 373, 42, 383], ⟨areaIndex (4, 6, 9), true, ((mkRat (65229) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [123, 57, 34, 379, 31, 382, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (5053) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 402, 47, 42, 28, 30, 389], ⟨areaIndex (1, 6, 9), true, ((mkRat (5129) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [77, 360, 399, 48, 8, 9, 391], ⟨areaIndex (0, 3, 6), true, ((mkRat (340977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 8, true⟩, [77, 360, 399, 48, 69, 362, 392], ⟨areaIndex (0, 6, 8), false, ((mkRat (207317) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [328, 398, 401, 48, 51, 56, 59], ⟨areaIndex (6, 7, 8), true, ((mkRat (67049) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [375, 403, 398], ⟨areaIndex (1, 5, 9), true, ((mkRat (41681) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 402], ⟨areaIndex (3, 4, 8), true, ((mkRat (12493) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 400, 397], ⟨areaIndex (4, 5, 8), true, ((mkRat (11979) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [385, 404, 28, 8, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (709) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [393, 17, 32, 9, 395], ⟨areaIndex (3, 5, 7), true, ((mkRat (96519) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [394, 19, 48, 12, 410, 362, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (144669) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [412, 28, 375], ⟨areaIndex (1, 3, 5), true, ((mkRat (346401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [61, 413, 9, 81, 61], ⟨areaIndex (0, 1, 5), false, ((mkRat (501231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [67, 411, 17, 9, 19, 43, 406], ⟨areaIndex (5, 6, 8), true, ((mkRat (119829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [396, 412, 375, 28, 31, 408, 409], ⟨areaIndex (4, 6, 8), true, ((mkRat (85251) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 4, 8, true⟩, [123, 57, 34, 407, 31, 409, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (126327) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 417], ⟨areaIndex (3, 4, 8), true, ((mkRat (312327) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 416, 415], ⟨areaIndex (4, 5, 8), true, ((mkRat (383331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 7⟩), [413, 17, 32, 9, 414], ⟨areaIndex (3, 5, 7), true, ((mkRat (193039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [420, 9, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (379039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [396, 412, 375, 28, 31, 418, 419], ⟨areaIndex (4, 6, 8), true, ((mkRat (170503) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .endpoint 0 false,
    .physical ⟨.endpoint 370 (0, 1, 6) false, [((mkRat (-190619) 1000000), []), (1, [0, 6])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 7 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    .endpoint 0 true,
    .endpoint 7 false,
    .endpoint 8 true,
    .endpoint 11 true,
    .physical ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 2 true,
    .endpoint 6 true,
    .endpoint 9 false,
    .physical ⟨.endpoint 421 (0, 3, 7) true, [((mkRat (-379039) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    .physical ⟨.endpoint 69 (0, 4, 8) false, [((mkRat (403100907189) 500000000000), []), (1, [3, 11]), (-1, [10])]⟩,
    .physical ⟨.endpoint 17 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    .endpoint 3 true,
    .endpoint 4 true,
    .endpoint 5 true,
    .endpoint 7 true,
    .endpoint 10 true,
    .physical ⟨.endpoint 19 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    .endpoint 2 false,
    .endpoint 4 false,
    .endpoint 10 false,
    .endpoint 11 false,
    .physical ⟨.endpoint 405 (0, 6, 8) false, [((mkRat (207317) 500000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    .physical ⟨.endpoint 24 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    .physical ⟨.endpoint 28 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    .endpoint 3 false,
    .physical ⟨.endpoint 30 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    .endpoint 9 true,
    .physical ⟨.endpoint 31 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 5 false,
    .endpoint 6 false,
    .physical ⟨.endpoint 71 (1, 4, 8) false, [((mkRat (121986513013) 500000000000), []), (-1, [0, 3]), (1, [0, 10]), (1, [3, 11]), (-1, [10])]⟩,
    .physical ⟨.endpoint 32 (1, 5, 7) true, [((mkRat (-347) 500), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    .physical ⟨.endpoint 72 (1, 7, 8) true, [((mkRat (12441157617) 25000000000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    .physical ⟨.endpoint 48 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    .physical ⟨.endpoint 49 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    .physical ⟨.endpoint 422 (4, 6, 8) true, [((mkRat (-170503) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    .physical ⟨.endpoint 56 (5, 7, 8) true, [((mkRat (-279) 1000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (0, 3, 7, 8) [5, 9] true), [((mkRat (-93) 125), []), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (0, 5, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [4, 9]), (-1, [5, 8]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (0, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (-1, [6, 11]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (1, 5, 2, 7) [6, 9] false), [((mkRat (-93) 125), []), (-1, [0, 4]), (1, [0, 8]), (-1, [1, 5]), (1, [1, 9])]⟩,
    .physical ⟨.relation (.quad (1, 5, 3, 7) [6, 9] false), [((mkRat (-93) 125), []), (-1, [0, 4]), (1, [0, 8]), (1, [2, 4]), (-1, [2, 8]), (-1, [5]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (5, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 11]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .endpoint 1 false,
    .endpoint 1 true], [(29592, [0, 1]), (501713, [2, 3]), (6344194, [4, 5]), (10000000, [4, 6]), (90880, [4, 7]), (37528, [4, 8]), (3815909, [9]), (190828, [9, 5]), (304349, [9, 10]), (2821721, [9, 11]), (2452964, [9, 6]), (877096, [9, 7]), (1671600, [9, 12]), (779597, [9, 8]), (184300, [13, 3]), (215403, [14, 3]), (871389, [15, 5]), (764120, [15, 10]), (426232, [15, 16]), (183541, [15, 17]), (262070, [15, 18]), (1419539, [15, 11]), (1057889, [15, 19]), (136062, [15, 3]), (5025172, [15, 12]), (1548140, [15, 20]), (208328, [21, 22]), (220942, [21, 16]), (1683665, [21, 23]), (1603230, [21, 18]), (1939970, [21, 24]), (427042, [21, 25]), (34246, [26, 3]), (2739012, [27]), (2779558, [27, 18]), (599303, [27, 8]), (2748403, [28]), (104008, [28, 5]), (279394, [28, 10]), (1522950, [28, 29]), (2346639, [28, 17]), (389890, [28, 18]), (2165323, [28, 20]), (213654, [28, 25]), (2702858, [30]), (104008, [30, 1]), (140906, [30, 22]), (578532, [30, 16]), (5515263, [30, 23]), (1430712, [30, 31]), (709764, [30, 20]), (22752, [30, 8]), (578532, [32, 29]), (858553, [32, 17]), (490106, [32, 33]), (3362366, [32, 34]), (3837188, [32, 19]), (1869421, [32, 31]), (2470987, [32, 24]), (93536, [35, 3]), (84334, [36]), (120872, [36, 1]), (254090, [36, 22]), (634712, [36, 29]), (648315, [36, 23]), (262070, [36, 33]), (3810119, [36, 11]), (163942, [36, 19]), (3813733, [36, 31]), (882756, [36, 24]), (322949, [36, 8]), (37064, [37, 3]), (2538394, [38, 5]), (1759879, [38, 22]), (578532, [38, 29]), (1683665, [38, 17]), (1430712, [38, 12]), (1959312, [38, 20]), (79670, [39, 10]), (681636, [39, 16]), (322949, [39, 25]), (508216, [40, 25]), (1118642, [41, 1]), (276923, [41, 10]), (392965, [41, 29]), (2431258, [41, 24]), (37064, [42, 3]), (414949, [43, 12]), (158877, [44, 25]), (74663, [45, 3]), (114812, [46, 3]), (2434386, [47, 5]), (312231, [47, 10]), (715565, [47, 16]), (1683665, [47, 17]), (1959312, [47, 20]), (2626, [1, 1, 16]), (9037, [5, 1, 17]), (2641, [5, 1, 3]), (60625, [5, 48, 25]), (3558, [1, 10, 29]), (4691, [5, 22, 3]), (3029, [1, 10, 24]), (31170, [1, 29, 17]), (15707, [1, 16, 18]), (1763, [5, 29, 3]), (9745, [1, 16, 3]), (19744, [5, 16, 12]), (63589, [1, 16, 31]), (575, [1, 29, 25]), (48472, [1, 17, 17]), (19594, [1, 17, 18]), (70616, [5, 17, 25]), (210739, [1, 18, 11]), (25508, [5, 33, 3]), (38149, [5, 11, 3]), (128624, [1, 11, 12]), (176929, [5, 34, 25]), (3582, [1, 6, 3]), (4950, [5, 3, 3]), (82140, [5, 3, 31]), (23630, [5, 3, 24]), (39631, [5, 3, 8]), (326196, [5, 12, 24]), (189953, [1, 24, 24]), (7337, [48, 33, 3]), (1663, [48, 33, 25]), (2434, [49, 19, 25]), (93126, [48, 6, 25]), (13940, [48, 3, 31]), (33445, [10, 22, 11]), (75656, [10, 16, 6]), (3713, [10, 29, 12]), (55712, [10, 23, 3]), (43034, [22, 17, 3]), (329087, [10, 17, 12]), (22558, [10, 23, 25]), (78510, [22, 17, 25]), (128289, [10, 33, 11]), (11286, [10, 33, 3]), (9327, [10, 18, 24]), (259201, [10, 11, 24]), (36159, [10, 34, 25]), (12590, [10, 19, 24]), (9781, [22, 3, 3]), (14586, [22, 3, 25]), (83593, [10, 12, 24]), (1141, [16, 16, 33]), (31769, [16, 29, 12]), (16552, [29, 29, 25]), (18627, [29, 17, 18]), (109811, [16, 17, 12]), (8725, [29, 23, 25]), (50972, [29, 18, 11]), (7618, [16, 33, 3]), (15828, [29, 18, 12]), (8441, [16, 18, 24]), (10449, [29, 33, 25]), (806, [29, 34, 25]), (7241, [16, 19, 24]), (130918, [29, 19, 25]), (852, [29, 7, 25]), (45772, [16, 12, 24]), (38434, [16, 12, 25]), (70697, [29, 24, 25]), (14540, [29, 25, 25]), (168202, [17, 17, 12]), (11669, [17, 33, 3]), (721671, [17, 11, 12]), (18776, [23, 3, 31]), (40991, [17, 3, 8]), (693, [23, 3, 25]), (224435, [17, 12, 12]), (212195, [17, 12, 24]), (205955, [17, 20, 25]), (50066, [33, 11, 3]), (56353, [18, 11, 12]), (163307, [33, 11, 25]), (11697, [33, 19, 3]), (194265, [18, 19, 24]), (1303, [33, 3, 3]), (15570, [33, 3, 12]), (1852, [33, 3, 20]), (81885, [18, 24, 24]), (3488, [11, 3, 25]), (1970, [34, 20, 25]), (7915, [34, 25, 25]), (4150, [6, 3, 24]), (2344, [6, 24, 24]), (9415, [6, 20, 25]), (80162, [7, 12, 25]), (69889, [3, 31, 8]), (11684, [3, 24, 8]), (3933, [3, 8, 25]), (58875, [12, 12, 24]), (66963, [12, 24, 24]), (22542, [12, 24, 25])]⟩⟩

def bittt_node_rpmpmmpppmmmpmmStage0Input : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261013) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (433081) 500000)), ((mkRat (186201) 500000), (mkRat (84223) 100000))]

def bittt_node_rpmpmmpppmmmpmmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmpmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpmmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage0Facts0
theorem bittt_node_rpmpmmpppmmmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts0 bittt_node_rpmpmmpppmmmpmmStage0SignData1 = some bittt_node_rpmpmmpppmmmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpmmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage0Facts1
theorem bittt_node_rpmpmmpppmmmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts1 bittt_node_rpmpmmpppmmmpmmStage0SignData2 = some bittt_node_rpmpmmpppmmmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpmmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage0Facts2
theorem bittt_node_rpmpmmpppmmmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts2 bittt_node_rpmpmmpppmmmpmmStage0SignData3 = some bittt_node_rpmpmmpppmmmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpmmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage0Facts3
theorem bittt_node_rpmpmmpppmmmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts3 bittt_node_rpmpmmpppmmmpmmStage0SignData4 = some bittt_node_rpmpmmpppmmmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmpmmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage0Facts4
theorem bittt_node_rpmpmmpppmmmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts4 bittt_node_rpmpmmpppmmmpmmStage0SignData5 = some bittt_node_rpmpmmpppmmmpmmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage0.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmpmmStage0Facts6 : List SFact := bittt_node_rpmpmmpppmmmpmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage0Facts5
theorem bittt_node_rpmpmmpppmmmpmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts5 bittt_node_rpmpmmpppmmmpmmStage0SignData6 = some bittt_node_rpmpmmpppmmmpmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts0 bittt_node_rpmpmmpppmmmpmmStage0.signs = some bittt_node_rpmpmmpppmmmpmmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmpmmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmpmmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmpmmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmpmmStage0SignData4 ++ (bittt_node_rpmpmmpppmmmpmmStage0SignData5 ++ (bittt_node_rpmpmmpppmmmpmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmpmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage0Signs5_checked (bittt_node_rpmpmmpppmmmpmmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds9_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.area.seeds (72,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Seeds_checked : bittt_node_rpmpmmpppmmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds4_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds5_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds6_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds7_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds8_checked, bittt_node_rpmpmmpppmmmpmmStage0Seeds9_checked]

def bittt_node_rpmpmmpppmmmpmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (5304589) 31250000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (436003) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (183016832007) 200000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (35828798087) 200000000000))⟩,
    ⟨47, true, ((mkRat (142691836833) 200000000000))⟩,
    ⟨48, true, ((mkRat (308971) 1000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (7039147163) 62500000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (347) 500))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (36358919787) 125000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (52550551263) 62500000000))⟩,
    ⟨13, false, ((mkRat (470491) 500000))⟩,
    ⟨15, false, ((mkRat (66514724143) 125000000000))⟩,
    ⟨17, false, ((mkRat (470491) 500000))⟩,
    ⟨18, false, ((mkRat (207086143159) 250000000000))⟩,
    ⟨26, false, ((mkRat (79895231523) 125000000000))⟩,
    ⟨34, false, ((mkRat (30928567451) 31250000000))⟩,
    ⟨37, false, ((mkRat (9840120927) 12500000000))⟩,
    ⟨38, false, ((mkRat (236417666519) 250000000000))⟩,
    ⟨47, false, ((mkRat (29794532021) 31250000000))⟩,
    ⟨48, false, ((mkRat (25198107649) 31250000000))⟩,
    ⟨137, false, ((mkRat (776923) 1000000))⟩,
    ⟨247, false, ((mkRat (861043639487) 1000000000000))⟩,
    ⟨347, false, ((mkRat (43758634129) 62500000000))⟩,
    ⟨348, false, ((mkRat (175033926879) 250000000000))⟩,
    ⟨358, false, ((mkRat (346621541153) 500000000000))⟩,
    ⟨457, false, ((mkRat (781337700253) 1000000000000))⟩,
    ⟨458, false, ((mkRat (172632481861) 250000000000))⟩,
    ⟨36, false, ((mkRat (169559) 250000))⟩,
    ⟨19, true, ((mkRat (177873) 500000))⟩,
    ⟨345, false, ((mkRat (717571) 1000000))⟩,
    ⟨15, true, ((mkRat (20497) 125000))⟩,
    ⟨28, true, ((mkRat (334763) 1000000))⟩,
    ⟨45, true, ((mkRat (96197) 500000))⟩,
    ⟨58, true, ((mkRat (114949) 1000000))⟩,
    ⟨346, true, ((mkRat (61917) 500000))⟩,
    ⟨134, true, ((mkRat (3443) 25000))⟩,
    ⟨46, true, ((mkRat (759) 5000))⟩,
    ⟨147, true, ((mkRat (13249) 125000))⟩,
    ⟨357, true, ((mkRat (85027) 500000))⟩,
    ⟨156, true, ((mkRat (93673) 1000000))⟩,
    ⟨178, true, ((mkRat (30113) 250000))⟩,
    ⟨257, true, ((mkRat (82377) 500000))⟩,
    ⟨236, true, ((mkRat (5873) 40000))⟩,
    ⟨346, true, ((mkRat (128067) 1000000))⟩,
    ⟨356, true, ((mkRat (131847) 1000000))⟩,
    ⟨168, true, ((mkRat (142097) 1000000))⟩,
    ⟨167, true, ((mkRat (29681) 200000))⟩,
    ⟨245, true, ((mkRat (113243) 1000000))⟩,
    ⟨258, true, ((mkRat (14617) 100000))⟩,
    ⟨359, true, ((mkRat (104983) 1000000))⟩,
    ⟨468, true, ((mkRat (2711) 25000))⟩,
    ⟨89, true, ((mkRat (11889) 100000))⟩,
    ⟨12, true, ((mkRat (43747) 125000))⟩,
    ⟨345, false, ((mkRat (704321) 1000000))⟩,
    ⟨36, true, ((mkRat (317847) 1000000))⟩,
    ⟨37, true, ((mkRat (178027) 500000))⟩,
    ⟨39, true, ((mkRat (290983) 1000000))⟩,
    ⟨48, true, ((mkRat (8831) 25000))⟩,
    ⟨78, true, ((mkRat (30489) 100000))⟩,
    ⟨123, true, ((mkRat (13313) 40000))⟩,
    ⟨159, true, ((mkRat (279673) 1000000))⟩,
    ⟨345, true, ((mkRat (176457) 500000))⟩,
    ⟨346, true, ((mkRat (136959) 1000000))⟩,
    ⟨468, true, ((mkRat (152273) 1000000))⟩,
    ⟨678, true, ((mkRat (61607) 500000))⟩,
    ⟨49, false, ((mkRat (30231) 40000))⟩,
    ⟨239, true, ((mkRat (58351) 500000))⟩,
    ⟨489, true, ((mkRat (371) 3125))⟩,
    ⟨567, true, ((mkRat (198591) 1000000))⟩,
    ⟨359, true, ((mkRat (25051) 200000))⟩,
    ⟨45, false, ((mkRat (543801) 1000000))⟩,
    ⟨135, false, ((mkRat (6567) 10000))⟩,
    ⟨58, true, ((mkRat (118007) 1000000))⟩,
    ⟨145, true, ((mkRat (49909) 500000))⟩,
    ⟨157, false, ((mkRat (405217) 500000))⟩,
    ⟨568, true, ((mkRat (118543) 1000000))⟩,
    ⟨149, true, ((mkRat (49311) 500000))⟩,
    ⟨569, true, ((mkRat (28613) 250000))⟩,
    ⟨467, true, ((mkRat (106971) 500000))⟩,
    ⟨469, true, ((mkRat (120469) 1000000))⟩,
    ⟨236, true, ((mkRat (151767) 1000000))⟩,
    ⟨239, true, ((mkRat (3013) 25000))⟩,
    ⟨459, false, ((mkRat (295281) 500000))⟩,
    ⟨16, true, ((mkRat (93079) 500000))⟩,
    ⟨46, true, ((mkRat (158241) 1000000))⟩,
    ⟨169, true, ((mkRat (100359) 1000000))⟩,
    ⟨149, true, ((mkRat (99913) 1000000))⟩,
    ⟨36, true, ((mkRat (333257) 1000000))⟩,
    ⟨156, true, ((mkRat (4319) 40000))⟩,
    ⟨678, true, ((mkRat (65471) 500000))⟩,
    ⟨36, false, ((mkRat (10341) 15625))⟩,
    ⟨28, true, ((mkRat (357177) 1000000))⟩,
    ⟨48, true, ((mkRat (201757) 500000))⟩,
    ⟨123, true, ((mkRat (337767) 1000000))⟩,
    ⟨159, true, ((mkRat (161393) 500000))⟩,
    ⟨345, true, ((mkRat (180903) 500000))⟩,
    ⟨348, true, ((mkRat (3809) 12500))⟩,
    ⟨458, true, ((mkRat (45477) 125000))⟩,
    ⟨459, true, ((mkRat (327921) 1000000))⟩,
    ⟨346, true, ((mkRat (27843) 200000))⟩,
    ⟨134, true, ((mkRat (140687) 1000000))⟩,
    ⟨46, true, ((mkRat (158857) 1000000))⟩,
    ⟨147, true, ((mkRat (10691) 100000))⟩,
    ⟨357, true, ((mkRat (90281) 500000))⟩,
    ⟨257, true, ((mkRat (172369) 1000000))⟩,
    ⟨236, true, ((mkRat (155939) 1000000))⟩,
    ⟨356, true, ((mkRat (71073) 500000))⟩,
    ⟨168, true, ((mkRat (32089) 200000))⟩,
    ⟨245, true, ((mkRat (1774) 15625))⟩,
    ⟨258, true, ((mkRat (29959) 200000))⟩,
    ⟨359, true, ((mkRat (128019) 1000000))⟩,
    ⟨139, true, ((mkRat (122439) 1000000))⟩,
    ⟨89, true, ((mkRat (121951) 1000000))⟩,
    ⟨27, true, ((mkRat (358369) 1000000))⟩,
    ⟨37, true, ((mkRat (183281) 500000))⟩,
    ⟨39, true, ((mkRat (314019) 1000000))⟩,
    ⟨48, true, ((mkRat (40413) 100000))⟩,
    ⟨78, true, ((mkRat (307951) 1000000))⟩,
    ⟨123, true, ((mkRat (341939) 1000000))⟩,
    ⟨135, true, ((mkRat (343121) 1000000))⟩,
    ⟨345, true, ((mkRat (374361) 1000000))⟩,
    ⟨359, true, ((mkRat (71067) 500000))⟩,
    ⟨15, false, ((mkRat (504861) 1000000))⟩,
    ⟨346, true, ((mkRat (28053) 200000))⟩,
    ⟨468, true, ((mkRat (33127) 200000))⟩,
    ⟨567, true, ((mkRat (50569) 250000))⟩,
    ⟨135, false, ((mkRat (656421) 1000000))⟩,
    ⟨58, true, ((mkRat (118369) 1000000))⟩,
    ⟨145, true, ((mkRat (25069) 250000))⟩,
    ⟨568, true, ((mkRat (3733) 31250))⟩,
    ⟨569, true, ((mkRat (60047) 500000))⟩,
    ⟨467, true, ((mkRat (109197) 500000))⟩,
    ⟨468, true, ((mkRat (83097) 500000))⟩,
    ⟨469, true, ((mkRat (127779) 1000000))⟩,
    ⟨239, true, ((mkRat (60783) 500000))⟩,
    ⟨459, false, ((mkRat (590509) 1000000))⟩,
    ⟨489, true, ((mkRat (124077) 1000000))⟩,
    ⟨16, true, ((mkRat (46623) 250000))⟩,
    ⟨46, true, ((mkRat (19893) 125000))⟩,
    ⟨169, true, ((mkRat (50979) 500000))⟩,
    ⟨149, true, ((mkRat (100373) 1000000))⟩,
    ⟨36, true, ((mkRat (67677) 200000))⟩,
    ⟨156, true, ((mkRat (27141) 250000))⟩,
    ⟨678, true, ((mkRat (2082) 15625))⟩,
    ⟨36, false, ((mkRat (66149) 100000))⟩,
    ⟨28, true, ((mkRat (90291) 250000))⟩,
    ⟨39, true, ((mkRat (164067) 500000))⟩,
    ⟨48, true, ((mkRat (209169) 500000))⟩,
    ⟨135, true, ((mkRat (34371) 100000))⟩,
    ⟨159, true, ((mkRat (41327) 125000))⟩,
    ⟨345, true, ((mkRat (375411) 1000000))⟩,
    ⟨348, true, ((mkRat (310077) 1000000))⟩,
    ⟨458, true, ((mkRat (7573) 20000))⟩,
    ⟨459, true, ((mkRat (340873) 1000000))⟩,
    ⟨346, true, ((mkRat (17629) 125000))⟩,
    ⟨134, true, ((mkRat (28261) 200000))⟩,
    ⟨46, true, ((mkRat (79677) 500000))⟩,
    ⟨147, true, ((mkRat (26743) 250000))⟩,
    ⟨357, true, ((mkRat (38231) 200000))⟩,
    ⟨257, true, ((mkRat (5419) 31250))⟩,
    ⟨236, true, ((mkRat (31371) 200000))⟩,
    ⟨356, true, ((mkRat (36011) 250000))⟩,
    ⟨168, true, ((mkRat (3259) 20000))⟩,
    ⟨258, true, ((mkRat (14987) 100000))⟩,
    ⟨139, true, ((mkRat (123979) 1000000))⟩,
    ⟨268, true, ((mkRat (180207) 1000000))⟩,
    ⟨89, true, ((mkRat (122589) 1000000))⟩,
    ⟨27, true, ((mkRat (22463) 62500))⟩,
    ⟨37, true, ((mkRat (75431) 200000))⟩,
    ⟨48, true, ((mkRat (104637) 250000))⟩,
    ⟨78, true, ((mkRat (308589) 1000000))⟩,
    ⟨123, true, ((mkRat (68571) 200000))⟩,
    ⟨128, true, ((mkRat (436157) 1000000))⟩,
    ⟨135, true, ((mkRat (43201) 125000))⟩,
    ⟨345, true, ((mkRat (94519) 250000))⟩,
    ⟨359, true, ((mkRat (3617) 25000))⟩,
    ⟨15, false, ((mkRat (251187) 500000))⟩,
    ⟨346, true, ((mkRat (70627) 500000))⟩,
    ⟨468, true, ((mkRat (168197) 1000000))⟩,
    ⟨567, true, ((mkRat (202351) 1000000))⟩,
    ⟨135, false, ((mkRat (656363) 1000000))⟩,
    ⟨58, true, ((mkRat (29611) 250000))⟩,
    ⟨145, true, ((mkRat (100357) 1000000))⟩,
    ⟨568, true, ((mkRat (7483) 62500))⟩,
    ⟨569, true, ((mkRat (30397) 250000))⟩,
    ⟨467, true, ((mkRat (218601) 1000000))⟩,
    ⟨468, true, ((mkRat (84689) 500000))⟩,
    ⟨469, true, ((mkRat (129739) 1000000))⟩,
    ⟨239, true, ((mkRat (121671) 1000000))⟩,
    ⟨459, false, ((mkRat (1181) 2000))⟩,
    ⟨489, true, ((mkRat (125779) 1000000))⟩,
    ⟨16, true, ((mkRat (186591) 1000000))⟩,
    ⟨46, true, ((mkRat (79707) 500000))⟩,
    ⟨169, true, ((mkRat (102291) 1000000))⟩,
    ⟨149, true, ((mkRat (100467) 1000000))⟩,
    ⟨36, true, ((mkRat (13589) 40000))⟩,
    ⟨156, true, ((mkRat (54297) 500000))⟩,
    ⟨678, true, ((mkRat (66933) 500000))⟩,
    ⟨28, true, ((mkRat (180657) 500000))⟩,
    ⟨39, true, ((mkRat (8267) 25000))⟩,
    ⟨48, true, ((mkRat (13181) 31250))⟩,
    ⟨135, true, ((mkRat (172819) 500000))⟩,
    ⟨158, true, ((mkRat (48909) 125000))⟩,
    ⟨159, true, ((mkRat (332473) 1000000))⟩,
    ⟨345, true, ((mkRat (189149) 500000))⟩,
    ⟨348, true, ((mkRat (311779) 1000000))⟩,
    ⟨458, true, ((mkRat (191053) 500000))⟩,
    ⟨459, true, ((mkRat (344327) 1000000))⟩,
    ⟨346, true, ((mkRat (8841) 62500))⟩,
    ⟨134, true, ((mkRat (141501) 1000000))⟩,
    ⟨46, true, ((mkRat (15947) 100000))⟩,
    ⟨147, true, ((mkRat (106983) 1000000))⟩,
    ⟨357, true, ((mkRat (96229) 500000))⟩,
    ⟨257, true, ((mkRat (34891) 200000))⟩,
    ⟨258, true, ((mkRat (150367) 1000000))⟩,
    ⟨236, true, ((mkRat (6279) 40000))⟩,
    ⟨356, true, ((mkRat (144453) 1000000))⟩,
    ⟨168, true, ((mkRat (81813) 500000))⟩,
    ⟨139, true, ((mkRat (124193) 1000000))⟩,
    ⟨268, true, ((mkRat (1447) 8000))⟩,
    ⟨89, true, ((mkRat (122791) 1000000))⟩,
    ⟨27, true, ((mkRat (72091) 200000))⟩,
    ⟨37, true, ((mkRat (189229) 500000))⟩,
    ⟨78, true, ((mkRat (308791) 1000000))⟩,
    ⟨123, true, ((mkRat (13719) 40000))⟩,
    ⟨128, true, ((mkRat (437501) 1000000))⟩,
    ⟨345, true, ((mkRat (378909) 1000000))⟩,
    ⟨359, true, ((mkRat (145067) 1000000))⟩,
    ⟨346, true, ((mkRat (70763) 500000))⟩,
    ⟨567, true, ((mkRat (202373) 1000000))⟩,
    ⟨45, false, ((mkRat (258903) 500000))⟩,
    ⟨135, false, ((mkRat (131269) 200000))⟩,
    ⟨58, true, ((mkRat (29617) 250000))⟩,
    ⟨145, true, ((mkRat (100381) 1000000))⟩,
    ⟨568, true, ((mkRat (119801) 1000000))⟩,
    ⟨569, true, ((mkRat (121987) 1000000))⟩,
    ⟨467, true, ((mkRat (10931) 50000))⟩,
    ⟨468, true, ((mkRat (85081) 500000))⟩,
    ⟨469, true, ((mkRat (65127) 500000))⟩,
    ⟨239, true, ((mkRat (24337) 200000))⟩,
    ⟨459, false, ((mkRat (590497) 1000000))⟩,
    ⟨489, true, ((mkRat (5047) 40000))⟩,
    ⟨16, true, ((mkRat (186619) 1000000))⟩,
    ⟨46, true, ((mkRat (159489) 1000000))⟩,
    ⟨169, true, ((mkRat (102381) 1000000))⟩,
    ⟨149, true, ((mkRat (6281) 62500))⟩,
    ⟨36, true, ((mkRat (339903) 1000000))⟩,
    ⟨156, true, ((mkRat (27151) 250000))⟩,
    ⟨678, true, ((mkRat (33507) 250000))⟩,
    ⟨28, true, ((mkRat (72367) 200000))⟩,
    ⟨39, true, ((mkRat (331067) 1000000))⟩,
    ⟨48, true, ((mkRat (422651) 1000000))⟩,
    ⟨158, true, ((mkRat (392031) 1000000))⟩,
    ⟨159, true, ((mkRat (83243) 250000))⟩,
    ⟨345, true, ((mkRat (378979) 1000000))⟩,
    ⟨348, true, ((mkRat (12487) 40000))⟩,
    ⟨458, true, ((mkRat (382963) 1000000))⟩,
    ⟨459, true, ((mkRat (345241) 1000000))⟩,
    ⟨346, true, ((mkRat (141553) 1000000))⟩,
    ⟨134, true, ((mkRat (141547) 1000000))⟩,
    ⟨46, true, ((mkRat (19937) 125000))⟩,
    ⟨147, true, ((mkRat (53493) 500000))⟩,
    ⟨357, true, ((mkRat (192711) 1000000))⟩,
    ⟨257, true, ((mkRat (21823) 125000))⟩,
    ⟨258, true, ((mkRat (6023) 40000))⟩,
    ⟨236, true, ((mkRat (157047) 1000000))⟩,
    ⟨356, true, ((mkRat (2891) 20000))⟩,
    ⟨168, true, ((mkRat (163791) 1000000))⟩,
    ⟨139, true, ((mkRat (62119) 500000))⟩,
    ⟨268, true, ((mkRat (9059) 50000))⟩,
    ⟨89, true, ((mkRat (61419) 500000))⟩,
    ⟨27, true, ((mkRat (45073) 125000))⟩,
    ⟨37, true, ((mkRat (378711) 1000000))⟩,
    ⟨78, true, ((mkRat (154419) 500000))⟩,
    ⟨123, true, ((mkRat (343047) 1000000))⟩,
    ⟨128, true, ((mkRat (437971) 1000000))⟩,
    ⟨345, true, ((mkRat (379103) 1000000))⟩,
    ⟨359, true, ((mkRat (72563) 500000))⟩,
    ⟨346, true, ((mkRat (14157) 100000))⟩,
    ⟨567, true, ((mkRat (202379) 1000000))⟩,
    ⟨45, false, ((mkRat (129403) 250000))⟩,
    ⟨135, false, ((mkRat (32817) 50000))⟩,
    ⟨58, true, ((mkRat (59237) 500000))⟩,
    ⟨145, true, ((mkRat (100387) 1000000))⟩,
    ⟨568, true, ((mkRat (5991) 50000))⟩,
    ⟨569, true, ((mkRat (30523) 250000))⟩,
    ⟨467, true, ((mkRat (1749) 8000))⟩,
    ⟨468, true, ((mkRat (10647) 62500))⟩,
    ⟨469, true, ((mkRat (16299) 125000))⟩,
    ⟨239, true, ((mkRat (121693) 1000000))⟩,
    ⟨459, false, ((mkRat (18453) 31250))⟩,
    ⟨489, true, ((mkRat (63137) 500000))⟩,
    ⟨16, true, ((mkRat (186623) 1000000))⟩,
    ⟨46, true, ((mkRat (159501) 1000000))⟩,
    ⟨169, true, ((mkRat (102403) 1000000))⟩,
    ⟨149, true, ((mkRat (100503) 1000000))⟩,
    ⟨36, true, ((mkRat (16997) 50000))⟩,
    ⟨156, true, ((mkRat (54303) 500000))⟩,
    ⟨678, true, ((mkRat (16759) 125000))⟩,
    ⟨28, true, ((mkRat (362049) 1000000))⟩,
    ⟨39, true, ((mkRat (165563) 500000))⟩,
    ⟨48, true, ((mkRat (422853) 1000000))⟩,
    ⟨158, true, ((mkRat (392217) 1000000))⟩,
    ⟨159, true, ((mkRat (333101) 1000000))⟩,
    ⟨345, true, ((mkRat (4739) 12500))⟩,
    ⟨348, true, ((mkRat (156137) 500000))⟩,
    ⟨458, true, ((mkRat (95793) 250000))⟩,
    ⟨459, true, ((mkRat (86371) 250000))⟩,
    ⟨346, true, ((mkRat (5663) 40000))⟩,
    ⟨134, true, ((mkRat (70779) 500000))⟩,
    ⟨46, true, ((mkRat (79751) 500000))⟩,
    ⟨147, true, ((mkRat (106987) 1000000))⟩,
    ⟨357, true, ((mkRat (24101) 125000))⟩,
    ⟨258, true, ((mkRat (150639) 1000000))⟩,
    ⟨236, true, ((mkRat (157079) 1000000))⟩,
    ⟨356, true, ((mkRat (14457) 100000))⟩,
    ⟨168, true, ((mkRat (163829) 1000000))⟩,
    ⟨139, true, ((mkRat (62127) 500000))⟩,
    ⟨268, true, ((mkRat (90617) 500000))⟩,
    ⟨89, true, ((mkRat (2457) 20000))⟩,
    ⟨37, true, ((mkRat (47351) 125000))⟩,
    ⟨78, true, ((mkRat (6177) 20000))⟩,
    ⟨123, true, ((mkRat (343079) 1000000))⟩,
    ⟨128, true, ((mkRat (438063) 1000000))⟩,
    ⟨345, true, ((mkRat (75829) 200000))⟩,
    ⟨359, true, ((mkRat (145141) 1000000))⟩,
    ⟨346, true, ((mkRat (141579) 1000000))⟩,
    ⟨567, true, ((mkRat (10119) 50000))⟩,
    ⟨45, false, ((mkRat (51757) 100000))⟩,
    ⟨135, false, ((mkRat (656339) 1000000))⟩,
    ⟨58, true, ((mkRat (4739) 40000))⟩,
    ⟨145, true, ((mkRat (25097) 250000))⟩,
    ⟨568, true, ((mkRat (59913) 500000))⟩,
    ⟨569, true, ((mkRat (3053) 25000))⟩,
    ⟨467, true, ((mkRat (218627) 1000000))⟩,
    ⟨468, true, ((mkRat (170399) 1000000))⟩,
    ⟨469, true, ((mkRat (32607) 250000))⟩,
    ⟨239, true, ((mkRat (121697) 1000000))⟩,
    ⟨489, true, ((mkRat (63149) 500000))⟩,
    ⟨16, true, ((mkRat (2916) 15625))⟩,
    ⟨46, true, ((mkRat (159503) 1000000))⟩,
    ⟨169, true, ((mkRat (12801) 125000))⟩,
    ⟨149, true, ((mkRat (20101) 200000))⟩,
    ⟨36, true, ((mkRat (21247) 62500))⟩,
    ⟨678, true, ((mkRat (134083) 1000000))⟩,
    ⟨28, true, ((mkRat (181057) 500000))⟩,
    ⟨39, true, ((mkRat (331141) 1000000))⟩,
    ⟨48, true, ((mkRat (211451) 500000))⟩,
    ⟨158, true, ((mkRat (392261) 1000000))⟩,
    ⟨159, true, ((mkRat (166567) 500000))⟩,
    ⟨345, true, ((mkRat (379149) 1000000))⟩,
    ⟨348, true, ((mkRat (156149) 500000))⟩,
    ⟨458, true, ((mkRat (15329) 40000))⟩,
    ⟨459, true, ((mkRat (86387) 250000))⟩,
    ⟨346, true, ((mkRat (141581) 1000000))⟩,
    ⟨134, true, ((mkRat (141561) 1000000))⟩,
    ⟨46, true, ((mkRat (9969) 62500))⟩,
    ⟨357, true, ((mkRat (192829) 1000000))⟩,
    ⟨258, true, ((mkRat (150653) 1000000))⟩,
    ⟨236, true, ((mkRat (15709) 100000))⟩,
    ⟨356, true, ((mkRat (5783) 40000))⟩,
    ⟨168, true, ((mkRat (163839) 1000000))⟩,
    ⟨139, true, ((mkRat (124257) 1000000))⟩,
    ⟨28, true, ((mkRat (22633) 62500))⟩,
    ⟨37, true, ((mkRat (378829) 1000000))⟩,
    ⟨123, true, ((mkRat (34309) 100000))⟩,
    ⟨345, true, ((mkRat (94789) 250000))⟩,
    ⟨359, true, ((mkRat (72573) 500000))⟩,
    ⟨346, true, ((mkRat (70791) 500000))⟩,
    ⟨45, false, ((mkRat (517559) 1000000))⟩,
    ⟨568, true, ((mkRat (119827) 1000000))⟩,
    ⟨569, true, ((mkRat (122127) 1000000))⟩,
    ⟨468, true, ((mkRat (170411) 1000000))⟩,
    ⟨469, true, ((mkRat (130437) 1000000))⟩,
    ⟨239, true, ((mkRat (60849) 500000))⟩,
    ⟨489, true, ((mkRat (3947) 31250))⟩,
    ⟨169, true, ((mkRat (102409) 1000000))⟩,
    ⟨69, true, ((mkRat (126129) 1000000))⟩,
    ⟨36, true, ((mkRat (67991) 200000))⟩,
    ⟨39, true, ((mkRat (165573) 500000))⟩,
    ⟨159, true, ((mkRat (166571) 500000))⟩,
    ⟨345, true, ((mkRat (379157) 1000000))⟩,
    ⟨348, true, ((mkRat (19519) 62500))⟩,
    ⟨458, true, ((mkRat (191619) 500000))⟩,
    ⟨459, true, ((mkRat (86391) 250000))⟩,
    ⟨346, true, ((mkRat (141583) 1000000))⟩,
    ⟨134, true, ((mkRat (70781) 500000))⟩,
    ⟨357, true, ((mkRat (38567) 200000))⟩,
    ⟨236, true, ((mkRat (157093) 1000000))⟩,
    ⟨356, true, ((mkRat (2259) 15625))⟩,
    ⟨139, true, ((mkRat (62129) 500000))⟩,
    ⟨37, true, ((mkRat (75767) 200000))⟩,
    ⟨123, true, ((mkRat (343093) 1000000))⟩,
    ⟨345, true, ((mkRat (379159) 1000000))⟩,
    ⟨359, true, ((mkRat (145147) 1000000))⟩,
    ⟨45, false, ((mkRat (129389) 250000))⟩,
    ⟨569, true, ((mkRat (122129) 1000000))⟩,
    ⟨468, true, ((mkRat (85207) 500000))⟩,
    ⟨469, true, ((mkRat (3261) 25000))⟩,
    ⟨239, true, ((mkRat (121699) 1000000))⟩,
    ⟨36, true, ((mkRat (84989) 250000))⟩,
    ⟨39, true, ((mkRat (331147) 1000000))⟩,
    ⟨46, false, ((mkRat (249603) 500000))⟩,
    ⟨159, true, ((mkRat (41643) 125000))⟩,
    ⟨458, true, ((mkRat (383241) 1000000))⟩,
    ⟨459, true, ((mkRat (345569) 1000000))⟩,
    ⟨357, true, ((mkRat (48209) 250000))⟩,
    ⟨139, true, ((mkRat (124259) 1000000))⟩,
    ⟨37, true, ((mkRat (94709) 250000))⟩,
    ⟨359, true, ((mkRat (36287) 250000))⟩,
    ⟨569, true, ((mkRat (12213) 100000))⟩,
    ⟨489, true, ((mkRat (63153) 500000))⟩,
    ⟨39, true, ((mkRat (82787) 250000))⟩,
    ⟨459, true, ((mkRat (34557) 100000))⟩]
theorem bittt_node_rpmpmmpppmmmpmmStage0Records_eq : bittt_node_rpmpmmpppmmmpmmStage0Records = bittt_node_rpmpmmpppmmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpmmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area3_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area4_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area5_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area6_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area7_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area8_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area9_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area10_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area11_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area12_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area13_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area14_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area15_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area16_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area17_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area18_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area19_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area20_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area21_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area22_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area23_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area24_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area25_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area26_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area27_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area28_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area29_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area30_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area31_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area32_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records (384,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Area_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.area.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 3)] bittt_node_rpmpmmpppmmmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmStage0Area0_checked, bittt_node_rpmpmmpppmmmpmmStage0Area1_checked, bittt_node_rpmpmmpppmmmpmmStage0Area2_checked, bittt_node_rpmpmmpppmmmpmmStage0Area3_checked, bittt_node_rpmpmmpppmmmpmmStage0Area4_checked, bittt_node_rpmpmmpppmmmpmmStage0Area5_checked, bittt_node_rpmpmmpppmmmpmmStage0Area6_checked, bittt_node_rpmpmmpppmmmpmmStage0Area7_checked, bittt_node_rpmpmmpppmmmpmmStage0Area8_checked, bittt_node_rpmpmmpppmmmpmmStage0Area9_checked, bittt_node_rpmpmmpppmmmpmmStage0Area10_checked, bittt_node_rpmpmmpppmmmpmmStage0Area11_checked, bittt_node_rpmpmmpppmmmpmmStage0Area12_checked, bittt_node_rpmpmmpppmmmpmmStage0Area13_checked, bittt_node_rpmpmmpppmmmpmmStage0Area14_checked, bittt_node_rpmpmmpppmmmpmmStage0Area15_checked, bittt_node_rpmpmmpppmmmpmmStage0Area16_checked, bittt_node_rpmpmmpppmmmpmmStage0Area17_checked, bittt_node_rpmpmmpppmmmpmmStage0Area18_checked, bittt_node_rpmpmmpppmmmpmmStage0Area19_checked, bittt_node_rpmpmmpppmmmpmmStage0Area20_checked, bittt_node_rpmpmmpppmmmpmmStage0Area21_checked, bittt_node_rpmpmmpppmmmpmmStage0Area22_checked, bittt_node_rpmpmmpppmmmpmmStage0Area23_checked, bittt_node_rpmpmmpppmmmpmmStage0Area24_checked, bittt_node_rpmpmmpppmmmpmmStage0Area25_checked, bittt_node_rpmpmmpppmmmpmmStage0Area26_checked, bittt_node_rpmpmmpppmmmpmmStage0Area27_checked, bittt_node_rpmpmmpppmmmpmmStage0Area28_checked, bittt_node_rpmpmmpppmmmpmmStage0Area29_checked, bittt_node_rpmpmmpppmmmpmmStage0Area30_checked, bittt_node_rpmpmmpppmmmpmmStage0Area31_checked, bittt_node_rpmpmmpppmmmpmmStage0Area32_checked]

theorem bittt_node_rpmpmmpppmmmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors (16,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Factors_checked : bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmStage0Factors0_checked, bittt_node_rpmpmmpppmmmpmmStage0Factors1_checked, bittt_node_rpmpmmpppmmmpmmStage0Factors2_checked]

def bittt_node_rpmpmmpppmmmpmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (266271) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (108213) 125000)), ((mkRat (186201) 500000), (mkRat (419187) 500000))]
theorem bittt_node_rpmpmmpppmmmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0CutData1 = some bittt_node_rpmpmmpppmmmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmpmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (651607) 1000000)), ((mkRat (365411) 1000000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (266271) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (108213) 125000)), ((mkRat (192223) 500000), (mkRat (817263) 1000000))]
theorem bittt_node_rpmpmmpppmmmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0CutBox1 bittt_node_rpmpmmpppmmmpmmStage0CutData2 = some bittt_node_rpmpmmpppmmmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmpmmStage0CutBox3 : Box := [((mkRat (71937) 100000), (mkRat (117579) 125000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (651607) 1000000)), ((mkRat (365411) 1000000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (266271) 500000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (128979) 250000), (mkRat (429369) 500000)), ((mkRat (192223) 500000), (mkRat (817263) 1000000))]
theorem bittt_node_rpmpmmpppmmmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0CutBox2 bittt_node_rpmpmmpppmmmpmmStage0CutData3 = some bittt_node_rpmpmmpppmmmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmpmmStage0CutBox4 : Box := [((mkRat (71937) 100000), (mkRat (117579) 125000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (651551) 1000000)), ((mkRat (365411) 1000000), (mkRat (715047) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (266271) 500000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (128993) 250000), (mkRat (429369) 500000)), ((mkRat (384841) 1000000), (mkRat (408433) 500000))]
theorem bittt_node_rpmpmmpppmmmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0CutBox3 bittt_node_rpmpmmpppmmmpmmStage0CutData4 = some bittt_node_rpmpmmpppmmmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmpmmStage0CutBox5 : Box := [((mkRat (71937) 100000), (mkRat (117579) 125000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15291) 62500), (mkRat (651551) 1000000)), ((mkRat (365411) 1000000), (mkRat (178753) 250000)), ((mkRat (22529) 25000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (532579) 1000000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (128993) 250000), (mkRat (171737) 200000)), ((mkRat (384841) 1000000), (mkRat (408433) 500000))]
theorem bittt_node_rpmpmmpppmmmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0CutBox4 bittt_node_rpmpmmpppmmmpmmStage0CutData5 = some bittt_node_rpmpmmpppmmmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates.drop 25).take 4
def bittt_node_rpmpmmpppmmmpmmStage0CutBox6 : Box := [((mkRat (71937) 100000), (mkRat (117579) 125000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651551) 1000000)), ((mkRat (365411) 1000000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (532579) 1000000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (516001) 1000000), (mkRat (171737) 200000)), ((mkRat (384841) 1000000), (mkRat (408433) 500000))]
theorem bittt_node_rpmpmmpppmmmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0CutBox5 bittt_node_rpmpmmpppmmmpmmStage0CutData6 = some bittt_node_rpmpmmpppmmmpmmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpmmStage0CutData1 ++ (bittt_node_rpmpmmpppmmmpmmStage0CutData2 ++ (bittt_node_rpmpmmpppmmmpmmStage0CutData3 ++ (bittt_node_rpmpmmpppmmmpmmStage0CutData4 ++ (bittt_node_rpmpmmpppmmmpmmStage0CutData5 ++ (bittt_node_rpmpmmpppmmmpmmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpmmStage0CutBox6 = bittt_node_rpmpmmpppmmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0Input updates = some bittt_node_rpmpmmpppmmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmmStage0Cut5_checked (bittt_node_rpmpmmpppmmmpmmStage0Cut6_checked)))))))

theorem bittt_node_rpmpmmpppmmmpmmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmpmmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input bittt_node_rpmpmmpppmmmpmmStage0Facts6 bittt_node_rpmpmmpppmmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpmmStage0Factors_checked bittt_node_rpmpmmpppmmmpmmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmpmmStage0_checked : bittt_node_rpmpmmpppmmmpmmStage0.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpmmStage0Signs_checked bittt_node_rpmpmmpppmmmpmmStage0Area_checked (bittt_node_rpmpmmpppmmmpmmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmpmmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmpmmStage1Input : Box := [((mkRat (71937) 100000), (mkRat (117579) 125000)), ((mkRat (10901) 25000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651551) 1000000)), ((mkRat (365411) 1000000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (472623) 1000000), (mkRat (880997) 1000000)), ((mkRat (532579) 1000000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (516001) 1000000), (mkRat (171737) 200000)), ((mkRat (384841) 1000000), (mkRat (408433) 500000))]

def bittt_node_rpmpmmpppmmmpmmStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmpmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpmmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage1Facts0
theorem bittt_node_rpmpmmpppmmmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts0 bittt_node_rpmpmmpppmmmpmmStage1SignData1 = some bittt_node_rpmpmmpppmmmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpmmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage1Facts1
theorem bittt_node_rpmpmmpppmmmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts1 bittt_node_rpmpmmpppmmmpmmStage1SignData2 = some bittt_node_rpmpmmpppmmmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpmmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage1Facts2
theorem bittt_node_rpmpmmpppmmmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts2 bittt_node_rpmpmmpppmmmpmmStage1SignData3 = some bittt_node_rpmpmmpppmmmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpmmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage1Facts3
theorem bittt_node_rpmpmmpppmmmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts3 bittt_node_rpmpmmpppmmmpmmStage1SignData4 = some bittt_node_rpmpmmpppmmmpmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmpmmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmpmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage1Facts4
theorem bittt_node_rpmpmmpppmmmpmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts4 bittt_node_rpmpmmpppmmmpmmStage1SignData5 = some bittt_node_rpmpmmpppmmmpmmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmpmmStage1.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmpmmStage1Facts6 : List SFact := bittt_node_rpmpmmpppmmmpmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmStage1Facts5
theorem bittt_node_rpmpmmpppmmmpmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts5 bittt_node_rpmpmmpppmmmpmmStage1SignData6 = some bittt_node_rpmpmmpppmmmpmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts0 bittt_node_rpmpmmpppmmmpmmStage1.signs = some bittt_node_rpmpmmpppmmmpmmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmpmmStage1SignData1 ++ (bittt_node_rpmpmmpppmmmpmmStage1SignData2 ++ (bittt_node_rpmpmmpppmmmpmmStage1SignData3 ++ (bittt_node_rpmpmmpppmmmpmmStage1SignData4 ++ (bittt_node_rpmpmmpppmmmpmmStage1SignData5 ++ (bittt_node_rpmpmmpppmmmpmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts0 steps = some bittt_node_rpmpmmpppmmmpmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmStage1Signs5_checked (bittt_node_rpmpmmpppmmmpmmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds9_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.area.seeds (72,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Seeds_checked : bittt_node_rpmpmmpppmmmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmStage1Seeds0_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds1_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds2_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds3_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds4_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds5_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds6_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds7_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds8_checked, bittt_node_rpmpmmpppmmmpmmStage1Seeds9_checked]

def bittt_node_rpmpmmpppmmmpmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (71937) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (1099988667) 6250000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (37119563937) 100000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (10901) 25000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (18301823817) 20000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (7165998239) 40000000000))⟩,
    ⟨47, true, ((mkRat (142698236833) 200000000000))⟩,
    ⟨48, true, ((mkRat (79881) 250000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (56482541319) 500000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (347) 500))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (293135070141) 1000000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (13132751247) 15625000000))⟩,
    ⟨13, false, ((mkRat (117579) 125000))⟩,
    ⟨15, false, ((mkRat (33098370921) 62500000000))⟩,
    ⟨17, false, ((mkRat (117579) 125000))⟩,
    ⟨18, false, ((mkRat (51752279271) 62500000000))⟩,
    ⟨26, false, ((mkRat (19965458829) 31250000000))⟩,
    ⟨34, false, ((mkRat (494855153847) 500000000000))⟩,
    ⟨37, false, ((mkRat (49200396487) 62500000000))⟩,
    ⟨38, false, ((mkRat (472286186577) 500000000000))⟩,
    ⟨47, false, ((mkRat (953272236613) 1000000000000))⟩,
    ⟨48, false, ((mkRat (806203297413) 1000000000000))⟩,
    ⟨137, false, ((mkRat (776923) 1000000))⟩,
    ⟨247, false, ((mkRat (861006639487) 1000000000000))⟩,
    ⟨347, false, ((mkRat (700109399913) 1000000000000))⟩,
    ⟨348, false, ((mkRat (350051279127) 500000000000))⟩,
    ⟨358, false, ((mkRat (346621541153) 500000000000))⟩,
    ⟨457, false, ((mkRat (390654704453) 500000000000))⟩,
    ⟨458, false, ((mkRat (345248616493) 500000000000))⟩,
    ⟨36, false, ((mkRat (335817) 500000))⟩,
    ⟨345, false, ((mkRat (717561) 1000000))⟩,
    ⟨15, true, ((mkRat (83487) 500000))⟩,
    ⟨28, true, ((mkRat (167891) 500000))⟩,
    ⟨45, true, ((mkRat (192399) 1000000))⟩,
    ⟨58, true, ((mkRat (114949) 1000000))⟩,
    ⟨346, true, ((mkRat (123981) 1000000))⟩,
    ⟨134, true, ((mkRat (27549) 200000))⟩,
    ⟨46, true, ((mkRat (151843) 1000000))⟩,
    ⟨147, true, ((mkRat (105997) 1000000))⟩,
    ⟨357, true, ((mkRat (170871) 1000000))⟩,
    ⟨156, true, ((mkRat (93677) 1000000))⟩,
    ⟨178, true, ((mkRat (60229) 500000))⟩,
    ⟨257, true, ((mkRat (32963) 200000))⟩,
    ⟨236, true, ((mkRat (73497) 500000))⟩,
    ⟨346, true, ((mkRat (129303) 1000000))⟩,
    ⟨356, true, ((mkRat (132307) 1000000))⟩,
    ⟨168, true, ((mkRat (144851) 1000000))⟩,
    ⟨167, true, ((mkRat (29703) 200000))⟩,
    ⟨245, true, ((mkRat (14161) 125000))⟩,
    ⟨258, true, ((mkRat (147607) 1000000))⟩,
    ⟨359, true, ((mkRat (104999) 1000000))⟩,
    ⟨468, true, ((mkRat (55689) 500000))⟩,
    ⟨89, true, ((mkRat (59449) 500000))⟩,
    ⟨12, true, ((mkRat (176487) 500000))⟩,
    ⟨345, false, ((mkRat (88039) 125000))⟩,
    ⟨36, true, ((mkRat (318307) 1000000))⟩,
    ⟨37, true, ((mkRat (356871) 1000000))⟩,
    ⟨39, true, ((mkRat (290999) 1000000))⟩,
    ⟨48, true, ((mkRat (356221) 1000000))⟩,
    ⟨78, true, ((mkRat (152449) 500000))⟩,
    ⟨123, true, ((mkRat (166497) 500000))⟩,
    ⟨159, true, ((mkRat (279677) 1000000))⟩,
    ⟨345, true, ((mkRat (35461) 100000))⟩,
    ⟨346, true, ((mkRat (137087) 1000000))⟩,
    ⟨468, true, ((mkRat (76913) 500000))⟩,
    ⟨678, true, ((mkRat (123241) 1000000))⟩,
    ⟨49, false, ((mkRat (377789) 500000))⟩,
    ⟨239, true, ((mkRat (14591) 125000))⟩,
    ⟨489, true, ((mkRat (7439) 62500))⟩,
    ⟨567, true, ((mkRat (100017) 500000))⟩,
    ⟨359, true, ((mkRat (5011) 40000))⟩,
    ⟨45, false, ((mkRat (542101) 1000000))⟩,
    ⟨135, false, ((mkRat (656443) 1000000))⟩,
    ⟨58, true, ((mkRat (118009) 1000000))⟩,
    ⟨145, true, ((mkRat (99821) 1000000))⟩,
    ⟨157, false, ((mkRat (405083) 500000))⟩,
    ⟨568, true, ((mkRat (59273) 500000))⟩,
    ⟨149, true, ((mkRat (12329) 125000))⟩,
    ⟨569, true, ((mkRat (14307) 125000))⟩,
    ⟨467, true, ((mkRat (213989) 1000000))⟩,
    ⟨469, true, ((mkRat (60243) 500000))⟩,
    ⟨236, true, ((mkRat (30451) 200000))⟩,
    ⟨239, true, ((mkRat (120549) 1000000))⟩,
    ⟨459, false, ((mkRat (147619) 250000))⟩,
    ⟨16, true, ((mkRat (95053) 500000))⟩,
    ⟨46, true, ((mkRat (3957) 25000))⟩,
    ⟨169, true, ((mkRat (50187) 500000))⟩,
    ⟨149, true, ((mkRat (99917) 1000000))⟩,
    ⟨36, true, ((mkRat (334883) 1000000))⟩,
    ⟨156, true, ((mkRat (27041) 250000))⟩,
    ⟨678, true, ((mkRat (130953) 1000000))⟩,
    ⟨36, false, ((mkRat (328763) 500000))⟩,
    ⟨28, true, ((mkRat (44827) 125000))⟩,
    ⟨48, true, ((mkRat (202553) 500000))⟩,
    ⟨123, true, ((mkRat (67651) 200000))⟩,
    ⟨159, true, ((mkRat (161497) 500000))⟩,
    ⟨345, true, ((mkRat (181197) 500000))⟩,
    ⟨348, true, ((mkRat (4766) 15625))⟩,
    ⟨458, true, ((mkRat (91343) 250000))⟩,
    ⟨459, true, ((mkRat (163971) 500000))⟩,
    ⟨346, true, ((mkRat (69757) 500000))⟩,
    ⟨134, true, ((mkRat (140747) 1000000))⟩,
    ⟨46, true, ((mkRat (158943) 1000000))⟩,
    ⟨147, true, ((mkRat (26729) 250000))⟩,
    ⟨357, true, ((mkRat (181229) 1000000))⟩,
    ⟨257, true, ((mkRat (86257) 500000))⟩,
    ⟨236, true, ((mkRat (78107) 500000))⟩,
    ⟨356, true, ((mkRat (71141) 500000))⟩,
    ⟨168, true, ((mkRat (161869) 1000000))⟩,
    ⟨245, true, ((mkRat (22717) 200000))⟩,
    ⟨258, true, ((mkRat (75387) 500000))⟩,
    ⟨359, true, ((mkRat (32017) 250000))⟩,
    ⟨139, true, ((mkRat (122537) 1000000))⟩,
    ⟨89, true, ((mkRat (30499) 250000))⟩,
    ⟨37, true, ((mkRat (367229) 1000000))⟩,
    ⟨39, true, ((mkRat (78517) 250000))⟩,
    ⟨48, true, ((mkRat (405769) 1000000))⟩,
    ⟨78, true, ((mkRat (76999) 250000))⟩,
    ⟨123, true, ((mkRat (171107) 500000))⟩,
    ⟨135, true, ((mkRat (171723) 500000))⟩,
    ⟨345, true, ((mkRat (93699) 250000))⟩,
    ⟨359, true, ((mkRat (142181) 1000000))⟩,
    ⟨15, false, ((mkRat (252093) 500000))⟩,
    ⟨346, true, ((mkRat (140583) 1000000))⟩,
    ⟨468, true, ((mkRat (83387) 500000))⟩,
    ⟨567, true, ((mkRat (203203) 1000000))⟩,
    ⟨135, false, ((mkRat (4101) 6250))⟩,
    ⟨58, true, ((mkRat (947) 8000))⟩,
    ⟨145, true, ((mkRat (25071) 250000))⟩,
    ⟨568, true, ((mkRat (119457) 1000000))⟩,
    ⟨569, true, ((mkRat (120101) 1000000))⟩,
    ⟨467, true, ((mkRat (54623) 250000))⟩,
    ⟨469, true, ((mkRat (127799) 1000000))⟩,
    ⟨239, true, ((mkRat (121607) 1000000))⟩,
    ⟨459, false, ((mkRat (590423) 1000000))⟩,
    ⟨489, true, ((mkRat (24853) 200000))⟩,
    ⟨16, true, ((mkRat (190473) 1000000))⟩,
    ⟨46, true, ((mkRat (31847) 200000))⟩,
    ⟨169, true, ((mkRat (25537) 250000))⟩,
    ⟨149, true, ((mkRat (50191) 500000))⟩,
    ⟨36, true, ((mkRat (339451) 1000000))⟩,
    ⟨156, true, ((mkRat (108689) 1000000))⟩,
    ⟨678, true, ((mkRat (6663) 50000))⟩,
    ⟨36, false, ((mkRat (657159) 1000000))⟩,
    ⟨28, true, ((mkRat (362149) 1000000))⟩,
    ⟨39, true, ((mkRat (328181) 1000000))⟩,
    ⟨48, true, ((mkRat (419009) 1000000))⟩,
    ⟨135, true, ((mkRat (343971) 1000000))⟩,
    ⟨159, true, ((mkRat (165469) 500000))⟩,
    ⟨345, true, ((mkRat (75173) 200000))⟩,
    ⟨348, true, ((mkRat (62053) 200000))⟩,
    ⟨458, true, ((mkRat (379231) 1000000))⟩,
    ⟨459, true, ((mkRat (3409) 10000))⟩,
    ⟨346, true, ((mkRat (70633) 500000))⟩,
    ⟨134, true, ((mkRat (141351) 1000000))⟩,
    ⟨46, true, ((mkRat (79711) 500000))⟩,
    ⟨147, true, ((mkRat (53489) 500000))⟩,
    ⟨357, true, ((mkRat (191459) 1000000))⟩,
    ⟨257, true, ((mkRat (86769) 500000))⟩,
    ⟨236, true, ((mkRat (31411) 200000))⟩,
    ⟨356, true, ((mkRat (36039) 250000))⟩,
    ⟨168, true, ((mkRat (164297) 1000000))⟩,
    ⟨258, true, ((mkRat (75429) 500000))⟩,
    ⟨139, true, ((mkRat (124031) 1000000))⟩,
    ⟨89, true, ((mkRat (6131) 50000))⟩,
    ⟨27, true, ((mkRat (179769) 500000))⟩,
    ⟨37, true, ((mkRat (377459) 1000000))⟩,
    ⟨48, true, ((mkRat (104799) 250000))⟩,
    ⟨78, true, ((mkRat (15431) 50000))⟩,
    ⟨123, true, ((mkRat (68611) 200000))⟩,
    ⟨135, true, ((mkRat (69169) 200000))⟩,
    ⟨345, true, ((mkRat (189211) 500000))⟩,
    ⟨359, true, ((mkRat (36183) 250000))⟩,
    ⟨15, false, ((mkRat (501787) 1000000))⟩,
    ⟨346, true, ((mkRat (35371) 250000))⟩,
    ⟨468, true, ((mkRat (33849) 200000))⟩,
    ⟨567, true, ((mkRat (101643) 500000))⟩,
    ⟨135, false, ((mkRat (82013) 125000))⟩,
    ⟨58, true, ((mkRat (7403) 62500))⟩,
    ⟨145, true, ((mkRat (100363) 1000000))⟩,
    ⟨568, true, ((mkRat (11973) 100000))⟩,
    ⟨569, true, ((mkRat (30399) 250000))⟩,
    ⟨467, true, ((mkRat (109341) 500000))⟩,
    ⟨468, true, ((mkRat (169563) 1000000))⟩,
    ⟨469, true, ((mkRat (811) 6250))⟩,
    ⟨239, true, ((mkRat (15213) 125000))⟩,
    ⟨459, false, ((mkRat (295207) 500000))⟩,
    ⟨489, true, ((mkRat (3933) 31250))⟩,
    ⟨16, true, ((mkRat (23821) 125000))⟩,
    ⟨46, true, ((mkRat (159481) 1000000))⟩,
    ⟨169, true, ((mkRat (10247) 100000))⟩,
    ⟨149, true, ((mkRat (50237) 500000))⟩,
    ⟨36, true, ((mkRat (85189) 250000))⟩,
    ⟨156, true, ((mkRat (1359) 12500))⟩,
    ⟨678, true, ((mkRat (66939) 500000))⟩,
    ⟨36, false, ((mkRat (82133) 125000))⟩,
    ⟨28, true, ((mkRat (181153) 500000))⟩,
    ⟨39, true, ((mkRat (82683) 250000))⟩,
    ⟨48, true, ((mkRat (105511) 250000))⟩,
    ⟨135, true, ((mkRat (86469) 250000))⟩,
    ⟨159, true, ((mkRat (166393) 500000))⟩,
    ⟨345, true, ((mkRat (4733) 12500))⟩,
    ⟨348, true, ((mkRat (19491) 62500))⟩,
    ⟨458, true, ((mkRat (382293) 1000000))⟩,
    ⟨459, true, ((mkRat (86089) 250000))⟩,
    ⟨346, true, ((mkRat (1771) 12500))⟩,
    ⟨134, true, ((mkRat (28307) 200000))⟩,
    ⟨46, true, ((mkRat (31907) 200000))⟩,
    ⟨147, true, ((mkRat (106989) 1000000))⟩,
    ⟨357, true, ((mkRat (24091) 125000))⟩,
    ⟨257, true, ((mkRat (3491) 20000))⟩,
    ⟨236, true, ((mkRat (157167) 1000000))⟩,
    ⟨356, true, ((mkRat (2891) 20000))⟩,
    ⟨168, true, ((mkRat (82459) 500000))⟩,
    ⟨258, true, ((mkRat (943) 6250))⟩,
    ⟨139, true, ((mkRat (62119) 500000))⟩,
    ⟨268, true, ((mkRat (18189) 100000))⟩,
    ⟨89, true, ((mkRat (122809) 1000000))⟩,
    ⟨27, true, ((mkRat (7211) 20000))⟩,
    ⟨37, true, ((mkRat (47341) 125000))⟩,
    ⟨48, true, ((mkRat (211049) 500000))⟩,
    ⟨78, true, ((mkRat (308809) 1000000))⟩,
    ⟨123, true, ((mkRat (343167) 1000000))⟩,
    ⟨128, true, ((mkRat (6872) 15625))⟩,
    ⟨135, true, ((mkRat (34627) 100000))⟩,
    ⟨345, true, ((mkRat (37923) 100000))⟩,
    ⟨359, true, ((mkRat (145113) 1000000))⟩,
    ⟨15, false, ((mkRat (250681) 500000))⟩,
    ⟨346, true, ((mkRat (141747) 1000000))⟩,
    ⟨468, true, ((mkRat (169877) 1000000))⟩,
    ⟨567, true, ((mkRat (203307) 1000000))⟩,
    ⟨135, false, ((mkRat (328043) 500000))⟩,
    ⟨58, true, ((mkRat (118471) 1000000))⟩,
    ⟨145, true, ((mkRat (50193) 500000))⟩,
    ⟨568, true, ((mkRat (119803) 1000000))⟩,
    ⟨569, true, ((mkRat (24399) 200000))⟩,
    ⟨467, true, ((mkRat (218701) 1000000))⟩,
    ⟨468, true, ((mkRat (170273) 1000000))⟩,
    ⟨469, true, ((mkRat (32569) 250000))⟩,
    ⟨239, true, ((mkRat (30429) 250000))⟩,
    ⟨459, false, ((mkRat (590411) 1000000))⟩,
    ⟨489, true, ((mkRat (1972) 15625))⟩,
    ⟨16, true, ((mkRat (38119) 200000))⟩,
    ⟨46, true, ((mkRat (159553) 1000000))⟩,
    ⟨169, true, ((mkRat (102553) 1000000))⟩,
    ⟨149, true, ((mkRat (100501) 1000000))⟩,
    ⟨36, true, ((mkRat (340929) 1000000))⟩,
    ⟨156, true, ((mkRat (108729) 1000000))⟩,
    ⟨678, true, ((mkRat (134041) 1000000))⟩,
    ⟨28, true, ((mkRat (362351) 1000000))⟩,
    ⟨39, true, ((mkRat (331113) 1000000))⟩,
    ⟨48, true, ((mkRat (211413) 500000))⟩,
    ⟨135, true, ((mkRat (346279) 1000000))⟩,
    ⟨158, true, ((mkRat (7869) 20000))⟩,
    ⟨159, true, ((mkRat (333277) 1000000))⟩,
    ⟨345, true, ((mkRat (379297) 1000000))⟩,
    ⟨348, true, ((mkRat (19513) 62500))⟩,
    ⟨458, true, ((mkRat (95769) 250000))⟩,
    ⟨459, true, ((mkRat (345271) 1000000))⟩,
    ⟨346, true, ((mkRat (141773) 1000000))⟩,
    ⟨134, true, ((mkRat (5663) 40000))⟩,
    ⟨46, true, ((mkRat (3989) 25000))⟩,
    ⟨147, true, ((mkRat (6687) 62500))⟩,
    ⟨357, true, ((mkRat (96483) 500000))⟩,
    ⟨257, true, ((mkRat (6987) 40000))⟩,
    ⟨258, true, ((mkRat (150999) 1000000))⟩,
    ⟨236, true, ((mkRat (31437) 200000))⟩,
    ⟨356, true, ((mkRat (36161) 250000))⟩,
    ⟨168, true, ((mkRat (41267) 250000))⟩,
    ⟨139, true, ((mkRat (3107) 25000))⟩,
    ⟨268, true, ((mkRat (91093) 500000))⟩,
    ⟨89, true, ((mkRat (122851) 1000000))⟩,
    ⟨27, true, ((mkRat (14427) 40000))⟩,
    ⟨37, true, ((mkRat (189483) 500000))⟩,
    ⟨78, true, ((mkRat (308851) 1000000))⟩,
    ⟨123, true, ((mkRat (68637) 200000))⟩,
    ⟨128, true, ((mkRat (220127) 500000))⟩,
    ⟨135, true, ((mkRat (346373) 1000000))⟩,
    ⟨345, true, ((mkRat (379417) 1000000))⟩,
    ⟨359, true, ((mkRat (145169) 1000000))⟩,
    ⟨15, false, ((mkRat (501259) 1000000))⟩,
    ⟨346, true, ((mkRat (35447) 250000))⟩,
    ⟨567, true, ((mkRat (203313) 1000000))⟩,
    ⟨135, false, ((mkRat (656083) 1000000))⟩,
    ⟨58, true, ((mkRat (29619) 250000))⟩,
    ⟨145, true, ((mkRat (100391) 1000000))⟩,
    ⟨568, true, ((mkRat (59911) 500000))⟩,
    ⟨569, true, ((mkRat (1221) 10000))⟩,
    ⟨467, true, ((mkRat (109353) 500000))⟩,
    ⟨468, true, ((mkRat (85223) 500000))⟩,
    ⟨469, true, ((mkRat (130413) 1000000))⟩,
    ⟨239, true, ((mkRat (121719) 1000000))⟩,
    ⟨489, true, ((mkRat (63149) 500000))⟩,
    ⟨16, true, ((mkRat (953) 5000))⟩,
    ⟨46, true, ((mkRat (39891) 250000))⟩,
    ⟨169, true, ((mkRat (102573) 1000000))⟩,
    ⟨149, true, ((mkRat (100507) 1000000))⟩,
    ⟨36, true, ((mkRat (85241) 250000))⟩,
    ⟨156, true, ((mkRat (108731) 1000000))⟩,
    ⟨678, true, ((mkRat (33521) 250000))⟩,
    ⟨28, true, ((mkRat (14499) 40000))⟩,
    ⟨39, true, ((mkRat (331169) 1000000))⟩,
    ⟨48, true, ((mkRat (42301) 100000))⟩,
    ⟨135, true, ((mkRat (2771) 8000))⟩,
    ⟨158, true, ((mkRat (393621) 1000000))⟩,
    ⟨159, true, ((mkRat (83351) 250000))⟩,
    ⟨345, true, ((mkRat (47429) 125000))⟩,
    ⟨348, true, ((mkRat (156149) 500000))⟩,
    ⟨458, true, ((mkRat (95817) 250000))⟩,
    ⟨459, true, ((mkRat (345513) 1000000))⟩,
    ⟨346, true, ((mkRat (141793) 1000000))⟩,
    ⟨134, true, ((mkRat (70793) 500000))⟩,
    ⟨46, true, ((mkRat (79783) 500000))⟩,
    ⟨357, true, ((mkRat (193023) 1000000))⟩,
    ⟨258, true, ((mkRat (7553) 50000))⟩,
    ⟨236, true, ((mkRat (157201) 1000000))⟩,
    ⟨356, true, ((mkRat (144663) 1000000))⟩,
    ⟨168, true, ((mkRat (10319) 62500))⟩,
    ⟨139, true, ((mkRat (12429) 100000))⟩,
    ⟨268, true, ((mkRat (91119) 500000))⟩,
    ⟨89, true, ((mkRat (61431) 500000))⟩,
    ⟨37, true, ((mkRat (379023) 1000000))⟩,
    ⟨78, true, ((mkRat (154431) 500000))⟩,
    ⟨123, true, ((mkRat (343201) 1000000))⟩,
    ⟨128, true, ((mkRat (220171) 500000))⟩,
    ⟨135, true, ((mkRat (173197) 500000))⟩,
    ⟨345, true, ((mkRat (5929) 15625))⟩,
    ⟨359, true, ((mkRat (72589) 500000))⟩,
    ⟨15, false, ((mkRat (250619) 500000))⟩,
    ⟨346, true, ((mkRat (141797) 1000000))⟩,
    ⟨567, true, ((mkRat (101657) 500000))⟩,
    ⟨135, false, ((mkRat (328041) 500000))⟩,
    ⟨58, true, ((mkRat (118477) 1000000))⟩,
    ⟨145, true, ((mkRat (12549) 125000))⟩,
    ⟨568, true, ((mkRat (119827) 1000000))⟩,
    ⟨569, true, ((mkRat (7633) 62500))⟩,
    ⟨467, true, ((mkRat (218707) 1000000))⟩,
    ⟨468, true, ((mkRat (170489) 1000000))⟩,
    ⟨469, true, ((mkRat (130449) 1000000))⟩,
    ⟨239, true, ((mkRat (3043) 25000))⟩,
    ⟨489, true, ((mkRat (1579) 12500))⟩,
    ⟨16, true, ((mkRat (190601) 1000000))⟩,
    ⟨46, true, ((mkRat (159567) 1000000))⟩,
    ⟨169, true, ((mkRat (51289) 500000))⟩,
    ⟨149, true, ((mkRat (100509) 1000000))⟩,
    ⟨36, true, ((mkRat (340971) 1000000))⟩,
    ⟨678, true, ((mkRat (26819) 200000))⟩,
    ⟨28, true, ((mkRat (362537) 1000000))⟩,
    ⟨39, true, ((mkRat (165589) 500000))⟩,
    ⟨48, true, ((mkRat (26441) 62500))⟩,
    ⟨158, true, ((mkRat (196831) 500000))⟩,
    ⟨159, true, ((mkRat (333437) 1000000))⟩,
    ⟨345, true, ((mkRat (18973) 50000))⟩,
    ⟨348, true, ((mkRat (976) 3125))⟩,
    ⟨458, true, ((mkRat (95829) 250000))⟩,
    ⟨459, true, ((mkRat (345577) 1000000))⟩,
    ⟨346, true, ((mkRat (70899) 500000))⟩,
    ⟨134, true, ((mkRat (35397) 250000))⟩,
    ⟨147, true, ((mkRat (106993) 1000000))⟩,
    ⟨357, true, ((mkRat (38607) 200000))⟩,
    ⟨258, true, ((mkRat (151073) 1000000))⟩,
    ⟨236, true, ((mkRat (15721) 100000))⟩,
    ⟨356, true, ((mkRat (144667) 1000000))⟩,
    ⟨168, true, ((mkRat (165113) 1000000))⟩,
    ⟨139, true, ((mkRat (124293) 1000000))⟩,
    ⟨28, true, ((mkRat (7251) 20000))⟩,
    ⟨37, true, ((mkRat (75807) 200000))⟩,
    ⟨123, true, ((mkRat (34321) 100000))⟩,
    ⟨135, true, ((mkRat (173199) 500000))⟩,
    ⟨345, true, ((mkRat (75893) 200000))⟩,
    ⟨359, true, ((mkRat (145181) 1000000))⟩,
    ⟨15, false, ((mkRat (250617) 500000))⟩,
    ⟨346, true, ((mkRat (141799) 1000000))⟩,
    ⟨135, false, ((mkRat (656081) 1000000))⟩,
    ⟨145, true, ((mkRat (100393) 1000000))⟩,
    ⟨568, true, ((mkRat (29957) 250000))⟩,
    ⟨569, true, ((mkRat (15267) 125000))⟩,
    ⟨467, true, ((mkRat (54677) 250000))⟩,
    ⟨468, true, ((mkRat (170499) 1000000))⟩,
    ⟨469, true, ((mkRat (65229) 500000))⟩,
    ⟨239, true, ((mkRat (121721) 1000000))⟩,
    ⟨489, true, ((mkRat (5053) 40000))⟩,
    ⟨169, true, ((mkRat (102579) 1000000))⟩,
    ⟨36, true, ((mkRat (340973) 1000000))⟩,
    ⟨678, true, ((mkRat (67049) 500000))⟩,
    ⟨39, true, ((mkRat (331181) 1000000))⟩,
    ⟨159, true, ((mkRat (166723) 500000))⟩,
    ⟨345, true, ((mkRat (189733) 500000))⟩,
    ⟨348, true, ((mkRat (12493) 40000))⟩,
    ⟨458, true, ((mkRat (383327) 1000000))⟩,
    ⟨459, true, ((mkRat (172797) 500000))⟩,
    ⟨134, true, ((mkRat (141589) 1000000))⟩,
    ⟨357, true, ((mkRat (193037) 1000000))⟩,
    ⟨236, true, ((mkRat (39303) 250000))⟩,
    ⟨356, true, ((mkRat (36167) 250000))⟩,
    ⟨123, true, ((mkRat (85803) 250000))⟩,
    ⟨135, true, ((mkRat (346399) 1000000))⟩,
    ⟨345, true, ((mkRat (379467) 1000000))⟩,
    ⟨359, true, ((mkRat (72591) 500000))⟩,
    ⟨15, false, ((mkRat (501233) 1000000))⟩,
    ⟨45, false, ((mkRat (129311) 250000))⟩,
    ⟨568, true, ((mkRat (119829) 1000000))⟩,
    ⟨569, true, ((mkRat (61069) 500000))⟩,
    ⟨468, true, ((mkRat (85251) 500000))⟩,
    ⟨469, true, ((mkRat (130461) 1000000))⟩,
    ⟨239, true, ((mkRat (60861) 500000))⟩,
    ⟨489, true, ((mkRat (126327) 1000000))⟩,
    ⟨69, true, ((mkRat (63133) 500000))⟩,
    ⟨149, true, ((mkRat (10051) 100000))⟩,
    ⟨39, true, ((mkRat (165591) 500000))⟩,
    ⟨348, true, ((mkRat (312327) 1000000))⟩,
    ⟨458, true, ((mkRat (383331) 1000000))⟩,
    ⟨459, true, ((mkRat (345599) 1000000))⟩,
    ⟨357, true, ((mkRat (96519) 500000))⟩,
    ⟨37, true, ((mkRat (189519) 500000))⟩,
    ⟨359, true, ((mkRat (145183) 1000000))⟩,
    ⟨468, true, ((mkRat (170503) 1000000))⟩,
    ⟨469, true, ((mkRat (65231) 500000))⟩,
    ⟨39, true, ((mkRat (331183) 1000000))⟩,
    ⟨46, false, ((mkRat (9977) 20000))⟩,
    ⟨458, true, ((mkRat (95833) 250000))⟩,
    ⟨459, true, ((mkRat (216) 625))⟩]
theorem bittt_node_rpmpmmpppmmmpmmStage1Records_eq : bittt_node_rpmpmmpppmmmpmmStage1Records = bittt_node_rpmpmmpppmmmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpmmStage1Area0_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area1_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area2_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area3_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area4_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area5_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area6_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area7_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area8_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area9_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area10_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area11_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area12_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area13_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area14_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area15_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area16_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area17_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area18_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area19_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area20_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area21_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area22_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area23_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area24_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area25_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area26_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area27_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area28_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area29_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area30_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area31_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area32_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records (384,9) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Area_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.area.check .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 9)] bittt_node_rpmpmmpppmmmpmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmStage1Area0_checked, bittt_node_rpmpmmpppmmmpmmStage1Area1_checked, bittt_node_rpmpmmpppmmmpmmStage1Area2_checked, bittt_node_rpmpmmpppmmmpmmStage1Area3_checked, bittt_node_rpmpmmpppmmmpmmStage1Area4_checked, bittt_node_rpmpmmpppmmmpmmStage1Area5_checked, bittt_node_rpmpmmpppmmmpmmStage1Area6_checked, bittt_node_rpmpmmpppmmmpmmStage1Area7_checked, bittt_node_rpmpmmpppmmmpmmStage1Area8_checked, bittt_node_rpmpmmpppmmmpmmStage1Area9_checked, bittt_node_rpmpmmpppmmmpmmStage1Area10_checked, bittt_node_rpmpmmpppmmmpmmStage1Area11_checked, bittt_node_rpmpmmpppmmmpmmStage1Area12_checked, bittt_node_rpmpmmpppmmmpmmStage1Area13_checked, bittt_node_rpmpmmpppmmmpmmStage1Area14_checked, bittt_node_rpmpmmpppmmmpmmStage1Area15_checked, bittt_node_rpmpmmpppmmmpmmStage1Area16_checked, bittt_node_rpmpmmpppmmmpmmStage1Area17_checked, bittt_node_rpmpmmpppmmmpmmStage1Area18_checked, bittt_node_rpmpmmpppmmmpmmStage1Area19_checked, bittt_node_rpmpmmpppmmmpmmStage1Area20_checked, bittt_node_rpmpmmpppmmmpmmStage1Area21_checked, bittt_node_rpmpmmpppmmmpmmStage1Area22_checked, bittt_node_rpmpmmpppmmmpmmStage1Area23_checked, bittt_node_rpmpmmpppmmmpmmStage1Area24_checked, bittt_node_rpmpmmpppmmmpmmStage1Area25_checked, bittt_node_rpmpmmpppmmmpmmStage1Area26_checked, bittt_node_rpmpmmpppmmmpmmStage1Area27_checked, bittt_node_rpmpmmpppmmmpmmStage1Area28_checked, bittt_node_rpmpmmpppmmmpmmStage1Area29_checked, bittt_node_rpmpmmpppmmmpmmStage1Area30_checked, bittt_node_rpmpmmpppmmmpmmStage1Area31_checked, bittt_node_rpmpmmpppmmmpmmStage1Area32_checked]

theorem bittt_node_rpmpmmpppmmmpmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors (8,4)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Factors_checked : bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmStage1Factors0_checked, bittt_node_rpmpmmpppmmmpmmStage1Factors1_checked]

def bittt_node_rpmpmmpppmmmpmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmpmmStage1CutBox1 : Box := [((mkRat (71937) 100000), (mkRat (117579) 125000)), ((mkRat (436097) 1000000), (mkRat (446767) 500000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44919) 200000), (mkRat (281499) 500000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651551) 1000000)), ((mkRat (365411) 1000000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (118207) 250000), (mkRat (880997) 1000000)), ((mkRat (266341) 500000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (516001) 1000000), (mkRat (171737) 200000)), ((mkRat (384841) 1000000), (mkRat (408433) 500000))]
theorem bittt_node_rpmpmmpppmmmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1CutData1 = some bittt_node_rpmpmmpppmmmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmpmmStage1CutBox2 : Box := [((mkRat (11242) 15625), (mkRat (117579) 125000)), ((mkRat (436097) 1000000), (mkRat (446767) 500000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44919) 200000), (mkRat (14067) 25000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651187) 1000000)), ((mkRat (73287) 200000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (118207) 250000), (mkRat (880997) 1000000)), ((mkRat (266341) 500000), (mkRat (440149) 500000)), ((mkRat (749423) 1000000), 1), ((mkRat (516001) 1000000), (mkRat (171737) 200000)), ((mkRat (76977) 200000), (mkRat (408433) 500000))]
theorem bittt_node_rpmpmmpppmmmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage1CutBox1 bittt_node_rpmpmmpppmmmpmmStage1CutData2 = some bittt_node_rpmpmmpppmmmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.updates.drop 10).take 2
def bittt_node_rpmpmmpppmmmpmmStage1CutBox3 : Box := [((mkRat (11242) 15625), (mkRat (117579) 125000)), ((mkRat (436097) 1000000), (mkRat (446767) 500000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44919) 200000), (mkRat (14067) 25000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651187) 1000000)), ((mkRat (73287) 200000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (118207) 250000), (mkRat (880997) 1000000)), ((mkRat (266341) 500000), (mkRat (440149) 500000)), ((mkRat (374719) 500000), 1), ((mkRat (516037) 1000000), (mkRat (171737) 200000)), ((mkRat (76977) 200000), (mkRat (408433) 500000))]
theorem bittt_node_rpmpmmpppmmmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage1CutBox2 bittt_node_rpmpmmpppmmmpmmStage1CutData3 = some bittt_node_rpmpmmpppmmmpmmStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmpmmStage1CutData1 ++ (bittt_node_rpmpmmpppmmmpmmStage1CutData2 ++ (bittt_node_rpmpmmpppmmmpmmStage1CutData3))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmpmmStage1CutBox3 = bittt_node_rpmpmmpppmmmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage1Input updates = some bittt_node_rpmpmmpppmmmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmpmmStage1Cut2_checked (bittt_node_rpmpmmpppmmmpmmStage1Cut3_checked))))

theorem bittt_node_rpmpmmpppmmmpmmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmpmmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmpmmStage1Input bittt_node_rpmpmmpppmmmpmmStage1Facts6 bittt_node_rpmpmmpppmmmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmpmmStage1Factors_checked bittt_node_rpmpmmpppmmmpmmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmpmmStage1_checked : bittt_node_rpmpmmpppmmmpmmStage1.check .bittt bittt_node_rpmpmmpppmmmpmmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmpmmStage1Signs_checked bittt_node_rpmpmmpppmmmpmmStage1Area_checked (bittt_node_rpmpmmpppmmmpmmStage1Records_eq ▸ bittt_node_rpmpmmpppmmmpmmStage1Coordinate_checked)

def bittt_node_rpmpmmpppmmmpmmEndInput : Box := [((mkRat (11242) 15625), (mkRat (117579) 125000)), ((mkRat (436097) 1000000), (mkRat (446767) 500000)), ((mkRat (52037) 500000), (mkRat (39853) 100000)), ((mkRat (98869) 1000000), (mkRat (42611) 200000)), ((mkRat (44919) 200000), (mkRat (14067) 25000)), ((mkRat (58183) 500000), (mkRat (42651) 200000)), ((mkRat (15291) 62500), (mkRat (651187) 1000000)), ((mkRat (73287) 200000), (mkRat (178753) 250000)), ((mkRat (112649) 125000), 1), ((mkRat (118207) 250000), (mkRat (880997) 1000000)), ((mkRat (266341) 500000), (mkRat (440149) 500000)), ((mkRat (374719) 500000), 1), ((mkRat (516037) 1000000), (mkRat (171737) 200000)), ((mkRat (76977) 200000), (mkRat (408433) 500000))]

def bittt_node_rpmpmmpppmmmpmmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmpmmEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpmmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpmmEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmEndFacts0
theorem bittt_node_rpmpmmpppmmmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts0 bittt_node_rpmpmmpppmmmpmmEndSignData1 = some bittt_node_rpmpmmpppmmmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpmmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpmmEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmEndFacts1
theorem bittt_node_rpmpmmpppmmmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts1 bittt_node_rpmpmmpppmmmpmmEndSignData2 = some bittt_node_rpmpmmpppmmmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpmmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpmmEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmEndFacts2
theorem bittt_node_rpmpmmpppmmmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts2 bittt_node_rpmpmmpppmmmpmmEndSignData3 = some bittt_node_rpmpmmpppmmmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpmmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpmmEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmEndFacts3
theorem bittt_node_rpmpmmpppmmmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts3 bittt_node_rpmpmmpppmmmpmmEndSignData4 = some bittt_node_rpmpmmpppmmmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpmmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmpmmEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmEndFacts4
theorem bittt_node_rpmpmmpppmmmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts4 bittt_node_rpmpmmpppmmmpmmEndSignData5 = some bittt_node_rpmpmmpppmmmpmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmmEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmmmpmmEnd.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmpmmEndFacts6 : List SFact := bittt_node_rpmpmmpppmmmpmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmmEndFacts5
theorem bittt_node_rpmpmmpppmmmpmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts5 bittt_node_rpmpmmpppmmmpmmEndSignData6 = some bittt_node_rpmpmmpppmmmpmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts0 bittt_node_rpmpmmpppmmmpmmEnd.signs = some bittt_node_rpmpmmpppmmmpmmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmmmpmmEndSignData1 ++ (bittt_node_rpmpmmpppmmmpmmEndSignData2 ++ (bittt_node_rpmpmmpppmmmpmmEndSignData3 ++ (bittt_node_rpmpmmpppmmmpmmEndSignData4 ++ (bittt_node_rpmpmmpppmmmpmmEndSignData5 ++ (bittt_node_rpmpmmpppmmmpmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts0 steps = some bittt_node_rpmpmmpppmmmpmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpmmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmmEndSigns5_checked (bittt_node_rpmpmmpppmmmpmmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds9_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmmEnd.area.seeds (72,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndSeeds_checked : bittt_node_rpmpmmpppmmmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmEndSeeds0_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds1_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds2_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds3_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds4_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds5_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds6_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds7_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds8_checked, bittt_node_rpmpmmpppmmmpmmEndSeeds9_checked]

def bittt_node_rpmpmmpppmmmpmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (11242) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (85950711) 488281250))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (2900643977) 7812500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (436097) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (18301823817) 20000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (7166398239) 40000000000))⟩,
    ⟨47, true, ((mkRat (142698236833) 200000000000))⟩,
    ⟨48, true, ((mkRat (319627) 1000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (56482541319) 500000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (347) 500))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (293419974609) 1000000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (52530417093) 62500000000))⟩,
    ⟨13, false, ((mkRat (117579) 125000))⟩,
    ⟨15, false, ((mkRat (1653983793) 3125000000))⟩,
    ⟨17, false, ((mkRat (117579) 125000))⟩,
    ⟨18, false, ((mkRat (51752279271) 62500000000))⟩,
    ⟨26, false, ((mkRat (79860941551) 125000000000))⟩,
    ⟨34, false, ((mkRat (494855153847) 500000000000))⟩,
    ⟨37, false, ((mkRat (49200396487) 62500000000))⟩,
    ⟨38, false, ((mkRat (236140413383) 250000000000))⟩,
    ⟨48, false, ((mkRat (403100907189) 500000000000))⟩,
    ⟨137, false, ((mkRat (776923) 1000000))⟩,
    ⟨148, false, ((mkRat (121986513013) 500000000000))⟩,
    ⟨178, false, ((mkRat (12441157617) 25000000000))⟩,
    ⟨247, false, ((mkRat (215249964079) 250000000000))⟩,
    ⟨347, false, ((mkRat (700109399913) 1000000000000))⟩,
    ⟨348, false, ((mkRat (350051279127) 500000000000))⟩,
    ⟨358, false, ((mkRat (346617061523) 500000000000))⟩,
    ⟨457, false, ((mkRat (195327054719) 250000000000))⟩,
    ⟨458, false, ((mkRat (345248616493) 500000000000))⟩,
    ⟨36, false, ((mkRat (134321) 200000))⟩,
    ⟨345, false, ((mkRat (717551) 1000000))⟩,
    ⟨15, true, ((mkRat (41747) 250000))⟩,
    ⟨28, true, ((mkRat (41979) 125000))⟩,
    ⟨45, true, ((mkRat (192399) 1000000))⟩,
    ⟨58, true, ((mkRat (114949) 1000000))⟩,
    ⟨346, true, ((mkRat (123981) 1000000))⟩,
    ⟨134, true, ((mkRat (27549) 200000))⟩,
    ⟨46, true, ((mkRat (75923) 500000))⟩,
    ⟨147, true, ((mkRat (105997) 1000000))⟩,
    ⟨357, true, ((mkRat (170967) 1000000))⟩,
    ⟨156, true, ((mkRat (93677) 1000000))⟩,
    ⟨178, true, ((mkRat (60229) 500000))⟩,
    ⟨257, true, ((mkRat (32963) 200000))⟩,
    ⟨236, true, ((mkRat (147) 1000))⟩,
    ⟨346, true, ((mkRat (25863) 200000))⟩,
    ⟨356, true, ((mkRat (66171) 500000))⟩,
    ⟨168, true, ((mkRat (144869) 1000000))⟩,
    ⟨167, true, ((mkRat (148529) 1000000))⟩,
    ⟨245, true, ((mkRat (14161) 125000))⟩,
    ⟨258, true, ((mkRat (147613) 1000000))⟩,
    ⟨359, true, ((mkRat (21) 200))⟩,
    ⟨468, true, ((mkRat (111397) 1000000))⟩,
    ⟨89, true, ((mkRat (118899) 1000000))⟩,
    ⟨345, false, ((mkRat (88039) 125000))⟩,
    ⟨36, true, ((mkRat (159171) 500000))⟩,
    ⟨37, true, ((mkRat (356967) 1000000))⟩,
    ⟨39, true, ((mkRat (291) 1000))⟩,
    ⟨48, true, ((mkRat (356243) 1000000))⟩,
    ⟨78, true, ((mkRat (304899) 1000000))⟩,
    ⟨123, true, ((mkRat (333) 1000))⟩,
    ⟨159, true, ((mkRat (279677) 1000000))⟩,
    ⟨345, true, ((mkRat (354657) 1000000))⟩,
    ⟨346, true, ((mkRat (34273) 250000))⟩,
    ⟨468, true, ((mkRat (76917) 500000))⟩,
    ⟨678, true, ((mkRat (123243) 1000000))⟩,
    ⟨239, true, ((mkRat (14591) 125000))⟩,
    ⟨489, true, ((mkRat (59513) 500000))⟩,
    ⟨567, true, ((mkRat (200041) 1000000))⟩,
    ⟨359, true, ((mkRat (5011) 40000))⟩,
    ⟨45, false, ((mkRat (271027) 500000))⟩,
    ⟨135, false, ((mkRat (656443) 1000000))⟩,
    ⟨58, true, ((mkRat (118009) 1000000))⟩,
    ⟨145, true, ((mkRat (99821) 1000000))⟩,
    ⟨157, false, ((mkRat (405083) 500000))⟩,
    ⟨568, true, ((mkRat (59273) 500000))⟩,
    ⟨149, true, ((mkRat (12329) 125000))⟩,
    ⟨569, true, ((mkRat (14307) 125000))⟩,
    ⟨467, true, ((mkRat (213989) 1000000))⟩,
    ⟨469, true, ((mkRat (60243) 500000))⟩,
    ⟨236, true, ((mkRat (152259) 1000000))⟩,
    ⟨239, true, ((mkRat (120549) 1000000))⟩,
    ⟨459, false, ((mkRat (23619) 40000))⟩,
    ⟨16, true, ((mkRat (1521) 8000))⟩,
    ⟨46, true, ((mkRat (158281) 1000000))⟩,
    ⟨169, true, ((mkRat (12547) 125000))⟩,
    ⟨149, true, ((mkRat (99917) 1000000))⟩,
    ⟨36, true, ((mkRat (334903) 1000000))⟩,
    ⟨156, true, ((mkRat (21633) 200000))⟩,
    ⟨678, true, ((mkRat (130953) 1000000))⟩,
    ⟨36, false, ((mkRat (657507) 1000000))⟩,
    ⟨28, true, ((mkRat (179311) 500000))⟩,
    ⟨48, true, ((mkRat (81023) 200000))⟩,
    ⟨123, true, ((mkRat (338259) 1000000))⟩,
    ⟨159, true, ((mkRat (322997) 1000000))⟩,
    ⟨345, true, ((mkRat (181217) 500000))⟩,
    ⟨348, true, ((mkRat (152513) 500000))⟩,
    ⟨458, true, ((mkRat (18269) 50000))⟩,
    ⟨459, true, ((mkRat (163971) 500000))⟩,
    ⟨346, true, ((mkRat (139517) 1000000))⟩,
    ⟨134, true, ((mkRat (140747) 1000000))⟩,
    ⟨46, true, ((mkRat (4967) 31250))⟩,
    ⟨147, true, ((mkRat (26729) 250000))⟩,
    ⟨357, true, ((mkRat (181251) 1000000))⟩,
    ⟨257, true, ((mkRat (43131) 250000))⟩,
    ⟨236, true, ((mkRat (31243) 200000))⟩,
    ⟨356, true, ((mkRat (142287) 1000000))⟩,
    ⟨168, true, ((mkRat (40469) 250000))⟩,
    ⟨245, true, ((mkRat (22717) 200000))⟩,
    ⟨258, true, ((mkRat (75389) 500000))⟩,
    ⟨359, true, ((mkRat (128071) 1000000))⟩,
    ⟨139, true, ((mkRat (6127) 50000))⟩,
    ⟨89, true, ((mkRat (30499) 250000))⟩,
    ⟨37, true, ((mkRat (367251) 1000000))⟩,
    ⟨39, true, ((mkRat (314071) 1000000))⟩,
    ⟨48, true, ((mkRat (202889) 500000))⟩,
    ⟨78, true, ((mkRat (76999) 250000))⟩,
    ⟨123, true, ((mkRat (68443) 200000))⟩,
    ⟨135, true, ((mkRat (85863) 250000))⟩,
    ⟨345, true, ((mkRat (93701) 250000))⟩,
    ⟨359, true, ((mkRat (71091) 500000))⟩,
    ⟨15, false, ((mkRat (25209) 50000))⟩,
    ⟨346, true, ((mkRat (70293) 500000))⟩,
    ⟨468, true, ((mkRat (166779) 1000000))⟩,
    ⟨567, true, ((mkRat (25401) 125000))⟩,
    ⟨135, false, ((mkRat (4101) 6250))⟩,
    ⟨58, true, ((mkRat (947) 8000))⟩,
    ⟨145, true, ((mkRat (25071) 250000))⟩,
    ⟨568, true, ((mkRat (119457) 1000000))⟩,
    ⟨569, true, ((mkRat (120101) 1000000))⟩,
    ⟨467, true, ((mkRat (54623) 250000))⟩,
    ⟨469, true, ((mkRat (127799) 1000000))⟩,
    ⟨239, true, ((mkRat (121607) 1000000))⟩,
    ⟨459, false, ((mkRat (295211) 500000))⟩,
    ⟨489, true, ((mkRat (62133) 500000))⟩,
    ⟨16, true, ((mkRat (47623) 250000))⟩,
    ⟨46, true, ((mkRat (39809) 250000))⟩,
    ⟨169, true, ((mkRat (102149) 1000000))⟩,
    ⟨149, true, ((mkRat (50191) 500000))⟩,
    ⟨36, true, ((mkRat (339459) 1000000))⟩,
    ⟨156, true, ((mkRat (10869) 100000))⟩,
    ⟨678, true, ((mkRat (6663) 50000))⟩,
    ⟨36, false, ((mkRat (32857) 50000))⟩,
    ⟨28, true, ((mkRat (362153) 1000000))⟩,
    ⟨39, true, ((mkRat (164091) 500000))⟩,
    ⟨48, true, ((mkRat (83803) 200000))⟩,
    ⟨135, true, ((mkRat (343977) 1000000))⟩,
    ⟨159, true, ((mkRat (16547) 50000))⟩,
    ⟨345, true, ((mkRat (375873) 1000000))⟩,
    ⟨348, true, ((mkRat (155133) 500000))⟩,
    ⟨458, true, ((mkRat (94809) 250000))⟩,
    ⟨459, true, ((mkRat (3409) 10000))⟩,
    ⟨346, true, ((mkRat (35317) 250000))⟩,
    ⟨134, true, ((mkRat (141351) 1000000))⟩,
    ⟨46, true, ((mkRat (79711) 500000))⟩,
    ⟨147, true, ((mkRat (53489) 500000))⟩,
    ⟨357, true, ((mkRat (191463) 1000000))⟩,
    ⟨236, true, ((mkRat (2454) 15625))⟩,
    ⟨356, true, ((mkRat (72079) 500000))⟩,
    ⟨168, true, ((mkRat (10269) 62500))⟩,
    ⟨258, true, ((mkRat (75431) 500000))⟩,
    ⟨139, true, ((mkRat (124031) 1000000))⟩,
    ⟨89, true, ((mkRat (6131) 50000))⟩,
    ⟨37, true, ((mkRat (377463) 1000000))⟩,
    ⟨48, true, ((mkRat (419201) 1000000))⟩,
    ⟨78, true, ((mkRat (15431) 50000))⟩,
    ⟨123, true, ((mkRat (21441) 62500))⟩,
    ⟨135, true, ((mkRat (43231) 125000))⟩,
    ⟨345, true, ((mkRat (189213) 500000))⟩,
    ⟨359, true, ((mkRat (36183) 250000))⟩,
    ⟨15, false, ((mkRat (62723) 125000))⟩,
    ⟨346, true, ((mkRat (70743) 500000))⟩,
    ⟨468, true, ((mkRat (677) 4000))⟩,
    ⟨567, true, ((mkRat (20329) 100000))⟩,
    ⟨135, false, ((mkRat (82013) 125000))⟩,
    ⟨58, true, ((mkRat (7403) 62500))⟩,
    ⟨145, true, ((mkRat (100363) 1000000))⟩,
    ⟨568, true, ((mkRat (11973) 100000))⟩,
    ⟨569, true, ((mkRat (30399) 250000))⟩,
    ⟨467, true, ((mkRat (218683) 1000000))⟩,
    ⟨468, true, ((mkRat (42391) 250000))⟩,
    ⟨469, true, ((mkRat (811) 6250))⟩,
    ⟨239, true, ((mkRat (15213) 125000))⟩,
    ⟨459, false, ((mkRat (590413) 1000000))⟩,
    ⟨489, true, ((mkRat (125857) 1000000))⟩,
    ⟨16, true, ((mkRat (95293) 500000))⟩,
    ⟨46, true, ((mkRat (79741) 500000))⟩,
    ⟨169, true, ((mkRat (102471) 1000000))⟩,
    ⟨149, true, ((mkRat (50237) 500000))⟩,
    ⟨36, true, ((mkRat (340761) 1000000))⟩,
    ⟨156, true, ((mkRat (108721) 1000000))⟩,
    ⟨678, true, ((mkRat (66939) 500000))⟩,
    ⟨36, false, ((mkRat (328523) 500000))⟩,
    ⟨28, true, ((mkRat (36231) 100000))⟩,
    ⟨39, true, ((mkRat (82683) 250000))⟩,
    ⟨48, true, ((mkRat (211023) 500000))⟩,
    ⟨135, true, ((mkRat (345879) 1000000))⟩,
    ⟨159, true, ((mkRat (83197) 250000))⟩,
    ⟨345, true, ((mkRat (94661) 250000))⟩,
    ⟨348, true, ((mkRat (311857) 1000000))⟩,
    ⟨458, true, ((mkRat (191147) 500000))⟩,
    ⟨459, true, ((mkRat (86089) 250000))⟩,
    ⟨346, true, ((mkRat (141681) 1000000))⟩,
    ⟨134, true, ((mkRat (28307) 200000))⟩,
    ⟨46, true, ((mkRat (31907) 200000))⟩,
    ⟨147, true, ((mkRat (106989) 1000000))⟩,
    ⟨357, true, ((mkRat (192729) 1000000))⟩,
    ⟨236, true, ((mkRat (9823) 62500))⟩,
    ⟨356, true, ((mkRat (144551) 1000000))⟩,
    ⟨168, true, ((mkRat (41231) 250000))⟩,
    ⟨258, true, ((mkRat (37721) 250000))⟩,
    ⟨139, true, ((mkRat (124239) 1000000))⟩,
    ⟨89, true, ((mkRat (12281) 100000))⟩,
    ⟨37, true, ((mkRat (378729) 1000000))⟩,
    ⟨48, true, ((mkRat (422099) 1000000))⟩,
    ⟨78, true, ((mkRat (30881) 100000))⟩,
    ⟨123, true, ((mkRat (5362) 15625))⟩,
    ⟨135, true, ((mkRat (10821) 31250))⟩,
    ⟨345, true, ((mkRat (11851) 31250))⟩,
    ⟨359, true, ((mkRat (145113) 1000000))⟩,
    ⟨15, false, ((mkRat (6267) 12500))⟩,
    ⟨346, true, ((mkRat (35437) 250000))⟩,
    ⟨468, true, ((mkRat (169881) 1000000))⟩,
    ⟨567, true, ((mkRat (203311) 1000000))⟩,
    ⟨135, false, ((mkRat (328043) 500000))⟩,
    ⟨58, true, ((mkRat (118471) 1000000))⟩,
    ⟨145, true, ((mkRat (50193) 500000))⟩,
    ⟨568, true, ((mkRat (119803) 1000000))⟩,
    ⟨569, true, ((mkRat (24399) 200000))⟩,
    ⟨467, true, ((mkRat (218701) 1000000))⟩,
    ⟨468, true, ((mkRat (85137) 500000))⟩,
    ⟨469, true, ((mkRat (32569) 250000))⟩,
    ⟨239, true, ((mkRat (121717) 1000000))⟩,
    ⟨459, false, ((mkRat (590411) 1000000))⟩,
    ⟨489, true, ((mkRat (1972) 15625))⟩,
    ⟨16, true, ((mkRat (95307) 500000))⟩,
    ⟨46, true, ((mkRat (159553) 1000000))⟩,
    ⟨169, true, ((mkRat (51277) 500000))⟩,
    ⟨149, true, ((mkRat (50251) 500000))⟩,
    ⟨36, true, ((mkRat (170467) 500000))⟩,
    ⟨156, true, ((mkRat (108729) 1000000))⟩,
    ⟨678, true, ((mkRat (134041) 1000000))⟩,
    ⟨28, true, ((mkRat (72471) 200000))⟩,
    ⟨39, true, ((mkRat (331113) 1000000))⟩,
    ⟨48, true, ((mkRat (422827) 1000000))⟩,
    ⟨135, true, ((mkRat (8657) 25000))⟩,
    ⟨159, true, ((mkRat (166639) 500000))⟩,
    ⟨345, true, ((mkRat (379299) 1000000))⟩,
    ⟨348, true, ((mkRat (19513) 62500))⟩,
    ⟨458, true, ((mkRat (383077) 1000000))⟩,
    ⟨459, true, ((mkRat (345271) 1000000))⟩,
    ⟨346, true, ((mkRat (70887) 500000))⟩,
    ⟨134, true, ((mkRat (5663) 40000))⟩,
    ⟨46, true, ((mkRat (3989) 25000))⟩,
    ⟨147, true, ((mkRat (6687) 62500))⟩,
    ⟨357, true, ((mkRat (192967) 1000000))⟩,
    ⟨236, true, ((mkRat (31437) 200000))⟩,
    ⟨356, true, ((mkRat (36161) 250000))⟩,
    ⟨168, true, ((mkRat (82537) 500000))⟩,
    ⟨139, true, ((mkRat (124281) 1000000))⟩,
    ⟨89, true, ((mkRat (122851) 1000000))⟩,
    ⟨37, true, ((mkRat (378967) 1000000))⟩,
    ⟨78, true, ((mkRat (308851) 1000000))⟩,
    ⟨123, true, ((mkRat (68637) 200000))⟩,
    ⟨135, true, ((mkRat (346373) 1000000))⟩,
    ⟨345, true, ((mkRat (189709) 500000))⟩,
    ⟨359, true, ((mkRat (14517) 100000))⟩,
    ⟨15, false, ((mkRat (501259) 1000000))⟩,
    ⟨346, true, ((mkRat (35447) 250000))⟩,
    ⟨567, true, ((mkRat (203317) 1000000))⟩,
    ⟨135, false, ((mkRat (656083) 1000000))⟩,
    ⟨58, true, ((mkRat (29619) 250000))⟩,
    ⟨145, true, ((mkRat (100391) 1000000))⟩,
    ⟨568, true, ((mkRat (59911) 500000))⟩,
    ⟨569, true, ((mkRat (1221) 10000))⟩,
    ⟨467, true, ((mkRat (109353) 500000))⟩,
    ⟨468, true, ((mkRat (85223) 500000))⟩,
    ⟨469, true, ((mkRat (130413) 1000000))⟩,
    ⟨239, true, ((mkRat (121719) 1000000))⟩,
    ⟨459, false, ((mkRat (59041) 100000))⟩,
    ⟨489, true, ((mkRat (63149) 500000))⟩,
    ⟨16, true, ((mkRat (95309) 500000))⟩,
    ⟨46, true, ((mkRat (39891) 250000))⟩,
    ⟨169, true, ((mkRat (51287) 500000))⟩,
    ⟨149, true, ((mkRat (25127) 250000))⟩,
    ⟨36, true, ((mkRat (42621) 125000))⟩,
    ⟨156, true, ((mkRat (108731) 1000000))⟩,
    ⟨678, true, ((mkRat (33521) 250000))⟩,
    ⟨39, true, ((mkRat (33117) 100000))⟩,
    ⟨48, true, ((mkRat (42301) 100000))⟩,
    ⟨135, true, ((mkRat (2771) 8000))⟩,
    ⟨159, true, ((mkRat (66681) 200000))⟩,
    ⟨345, true, ((mkRat (47429) 125000))⟩,
    ⟨348, true, ((mkRat (156149) 500000))⟩,
    ⟨458, true, ((mkRat (95817) 250000))⟩,
    ⟨459, true, ((mkRat (345513) 1000000))⟩,
    ⟨346, true, ((mkRat (70897) 500000))⟩,
    ⟨134, true, ((mkRat (70793) 500000))⟩,
    ⟨46, true, ((mkRat (79783) 500000))⟩,
    ⟨357, true, ((mkRat (193023) 1000000))⟩,
    ⟨356, true, ((mkRat (144663) 1000000))⟩,
    ⟨168, true, ((mkRat (16511) 100000))⟩,
    ⟨139, true, ((mkRat (124291) 1000000))⟩,
    ⟨89, true, ((mkRat (61431) 500000))⟩,
    ⟨37, true, ((mkRat (379023) 1000000))⟩,
    ⟨78, true, ((mkRat (154431) 500000))⟩,
    ⟨135, true, ((mkRat (173197) 500000))⟩,
    ⟨345, true, ((mkRat (379457) 1000000))⟩,
    ⟨359, true, ((mkRat (145179) 1000000))⟩,
    ⟨15, false, ((mkRat (250619) 500000))⟩,
    ⟨346, true, ((mkRat (70899) 500000))⟩,
    ⟨567, true, ((mkRat (101659) 500000))⟩,
    ⟨135, false, ((mkRat (328041) 500000))⟩,
    ⟨58, true, ((mkRat (118477) 1000000))⟩,
    ⟨145, true, ((mkRat (12549) 125000))⟩,
    ⟨568, true, ((mkRat (119827) 1000000))⟩,
    ⟨569, true, ((mkRat (7633) 62500))⟩,
    ⟨467, true, ((mkRat (218707) 1000000))⟩,
    ⟨468, true, ((mkRat (170489) 1000000))⟩,
    ⟨469, true, ((mkRat (130449) 1000000))⟩,
    ⟨489, true, ((mkRat (1579) 12500))⟩,
    ⟨16, true, ((mkRat (190619) 1000000))⟩,
    ⟨46, true, ((mkRat (159567) 1000000))⟩,
    ⟨169, true, ((mkRat (51289) 500000))⟩,
    ⟨149, true, ((mkRat (100509) 1000000))⟩,
    ⟨36, true, ((mkRat (21311) 62500))⟩,
    ⟨156, true, ((mkRat (27183) 250000))⟩,
    ⟨678, true, ((mkRat (8381) 62500))⟩,
    ⟨48, true, ((mkRat (26441) 62500))⟩,
    ⟨135, true, ((mkRat (69279) 200000))⟩,
    ⟨159, true, ((mkRat (166719) 500000))⟩,
    ⟨345, true, ((mkRat (379461) 1000000))⟩,
    ⟨348, true, ((mkRat (976) 3125))⟩,
    ⟨458, true, ((mkRat (95829) 250000))⟩,
    ⟨459, true, ((mkRat (345577) 1000000))⟩,
    ⟨346, true, ((mkRat (141799) 1000000))⟩,
    ⟨134, true, ((mkRat (35397) 250000))⟩,
    ⟨147, true, ((mkRat (106993) 1000000))⟩,
    ⟨357, true, ((mkRat (38607) 200000))⟩,
    ⟨356, true, ((mkRat (36167) 250000))⟩,
    ⟨168, true, ((mkRat (165119) 1000000))⟩,
    ⟨89, true, ((mkRat (24573) 200000))⟩,
    ⟨37, true, ((mkRat (75807) 200000))⟩,
    ⟨78, true, ((mkRat (61773) 200000))⟩,
    ⟨135, true, ((mkRat (433) 1250))⟩,
    ⟨345, true, ((mkRat (379467) 1000000))⟩,
    ⟨15, false, ((mkRat (31327) 62500))⟩,
    ⟨135, false, ((mkRat (656081) 1000000))⟩,
    ⟨568, true, ((mkRat (29957) 250000))⟩,
    ⟨569, true, ((mkRat (15267) 125000))⟩,
    ⟨467, true, ((mkRat (54677) 250000))⟩,
    ⟨468, true, ((mkRat (341) 2000))⟩,
    ⟨469, true, ((mkRat (65229) 500000))⟩,
    ⟨489, true, ((mkRat (5053) 40000))⟩,
    ⟨169, true, ((mkRat (5129) 50000))⟩,
    ⟨36, true, ((mkRat (340977) 1000000))⟩,
    ⟨68, false, ((mkRat (207317) 500000))⟩,
    ⟨678, true, ((mkRat (67049) 500000))⟩,
    ⟨159, true, ((mkRat (41681) 125000))⟩,
    ⟨348, true, ((mkRat (12493) 40000))⟩,
    ⟨458, true, ((mkRat (11979) 31250))⟩,
    ⟨346, true, ((mkRat (709) 5000))⟩,
    ⟨357, true, ((mkRat (96519) 500000))⟩,
    ⟨356, true, ((mkRat (144669) 1000000))⟩,
    ⟨135, true, ((mkRat (346401) 1000000))⟩,
    ⟨15, false, ((mkRat (501231) 1000000))⟩,
    ⟨568, true, ((mkRat (119829) 1000000))⟩,
    ⟨468, true, ((mkRat (85251) 500000))⟩,
    ⟨489, true, ((mkRat (126327) 1000000))⟩,
    ⟨348, true, ((mkRat (312327) 1000000))⟩,
    ⟨458, true, ((mkRat (383331) 1000000))⟩,
    ⟨357, true, ((mkRat (193039) 1000000))⟩,
    ⟨37, true, ((mkRat (379039) 1000000))⟩,
    ⟨468, true, ((mkRat (170503) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmpmmEndRecords_eq : bittt_node_rpmpmmpppmmmpmmEndRecords = bittt_node_rpmpmmpppmmmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpmmEndArea0_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea1_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea2_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea3_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea4_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea5_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea6_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea7_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea8_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea9_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea10_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea11_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea12_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea13_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea14_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea15_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea16_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea17_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea18_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea19_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea20_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea21_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea22_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea23_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea24_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea25_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea26_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea27_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea28_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 bittt_node_rpmpmmpppmmmpmmEndRecords (336,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmmEndArea_checked :
    bittt_node_rpmpmmpppmmmpmmEnd.area.check .bittt bittt_node_rpmpmmpppmmmpmmEndInput bittt_node_rpmpmmpppmmmpmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 8)] bittt_node_rpmpmmpppmmmpmmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmmEndArea0_checked, bittt_node_rpmpmmpppmmmpmmEndArea1_checked, bittt_node_rpmpmmpppmmmpmmEndArea2_checked, bittt_node_rpmpmmpppmmmpmmEndArea3_checked, bittt_node_rpmpmmpppmmmpmmEndArea4_checked, bittt_node_rpmpmmpppmmmpmmEndArea5_checked, bittt_node_rpmpmmpppmmmpmmEndArea6_checked, bittt_node_rpmpmmpppmmmpmmEndArea7_checked, bittt_node_rpmpmmpppmmmpmmEndArea8_checked, bittt_node_rpmpmmpppmmmpmmEndArea9_checked, bittt_node_rpmpmmpppmmmpmmEndArea10_checked, bittt_node_rpmpmmpppmmmpmmEndArea11_checked, bittt_node_rpmpmmpppmmmpmmEndArea12_checked, bittt_node_rpmpmmpppmmmpmmEndArea13_checked, bittt_node_rpmpmmpppmmmpmmEndArea14_checked, bittt_node_rpmpmmpppmmmpmmEndArea15_checked, bittt_node_rpmpmmpppmmmpmmEndArea16_checked, bittt_node_rpmpmmpppmmmpmmEndArea17_checked, bittt_node_rpmpmmpppmmmpmmEndArea18_checked, bittt_node_rpmpmmpppmmmpmmEndArea19_checked, bittt_node_rpmpmmpppmmmpmmEndArea20_checked, bittt_node_rpmpmmpppmmmpmmEndArea21_checked, bittt_node_rpmpmmpppmmmpmmEndArea22_checked, bittt_node_rpmpmmpppmmmpmmEndArea23_checked, bittt_node_rpmpmmpppmmmpmmEndArea24_checked, bittt_node_rpmpmmpppmmmpmmEndArea25_checked, bittt_node_rpmpmmpppmmmpmmEndArea26_checked, bittt_node_rpmpmmpppmmmpmmEndArea27_checked, bittt_node_rpmpmmpppmmmpmmEndArea28_checked]

theorem bittt_node_rpmpmmpppmmmpmmEnd_checked : bittt_node_rpmpmmpppmmmpmmEnd.check .bittt bittt_node_rpmpmmpppmmmpmmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmpmmpppmmmpmmEndSigns_checked bittt_node_rpmpmmpppmmmpmmEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmpmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmpmm : Branch :=
  .refine bittt_node_rpmpmmpppmmmpmmStage0 (.refine bittt_node_rpmpmmpppmmmpmmStage1 (.weighted bittt_node_rpmpmmpppmmmpmmEnd))

theorem bittt_node_rpmpmmpppmmmpmm_checked : bittt_node_rpmpmmpppmmmpmm.check .bittt [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261013) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (433081) 500000)), ((mkRat (186201) 500000), (mkRat (84223) 100000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmpmmStage0.check .bittt bittt_node_rpmpmmpppmmmpmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmpmmpppmmmpmmStage1.check .bittt bittt_node_rpmpmmpppmmmpmmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) && (bittt_node_rpmpmmpppmmmpmmEnd.check .bittt bittt_node_rpmpmmpppmmmpmmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmpmmStage0_checked, bittt_node_rpmpmmpppmmmpmmStage1_checked, bittt_node_rpmpmmpppmmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
