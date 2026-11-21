module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppmmm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpppmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-8363073499) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-178707354029) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-244068333151) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-43080490013) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-115082064317) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-178707354029) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (29157774487) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-22608519697) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-107985369) 800000000)),
    .box (1, 3, 8) true ((mkRat (1144650799) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-1223681037) 62500000000)),
    .box (1, 7, 8) false ((mkRat (-6725176231) 200000000000)),
    .box (2, 4, 8) false ((mkRat (383881463) 62500000000)),
    .box (2, 4, 9) false ((mkRat (2353727271) 31250000000)),
    .box (2, 6, 7) false ((mkRat (84259108623) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-27543433599) 500000000000)),
    .box (6, 8, 9) true ((mkRat (44986735289) 500000000000)),
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(2, 4, 9), [6], 8, ((2, 8, 9), true)⟩ false ((mkRat (13012973793) 25000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (11222484869) 20000000000)),
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 7, 9), true)⟩ false ((mkRat (121588785561) 200000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (176960724889) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (420667) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (7470625253) 20000000000))),
    (.floor (0, 1, 8) false, ((mkRat (51219151919) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (420667) 1000000))),
    (.floor (0, 2, 6) true, ((mkRat (130835429673) 1000000000000))),
    (.floor (0, 2, 7) true, ((mkRat (7470625253) 20000000000))),
    (.floor (0, 2, 8) true, ((mkRat (158469044903) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (951124960071) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (666873) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (244068333151) 500000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (570101800411) 1000000000000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (37714188661) 200000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (170593) 200000))),
    (.cap (0, 2, 9) true .box, ((mkRat (152787014439) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988113113271) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (16205735907) 25000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890973) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (528386536359) 1000000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (21143282489) 40000000000))),
    (.cap (1, 8, 9) true .box, ((mkRat (5681062081) 12500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (16205735907) 25000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (528386536359) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (890973) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (793832886729) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (555335452143) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (555335452143) 1000000000000)))], #[⟨.relation (.fan (0, 2, 9) 6), [35, 7, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (63367) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [63, 34, 45], ⟨areaIndex (2, 7, 9), false, ((mkRat (518973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 12, 41, 11, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (7737) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [40, 20, 41, 19, 65], ⟨areaIndex (1, 3, 8), true, ((mkRat (2546) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [37, 41, 38, 40, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (32949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [32, 2, 22, 6, 54], ⟨areaIndex (1, 2, 4), true, ((mkRat (100703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [37, 2, 22, 10, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (365267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [31, 13, 42, 6, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (204167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [34, 13, 45, 6, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (261229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [71, 75, 46, 10, 55], ⟨areaIndex (3, 4, 9), true, ((mkRat (71899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 22, 45, 72, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (108389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [32, 16, 45, 8, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (126421) 500000))⟩⟩,
    ⟨.relation (.six 0 1 2 4 7 9), [45, 0, 78, 2, 34, 3, 63], ⟨areaIndex (0, 1, 9), true, ((mkRat (16183) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 8), [72, 69, 33, 1, 23, 5, 51], ⟨areaIndex (1, 2, 8), true, ((mkRat (92231) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [21, 69, 43, 1, 25, 10, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (68847) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [39, 2, 25, 10, 70, 74, 55], ⟨areaIndex (1, 3, 6), true, ((mkRat (152561) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [29, 14, 36, 8, 31, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (8491) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [73, 15, 36, 79, 82, 75, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (13) 125))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [37, 25, 40, 84, 71, 24, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (155709) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 2 6 9), [35, 4, 15, 80, 67, 25, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (154983) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [14, 76, 16, 36, 15, 37, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (105111) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [24, 71, 27, 36, 25, 37, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (79251) 500000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 7 9), [17, 41, 28, 30, 18, 40, 68], ⟨areaIndex (1, 3, 8), true, ((mkRat (21103) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 43, 10, 25, 2, 39, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (4203) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [73, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (405709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [35, 86, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (340983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 10, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 10, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [71, 10, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (228369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [45, 54, 75], ⟨areaIndex (0, 7, 9), false, ((mkRat (548961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (291111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [90, 15, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (7923) 20000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 77, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (294389) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [24, 25, 88], ⟨areaIndex (1, 7, 8), true, ((mkRat (172251) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [83, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (5029) 15625))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [40, 39, 88], ⟨areaIndex (3, 6, 7), true, ((mkRat (172251) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [45, 44, 87], ⟨areaIndex (4, 6, 7), true, ((mkRat (291111) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [91], ⟨areaIndex (0, 2, 4), false, ((mkRat (405709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [50, 35, 15, 86, 95, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (109479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [51, 36, 74, 81, 98, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (30383) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 45, 97, 75, 8, 32], ⟨areaIndex (2, 7, 9), true, ((mkRat (65537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [54, 45, 97, 75, 94, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (150041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [55, 43, 90, 74, 5, 101, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (149279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [96, 87, 15, 14, 2, 99, 77], ⟨areaIndex (1, 4, 6), true, ((mkRat (32431) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [57, 40, 100, 89, 57], ⟨areaIndex (1, 3, 8), false, ((mkRat (453471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [57, 40, 100, 89, 28, 108], ⟨areaIndex (7, 8, 9), true, ((mkRat (15717) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [59, 43, 25, 110, 0, 6, 9], ⟨areaIndex (0, 2, 6), true, ((mkRat (103927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [59, 43, 25, 110, 1, 10, 95], ⟨areaIndex (0, 3, 6), true, ((mkRat (77873) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [61, 36, 31, 109, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (30411) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [63, 45, 107, 34, 0, 2, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (189609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [63, 45, 107, 34, 104, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (751709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [63, 45, 107, 34, 5, 51, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (424337) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [63, 45, 107, 34, 6, 93], ⟨areaIndex (0, 4, 9), true, ((mkRat (276239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 107, 34, 8, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (4871) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 107, 34, 72, 99], ⟨areaIndex (1, 4, 9), true, ((mkRat (14151) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 45, 107, 34, 62, 64], ⟨areaIndex (3, 7, 9), false, ((mkRat (103509) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 112, 41, 40, 5, 8, 92], ⟨areaIndex (0, 2, 8), true, ((mkRat (187971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 112, 41, 40, 118, 120], ⟨areaIndex (0, 8, 9), false, ((mkRat (789) 1250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [122, 112, 41, 40, 57, 28], ⟨areaIndex (1, 7, 8), false, ((mkRat (69257) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [122, 112, 41, 40, 101, 32, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (22749) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [122, 112, 41, 40, 37, 76], ⟨areaIndex (3, 4, 8), true, ((mkRat (150547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [122, 112, 41, 40, 36, 103, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (128599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [66, 112, 46, 45, 36, 102, 105], ⟨areaIndex (3, 6, 9), true, ((mkRat (137877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 113, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (196927) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [129, 85, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (193293) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 121, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (37401) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [128, 110, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (351323) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [25, 26, 106], ⟨areaIndex (1, 8, 9), true, ((mkRat (76883) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [109, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (335279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 93, 6, 94, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (96423) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [10, 15, 114, 119, 118], ⟨areaIndex (0, 4, 6), true, ((mkRat (230963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [127, 94, 40, 10, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (63033) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [40, 131, 41, 19, 122], ⟨areaIndex (1, 3, 8), true, ((mkRat (7767) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [126, 2, 133, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (53139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [127, 2, 133, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (40741) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [127, 119, 46, 10, 55], ⟨areaIndex (3, 4, 9), true, ((mkRat (6087) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 132, 45, 140, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (2897) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [40, 134, 41, 100, 111], ⟨areaIndex (7, 8, 9), true, ((mkRat (66861) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 8 9), [139, 119, 41, 2, 134, 10, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (16607) 40000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [135, 14, 36, 136, 31, 94, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (150633) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 6 8), [128, 116, 25, 119, 133, 15, 124], ⟨areaIndex (1, 4, 6), true, ((mkRat (65547) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [14, 142, 97, 36, 15, 37, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (107039) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [24, 127, 100, 36, 25, 37, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (17059) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 128, 10, 25, 2, 105, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (7363) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [141, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (30771) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 148], ⟨areaIndex (0, 7, 9), true, ((mkRat (293039) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [150, 15, 106], ⟨areaIndex (0, 8, 9), true, ((mkRat (112537) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [128, 147, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (352693) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 143, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (7547) 25000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [24, 25, 149], ⟨areaIndex (1, 7, 8), true, ((mkRat (35659) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [146, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (336633) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [40, 41, 144], ⟨areaIndex (3, 7, 9), true, ((mkRat (159861) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [45, 44, 148], ⟨areaIndex (4, 6, 7), true, ((mkRat (293039) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [151], ⟨areaIndex (0, 2, 4), false, ((mkRat (30771) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [117, 35, 15, 113, 138, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (112687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [51, 36, 137, 114, 153, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (63307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [54, 45, 152, 119, 160, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (11531) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 45, 152, 119, 136, 32], ⟨areaIndex (2, 7, 9), true, ((mkRat (264881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [55, 128, 150, 137, 5, 157, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (80087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [124, 162, 15, 150, 2, 154, 143], ⟨areaIndex (1, 4, 6), true, ((mkRat (139803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [57, 40, 156, 139, 57], ⟨areaIndex (1, 3, 8), false, ((mkRat (441383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [57, 40, 156, 139, 28, 158], ⟨areaIndex (7, 8, 9), true, ((mkRat (34417) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 1, 8, true⟩, [58, 45, 28, 143, 59, 125], ⟨areaIndex (1, 8, 9), false, ((mkRat (90411) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [59, 128, 25, 166, 1, 10, 138], ⟨areaIndex (0, 3, 6), true, ((mkRat (416117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 162, 26, 25, 0, 123, 130], ⟨areaIndex (0, 2, 6), true, ((mkRat (111923) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 164, 34, 136, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (485831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 164, 34, 140, 155], ⟨areaIndex (1, 4, 9), true, ((mkRat (116717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 168, 41, 40, 5, 136, 130], ⟨areaIndex (0, 2, 8), true, ((mkRat (24957) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 168, 41, 40, 118, 172], ⟨areaIndex (0, 8, 9), false, ((mkRat (157743) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [122, 168, 41, 40, 19, 145], ⟨areaIndex (1, 3, 8), true, ((mkRat (12457) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [122, 168, 41, 40, 157, 32, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (368903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [122, 168, 41, 40, 37, 142], ⟨areaIndex (3, 4, 8), true, ((mkRat (152053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [122, 168, 41, 40, 36, 159, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (25789) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 171, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (204923) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 173, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (302717) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [179, 166, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (90437) 250000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [25, 26, 162], ⟨areaIndex (1, 8, 9), true, ((mkRat (156307) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [165, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (173087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [5, 152, 180, 94, 118], ⟨areaIndex (0, 2, 7), true, ((mkRat (390411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [10, 15, 170, 119, 118], ⟨areaIndex (0, 4, 6), true, ((mkRat (23967) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [178, 94, 40, 10, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (253539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [177, 2, 182, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (218223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [178, 2, 182, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (419177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [178, 119, 46, 10, 55], ⟨areaIndex (3, 4, 9), true, ((mkRat (76331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 181, 45, 188, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (117571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [40, 183, 41, 156, 167], ⟨areaIndex (7, 8, 9), true, ((mkRat (70501) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 8 9), [176, 119, 41, 2, 183, 10, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (105623) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [14, 190, 152, 36, 15, 37, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (107267) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [24, 178, 156, 36, 25, 37, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (8627) 50000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 179, 10, 25, 2, 161, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (236301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [189, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (189377) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 194], ⟨areaIndex (0, 7, 9), true, ((mkRat (293267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [196, 15, 162], ⟨areaIndex (0, 8, 9), true, ((mkRat (91183) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 191, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (303571) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [24, 25, 195], ⟨areaIndex (1, 7, 8), true, ((mkRat (17927) 50000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [40, 41, 192], ⟨areaIndex (3, 7, 9), true, ((mkRat (163501) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [45, 44, 194], ⟨areaIndex (4, 6, 7), true, ((mkRat (293267) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [197], ⟨areaIndex (0, 2, 4), false, ((mkRat (189377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [163, 35, 15, 171, 187, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (11323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [51, 36, 186, 170, 199, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (127157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [54, 45, 198, 119, 204, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (367071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 45, 198, 119, 185, 32], ⟨areaIndex (2, 7, 9), true, ((mkRat (132771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [55, 179, 196, 186, 5, 184, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (163007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [175, 206, 15, 196, 2, 182, 191], ⟨areaIndex (1, 4, 6), true, ((mkRat (141813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [57, 40, 201, 176, 57], ⟨areaIndex (1, 3, 8), false, ((mkRat (439433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [57, 40, 201, 176, 28, 202], ⟨areaIndex (7, 8, 9), true, ((mkRat (141297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [59, 179, 25, 210, 1, 10, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (104261) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 206, 26, 25, 0, 174, 180], ⟨areaIndex (0, 2, 6), true, ((mkRat (11477) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 208, 34, 185, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (242669) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 208, 34, 188, 200], ⟨areaIndex (1, 4, 9), true, ((mkRat (58919) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 212, 41, 40, 5, 185, 180], ⟨areaIndex (0, 2, 8), true, ((mkRat (101689) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 212, 41, 40, 118, 215], ⟨areaIndex (0, 8, 9), false, ((mkRat (630883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [122, 212, 41, 40, 19, 193], ⟨areaIndex (1, 3, 8), true, ((mkRat (200627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [122, 212, 41, 40, 184, 32, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (46489) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [122, 212, 41, 40, 37, 190], ⟨areaIndex (3, 4, 8), true, ((mkRat (7607) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [122, 212, 41, 40, 36, 203, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (64493) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 214, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (20777) 50000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 216, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (151919) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [222, 210, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (363799) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [25, 26, 206], ⟨areaIndex (1, 8, 9), true, ((mkRat (313157) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [209, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (349007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [5, 198, 223, 94, 118], ⟨areaIndex (0, 2, 7), true, ((mkRat (395413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [10, 15, 213, 119, 118], ⟨areaIndex (0, 4, 6), true, ((mkRat (59993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [221, 94, 40, 10, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (12681) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [220, 2, 225, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (5489) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [221, 2, 225, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (421469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [221, 119, 46, 10, 55], ⟨areaIndex (3, 4, 9), true, ((mkRat (15269) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 224, 45, 231, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (118061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [40, 226, 41, 201, 211], ⟨areaIndex (7, 8, 9), true, ((mkRat (28431) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 8 9), [219, 119, 41, 2, 226, 10, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (211761) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [14, 233, 198, 36, 15, 37, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (107291) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [24, 221, 201, 36, 25, 37, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (5401) 31250))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 222, 10, 25, 2, 205, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (47281) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [232, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (47201) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 237], ⟨areaIndex (0, 7, 9), true, ((mkRat (293291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [239, 15, 206], ⟨areaIndex (0, 8, 9), true, ((mkRat (228281) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 234, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (304061) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [24, 25, 238], ⟨areaIndex (1, 7, 8), true, ((mkRat (22427) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [45, 44, 237], ⟨areaIndex (4, 6, 7), true, ((mkRat (293291) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [240], ⟨areaIndex (0, 2, 4), false, ((mkRat (47201) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [207, 35, 15, 214, 230, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (113347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [51, 36, 229, 213, 242, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (63609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [54, 45, 241, 119, 246, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (146679) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 45, 241, 119, 228, 32], ⟨areaIndex (2, 7, 9), true, ((mkRat (66519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [55, 222, 239, 229, 5, 227, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (81911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [218, 248, 15, 239, 2, 225, 234], ⟨areaIndex (1, 4, 6), true, ((mkRat (14231) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [57, 40, 244, 219, 57], ⟨areaIndex (1, 3, 8), false, ((mkRat (439141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [59, 222, 25, 252, 1, 10, 230], ⟨areaIndex (0, 3, 6), true, ((mkRat (417103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 248, 26, 25, 0, 217, 223], ⟨areaIndex (0, 2, 6), true, ((mkRat (231477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 250, 34, 228, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (30301) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 250, 34, 231, 243], ⟨areaIndex (1, 4, 9), true, ((mkRat (118131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 235, 41, 40, 5, 228, 223], ⟨areaIndex (0, 2, 8), true, ((mkRat (2053) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 235, 41, 40, 118, 256], ⟨areaIndex (0, 8, 9), false, ((mkRat (630789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [122, 235, 41, 40, 19, 236], ⟨areaIndex (1, 3, 8), true, ((mkRat (50203) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [122, 235, 41, 40, 227, 32, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (186401) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [122, 235, 41, 40, 37, 233], ⟨areaIndex (3, 4, 8), true, ((mkRat (30429) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [122, 235, 41, 40, 36, 245, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (128991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 255, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (417477) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 257, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (304131) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [263, 252, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (364301) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [25, 26, 248], ⟨areaIndex (1, 8, 9), true, ((mkRat (156609) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [251, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (174911) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [64, 262, 40], ⟨areaIndex (4, 7, 8), false, ((mkRat (34293) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [5, 241, 264, 94, 118], ⟨areaIndex (0, 2, 7), true, ((mkRat (397109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [10, 15, 254, 119, 118], ⟨areaIndex (0, 4, 6), true, ((mkRat (239991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [262, 94, 40, 10, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (2029) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [261, 2, 266, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (3436) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [262, 2, 266, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (105507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [262, 119, 46, 10, 55], ⟨areaIndex (3, 4, 9), true, ((mkRat (152691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 265, 45, 273, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (118189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [40, 267, 41, 244, 253], ⟨areaIndex (7, 8, 9), true, ((mkRat (35581) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 8 9), [260, 119, 41, 2, 267, 10, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (423649) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [14, 275, 241, 36, 15, 37, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (107293) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [24, 262, 244, 36, 25, 37, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (1383) 8000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 263, 10, 25, 2, 247, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (9457) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [274, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (754657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 279], ⟨areaIndex (0, 7, 9), true, ((mkRat (293293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [281, 15, 248], ⟨areaIndex (0, 8, 9), true, ((mkRat (456643) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 276, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (304189) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [24, 25, 280], ⟨areaIndex (1, 7, 8), true, ((mkRat (2871) 8000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [45, 44, 279], ⟨areaIndex (4, 6, 7), true, ((mkRat (293293) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [282], ⟨areaIndex (0, 2, 4), false, ((mkRat (754657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [249, 35, 15, 255, 272, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (14171) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [51, 36, 271, 254, 284, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (5089) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [54, 45, 283, 119, 288, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (733213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [54, 45, 283, 119, 270, 32], ⟨areaIndex (2, 7, 9), true, ((mkRat (66563) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [55, 263, 281, 271, 5, 268, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (164053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [259, 290, 15, 281, 2, 266, 276], ⟨areaIndex (1, 4, 6), true, ((mkRat (3561) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [57, 40, 286, 260, 57], ⟨areaIndex (1, 3, 8), false, ((mkRat (219549) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [59, 263, 25, 294, 1, 10, 272], ⟨areaIndex (0, 3, 6), true, ((mkRat (104277) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 290, 26, 25, 0, 258, 264], ⟨areaIndex (0, 2, 6), true, ((mkRat (232271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 292, 34, 270, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (484639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 292, 34, 273, 285], ⟨areaIndex (1, 4, 9), true, ((mkRat (118207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 277, 41, 40, 5, 270, 264], ⟨areaIndex (0, 2, 8), true, ((mkRat (205953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 277, 41, 40, 118, 298], ⟨areaIndex (0, 8, 9), false, ((mkRat (630757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [122, 277, 41, 40, 19, 278], ⟨areaIndex (1, 3, 8), true, ((mkRat (40167) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [122, 277, 41, 40, 268, 32, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (373049) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 297, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (418271) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 299, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (304207) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [263, 294, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (364431) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [25, 26, 290], ⟨areaIndex (1, 8, 9), true, ((mkRat (12529) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [293, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (350053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [5, 283, 304, 94, 118], ⟨areaIndex (0, 2, 7), true, ((mkRat (99451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [10, 15, 296, 119, 118], ⟨areaIndex (0, 4, 6), true, ((mkRat (239993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [303, 2, 306, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (43999) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [262, 2, 306, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (422173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 305, 45, 311, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (59111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [32, 283, 45, 309, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (66581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [40, 307, 41, 286, 295], ⟨areaIndex (7, 8, 9), true, ((mkRat (142349) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 8 9), [302, 119, 41, 2, 307, 10, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (26479) 62500))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [24, 262, 286, 36, 25, 37, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (172881) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 263, 10, 25, 2, 289, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (59107) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [312, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (47157) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [318, 15, 290], ⟨areaIndex (0, 8, 9), true, ((mkRat (456653) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 313, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (152111) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [24, 25, 317], ⟨areaIndex (1, 7, 8), true, ((mkRat (358881) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [319], ⟨areaIndex (0, 2, 4), false, ((mkRat (47157) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [291, 35, 15, 297, 272, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (113373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [51, 36, 310, 296, 320, 41, 46], ⟨areaIndex (6, 8, 9), true, ((mkRat (63613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [54, 45, 283, 119, 323, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (366583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [55, 263, 318, 310, 5, 308, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (82059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [301, 325, 15, 318, 2, 306, 313], ⟨areaIndex (1, 4, 6), true, ((mkRat (71237) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [57, 40, 322, 302, 57], ⟨areaIndex (1, 3, 8), false, ((mkRat (109773) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 325, 26, 25, 0, 300, 304], ⟨areaIndex (0, 2, 6), true, ((mkRat (232569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 314, 34, 309, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (242283) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 314, 34, 311, 321], ⟨areaIndex (1, 4, 9), true, ((mkRat (118227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 315, 41, 40, 5, 309, 304], ⟨areaIndex (0, 2, 8), true, ((mkRat (206221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 315, 41, 40, 118, 331], ⟨areaIndex (0, 8, 9), false, ((mkRat (78843) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [122, 315, 41, 40, 19, 316], ⟨areaIndex (1, 3, 8), true, ((mkRat (100419) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [122, 315, 41, 40, 308, 32, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (93279) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 330, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (418569) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 332, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (304227) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [263, 328, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (72893) 200000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [25, 26, 325], ⟨areaIndex (1, 8, 9), true, ((mkRat (156613) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [327, 31, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (175059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [5, 283, 337, 94, 118], ⟨areaIndex (0, 2, 7), true, ((mkRat (24879) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [336, 2, 339, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (220019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [262, 2, 339, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (422211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 338, 45, 343, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (118231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [32, 283, 45, 342, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (5327) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [40, 340, 41, 322, 329], ⟨areaIndex (7, 8, 9), true, ((mkRat (8897) 62500))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [24, 262, 322, 36, 25, 37, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (86441) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 263, 10, 25, 2, 324, 56], ⟨areaIndex (0, 6, 8), true, ((mkRat (236429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [344, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (377237) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [349, 15, 325], ⟨areaIndex (0, 8, 9), true, ((mkRat (91331) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 345, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (304231) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [24, 25, 348], ⟨areaIndex (1, 7, 8), true, ((mkRat (179441) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [40, 324, 348], ⟨areaIndex (3, 6, 7), true, ((mkRat (75851) 200000))⟩⟩,
    ⟨.relation (.contact 0), [350], ⟨areaIndex (0, 2, 4), false, ((mkRat (377237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [326, 35, 15, 330, 272, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (56687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [54, 45, 283, 119, 355, 49], ⟨areaIndex (0, 2, 9), false, ((mkRat (366577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [334, 325, 15, 349, 2, 339, 345], ⟨areaIndex (1, 4, 6), true, ((mkRat (142483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [57, 40, 353, 335, 57], ⟨areaIndex (1, 3, 8), false, ((mkRat (439091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 325, 26, 25, 0, 333, 337], ⟨areaIndex (0, 2, 6), true, ((mkRat (46537) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 346, 34, 342, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (484539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 346, 34, 343, 352], ⟨areaIndex (1, 4, 9), true, ((mkRat (14779) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 347, 41, 40, 5, 342, 337], ⟨areaIndex (0, 2, 8), true, ((mkRat (206321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 347, 41, 40, 118, 361], ⟨areaIndex (0, 8, 9), false, ((mkRat (630739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [122, 347, 41, 40, 341, 32, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (186567) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [269, 347, 46, 45, 36, 354, 356], ⟨areaIndex (3, 6, 9), true, ((mkRat (36243) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 360, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (83737) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [366, 296, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (16377) 25000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 362, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (38029) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [263, 358, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (182237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [5, 283, 367, 94, 118], ⟨areaIndex (0, 2, 7), true, ((mkRat (199083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [365, 2, 370, 6, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (110013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [262, 2, 370, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (422221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [34, 369, 45, 372, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (118233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [32, 283, 45, 371, 54], ⟨areaIndex (2, 7, 9), true, ((mkRat (266361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [40, 340, 41, 353, 359], ⟨areaIndex (7, 8, 9), true, ((mkRat (142353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [373, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (23577) 31250))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 374, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (304233) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [40, 41, 376], ⟨areaIndex (3, 7, 9), true, ((mkRat (328353) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [45, 46, 376], ⟨areaIndex (4, 7, 8), true, ((mkRat (328353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [357, 35, 15, 360, 272, 30, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (907) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [364, 325, 15, 349, 2, 370, 374], ⟨areaIndex (1, 4, 6), true, ((mkRat (71243) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [57, 40, 353, 335, 377, 52], ⟨areaIndex (0, 3, 8), false, ((mkRat (523863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 325, 26, 25, 0, 363, 367], ⟨areaIndex (0, 2, 6), true, ((mkRat (23273) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [63, 45, 375, 34, 371, 54], ⟨areaIndex (0, 7, 9), false, ((mkRat (484529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [63, 45, 375, 34, 372, 378], ⟨areaIndex (1, 4, 9), true, ((mkRat (59117) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [122, 376, 41, 40, 5, 371, 367], ⟨areaIndex (0, 2, 8), true, ((mkRat (5159) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [122, 376, 41, 40, 118, 385], ⟨areaIndex (0, 8, 9), false, ((mkRat (315369) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 384, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (41873) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 386, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (152117) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [263, 382, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (364477) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [40, 381, 348], ⟨areaIndex (3, 6, 7), true, ((mkRat (379257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 1, 4, true⟩, [388, 325, 15, 349, 2, 391, 386], ⟨areaIndex (1, 4, 6), true, ((mkRat (142487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [169, 325, 26, 25, 0, 387, 389], ⟨areaIndex (0, 2, 6), true, ((mkRat (232747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [35, 394, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (418747) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [263, 393, 25], ⟨areaIndex (1, 4, 8), true, ((mkRat (182239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [262, 2, 396, 10, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (16889) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [10, 25, 262, 115, 272, 393, 55], ⟨areaIndex (1, 3, 6), true, ((mkRat (172871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [397, 51, 48], ⟨areaIndex (0, 1, 3), false, ((mkRat (37723) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [396, 55, 48], ⟨areaIndex (0, 1, 8), false, ((mkRat (135729) 200000))⟩⟩,
    ⟨.relation (.contact 0), [399], ⟨areaIndex (0, 2, 4), false, ((mkRat (37723) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 401 (0, 2, 4) true, [((mkRat (37723) 50000), []), (-1, [1])]⟩,
    ⟨.endpoint 399 (0, 1, 3) false, [((mkRat (37723) 50000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 37 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 397 (1, 3, 4) true, [((mkRat (23111) 40000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 390 (1, 4, 7) false, [((mkRat (-152117) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 392 (3, 6, 7) false, [((mkRat (-379257) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 287 (4, 6, 7) true, [((mkRat (-293293) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 380 (4, 7, 8) false, [((mkRat (-328353) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 262 (3, 4, 8) false, [((mkRat (-230429) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 396 (1, 4, 8) false, [((mkRat (-182239) 500000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 379 (3, 7, 9) true, [((mkRat (-328353) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 45 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 275 (3, 4, 9) false, [((mkRat (-1152691) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 395 (0, 2, 9) true, [((mkRat (-418747) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 349 (0, 6, 8) false, [((mkRat (-236429) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 15 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 398 (1, 3, 6) true, [((mkRat (-172871) 1000000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 25 (1, 6, 8) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 31 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 368 (0, 3, 9) true, [((mkRat (-16377) 25000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 351 (0, 8, 9) true, [((mkRat (-91331) 200000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 353 (1, 7, 8) false, [((mkRat (-179441) 500000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 34 (2, 4, 9) false, [((mkRat (-279) 1000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 340 (1, 8, 9) true, [((mkRat (-156613) 500000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 4, 1, 0), true, ((mkRat (39) 100), (mkRat (6037) 10000), (mkRat (3049) 10000)), ⟨.record 262, (mkRat (30429) 200000)⟩, ⟨.record 396, (mkRat (182239) 500000)⟩, ⟨.record 2, (mkRat (93) 1000)⟩, ⟨.record 272, (mkRat (2029) 8000)⟩, ⟨.record 359, (mkRat (439091) 1000000)⟩, ⟨.record 1, (mkRat (420667) 1000000)⟩, ⟨.record 400, (mkRat (135729) 200000)⟩⟩, true, ⟨.record 383, (mkRat (523863) 1000000)⟩⟩, [((mkRat (-14531237) 12500000), [0]), ((mkRat (42159049) 25000000), [0, 10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 36 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 41 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, false, ((mkRat (37723) 50000))⟩,
    ⟨1, 0, false, ((mkRat (37723) 50000))⟩,
    ⟨2, 3, true, ((mkRat (61633) 500000))⟩,
    ⟨3, 2, false, ((mkRat (104213) 500000))⟩,
    ⟨3, 8, true, ((mkRat (902189) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (900601) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (710817) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (666967) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (287167) 500000))⟩,
    ⟨7, 7, false, ((mkRat (665471) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (312741) 500000))⟩,
    ⟨9, 10, true, ((mkRat (662561) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (77727) 200000))⟩,
    ⟨10, 0, false, ((mkRat (16501) 25000))⟩,
    ⟨11, 12, false, ((mkRat (631467) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (35757) 40000))⟩,
    ⟨13, 12, true, ((mkRat (399021) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (82213) 125000))⟩,
    ⟨14, 1, true, ((mkRat (117109) 250000))⟩,
    ⟨15, 7, true, ((mkRat (365803) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (133659) 500000))⟩,
    ⟨17, 7, true, ((mkRat (51819) 125000))⟩,
    ⟨18, 7, true, ((mkRat (125991) 250000))⟩,
    ⟨19, 6, true, ((mkRat (66347) 200000))⟩,
    ⟨20, 13, true, ((mkRat (87323) 125000))⟩,
    ⟨21, 10, true, ((mkRat (684317) 1000000))⟩,
    ⟨22, 11, false, ((mkRat (302817) 500000))⟩,
    ⟨23, 12, true, ((mkRat (438879) 1000000))⟩,
    ⟨24, 13, true, ((mkRat (186953) 250000))⟩,
    ⟨25, 0, true, ((mkRat (117109) 250000))⟩,
    ⟨25, 1, false, ((mkRat (16501) 25000))⟩,
    ⟨26, 10, true, ((mkRat (689353) 1000000))⟩,
    ⟨27, 2, true, ((mkRat (1409) 10000))⟩,
    ⟨2, 3, true, ((mkRat (1409) 10000))⟩,
    ⟨3, 2, false, ((mkRat (96089) 500000))⟩,
    ⟨3, 3, false, ((mkRat (96089) 500000))⟩,
    ⟨3, 8, true, ((mkRat (474361) 500000))⟩,
    ⟨3, 9, true, ((mkRat (474361) 500000))⟩,
    ⟨5, 0, false, ((mkRat (654279) 1000000))⟩,
    ⟨28, 6, false, ((mkRat (57309) 100000))⟩,
    ⟨6, 6, false, ((mkRat (279271) 500000))⟩,
    ⟨7, 7, false, ((mkRat (131721) 200000))⟩,
    ⟨29, 10, false, ((mkRat (222937) 250000))⟩,
    ⟨9, 10, true, ((mkRat (178091) 250000))⟩,
    ⟨9, 11, true, ((mkRat (341) 800))⟩,
    ⟨10, 0, false, ((mkRat (159153) 250000))⟩,
    ⟨11, 12, false, ((mkRat (123559) 200000))⟩,
    ⟨12, 13, false, ((mkRat (222937) 250000))⟩,
    ⟨14, 1, true, ((mkRat (469579) 1000000))⟩,
    ⟨30, 10, true, ((mkRat (180891) 250000))⟩,
    ⟨16, 6, true, ((mkRat (176159) 500000))⟩,
    ⟨18, 7, true, ((mkRat (273151) 500000))⟩,
    ⟨31, 6, false, ((mkRat (529871) 1000000))⟩,
    ⟨22, 11, false, ((mkRat (601781) 1000000))⟩,
    ⟨23, 12, true, ((mkRat (11387) 25000))⟩,
    ⟨24, 13, true, ((mkRat (790459) 1000000))⟩,
    ⟨25, 0, true, ((mkRat (469579) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (159153) 250000))⟩,
    ⟨27, 1, true, ((mkRat (241963) 500000))⟩,
    ⟨27, 2, true, ((mkRat (29217) 200000))⟩,
    ⟨2, 0, true, ((mkRat (241963) 500000))⟩,
    ⟨2, 3, true, ((mkRat (29217) 200000))⟩,
    ⟨3, 2, false, ((mkRat (187273) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (187273) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (239703) 250000))⟩,
    ⟨3, 9, true, ((mkRat (239703) 250000))⟩,
    ⟨28, 6, false, ((mkRat (263271) 500000))⟩,
    ⟨7, 7, false, ((mkRat (164133) 250000))⟩,
    ⟨29, 10, false, ((mkRat (89109) 100000))⟩,
    ⟨9, 11, true, ((mkRat (27073) 62500))⟩,
    ⟨10, 0, false, ((mkRat (126593) 200000))⟩,
    ⟨11, 12, false, ((mkRat (307737) 500000))⟩,
    ⟨12, 13, false, ((mkRat (89109) 100000))⟩,
    ⟨30, 10, true, ((mkRat (379623) 500000))⟩,
    ⟨30, 11, true, ((mkRat (445759) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (47951) 125000))⟩,
    ⟨18, 7, true, ((mkRat (565739) 1000000))⟩,
    ⟨31, 6, false, ((mkRat (259413) 500000))⟩,
    ⟨22, 11, false, ((mkRat (120229) 200000))⟩,
    ⟨23, 12, true, ((mkRat (461879) 1000000))⟩,
    ⟨24, 11, false, ((mkRat (5913) 10000))⟩,
    ⟨24, 13, true, ((mkRat (50567) 62500))⟩,
    ⟨25, 1, false, ((mkRat (126593) 200000))⟩],
    [((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (47951) 125000), (mkRat (259413) 500000)), ((mkRat (565739) 1000000), (mkRat (164133) 250000)), ((mkRat (239703) 250000), 1), ((mkRat (239703) 250000), 1), ((mkRat (379623) 500000), (mkRat (89109) 100000)), ((mkRat (445759) 1000000), (mkRat (5913) 10000)), ((mkRat (461879) 1000000), (mkRat (307737) 500000)), ((mkRat (50567) 62500), (mkRat (89109) 100000))]⟩⟩

def mmpm_node_rmmpppmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-234288449251) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-27888190243) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-346905168799) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-65164320691) 250000000000)),
    .box (0, 4, 8) false ((mkRat (-6485114751) 10000000000)),
    .box (0, 4, 9) false ((mkRat (-29500190243) 100000000000)),
    .box (0, 7, 8) false ((mkRat (-17084271969) 125000000000)),
    .box (0, 7, 9) true ((mkRat (-2504280351) 15625000000)),
    .box (0, 8, 9) true ((mkRat (-31294362939) 125000000000)),
    .box (1, 2, 8) true ((mkRat (-343260504641) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-377575997317) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-18897983529) 125000000000)),
    .box (1, 3, 9) true ((mkRat (-95490693817) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-4623525381) 250000000000)),
    .box (1, 7, 8) false ((mkRat (-63295323989) 250000000000)),
    .box (1, 7, 9) true ((mkRat (28523497353) 500000000000)),
    .box (1, 8, 9) true ((mkRat (-152952723857) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-81238055057) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-2961108091) 15625000000)),
    .box (2, 6, 7) false ((mkRat (-116880765377) 500000000000)),
    .box (2, 6, 8) false ((mkRat (-3058014329) 25000000000)),
    .box (2, 7, 9) true ((mkRat (-7895905181) 31250000000)),
    .box (2, 8, 9) true ((mkRat (-109967191901) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-5700380639) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-44329856651) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-4012837767) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-3876952803) 125000000000)),
    .box (6, 7, 8) false ((mkRat (-41101661023) 500000000000)),
    .box (6, 7, 9) true ((mkRat (-1012883359) 125000000000)),
    .box (6, 8, 9) true ((mkRat (-24670776769) 1000000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (58546093369) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (241963) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (11602367813) 62500000000))),
    (.floor (0, 1, 7) false, ((mkRat (57999256989) 125000000000))),
    (.floor (0, 1, 8) false, ((mkRat (91854719949) 250000000000))),
    (.floor (0, 1, 9) false, ((mkRat (111757628477) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (241963) 500000))),
    (.floor (0, 2, 6) true, ((mkRat (136887905657) 500000000000))),
    (.floor (0, 2, 7) true, ((mkRat (57999256989) 125000000000))),
    (.floor (0, 2, 8) true, ((mkRat (107857184917) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (964928823471) 1000000000000))),
    (.floor (0, 3, 6) true, ((mkRat (234288449251) 500000000000))),
    (.floor (0, 3, 7) true, ((mkRat (771539) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (346905168799) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (771539) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (6485114751) 10000000000))),
    (.floor (0, 4, 9) false, ((mkRat (29500190243) 100000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (54016894287) 200000000000))),
    (.floor (1, 2, 4) true, ((mkRat (54016894287) 200000000000))),
    (.floor (1, 2, 6) true, ((mkRat (20025873263) 100000000000))),
    (.floor (1, 2, 7) true, ((mkRat (173450934587) 250000000000))),
    (.floor (1, 2, 8) true, ((mkRat (343260504641) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (21607195791) 50000000000))),
    (.floor (1, 3, 7) true, ((mkRat (47073864869) 62500000000))),
    (.floor (1, 3, 9) true, ((mkRat (95490693817) 250000000000))),
    (.floor (1, 4, 9) false, ((mkRat (3029647891) 25000000000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (21607195791) 50000000000))),
    (.floor (2, 3, 6) true, ((mkRat (2804000121) 12500000000))),
    (.floor (2, 3, 7) true, ((mkRat (56636363373) 200000000000))),
    (.floor (2, 3, 9) true, ((mkRat (59902582851) 200000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (47073864869) 62500000000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (23707450889) 200000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (23707450889) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (126593) 200000))),
    (.cap (0, 2, 7) true .box, ((mkRat (126593) 200000))),
    (.cap (0, 2, 9) true .box, ((mkRat (11280575637) 20000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39146366911) 40000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (15012315633) 25000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (42996597449) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (164723281257) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (42996597449) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (165194259297) 200000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (112058718063) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (579342497593) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (170783) 200000))),
    (.cap (1, 4, 7) false .box, ((mkRat (44670027869) 100000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (467016029251) 1000000000000))),
    (.cap (1, 8, 9) true .box, ((mkRat (193155282459) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (44670027869) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (170783) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (29166833089) 40000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (91901918743) 200000000000))),
    (.cap (4, 6, 9) true .box, ((mkRat (177968706599) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (94654940703) 200000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (2037953539) 12500000000)))], #[⟨.relation (.fan (0, 2, 9) 6), [42, 9, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (18391) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [54, 42, 20], ⟨areaIndex (0, 2, 6), false, ((mkRat (378029) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [42, 24, 33], ⟨areaIndex (1, 2, 9), true, ((mkRat (193129) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 30, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (61437) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [68, 41, 48], ⟨areaIndex (2, 7, 9), false, ((mkRat (96383) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [12, 20, 13, 18, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (27679) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [62, 56, 43, 1, 12], ⟨areaIndex (1, 3, 6), false, ((mkRat (62779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [44, 13, 43, 14, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (405601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [45, 13, 43, 15, 55], ⟨areaIndex (3, 6, 9), true, ((mkRat (110459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [46, 15, 47, 14, 70], ⟨areaIndex (0, 3, 8), true, ((mkRat (296571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [46, 29, 47, 28, 70], ⟨areaIndex (1, 3, 8), true, ((mkRat (229741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [37, 47, 38, 46, 70], ⟨areaIndex (2, 3, 8), true, ((mkRat (117931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [44, 47, 45, 46, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (1991) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [46, 82, 47, 81, 70], ⟨areaIndex (3, 6, 8), true, ((mkRat (20889) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [41, 16, 48, 8, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (304789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [86, 79, 43, 17, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (4267) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [41, 77, 48, 23, 68], ⟨areaIndex (1, 4, 9), true, ((mkRat (129781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [44, 49, 86, 48, 72], ⟨areaIndex (3, 4, 9), true, ((mkRat (20959) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 9⟩), [36, 20, 42, 13, 75], ⟨areaIndex (3, 6, 9), true, ((mkRat (170461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [81, 32, 87, 31, 80], ⟨areaIndex (6, 7, 8), true, ((mkRat (30223) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [44, 21, 48, 14, 59], ⟨areaIndex (3, 7, 9), true, ((mkRat (77151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [42, 6, 76, 20, 54], ⟨areaIndex (1, 6, 9), true, ((mkRat (50271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 6⟩), [41, 20, 42, 88, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (48129) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 6 7 8), [31, 83, 93, 1, 32, 14, 56], ⟨areaIndex (1, 7, 8), true, ((mkRat (143601) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [87, 2, 32, 12, 84, 79, 60], ⟨areaIndex (1, 3, 6), true, ((mkRat (197393) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [22, 20, 36, 6, 98, 74, 58], ⟨areaIndex (1, 2, 6), true, ((mkRat (100783) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [27, 20, 43, 6, 98, 88, 58], ⟨areaIndex (1, 4, 6), true, ((mkRat (73541) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [46, 95, 47, 31, 94, 32, 80], ⟨areaIndex (7, 8, 9), true, ((mkRat (74387) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 2 6 9), [42, 5, 20, 26, 74, 32, 66], ⟨areaIndex (0, 2, 6), true, ((mkRat (281773) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [3, 86, 32, 12, 5, 43, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (52983) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [19, 91, 21, 43, 20, 44, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (21679) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [31, 86, 97, 43, 32, 44, 62], ⟨areaIndex (6, 7, 8), true, ((mkRat (183077) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 7 9), [25, 47, 34, 85, 76, 46, 78], ⟨areaIndex (1, 3, 8), true, ((mkRat (57797) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 2 6 9), [102, 48, 42, 16, 20, 40, 54], ⟨areaIndex (4, 6, 7), true, ((mkRat (37233) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 96, 27, 20, 2, 92, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (104861) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [35, 20, 12, 42, 51, 71, 52], ⟨areaIndex (3, 6, 9), true, ((mkRat (171939) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 3 4 6 7), [43, 101, 107, 47, 81, 49, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (13587) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [42, 102, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (467773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [44, 12, 57], ⟨areaIndex (0, 4, 7), true, ((mkRat (199749) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [44, 12, 59], ⟨areaIndex (0, 3, 7), true, ((mkRat (199749) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [86, 12, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (298237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [91, 12, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (38623) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [109, 13, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (146703) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 104], ⟨areaIndex (0, 7, 9), true, ((mkRat (58879) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [103, 20, 110], ⟨areaIndex (0, 8, 9), true, ((mkRat (466611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [42, 99, 108], ⟨areaIndex (1, 2, 9), true, ((mkRat (399427) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [43, 98, 100], ⟨areaIndex (1, 3, 4), true, ((mkRat (17499) 40000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [31, 32, 105], ⟨areaIndex (1, 7, 8), true, ((mkRat (369077) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [39, 42, 96], ⟨areaIndex (2, 4, 9), true, ((mkRat (141129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [46, 47, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (167387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 3, true⟩, [54, 42, 20, 102, 7, 58], ⟨areaIndex (0, 3, 6), false, ((mkRat (268339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [54, 42, 20, 102, 114, 85, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (130951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 7, true⟩, [54, 42, 20, 102, 112, 40, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (159131) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 9, true⟩, [54, 42, 20, 102, 115, 122], ⟨areaIndex (4, 6, 9), true, ((mkRat (97487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [55, 43, 79, 13, 118, 47, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (128503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, true⟩, [58, 109, 20, 13, 113, 61], ⟨areaIndex (0, 6, 7), false, ((mkRat (53457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [58, 109, 20, 13, 2, 120, 90], ⟨areaIndex (1, 4, 6), true, ((mkRat (76411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [59, 48, 117, 115, 10, 40], ⟨areaIndex (2, 7, 9), true, ((mkRat (308029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [63, 46, 121, 106, 34, 123], ⟨areaIndex (7, 8, 9), true, ((mkRat (154823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 2, 3, false⟩, [64, 48, 34, 90, 22, 35, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (307629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [65, 89, 32, 130, 1, 12, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (236707) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [66, 128, 108, 32, 0, 11, 111], ⟨areaIndex (0, 2, 6), true, ((mkRat (141269) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [68, 48, 131, 122, 0, 2, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (115503) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [68, 48, 131, 122, 7, 55, 57], ⟨areaIndex (0, 3, 9), false, ((mkRat (8227) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [68, 48, 131, 122, 8, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (316809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [68, 48, 131, 122, 10, 59], ⟨areaIndex (0, 7, 9), false, ((mkRat (431497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [68, 48, 131, 122, 67, 69], ⟨areaIndex (3, 7, 9), false, ((mkRat (457383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 2, false⟩, [140, 132, 47, 46, 7, 10, 111], ⟨areaIndex (0, 2, 8), true, ((mkRat (244637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, false⟩, [140, 132, 47, 46, 113, 116], ⟨areaIndex (0, 3, 8), true, ((mkRat (155803) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, false⟩, [140, 132, 47, 46, 124, 129, 20], ⟨areaIndex (0, 6, 8), false, ((mkRat (343) 1000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [140, 132, 47, 46, 137, 139], ⟨areaIndex (0, 8, 9), false, ((mkRat (575877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [140, 132, 47, 46, 22, 25, 119], ⟨areaIndex (1, 2, 8), true, ((mkRat (191269) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [140, 132, 47, 46, 63, 34], ⟨areaIndex (1, 7, 8), false, ((mkRat (487751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [140, 132, 47, 46, 35, 40, 122], ⟨areaIndex (2, 4, 8), true, ((mkRat (428747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [140, 132, 47, 46, 44, 91], ⟨areaIndex (3, 4, 8), true, ((mkRat (43801) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [140, 132, 47, 46, 43, 126, 127], ⟨areaIndex (4, 6, 8), true, ((mkRat (27943) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [140, 132, 47, 46, 69, 73], ⟨areaIndex (4, 7, 8), false, ((mkRat (116449) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 7, 9, true⟩, [140, 132, 47, 46, 140], ⟨areaIndex (7, 8, 9), false, ((mkRat (271383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 8, true⟩, [150, 132, 49, 48, 65, 146], ⟨areaIndex (1, 8, 9), false, ((mkRat (95869) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [150, 132, 49, 48, 44, 148], ⟨areaIndex (3, 4, 9), true, ((mkRat (173543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [42, 135, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (234269) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [109, 134, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (738353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [103, 20, 128], ⟨areaIndex (0, 8, 9), true, ((mkRat (243209) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [149, 130, 32], ⟨areaIndex (1, 4, 8), true, ((mkRat (385537) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [32, 108, 128], ⟨areaIndex (1, 8, 9), true, ((mkRat (81591) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 42, 127], ⟨areaIndex (2, 4, 9), true, ((mkRat (283487) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [46, 47, 132], ⟨areaIndex (3, 7, 9), true, ((mkRat (340823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [113, 2, 112, 1, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (471013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [134, 136, 1, 20, 137], ⟨areaIndex (0, 1, 6), true, ((mkRat (93817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 8, 9⟩), [142, 136, 1, 156, 137], ⟨areaIndex (0, 1, 8), true, ((mkRat (74723) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [7, 117, 154, 113, 137], ⟨areaIndex (0, 2, 7), true, ((mkRat (488317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [12, 20, 134, 138, 137], ⟨areaIndex (0, 4, 6), true, ((mkRat (145691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [62, 124, 43, 1, 12], ⟨areaIndex (1, 3, 6), false, ((mkRat (275581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [148, 113, 46, 12, 69], ⟨areaIndex (0, 3, 8), true, ((mkRat (6301) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [153, 167, 47, 12, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (35107) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [35, 46, 37, 168, 69], ⟨areaIndex (2, 3, 8), true, ((mkRat (123287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [44, 47, 153, 46, 140], ⟨areaIndex (3, 4, 8), true, ((mkRat (88199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [159, 112, 48, 8, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (317959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [170, 171, 49, 12, 60], ⟨areaIndex (3, 4, 9), true, ((mkRat (3531) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [147, 32, 149, 145, 65], ⟨areaIndex (2, 6, 8), true, ((mkRat (199821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 6⟩), [133, 20, 42, 155, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (86233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 6⟩), [159, 20, 42, 171, 54], ⟨areaIndex (4, 6, 9), true, ((mkRat (99169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [48, 158, 49, 34, 151], ⟨areaIndex (1, 4, 9), true, ((mkRat (143711) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 6 8), [173, 136, 32, 154, 145, 20, 144], ⟨areaIndex (1, 2, 6), true, ((mkRat (108799) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 6 8), [149, 136, 32, 171, 157, 20, 144], ⟨areaIndex (1, 4, 6), true, ((mkRat (84827) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [12, 32, 170, 162, 167, 178, 60], ⟨areaIndex (1, 3, 6), true, ((mkRat (53357) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [46, 108, 47, 31, 160, 32, 166], ⟨areaIndex (7, 8, 9), true, ((mkRat (181789) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 2 6 9), [42, 163, 20, 145, 154, 32, 152], ⟨areaIndex (0, 2, 6), true, ((mkRat (29701) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [19, 172, 117, 43, 20, 44, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (55351) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 149, 12, 32, 2, 125, 143], ⟨areaIndex (1, 3, 4), true, ((mkRat (123563) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 149, 12, 32, 2, 125, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (146311) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [7, 149, 35, 184, 8, 125, 55], ⟨areaIndex (2, 6, 8), true, ((mkRat (207241) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 175, 183, 20, 2, 174, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (112393) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 7), [7, 182, 37, 20, 113, 42, 53], ⟨areaIndex (3, 6, 9), true, ((mkRat (87633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [183, 55, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (120589) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [42, 181, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (48301) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [170, 12, 60], ⟨areaIndex (0, 3, 8), true, ((mkRat (63071) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [172, 12, 137], ⟨areaIndex (0, 4, 9), true, ((mkRat (159389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 182], ⟨areaIndex (0, 7, 9), true, ((mkRat (148351) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [184, 20, 128], ⟨areaIndex (0, 8, 9), true, ((mkRat (4113) 8000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [42, 177, 186], ⟨areaIndex (1, 2, 9), true, ((mkRat (422991) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [187, 179, 186], ⟨areaIndex (1, 3, 9), true, ((mkRat (501087) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [39, 42, 175], ⟨areaIndex (2, 4, 9), true, ((mkRat (285169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [69, 170, 46], ⟨areaIndex (4, 7, 8), false, ((mkRat (459773) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [46, 47, 180], ⟨areaIndex (3, 7, 9), true, ((mkRat (367789) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [48, 49, 180], ⟨areaIndex (4, 7, 8), true, ((mkRat (367789) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [188], ⟨areaIndex (0, 2, 4), false, ((mkRat (120589) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 3, true⟩, [54, 42, 20, 181, 7, 137], ⟨areaIndex (0, 3, 6), false, ((mkRat (8376) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [54, 42, 20, 181, 190, 169, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (2104) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 9, true⟩, [54, 42, 20, 181, 191, 196], ⟨areaIndex (4, 6, 9), true, ((mkRat (99581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [55, 43, 165, 134, 193, 47, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (66509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, true⟩, [137, 187, 20, 134, 113, 139], ⟨areaIndex (0, 6, 7), false, ((mkRat (8019) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [59, 48, 192, 191, 164, 40], ⟨areaIndex (2, 7, 9), true, ((mkRat (7817) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 1, 8, true⟩, [64, 48, 34, 176, 65, 146], ⟨areaIndex (1, 8, 9), false, ((mkRat (5967) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [65, 149, 32, 178, 1, 12, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (495139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [65, 149, 32, 178, 22, 35, 169], ⟨areaIndex (2, 3, 6), true, ((mkRat (57177) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 4, 7, false⟩, [65, 149, 32, 178, 64, 197], ⟨areaIndex (4, 6, 7), false, ((mkRat (72861) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 2, false⟩, [207, 204, 186, 32, 0, 141, 189], ⟨areaIndex (0, 2, 6), true, ((mkRat (4654) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 3, 4, true⟩, [207, 204, 186, 32, 62, 170, 172], ⟨areaIndex (3, 4, 6), false, ((mkRat (86421) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [68, 48, 206, 196, 0, 2, 161], ⟨areaIndex (0, 1, 9), true, ((mkRat (46923) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [68, 48, 206, 196, 7, 55, 57], ⟨areaIndex (0, 3, 9), false, ((mkRat (102787) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [68, 48, 206, 196, 8, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (79883) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [68, 48, 206, 196, 164, 59], ⟨areaIndex (0, 7, 9), false, ((mkRat (106479) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [68, 48, 206, 196, 67, 69], ⟨areaIndex (3, 7, 9), false, ((mkRat (454897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [69, 199, 46, 170, 12, 113], ⟨areaIndex (0, 3, 8), true, ((mkRat (158179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [69, 199, 46, 170, 55, 59], ⟨areaIndex (0, 4, 8), false, ((mkRat (825117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, true⟩, [69, 48, 198, 172, 51, 200, 53], ⟨areaIndex (0, 2, 9), false, ((mkRat (138053) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [69, 48, 198, 172, 55, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (114071) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 6, true⟩, [69, 48, 198, 172, 212, 210], ⟨areaIndex (4, 6, 9), false, ((mkRat (156133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, false⟩, [217, 180, 47, 46, 201, 205, 20], ⟨areaIndex (0, 6, 8), false, ((mkRat (338849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [217, 180, 47, 46, 214, 216], ⟨areaIndex (0, 8, 9), false, ((mkRat (143287) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [217, 180, 47, 46, 22, 25, 194], ⟨areaIndex (1, 2, 8), true, ((mkRat (38797) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [217, 180, 47, 46, 28, 195], ⟨areaIndex (1, 3, 8), true, ((mkRat (10257) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [217, 180, 47, 46, 63, 34], ⟨areaIndex (1, 7, 8), false, ((mkRat (1943) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [217, 180, 47, 46, 44, 172], ⟨areaIndex (3, 4, 8), true, ((mkRat (22247) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [217, 180, 47, 46, 43, 126, 203], ⟨areaIndex (4, 6, 8), true, ((mkRat (70199) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 8, true⟩, [197, 180, 49, 48, 65, 227], ⟨areaIndex (1, 8, 9), false, ((mkRat (380089) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [42, 211, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (30241) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [220, 42, 20], ⟨areaIndex (0, 2, 6), false, ((mkRat (91553) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [187, 208, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (152681) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [184, 20, 204], ⟨areaIndex (0, 8, 9), true, ((mkRat (6483) 12500))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [229, 178, 32], ⟨areaIndex (1, 4, 8), true, ((mkRat (100763) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 42, 203], ⟨areaIndex (2, 4, 9), true, ((mkRat (285581) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [69, 228, 46], ⟨areaIndex (4, 7, 8), false, ((mkRat (91639) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 8, 9⟩), [218, 213, 1, 234, 214], ⟨areaIndex (0, 1, 8), true, ((mkRat (98871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [231, 12, 51, 221, 214], ⟨areaIndex (0, 2, 4), true, ((mkRat (62751) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [7, 192, 231, 113, 214], ⟨areaIndex (0, 2, 7), true, ((mkRat (251851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [12, 20, 208, 215, 214], ⟨areaIndex (0, 4, 6), true, ((mkRat (60307) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [62, 201, 43, 1, 12], ⟨areaIndex (1, 3, 6), false, ((mkRat (68803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [46, 233, 47, 113, 217], ⟨areaIndex (0, 3, 8), true, ((mkRat (15971) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [35, 46, 37, 228, 69], ⟨areaIndex (2, 3, 8), true, ((mkRat (24847) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [236, 112, 48, 239, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (321887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [228, 245, 49, 12, 219], ⟨areaIndex (3, 4, 9), true, ((mkRat (44547) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 9⟩), [209, 20, 42, 208, 232], ⟨areaIndex (3, 6, 9), true, ((mkRat (183821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 9⟩), [37, 34, 198, 25, 63], ⟨areaIndex (2, 7, 9), true, ((mkRat (82417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 6⟩), [236, 20, 42, 245, 220], ⟨areaIndex (4, 6, 9), true, ((mkRat (20461) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 6 8), [185, 213, 32, 231, 225, 20, 224], ⟨areaIndex (1, 2, 6), true, ((mkRat (28287) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [202, 213, 32, 233, 226, 20, 224], ⟨areaIndex (1, 3, 6), true, ((mkRat (1103) 5000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 6 8), [229, 213, 32, 245, 235, 20, 224], ⟨areaIndex (1, 4, 6), true, ((mkRat (175101) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [46, 186, 47, 31, 198, 32, 242], ⟨areaIndex (7, 8, 9), true, ((mkRat (19369) 100000))⟩⟩,
    ⟨.relation (.six 1 8 0 2 6 9), [42, 238, 20, 225, 231, 32, 230], ⟨areaIndex (0, 2, 6), true, ((mkRat (77521) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [19, 246, 192, 43, 20, 44, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (111077) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 229, 12, 32, 2, 202, 223], ⟨areaIndex (1, 3, 4), true, ((mkRat (502299) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 229, 12, 32, 2, 202, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (293787) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 249, 256, 20, 2, 247, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (28947) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [35, 20, 12, 42, 51, 222, 200], ⟨areaIndex (3, 6, 9), true, ((mkRat (184793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [256, 55, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (297449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [7, 200, 12], ⟨areaIndex (2, 3, 4), true, ((mkRat (454983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [42, 254, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (124021) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [259, 208, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (193233) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 255], ⟨areaIndex (0, 7, 9), true, ((mkRat (297077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [257, 20, 204], ⟨areaIndex (0, 8, 9), true, ((mkRat (103961) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [42, 250, 258], ⟨areaIndex (1, 2, 9), true, ((mkRat (108771) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [259, 251, 258], ⟨areaIndex (1, 3, 9), true, ((mkRat (521181) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [261, 68, 44], ⟨areaIndex (2, 3, 7), true, ((mkRat (73767) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [39, 42, 249], ⟨areaIndex (2, 4, 9), true, ((mkRat (57661) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [46, 47, 253], ⟨areaIndex (3, 7, 9), true, ((mkRat (37969) 100000))⟩⟩,
    ⟨.relation (.contact 0), [239], ⟨areaIndex (0, 1, 3), true, ((mkRat (62751) 125000))⟩⟩,
    ⟨.relation (.contact 0), [260], ⟨areaIndex (0, 2, 4), false, ((mkRat (297449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 3, true⟩, [220, 42, 20, 254, 7, 214], ⟨areaIndex (0, 3, 6), false, ((mkRat (264831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [220, 42, 20, 254, 243, 244, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (17049) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 7, true⟩, [220, 42, 20, 254, 112, 40, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (161541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 9, true⟩, [220, 42, 20, 254, 245, 269], ⟨areaIndex (4, 6, 9), true, ((mkRat (25691) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [55, 43, 241, 208, 265, 47, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (66779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, true⟩, [214, 259, 20, 208, 113, 216], ⟨areaIndex (0, 6, 7), false, ((mkRat (95833) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [65, 229, 32, 252, 271, 12, 243], ⟨areaIndex (0, 3, 6), true, ((mkRat (100571) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 4, 7, false⟩, [65, 229, 32, 252, 64, 237], ⟨areaIndex (4, 6, 7), false, ((mkRat (45437) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 3, 4, true⟩, [230, 277, 258, 32, 62, 228, 246], ⟨areaIndex (3, 4, 6), false, ((mkRat (81643) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [68, 48, 248, 269, 7, 55, 57], ⟨areaIndex (0, 3, 9), false, ((mkRat (41093) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [68, 48, 248, 269, 239, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (81109) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [68, 48, 248, 269, 240, 59], ⟨areaIndex (0, 7, 9), false, ((mkRat (210541) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [68, 48, 248, 269, 67, 69], ⟨areaIndex (3, 7, 9), false, ((mkRat (452219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, true⟩, [69, 48, 270, 246, 51, 272, 53], ⟨areaIndex (0, 2, 9), false, ((mkRat (136883) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [69, 48, 270, 246, 55, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (110011) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [69, 48, 270, 246, 62, 63], ⟨areaIndex (1, 3, 9), false, ((mkRat (602031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 4, false⟩, [69, 48, 270, 246, 69], ⟨areaIndex (3, 4, 9), false, ((mkRat (256481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 6, true⟩, [69, 48, 270, 246, 281, 280], ⟨areaIndex (4, 6, 9), false, ((mkRat (37171) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, false⟩, [285, 253, 47, 46, 113, 263], ⟨areaIndex (0, 3, 8), true, ((mkRat (323271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, false⟩, [285, 253, 47, 46, 273, 278, 20], ⟨areaIndex (0, 6, 8), false, ((mkRat (332101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [285, 253, 47, 46, 282, 284], ⟨areaIndex (0, 8, 9), false, ((mkRat (285211) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [285, 253, 47, 46, 22, 25, 266], ⟨areaIndex (1, 2, 8), true, ((mkRat (97789) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [285, 253, 47, 46, 63, 34], ⟨areaIndex (1, 7, 8), false, ((mkRat (48357) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [285, 253, 47, 46, 44, 246], ⟨areaIndex (3, 4, 8), true, ((mkRat (179367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [285, 253, 47, 46, 43, 275, 276], ⟨areaIndex (4, 6, 8), true, ((mkRat (35581) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 9, false⟩, [285, 253, 47, 46, 289, 48], ⟨areaIndex (4, 8, 9), false, ((mkRat (16483) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 8, true⟩, [237, 253, 49, 48, 65, 295], ⟨areaIndex (1, 8, 9), false, ((mkRat (189211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [259, 279, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (97581) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [257, 20, 277], ⟨areaIndex (0, 8, 9), true, ((mkRat (104069) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 42, 276], ⟨areaIndex (2, 4, 9), true, ((mkRat (72191) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [69, 296, 46], ⟨areaIndex (4, 7, 8), false, ((mkRat (114201) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [113, 2, 112, 271, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (19431) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [300, 2, 283, 271, 55], ⟨areaIndex (0, 1, 9), true, ((mkRat (60151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 8, 9⟩), [291, 305, 271, 301, 282], ⟨areaIndex (0, 1, 8), true, ((mkRat (103119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [262, 12, 51, 287, 282], ⟨areaIndex (0, 2, 4), true, ((mkRat (259487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 9⟩), [7, 264, 262, 113, 282], ⟨areaIndex (0, 2, 7), true, ((mkRat (515899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [273, 284, 113, 20, 300], ⟨areaIndex (0, 6, 7), false, ((mkRat (38103) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [261, 271, 256, 7, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (140559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [62, 273, 43, 271, 12], ⟨areaIndex (1, 3, 6), false, ((mkRat (134813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [44, 271, 256, 113, 55], ⟨areaIndex (1, 3, 7), true, ((mkRat (766077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [261, 300, 289, 51, 55], ⟨areaIndex (2, 3, 9), true, ((mkRat (331861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [44, 279, 43, 113, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (216259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [46, 300, 47, 113, 285], ⟨areaIndex (0, 3, 8), true, ((mkRat (324857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [46, 267, 47, 312, 285], ⟨areaIndex (1, 3, 8), true, ((mkRat (264727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [261, 46, 268, 296, 69], ⟨areaIndex (2, 3, 8), true, ((mkRat (32653) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [302, 112, 48, 307, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (326713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [270, 304, 34, 113, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (37877) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 7⟩), [313, 319, 270, 262, 282], ⟨areaIndex (2, 7, 9), true, ((mkRat (17577) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [313, 301, 47, 262, 282], ⟨areaIndex (2, 8, 9), true, ((mkRat (266247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 6⟩), [302, 20, 42, 318, 286], ⟨areaIndex (4, 6, 9), true, ((mkRat (5227) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 6, 8⟩), [321, 20, 42, 301, 286], ⟨areaIndex (6, 8, 9), true, ((mkRat (26721) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [47, 318, 49, 300, 293], ⟨areaIndex (3, 4, 9), true, ((mkRat (180541) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [252, 315, 297, 271, 32, 12, 273], ⟨areaIndex (1, 4, 8), true, ((mkRat (411713) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [274, 305, 32, 300, 316, 20, 293], ⟨areaIndex (1, 3, 6), true, ((mkRat (45593) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 4 6 8), [297, 305, 32, 318, 325, 20, 293], ⟨areaIndex (1, 4, 6), true, ((mkRat (180423) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [46, 258, 47, 31, 270, 32, 311], ⟨areaIndex (7, 8, 9), true, ((mkRat (202979) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 2 6 9), [42, 306, 20, 294, 262, 32, 299], ⟨areaIndex (0, 2, 6), true, ((mkRat (159707) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [271, 275, 2, 314, 62, 309, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (94047) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [271, 297, 12, 32, 2, 274, 292], ⟨areaIndex (1, 3, 4), true, ((mkRat (523547) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [271, 297, 12, 32, 2, 274, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (300117) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [261, 20, 12, 42, 51, 290, 272], ⟨areaIndex (3, 6, 9), true, ((mkRat (192347) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [62, 284, 271, 48, 2, 270, 12], ⟨areaIndex (1, 7, 9), false, ((mkRat (1049) 6250))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [261, 301, 307, 47, 51, 298, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (34407) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [331, 55, 50], ⟨areaIndex (0, 1, 3), false, ((mkRat (11473) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [7, 272, 12], ⟨areaIndex (2, 3, 4), true, ((mkRat (46303) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [42, 329, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (252707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [333, 279, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (394101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [332, 20, 323], ⟨areaIndex (0, 8, 9), true, ((mkRat (263361) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [44, 331, 63], ⟨areaIndex (1, 4, 7), true, ((mkRat (22727) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [337, 68, 44], ⟨areaIndex (2, 3, 7), true, ((mkRat (60623) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [39, 42, 322], ⟨areaIndex (2, 4, 9), true, ((mkRat (14527) 50000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [46, 47, 328], ⟨areaIndex (3, 7, 9), true, ((mkRat (388979) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [307], ⟨areaIndex (0, 1, 3), true, ((mkRat (259487) 500000))⟩⟩,
    ⟨.relation (.contact 0), [336], ⟨areaIndex (0, 2, 4), false, ((mkRat (11473) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 3, true⟩, [286, 42, 20, 329, 7, 282], ⟨areaIndex (0, 3, 6), false, ((mkRat (526873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 3, true⟩, [286, 42, 20, 329, 345, 310, 288], ⟨areaIndex (1, 3, 6), false, ((mkRat (13081) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [286, 42, 20, 329, 315, 317, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (13877) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 9, true⟩, [286, 42, 20, 329, 318, 343], ⟨areaIndex (4, 6, 9), true, ((mkRat (52421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 8, 9, false⟩, [286, 42, 20, 329, 340, 335], ⟨areaIndex (6, 8, 9), true, ((mkRat (68109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 2, false⟩, [282, 333, 20, 279, 7, 338], ⟨areaIndex (0, 2, 6), true, ((mkRat (319761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, true⟩, [282, 333, 20, 279, 113, 284], ⟨areaIndex (0, 6, 7), false, ((mkRat (23059) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 4, 7, true⟩, [282, 333, 20, 279, 112, 44, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (163119) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [65, 297, 32, 327, 345, 12, 315], ⟨areaIndex (0, 3, 6), true, ((mkRat (127869) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [68, 48, 320, 343, 7, 55, 57], ⟨areaIndex (0, 3, 9), false, ((mkRat (821549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [68, 48, 320, 343, 307, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (2627) 8000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [68, 48, 320, 343, 308, 59], ⟨areaIndex (0, 7, 9), false, ((mkRat (417503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [68, 48, 320, 343, 67, 69], ⟨areaIndex (3, 7, 9), false, ((mkRat (450311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, true⟩, [69, 48, 344, 324, 51, 346, 53], ⟨areaIndex (0, 2, 9), false, ((mkRat (16741) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [69, 48, 344, 324, 55, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (213597) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [69, 48, 344, 324, 62, 63], ⟨areaIndex (1, 3, 9), false, ((mkRat (299267) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, false⟩, [359, 328, 47, 46, 113, 339], ⟨areaIndex (0, 3, 8), true, ((mkRat (163897) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, false⟩, [359, 328, 47, 46, 347, 353, 20], ⟨areaIndex (0, 6, 8), false, ((mkRat (328141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 9, false⟩, [359, 328, 47, 46, 356, 358], ⟨areaIndex (0, 8, 9), false, ((mkRat (113687) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [359, 328, 47, 46, 63, 34], ⟨areaIndex (1, 7, 8), false, ((mkRat (482001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [359, 328, 47, 46, 43, 354, 350], ⟨areaIndex (4, 6, 8), true, ((mkRat (71807) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 8, true⟩, [303, 328, 49, 48, 65, 366], ⟨areaIndex (1, 8, 9), false, ((mkRat (377213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [42, 352, 20], ⟨areaIndex (0, 2, 9), true, ((mkRat (505761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [360, 42, 20], ⟨areaIndex (0, 2, 6), false, ((mkRat (21857) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 43, 355], ⟨areaIndex (0, 4, 6), false, ((mkRat (46773) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [333, 355, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (796823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [356, 355, 20], ⟨areaIndex (3, 6, 9), false, ((mkRat (217073) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [332, 20, 351], ⟨areaIndex (0, 8, 9), true, ((mkRat (105867) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 42, 350], ⟨areaIndex (2, 4, 9), true, ((mkRat (145421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [113, 2, 112, 345, 55], ⟨areaIndex (0, 1, 7), true, ((mkRat (499627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [372, 2, 357, 345, 55], ⟨areaIndex (0, 1, 9), true, ((mkRat (124927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 8, 9⟩), [363, 377, 345, 374, 356], ⟨areaIndex (0, 1, 8), true, ((mkRat (54259) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [369, 12, 51, 361, 356], ⟨areaIndex (0, 2, 4), true, ((mkRat (53239) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [12, 20, 355, 357, 356], ⟨areaIndex (0, 4, 6), true, ((mkRat (78417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [347, 358, 113, 20, 372], ⟨areaIndex (0, 6, 7), false, ((mkRat (182807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [337, 345, 331, 7, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (73823) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [44, 345, 331, 113, 55], ⟨areaIndex (1, 3, 7), true, ((mkRat (159091) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [349, 345, 326, 363, 347], ⟨areaIndex (1, 3, 8), true, ((mkRat (278517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 6⟩), [337, 355, 43, 7, 55], ⟨areaIndex (2, 3, 6), true, ((mkRat (25083) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [44, 355, 43, 113, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (438631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [324, 363, 47, 12, 356], ⟨areaIndex (3, 4, 8), true, ((mkRat (36253) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [46, 372, 47, 113, 359], ⟨areaIndex (0, 3, 8), true, ((mkRat (164787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [337, 46, 342, 387, 69], ⟨areaIndex (2, 3, 8), true, ((mkRat (134407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [337, 2, 331, 379, 55], ⟨areaIndex (1, 2, 4), true, ((mkRat (32881) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [375, 341, 48, 390, 68], ⟨areaIndex (1, 4, 9), true, ((mkRat (159663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 9⟩), [385, 20, 42, 355, 370], ⟨areaIndex (3, 6, 9), true, ((mkRat (101361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 9⟩), [39, 20, 42, 380, 370], ⟨areaIndex (4, 6, 9), true, ((mkRat (54073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 9⟩), [373, 371, 43, 20, 355], ⟨areaIndex (4, 6, 9), false, ((mkRat (17737) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [386, 32, 349, 330, 348], ⟨areaIndex (6, 7, 8), true, ((mkRat (12863) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 6⟩), [354, 376, 64, 381, 59], ⟨areaIndex (1, 6, 7), true, ((mkRat (18917) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [47, 20, 392, 374, 356], ⟨areaIndex (6, 8, 9), true, ((mkRat (17643) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 6 7 8), [396, 388, 395, 345, 32, 113, 347], ⟨areaIndex (1, 7, 8), true, ((mkRat (402921) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 8), [382, 374, 389, 377, 384, 369, 356], ⟨areaIndex (1, 2, 8), true, ((mkRat (402597) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [349, 377, 32, 372, 384, 20, 365], ⟨areaIndex (1, 3, 6), true, ((mkRat (236929) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 6 9), [392, 376, 20, 383, 347, 334, 356], ⟨areaIndex (1, 6, 7), true, ((mkRat (105693) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 2 6 9), [42, 378, 20, 399, 369, 32, 368], ⟨areaIndex (0, 2, 6), true, ((mkRat (330969) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [401, 47, 398, 392, 32, 344, 362], ⟨areaIndex (6, 7, 8), true, ((mkRat (21333) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 6 9), [355, 48, 392, 112, 20, 44, 356], ⟨areaIndex (4, 6, 7), true, ((mkRat (333617) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [345, 404, 2, 386, 62, 381, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (55189) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [345, 367, 12, 32, 2, 349, 364], ⟨areaIndex (1, 3, 4), true, ((mkRat (269969) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [345, 367, 12, 32, 2, 349, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (152911) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [345, 393, 406, 20, 2, 392, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (63961) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [337, 20, 12, 42, 51, 394, 373], ⟨areaIndex (0, 2, 4), true, ((mkRat (534291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [392, 355, 20], ⟨areaIndex (0, 3, 9), true, ((mkRat (403599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [47, 410, 365], ⟨areaIndex (0, 3, 8), true, ((mkRat (331763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [407, 20, 397], ⟨areaIndex (0, 8, 9), true, ((mkRat (269983) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [392, 400, 408], ⟨areaIndex (1, 3, 9), true, ((mkRat (567573) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [344, 63, 413], ⟨areaIndex (1, 7, 9), true, ((mkRat (102637) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [47, 413, 368], ⟨areaIndex (1, 3, 8), true, ((mkRat (1771) 6250))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [405, 32, 403], ⟨areaIndex (1, 7, 8), true, ((mkRat (104177) 250000))⟩⟩,
    ⟨.relation (.contact 0), [409], ⟨areaIndex (0, 1, 3), true, ((mkRat (534291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 3, true⟩, [360, 42, 20, 402, 7, 356], ⟨areaIndex (0, 3, 6), false, ((mkRat (260081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 8, 9, false⟩, [356, 392, 20, 355, 412, 47], ⟨areaIndex (6, 8, 9), true, ((mkRat (143767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 7, false⟩, [63, 46, 416, 415, 63], ⟨areaIndex (1, 7, 8), false, ((mkRat (95511) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 1, 8, true⟩, [64, 48, 414, 391, 65, 420], ⟨areaIndex (1, 8, 9), false, ((mkRat (37571) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 3, false⟩, [421, 419, 408, 32, 417, 411, 410], ⟨areaIndex (0, 3, 6), true, ((mkRat (263473) 500000))⟩⟩]⟩, .interval 422 418⟩

def mmpm_node_rmmpppmmmStage0Input : Box := [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]

def mmpm_node_rmmpppmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmpppmmmStage0SignData1 : List SignStep := (mmpm_node_rmmpppmmmStage0.signs.drop 0).take 8
def mmpm_node_rmmpppmmmStage0Facts1 : List SFact := mmpm_node_rmmpppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmStage0Facts0
theorem mmpm_node_rmmpppmmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts0 mmpm_node_rmmpppmmmStage0SignData1 = some mmpm_node_rmmpppmmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0SignData2 : List SignStep := (mmpm_node_rmmpppmmmStage0.signs.drop 8).take 8
def mmpm_node_rmmpppmmmStage0Facts2 : List SFact := mmpm_node_rmmpppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmStage0Facts1
theorem mmpm_node_rmmpppmmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts1 mmpm_node_rmmpppmmmStage0SignData2 = some mmpm_node_rmmpppmmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0SignData3 : List SignStep := (mmpm_node_rmmpppmmmStage0.signs.drop 16).take 8
def mmpm_node_rmmpppmmmStage0Facts3 : List SFact := mmpm_node_rmmpppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmStage0Facts2
theorem mmpm_node_rmmpppmmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts2 mmpm_node_rmmpppmmmStage0SignData3 = some mmpm_node_rmmpppmmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0SignData4 : List SignStep := (mmpm_node_rmmpppmmmStage0.signs.drop 24).take 6
def mmpm_node_rmmpppmmmStage0Facts4 : List SFact := mmpm_node_rmmpppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmStage0Facts3
theorem mmpm_node_rmmpppmmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts3 mmpm_node_rmmpppmmmStage0SignData4 = some mmpm_node_rmmpppmmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts0 mmpm_node_rmmpppmmmStage0.signs = some mmpm_node_rmmpppmmmStage0Facts4 := by
  let chunks := mmpm_node_rmmpppmmmStage0SignData1 ++ (mmpm_node_rmmpppmmmStage0SignData2 ++ (mmpm_node_rmmpppmmmStage0SignData3 ++ (mmpm_node_rmmpppmmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmpppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts0 steps = some mmpm_node_rmmpppmmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppmmmStage0Signs1_checked (replaySigns_compose mmpm_node_rmmpppmmmStage0Signs2_checked (replaySigns_compose mmpm_node_rmmpppmmmStage0Signs3_checked (mmpm_node_rmmpppmmmStage0Signs4_checked))))

theorem mmpm_node_rmmpppmmmStage0Seeds0_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds1_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds2_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds3_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds4_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds5_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds6_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds7_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds8_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.area.seeds (64,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Seeds_checked : mmpm_node_rmmpppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmmmStage0Seeds0_checked, mmpm_node_rmmpppmmmStage0Seeds1_checked, mmpm_node_rmmpppmmmStage0Seeds2_checked, mmpm_node_rmmpppmmmStage0Seeds3_checked, mmpm_node_rmmpppmmmStage0Seeds4_checked, mmpm_node_rmmpppmmmStage0Seeds5_checked, mmpm_node_rmmpppmmmStage0Seeds6_checked, mmpm_node_rmmpppmmmStage0Seeds7_checked, mmpm_node_rmmpppmmmStage0Seeds8_checked]

def mmpm_node_rmmpppmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (176960724889) 1000000000000))⟩,
    ⟨13, true, ((mkRat (420667) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (7470625253) 20000000000))⟩,
    ⟨18, true, ((mkRat (51219151919) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (420667) 1000000))⟩,
    ⟨26, true, ((mkRat (130835429673) 1000000000000))⟩,
    ⟨27, true, ((mkRat (7470625253) 20000000000))⟩,
    ⟨28, true, ((mkRat (158469044903) 1000000000000))⟩,
    ⟨34, true, ((mkRat (951124960071) 1000000000000))⟩,
    ⟨37, true, ((mkRat (666873) 1000000))⟩,
    ⟨39, true, ((mkRat (244068333151) 500000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨127, true, ((mkRat (570101800411) 1000000000000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (37714188661) 200000000000))⟩,
    ⟨27, false, ((mkRat (170593) 200000))⟩,
    ⟨29, false, ((mkRat (152787014439) 200000000000))⟩,
    ⟨34, false, ((mkRat (988113113271) 1000000000000))⟩,
    ⟨37, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨39, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨47, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨48, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨134, false, ((mkRat (16205735907) 25000000000))⟩,
    ⟨137, false, ((mkRat (890973) 1000000))⟩,
    ⟨147, false, ((mkRat (528386536359) 1000000000000))⟩,
    ⟨148, false, ((mkRat (21143282489) 40000000000))⟩,
    ⟨189, false, ((mkRat (5681062081) 12500000000))⟩,
    ⟨234, false, ((mkRat (16205735907) 25000000000))⟩,
    ⟨237, false, ((mkRat (528386536359) 1000000000000))⟩,
    ⟨247, false, ((mkRat (890973) 1000000))⟩,
    ⟨347, false, ((mkRat (793832886729) 1000000000000))⟩,
    ⟨379, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨478, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨29, true, ((mkRat (63367) 200000))⟩,
    ⟨279, false, ((mkRat (518973) 1000000))⟩,
    ⟨38, true, ((mkRat (7737) 40000))⟩,
    ⟨138, true, ((mkRat (2546) 15625))⟩,
    ⟨348, true, ((mkRat (32949) 250000))⟩,
    ⟨124, true, ((mkRat (100703) 500000))⟩,
    ⟨134, true, ((mkRat (365267) 1000000))⟩,
    ⟨46, true, ((mkRat (204167) 1000000))⟩,
    ⟨49, true, ((mkRat (261229) 1000000))⟩,
    ⟨349, true, ((mkRat (71899) 500000))⟩,
    ⟨149, true, ((mkRat (108389) 1000000))⟩,
    ⟨279, true, ((mkRat (126421) 500000))⟩,
    ⟨19, true, ((mkRat (16183) 100000))⟩,
    ⟨128, true, ((mkRat (92231) 500000))⟩,
    ⟨36, true, ((mkRat (68847) 250000))⟩,
    ⟨136, true, ((mkRat (152561) 1000000))⟩,
    ⟨236, true, ((mkRat (8491) 62500))⟩,
    ⟨146, true, ((mkRat (13) 125))⟩,
    ⟨136, true, ((mkRat (155709) 1000000))⟩,
    ⟨26, true, ((mkRat (154983) 1000000))⟩,
    ⟨679, true, ((mkRat (105111) 1000000))⟩,
    ⟨678, true, ((mkRat (79251) 500000))⟩,
    ⟨138, true, ((mkRat (21103) 125000))⟩,
    ⟨68, true, ((mkRat (4203) 20000))⟩,
    ⟨13, false, ((mkRat (405709) 500000))⟩,
    ⟨29, true, ((mkRat (340983) 1000000))⟩,
    ⟨47, true, ((mkRat (148387) 200000))⟩,
    ⟨37, true, ((mkRat (148387) 200000))⟩,
    ⟨38, true, ((mkRat (228369) 1000000))⟩,
    ⟨79, false, ((mkRat (548961) 1000000))⟩,
    ⟨79, true, ((mkRat (291111) 1000000))⟩,
    ⟨89, true, ((mkRat (7923) 20000))⟩,
    ⟨147, true, ((mkRat (294389) 1000000))⟩,
    ⟨178, true, ((mkRat (172251) 500000))⟩,
    ⟨234, true, ((mkRat (5029) 15625))⟩,
    ⟨367, true, ((mkRat (172251) 500000))⟩,
    ⟨467, true, ((mkRat (291111) 1000000))⟩,
    ⟨24, false, ((mkRat (405709) 500000))⟩,
    ⟨368, true, ((mkRat (109479) 1000000))⟩,
    ⟨689, true, ((mkRat (30383) 250000))⟩,
    ⟨279, true, ((mkRat (65537) 250000))⟩,
    ⟨379, true, ((mkRat (150041) 500000))⟩,
    ⟨236, true, ((mkRat (149279) 1000000))⟩,
    ⟨146, true, ((mkRat (32431) 250000))⟩,
    ⟨138, false, ((mkRat (453471) 1000000))⟩,
    ⟨789, true, ((mkRat (15717) 125000))⟩,
    ⟨26, true, ((mkRat (103927) 500000))⟩,
    ⟨36, true, ((mkRat (77873) 200000))⟩,
    ⟨16, true, ((mkRat (30411) 200000))⟩,
    ⟨19, true, ((mkRat (189609) 1000000))⟩,
    ⟨29, false, ((mkRat (751709) 1000000))⟩,
    ⟨39, false, ((mkRat (424337) 500000))⟩,
    ⟨49, true, ((mkRat (276239) 1000000))⟩,
    ⟨79, false, ((mkRat (4871) 10000))⟩,
    ⟨149, true, ((mkRat (14151) 125000))⟩,
    ⟨379, false, ((mkRat (103509) 200000))⟩,
    ⟨28, true, ((mkRat (187971) 1000000))⟩,
    ⟨89, false, ((mkRat (789) 1250))⟩,
    ⟨178, false, ((mkRat (69257) 125000))⟩,
    ⟨248, true, ((mkRat (22749) 62500))⟩,
    ⟨348, true, ((mkRat (150547) 1000000))⟩,
    ⟨468, true, ((mkRat (128599) 1000000))⟩,
    ⟨369, true, ((mkRat (137877) 1000000))⟩,
    ⟨29, true, ((mkRat (196927) 500000))⟩,
    ⟨139, true, ((mkRat (193293) 500000))⟩,
    ⟨147, true, ((mkRat (37401) 125000))⟩,
    ⟨148, true, ((mkRat (351323) 1000000))⟩,
    ⟨189, true, ((mkRat (76883) 250000))⟩,
    ⟨234, true, ((mkRat (335279) 1000000))⟩,
    ⟨27, true, ((mkRat (96423) 250000))⟩,
    ⟨46, true, ((mkRat (230963) 1000000))⟩,
    ⟨38, true, ((mkRat (63033) 250000))⟩,
    ⟨138, true, ((mkRat (7767) 40000))⟩,
    ⟨124, true, ((mkRat (53139) 250000))⟩,
    ⟨134, true, ((mkRat (40741) 100000))⟩,
    ⟨349, true, ((mkRat (6087) 40000))⟩,
    ⟨149, true, ((mkRat (2897) 25000))⟩,
    ⟨789, true, ((mkRat (66861) 500000))⟩,
    ⟨139, true, ((mkRat (16607) 40000))⟩,
    ⟨236, true, ((mkRat (150633) 1000000))⟩,
    ⟨146, true, ((mkRat (65547) 500000))⟩,
    ⟨679, true, ((mkRat (107039) 1000000))⟩,
    ⟨678, true, ((mkRat (17059) 100000))⟩,
    ⟨68, true, ((mkRat (7363) 31250))⟩,
    ⟨13, false, ((mkRat (30771) 40000))⟩,
    ⟨79, true, ((mkRat (293039) 1000000))⟩,
    ⟨89, true, ((mkRat (112537) 250000))⟩,
    ⟨148, true, ((mkRat (352693) 1000000))⟩,
    ⟨147, true, ((mkRat (7547) 25000))⟩,
    ⟨178, true, ((mkRat (35659) 100000))⟩,
    ⟨234, true, ((mkRat (336633) 1000000))⟩,
    ⟨379, true, ((mkRat (159861) 500000))⟩,
    ⟨467, true, ((mkRat (293039) 1000000))⟩,
    ⟨24, false, ((mkRat (30771) 40000))⟩,
    ⟨368, true, ((mkRat (112687) 1000000))⟩,
    ⟨689, true, ((mkRat (63307) 500000))⟩,
    ⟨29, false, ((mkRat (11531) 15625))⟩,
    ⟨279, true, ((mkRat (264881) 1000000))⟩,
    ⟨236, true, ((mkRat (80087) 500000))⟩,
    ⟨146, true, ((mkRat (139803) 1000000))⟩,
    ⟨138, false, ((mkRat (441383) 1000000))⟩,
    ⟨789, true, ((mkRat (34417) 250000))⟩,
    ⟨189, false, ((mkRat (90411) 200000))⟩,
    ⟨36, true, ((mkRat (416117) 1000000))⟩,
    ⟨26, true, ((mkRat (111923) 500000))⟩,
    ⟨79, false, ((mkRat (485831) 1000000))⟩,
    ⟨149, true, ((mkRat (116717) 1000000))⟩,
    ⟨28, true, ((mkRat (24957) 125000))⟩,
    ⟨89, false, ((mkRat (157743) 250000))⟩,
    ⟨138, true, ((mkRat (12457) 62500))⟩,
    ⟨248, true, ((mkRat (368903) 1000000))⟩,
    ⟨348, true, ((mkRat (152053) 1000000))⟩,
    ⟨468, true, ((mkRat (25789) 200000))⟩,
    ⟨29, true, ((mkRat (204923) 500000))⟩,
    ⟨147, true, ((mkRat (302717) 1000000))⟩,
    ⟨148, true, ((mkRat (90437) 250000))⟩,
    ⟨189, true, ((mkRat (156307) 500000))⟩,
    ⟨234, true, ((mkRat (173087) 500000))⟩,
    ⟨27, true, ((mkRat (390411) 1000000))⟩,
    ⟨46, true, ((mkRat (23967) 100000))⟩,
    ⟨38, true, ((mkRat (253539) 1000000))⟩,
    ⟨124, true, ((mkRat (218223) 1000000))⟩,
    ⟨134, true, ((mkRat (419177) 1000000))⟩,
    ⟨349, true, ((mkRat (76331) 500000))⟩,
    ⟨149, true, ((mkRat (117571) 1000000))⟩,
    ⟨789, true, ((mkRat (70501) 500000))⟩,
    ⟨139, true, ((mkRat (105623) 250000))⟩,
    ⟨679, true, ((mkRat (107267) 1000000))⟩,
    ⟨678, true, ((mkRat (8627) 50000))⟩,
    ⟨68, true, ((mkRat (236301) 1000000))⟩,
    ⟨13, false, ((mkRat (189377) 250000))⟩,
    ⟨79, true, ((mkRat (293267) 1000000))⟩,
    ⟨89, true, ((mkRat (91183) 200000))⟩,
    ⟨147, true, ((mkRat (303571) 1000000))⟩,
    ⟨178, true, ((mkRat (17927) 50000))⟩,
    ⟨379, true, ((mkRat (163501) 500000))⟩,
    ⟨467, true, ((mkRat (293267) 1000000))⟩,
    ⟨24, false, ((mkRat (189377) 250000))⟩,
    ⟨368, true, ((mkRat (11323) 100000))⟩,
    ⟨689, true, ((mkRat (127157) 1000000))⟩,
    ⟨29, false, ((mkRat (367071) 500000))⟩,
    ⟨279, true, ((mkRat (132771) 500000))⟩,
    ⟨236, true, ((mkRat (163007) 1000000))⟩,
    ⟨146, true, ((mkRat (141813) 1000000))⟩,
    ⟨138, false, ((mkRat (439433) 1000000))⟩,
    ⟨789, true, ((mkRat (141297) 1000000))⟩,
    ⟨36, true, ((mkRat (104261) 250000))⟩,
    ⟨26, true, ((mkRat (11477) 50000))⟩,
    ⟨79, false, ((mkRat (242669) 500000))⟩,
    ⟨149, true, ((mkRat (58919) 500000))⟩,
    ⟨28, true, ((mkRat (101689) 500000))⟩,
    ⟨89, false, ((mkRat (630883) 1000000))⟩,
    ⟨138, true, ((mkRat (200627) 1000000))⟩,
    ⟨248, true, ((mkRat (46489) 125000))⟩,
    ⟨348, true, ((mkRat (7607) 50000))⟩,
    ⟨468, true, ((mkRat (64493) 500000))⟩,
    ⟨29, true, ((mkRat (20777) 50000))⟩,
    ⟨147, true, ((mkRat (151919) 500000))⟩,
    ⟨148, true, ((mkRat (363799) 1000000))⟩,
    ⟨189, true, ((mkRat (313157) 1000000))⟩,
    ⟨234, true, ((mkRat (349007) 1000000))⟩,
    ⟨27, true, ((mkRat (395413) 1000000))⟩,
    ⟨46, true, ((mkRat (59993) 250000))⟩,
    ⟨38, true, ((mkRat (12681) 50000))⟩,
    ⟨124, true, ((mkRat (5489) 25000))⟩,
    ⟨134, true, ((mkRat (421469) 1000000))⟩,
    ⟨349, true, ((mkRat (15269) 100000))⟩,
    ⟨149, true, ((mkRat (118061) 1000000))⟩,
    ⟨789, true, ((mkRat (28431) 200000))⟩,
    ⟨139, true, ((mkRat (211761) 500000))⟩,
    ⟨679, true, ((mkRat (107291) 1000000))⟩,
    ⟨678, true, ((mkRat (5401) 31250))⟩,
    ⟨68, true, ((mkRat (47281) 200000))⟩,
    ⟨13, false, ((mkRat (47201) 62500))⟩,
    ⟨79, true, ((mkRat (293291) 1000000))⟩,
    ⟨89, true, ((mkRat (228281) 500000))⟩,
    ⟨147, true, ((mkRat (304061) 1000000))⟩,
    ⟨178, true, ((mkRat (22427) 62500))⟩,
    ⟨467, true, ((mkRat (293291) 1000000))⟩,
    ⟨24, false, ((mkRat (47201) 62500))⟩,
    ⟨368, true, ((mkRat (113347) 1000000))⟩,
    ⟨689, true, ((mkRat (63609) 500000))⟩,
    ⟨29, false, ((mkRat (146679) 200000))⟩,
    ⟨279, true, ((mkRat (66519) 250000))⟩,
    ⟨236, true, ((mkRat (81911) 500000))⟩,
    ⟨146, true, ((mkRat (14231) 100000))⟩,
    ⟨138, false, ((mkRat (439141) 1000000))⟩,
    ⟨36, true, ((mkRat (417103) 1000000))⟩,
    ⟨26, true, ((mkRat (231477) 1000000))⟩,
    ⟨79, false, ((mkRat (30301) 62500))⟩,
    ⟨149, true, ((mkRat (118131) 1000000))⟩,
    ⟨28, true, ((mkRat (2053) 10000))⟩,
    ⟨89, false, ((mkRat (630789) 1000000))⟩,
    ⟨138, true, ((mkRat (50203) 250000))⟩,
    ⟨248, true, ((mkRat (186401) 500000))⟩,
    ⟨348, true, ((mkRat (30429) 200000))⟩,
    ⟨468, true, ((mkRat (128991) 1000000))⟩,
    ⟨29, true, ((mkRat (417477) 1000000))⟩,
    ⟨147, true, ((mkRat (304131) 1000000))⟩,
    ⟨148, true, ((mkRat (364301) 1000000))⟩,
    ⟨189, true, ((mkRat (156609) 500000))⟩,
    ⟨234, true, ((mkRat (174911) 500000))⟩,
    ⟨478, false, ((mkRat (34293) 62500))⟩,
    ⟨27, true, ((mkRat (397109) 1000000))⟩,
    ⟨46, true, ((mkRat (239991) 1000000))⟩,
    ⟨38, true, ((mkRat (2029) 8000))⟩,
    ⟨124, true, ((mkRat (3436) 15625))⟩,
    ⟨134, true, ((mkRat (105507) 250000))⟩,
    ⟨349, true, ((mkRat (152691) 1000000))⟩,
    ⟨149, true, ((mkRat (118189) 1000000))⟩,
    ⟨789, true, ((mkRat (35581) 250000))⟩,
    ⟨139, true, ((mkRat (423649) 1000000))⟩,
    ⟨679, true, ((mkRat (107293) 1000000))⟩,
    ⟨678, true, ((mkRat (1383) 8000))⟩,
    ⟨68, true, ((mkRat (9457) 40000))⟩,
    ⟨13, false, ((mkRat (754657) 1000000))⟩,
    ⟨79, true, ((mkRat (293293) 1000000))⟩,
    ⟨89, true, ((mkRat (456643) 1000000))⟩,
    ⟨147, true, ((mkRat (304189) 1000000))⟩,
    ⟨178, true, ((mkRat (2871) 8000))⟩,
    ⟨467, true, ((mkRat (293293) 1000000))⟩,
    ⟨24, false, ((mkRat (754657) 1000000))⟩,
    ⟨368, true, ((mkRat (14171) 125000))⟩,
    ⟨689, true, ((mkRat (5089) 40000))⟩,
    ⟨29, false, ((mkRat (733213) 1000000))⟩,
    ⟨279, true, ((mkRat (66563) 250000))⟩,
    ⟨236, true, ((mkRat (164053) 1000000))⟩,
    ⟨146, true, ((mkRat (3561) 25000))⟩,
    ⟨138, false, ((mkRat (219549) 500000))⟩,
    ⟨36, true, ((mkRat (104277) 250000))⟩,
    ⟨26, true, ((mkRat (232271) 1000000))⟩,
    ⟨79, false, ((mkRat (484639) 1000000))⟩,
    ⟨149, true, ((mkRat (118207) 1000000))⟩,
    ⟨28, true, ((mkRat (205953) 1000000))⟩,
    ⟨89, false, ((mkRat (630757) 1000000))⟩,
    ⟨138, true, ((mkRat (40167) 200000))⟩,
    ⟨248, true, ((mkRat (373049) 1000000))⟩,
    ⟨29, true, ((mkRat (418271) 1000000))⟩,
    ⟨147, true, ((mkRat (304207) 1000000))⟩,
    ⟨148, true, ((mkRat (364431) 1000000))⟩,
    ⟨189, true, ((mkRat (12529) 40000))⟩,
    ⟨234, true, ((mkRat (350053) 1000000))⟩,
    ⟨27, true, ((mkRat (99451) 250000))⟩,
    ⟨46, true, ((mkRat (239993) 1000000))⟩,
    ⟨124, true, ((mkRat (43999) 200000))⟩,
    ⟨134, true, ((mkRat (422173) 1000000))⟩,
    ⟨149, true, ((mkRat (59111) 500000))⟩,
    ⟨279, true, ((mkRat (66581) 250000))⟩,
    ⟨789, true, ((mkRat (142349) 1000000))⟩,
    ⟨139, true, ((mkRat (26479) 62500))⟩,
    ⟨678, true, ((mkRat (172881) 1000000))⟩,
    ⟨68, true, ((mkRat (59107) 250000))⟩,
    ⟨13, false, ((mkRat (47157) 62500))⟩,
    ⟨89, true, ((mkRat (456653) 1000000))⟩,
    ⟨147, true, ((mkRat (152111) 500000))⟩,
    ⟨178, true, ((mkRat (358881) 1000000))⟩,
    ⟨24, false, ((mkRat (47157) 62500))⟩,
    ⟨368, true, ((mkRat (113373) 1000000))⟩,
    ⟨689, true, ((mkRat (63613) 500000))⟩,
    ⟨29, false, ((mkRat (366583) 500000))⟩,
    ⟨236, true, ((mkRat (82059) 500000))⟩,
    ⟨146, true, ((mkRat (71237) 500000))⟩,
    ⟨138, false, ((mkRat (109773) 250000))⟩,
    ⟨26, true, ((mkRat (232569) 1000000))⟩,
    ⟨79, false, ((mkRat (242283) 500000))⟩,
    ⟨149, true, ((mkRat (118227) 1000000))⟩,
    ⟨28, true, ((mkRat (206221) 1000000))⟩,
    ⟨89, false, ((mkRat (78843) 125000))⟩,
    ⟨138, true, ((mkRat (100419) 500000))⟩,
    ⟨248, true, ((mkRat (93279) 250000))⟩,
    ⟨29, true, ((mkRat (418569) 1000000))⟩,
    ⟨147, true, ((mkRat (304227) 1000000))⟩,
    ⟨148, true, ((mkRat (72893) 200000))⟩,
    ⟨189, true, ((mkRat (156613) 500000))⟩,
    ⟨234, true, ((mkRat (175059) 500000))⟩,
    ⟨27, true, ((mkRat (24879) 62500))⟩,
    ⟨124, true, ((mkRat (220019) 1000000))⟩,
    ⟨134, true, ((mkRat (422211) 1000000))⟩,
    ⟨149, true, ((mkRat (118231) 1000000))⟩,
    ⟨279, true, ((mkRat (5327) 20000))⟩,
    ⟨789, true, ((mkRat (8897) 62500))⟩,
    ⟨678, true, ((mkRat (86441) 500000))⟩,
    ⟨68, true, ((mkRat (236429) 1000000))⟩,
    ⟨13, false, ((mkRat (377237) 500000))⟩,
    ⟨89, true, ((mkRat (91331) 200000))⟩,
    ⟨147, true, ((mkRat (304231) 1000000))⟩,
    ⟨178, true, ((mkRat (179441) 500000))⟩,
    ⟨367, true, ((mkRat (75851) 200000))⟩,
    ⟨24, false, ((mkRat (377237) 500000))⟩,
    ⟨368, true, ((mkRat (56687) 500000))⟩,
    ⟨29, false, ((mkRat (366577) 500000))⟩,
    ⟨146, true, ((mkRat (142483) 1000000))⟩,
    ⟨138, false, ((mkRat (439091) 1000000))⟩,
    ⟨26, true, ((mkRat (46537) 200000))⟩,
    ⟨79, false, ((mkRat (484539) 1000000))⟩,
    ⟨149, true, ((mkRat (14779) 125000))⟩,
    ⟨28, true, ((mkRat (206321) 1000000))⟩,
    ⟨89, false, ((mkRat (630739) 1000000))⟩,
    ⟨248, true, ((mkRat (186567) 500000))⟩,
    ⟨369, true, ((mkRat (36243) 250000))⟩,
    ⟨29, true, ((mkRat (83737) 200000))⟩,
    ⟨39, true, ((mkRat (16377) 25000))⟩,
    ⟨147, true, ((mkRat (38029) 125000))⟩,
    ⟨148, true, ((mkRat (182237) 500000))⟩,
    ⟨27, true, ((mkRat (199083) 500000))⟩,
    ⟨124, true, ((mkRat (110013) 500000))⟩,
    ⟨134, true, ((mkRat (422221) 1000000))⟩,
    ⟨149, true, ((mkRat (118233) 1000000))⟩,
    ⟨279, true, ((mkRat (266361) 1000000))⟩,
    ⟨789, true, ((mkRat (142353) 1000000))⟩,
    ⟨13, false, ((mkRat (23577) 31250))⟩,
    ⟨147, true, ((mkRat (304233) 1000000))⟩,
    ⟨379, true, ((mkRat (328353) 1000000))⟩,
    ⟨478, true, ((mkRat (328353) 1000000))⟩,
    ⟨368, true, ((mkRat (907) 8000))⟩,
    ⟨146, true, ((mkRat (71243) 500000))⟩,
    ⟨38, false, ((mkRat (523863) 1000000))⟩,
    ⟨26, true, ((mkRat (23273) 100000))⟩,
    ⟨79, false, ((mkRat (484529) 1000000))⟩,
    ⟨149, true, ((mkRat (59117) 500000))⟩,
    ⟨28, true, ((mkRat (5159) 25000))⟩,
    ⟨89, false, ((mkRat (315369) 500000))⟩,
    ⟨29, true, ((mkRat (41873) 100000))⟩,
    ⟨147, true, ((mkRat (152117) 500000))⟩,
    ⟨148, true, ((mkRat (364477) 1000000))⟩,
    ⟨367, true, ((mkRat (379257) 1000000))⟩,
    ⟨146, true, ((mkRat (142487) 1000000))⟩,
    ⟨26, true, ((mkRat (232747) 1000000))⟩,
    ⟨29, true, ((mkRat (418747) 1000000))⟩,
    ⟨148, true, ((mkRat (182239) 500000))⟩,
    ⟨134, true, ((mkRat (16889) 40000))⟩,
    ⟨136, true, ((mkRat (172871) 1000000))⟩,
    ⟨13, false, ((mkRat (37723) 50000))⟩,
    ⟨18, false, ((mkRat (135729) 200000))⟩,
    ⟨24, false, ((mkRat (37723) 50000))⟩]
theorem mmpm_node_rmmpppmmmStage0Records_eq : mmpm_node_rmmpppmmmStage0Records = mmpm_node_rmmpppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppmmmStage0Area0_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area1_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area2_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area3_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area4_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area5_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area6_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area7_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area8_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area9_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area10_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area11_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area12_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area13_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area14_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area15_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area16_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area17_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area18_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area19_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area20_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area21_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area22_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area23_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area24_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area25_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area26_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area27_checked :
    mmpm_node_rmmpppmmmStage0.area.checkSlice .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records (324,11) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Area_checked :
    mmpm_node_rmmpppmmmStage0.area.check .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 11)] mmpm_node_rmmpppmmmStage0Records_eq (by decide +kernel) mmpm_node_rmmpppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmmmStage0Area0_checked, mmpm_node_rmmpppmmmStage0Area1_checked, mmpm_node_rmmpppmmmStage0Area2_checked, mmpm_node_rmmpppmmmStage0Area3_checked, mmpm_node_rmmpppmmmStage0Area4_checked, mmpm_node_rmmpppmmmStage0Area5_checked, mmpm_node_rmmpppmmmStage0Area6_checked, mmpm_node_rmmpppmmmStage0Area7_checked, mmpm_node_rmmpppmmmStage0Area8_checked, mmpm_node_rmmpppmmmStage0Area9_checked, mmpm_node_rmmpppmmmStage0Area10_checked, mmpm_node_rmmpppmmmStage0Area11_checked, mmpm_node_rmmpppmmmStage0Area12_checked, mmpm_node_rmmpppmmmStage0Area13_checked, mmpm_node_rmmpppmmmStage0Area14_checked, mmpm_node_rmmpppmmmStage0Area15_checked, mmpm_node_rmmpppmmmStage0Area16_checked, mmpm_node_rmmpppmmmStage0Area17_checked, mmpm_node_rmmpppmmmStage0Area18_checked, mmpm_node_rmmpppmmmStage0Area19_checked, mmpm_node_rmmpppmmmStage0Area20_checked, mmpm_node_rmmpppmmmStage0Area21_checked, mmpm_node_rmmpppmmmStage0Area22_checked, mmpm_node_rmmpppmmmStage0Area23_checked, mmpm_node_rmmpppmmmStage0Area24_checked, mmpm_node_rmmpppmmmStage0Area25_checked, mmpm_node_rmmpppmmmStage0Area26_checked, mmpm_node_rmmpppmmmStage0Area27_checked]

theorem mmpm_node_rmmpppmmmStage0Factors0_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Factors1_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Factors2_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Factors3_checked :
    (listSlice mmpm_node_rmmpppmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Factors_checked : mmpm_node_rmmpppmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmmmStage0Factors0_checked, mmpm_node_rmmpppmmmStage0Factors1_checked, mmpm_node_rmmpppmmmStage0Factors2_checked, mmpm_node_rmmpppmmmStage0Factors3_checked]

def mmpm_node_rmmpppmmmStage0CutData1 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpppmmmStage0CutBox1 : Box := [((mkRat (420667) 1000000), (mkRat (37723) 50000)), ((mkRat (420667) 1000000), (mkRat (37723) 50000)), ((mkRat (109027) 1000000), (mkRat (104213) 500000)), ((mkRat (61633) 500000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (902189) 1000000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppmmmStage0Cut1_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0CutData1 = some mmpm_node_rmmpppmmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData2 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpppmmmStage0CutBox2 : Box := [((mkRat (420667) 1000000), (mkRat (666967) 1000000)), ((mkRat (420667) 1000000), (mkRat (37723) 50000)), ((mkRat (109027) 1000000), (mkRat (104213) 500000)), ((mkRat (61633) 500000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (287167) 500000)), ((mkRat (311019) 1000000), (mkRat (665471) 1000000)), ((mkRat (902189) 1000000), 1), ((mkRat (900601) 1000000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppmmmStage0Cut2_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox1 mmpm_node_rmmpppmmmStage0CutData2 = some mmpm_node_rmmpppmmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData3 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpppmmmStage0CutBox3 : Box := [((mkRat (420667) 1000000), (mkRat (16501) 25000)), ((mkRat (420667) 1000000), (mkRat (37723) 50000)), ((mkRat (109027) 1000000), (mkRat (104213) 500000)), ((mkRat (61633) 500000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (287167) 500000)), ((mkRat (311019) 1000000), (mkRat (665471) 1000000)), ((mkRat (902189) 1000000), 1), ((mkRat (900601) 1000000), 1), ((mkRat (662561) 1000000), (mkRat (895623) 1000000)), ((mkRat (77727) 200000), (mkRat (312741) 500000)), ((mkRat (376709) 1000000), (mkRat (631467) 1000000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppmmmStage0Cut3_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox2 mmpm_node_rmmpppmmmStage0CutData3 = some mmpm_node_rmmpppmmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData4 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpppmmmStage0CutBox4 : Box := [((mkRat (420667) 1000000), (mkRat (16501) 25000)), ((mkRat (117109) 250000), (mkRat (37723) 50000)), ((mkRat (109027) 1000000), (mkRat (104213) 500000)), ((mkRat (61633) 500000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (287167) 500000)), ((mkRat (365803) 1000000), (mkRat (665471) 1000000)), ((mkRat (902189) 1000000), 1), ((mkRat (900601) 1000000), 1), ((mkRat (662561) 1000000), (mkRat (895623) 1000000)), ((mkRat (77727) 200000), (mkRat (312741) 500000)), ((mkRat (399021) 1000000), (mkRat (631467) 1000000)), ((mkRat (82213) 125000), (mkRat (35757) 40000))]
theorem mmpm_node_rmmpppmmmStage0Cut4_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox3 mmpm_node_rmmpppmmmStage0CutData4 = some mmpm_node_rmmpppmmmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData5 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpppmmmStage0CutBox5 : Box := [((mkRat (420667) 1000000), (mkRat (16501) 25000)), ((mkRat (117109) 250000), (mkRat (37723) 50000)), ((mkRat (109027) 1000000), (mkRat (104213) 500000)), ((mkRat (61633) 500000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66347) 200000), (mkRat (287167) 500000)), ((mkRat (125991) 250000), (mkRat (665471) 1000000)), ((mkRat (902189) 1000000), 1), ((mkRat (900601) 1000000), 1), ((mkRat (662561) 1000000), (mkRat (895623) 1000000)), ((mkRat (77727) 200000), (mkRat (312741) 500000)), ((mkRat (399021) 1000000), (mkRat (631467) 1000000)), ((mkRat (87323) 125000), (mkRat (35757) 40000))]
theorem mmpm_node_rmmpppmmmStage0Cut5_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox4 mmpm_node_rmmpppmmmStage0CutData5 = some mmpm_node_rmmpppmmmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData6 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpppmmmStage0CutBox6 : Box := [((mkRat (117109) 250000), (mkRat (16501) 25000)), ((mkRat (117109) 250000), (mkRat (37723) 50000)), ((mkRat (109027) 1000000), (mkRat (104213) 500000)), ((mkRat (61633) 500000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66347) 200000), (mkRat (287167) 500000)), ((mkRat (125991) 250000), (mkRat (665471) 1000000)), ((mkRat (902189) 1000000), 1), ((mkRat (900601) 1000000), 1), ((mkRat (684317) 1000000), (mkRat (895623) 1000000)), ((mkRat (77727) 200000), (mkRat (302817) 500000)), ((mkRat (438879) 1000000), (mkRat (631467) 1000000)), ((mkRat (186953) 250000), (mkRat (35757) 40000))]
theorem mmpm_node_rmmpppmmmStage0Cut6_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox5 mmpm_node_rmmpppmmmStage0CutData6 = some mmpm_node_rmmpppmmmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData7 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpppmmmStage0CutBox7 : Box := [((mkRat (117109) 250000), (mkRat (16501) 25000)), ((mkRat (117109) 250000), (mkRat (16501) 25000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (1409) 10000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66347) 200000), (mkRat (287167) 500000)), ((mkRat (125991) 250000), (mkRat (665471) 1000000)), ((mkRat (902189) 1000000), 1), ((mkRat (900601) 1000000), 1), ((mkRat (689353) 1000000), (mkRat (895623) 1000000)), ((mkRat (77727) 200000), (mkRat (302817) 500000)), ((mkRat (438879) 1000000), (mkRat (631467) 1000000)), ((mkRat (186953) 250000), (mkRat (35757) 40000))]
theorem mmpm_node_rmmpppmmmStage0Cut7_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox6 mmpm_node_rmmpppmmmStage0CutData7 = some mmpm_node_rmmpppmmmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData8 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpppmmmStage0CutBox8 : Box := [((mkRat (117109) 250000), (mkRat (654279) 1000000)), ((mkRat (117109) 250000), (mkRat (16501) 25000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66347) 200000), (mkRat (57309) 100000)), ((mkRat (125991) 250000), (mkRat (665471) 1000000)), ((mkRat (474361) 500000), 1), ((mkRat (474361) 500000), 1), ((mkRat (689353) 1000000), (mkRat (895623) 1000000)), ((mkRat (77727) 200000), (mkRat (302817) 500000)), ((mkRat (438879) 1000000), (mkRat (631467) 1000000)), ((mkRat (186953) 250000), (mkRat (35757) 40000))]
theorem mmpm_node_rmmpppmmmStage0Cut8_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox7 mmpm_node_rmmpppmmmStage0CutData8 = some mmpm_node_rmmpppmmmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData9 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpppmmmStage0CutBox9 : Box := [((mkRat (117109) 250000), (mkRat (654279) 1000000)), ((mkRat (117109) 250000), (mkRat (16501) 25000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66347) 200000), (mkRat (279271) 500000)), ((mkRat (125991) 250000), (mkRat (131721) 200000)), ((mkRat (474361) 500000), 1), ((mkRat (474361) 500000), 1), ((mkRat (178091) 250000), (mkRat (222937) 250000)), ((mkRat (341) 800), (mkRat (302817) 500000)), ((mkRat (438879) 1000000), (mkRat (631467) 1000000)), ((mkRat (186953) 250000), (mkRat (35757) 40000))]
theorem mmpm_node_rmmpppmmmStage0Cut9_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox8 mmpm_node_rmmpppmmmStage0CutData9 = some mmpm_node_rmmpppmmmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData10 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmpppmmmStage0CutBox10 : Box := [((mkRat (117109) 250000), (mkRat (159153) 250000)), ((mkRat (469579) 1000000), (mkRat (16501) 25000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66347) 200000), (mkRat (279271) 500000)), ((mkRat (125991) 250000), (mkRat (131721) 200000)), ((mkRat (474361) 500000), 1), ((mkRat (474361) 500000), 1), ((mkRat (180891) 250000), (mkRat (222937) 250000)), ((mkRat (341) 800), (mkRat (302817) 500000)), ((mkRat (438879) 1000000), (mkRat (123559) 200000)), ((mkRat (186953) 250000), (mkRat (222937) 250000))]
theorem mmpm_node_rmmpppmmmStage0Cut10_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox9 mmpm_node_rmmpppmmmStage0CutData10 = some mmpm_node_rmmpppmmmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData11 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmpppmmmStage0CutBox11 : Box := [((mkRat (117109) 250000), (mkRat (159153) 250000)), ((mkRat (469579) 1000000), (mkRat (16501) 25000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176159) 500000), (mkRat (529871) 1000000)), ((mkRat (273151) 500000), (mkRat (131721) 200000)), ((mkRat (474361) 500000), 1), ((mkRat (474361) 500000), 1), ((mkRat (180891) 250000), (mkRat (222937) 250000)), ((mkRat (341) 800), (mkRat (601781) 1000000)), ((mkRat (11387) 25000), (mkRat (123559) 200000)), ((mkRat (186953) 250000), (mkRat (222937) 250000))]
theorem mmpm_node_rmmpppmmmStage0Cut11_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox10 mmpm_node_rmmpppmmmStage0CutData11 = some mmpm_node_rmmpppmmmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData12 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmpppmmmStage0CutBox12 : Box := [((mkRat (469579) 1000000), (mkRat (159153) 250000)), ((mkRat (241963) 500000), (mkRat (159153) 250000)), ((mkRat (29217) 200000), (mkRat (96089) 500000)), ((mkRat (1409) 10000), (mkRat (96089) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176159) 500000), (mkRat (529871) 1000000)), ((mkRat (273151) 500000), (mkRat (131721) 200000)), ((mkRat (474361) 500000), 1), ((mkRat (474361) 500000), 1), ((mkRat (180891) 250000), (mkRat (222937) 250000)), ((mkRat (341) 800), (mkRat (601781) 1000000)), ((mkRat (11387) 25000), (mkRat (123559) 200000)), ((mkRat (790459) 1000000), (mkRat (222937) 250000))]
theorem mmpm_node_rmmpppmmmStage0Cut12_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox11 mmpm_node_rmmpppmmmStage0CutData12 = some mmpm_node_rmmpppmmmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData13 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmpppmmmStage0CutBox13 : Box := [((mkRat (241963) 500000), (mkRat (159153) 250000)), ((mkRat (241963) 500000), (mkRat (159153) 250000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176159) 500000), (mkRat (529871) 1000000)), ((mkRat (273151) 500000), (mkRat (131721) 200000)), ((mkRat (239703) 250000), 1), ((mkRat (474361) 500000), 1), ((mkRat (180891) 250000), (mkRat (222937) 250000)), ((mkRat (341) 800), (mkRat (601781) 1000000)), ((mkRat (11387) 25000), (mkRat (123559) 200000)), ((mkRat (790459) 1000000), (mkRat (222937) 250000))]
theorem mmpm_node_rmmpppmmmStage0Cut13_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox12 mmpm_node_rmmpppmmmStage0CutData13 = some mmpm_node_rmmpppmmmStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData14 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rmmpppmmmStage0CutBox14 : Box := [((mkRat (241963) 500000), (mkRat (159153) 250000)), ((mkRat (241963) 500000), (mkRat (159153) 250000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176159) 500000), (mkRat (263271) 500000)), ((mkRat (273151) 500000), (mkRat (164133) 250000)), ((mkRat (239703) 250000), 1), ((mkRat (239703) 250000), 1), ((mkRat (180891) 250000), (mkRat (89109) 100000)), ((mkRat (27073) 62500), (mkRat (601781) 1000000)), ((mkRat (11387) 25000), (mkRat (123559) 200000)), ((mkRat (790459) 1000000), (mkRat (222937) 250000))]
theorem mmpm_node_rmmpppmmmStage0Cut14_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox13 mmpm_node_rmmpppmmmStage0CutData14 = some mmpm_node_rmmpppmmmStage0CutBox14 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData15 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rmmpppmmmStage0CutBox15 : Box := [((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (241963) 500000), (mkRat (159153) 250000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176159) 500000), (mkRat (263271) 500000)), ((mkRat (273151) 500000), (mkRat (164133) 250000)), ((mkRat (239703) 250000), 1), ((mkRat (239703) 250000), 1), ((mkRat (379623) 500000), (mkRat (89109) 100000)), ((mkRat (445759) 1000000), (mkRat (601781) 1000000)), ((mkRat (11387) 25000), (mkRat (307737) 500000)), ((mkRat (790459) 1000000), (mkRat (89109) 100000))]
theorem mmpm_node_rmmpppmmmStage0Cut15_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox14 mmpm_node_rmmpppmmmStage0CutData15 = some mmpm_node_rmmpppmmmStage0CutBox15 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData16 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 75).take 5
def mmpm_node_rmmpppmmmStage0CutBox16 : Box := [((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (241963) 500000), (mkRat (159153) 250000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (47951) 125000), (mkRat (259413) 500000)), ((mkRat (565739) 1000000), (mkRat (164133) 250000)), ((mkRat (239703) 250000), 1), ((mkRat (239703) 250000), 1), ((mkRat (379623) 500000), (mkRat (89109) 100000)), ((mkRat (445759) 1000000), (mkRat (120229) 200000)), ((mkRat (461879) 1000000), (mkRat (307737) 500000)), ((mkRat (790459) 1000000), (mkRat (89109) 100000))]
theorem mmpm_node_rmmpppmmmStage0Cut16_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox15 mmpm_node_rmmpppmmmStage0CutData16 = some mmpm_node_rmmpppmmmStage0CutBox16 := by
  decide +kernel

def mmpm_node_rmmpppmmmStage0CutData17 : List Cut := (mmpm_node_rmmpppmmmStage0.coordinate.updates.drop 80).take 3
def mmpm_node_rmmpppmmmStage0CutBox17 : Box := [((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (47951) 125000), (mkRat (259413) 500000)), ((mkRat (565739) 1000000), (mkRat (164133) 250000)), ((mkRat (239703) 250000), 1), ((mkRat (239703) 250000), 1), ((mkRat (379623) 500000), (mkRat (89109) 100000)), ((mkRat (445759) 1000000), (mkRat (5913) 10000)), ((mkRat (461879) 1000000), (mkRat (307737) 500000)), ((mkRat (50567) 62500), (mkRat (89109) 100000))]
theorem mmpm_node_rmmpppmmmStage0Cut17_checked : fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0CutBox16 mmpm_node_rmmpppmmmStage0CutData17 = some mmpm_node_rmmpppmmmStage0CutBox17 := by
  decide +kernel

theorem mmpm_node_rmmpppmmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0.coordinate.updates = some mmpm_node_rmmpppmmmStage0.coordinate.final := by
  let chunks := mmpm_node_rmmpppmmmStage0CutData1 ++ (mmpm_node_rmmpppmmmStage0CutData2 ++ (mmpm_node_rmmpppmmmStage0CutData3 ++ (mmpm_node_rmmpppmmmStage0CutData4 ++ (mmpm_node_rmmpppmmmStage0CutData5 ++ (mmpm_node_rmmpppmmmStage0CutData6 ++ (mmpm_node_rmmpppmmmStage0CutData7 ++ (mmpm_node_rmmpppmmmStage0CutData8 ++ (mmpm_node_rmmpppmmmStage0CutData9 ++ (mmpm_node_rmmpppmmmStage0CutData10 ++ (mmpm_node_rmmpppmmmStage0CutData11 ++ (mmpm_node_rmmpppmmmStage0CutData12 ++ (mmpm_node_rmmpppmmmStage0CutData13 ++ (mmpm_node_rmmpppmmmStage0CutData14 ++ (mmpm_node_rmmpppmmmStage0CutData15 ++ (mmpm_node_rmmpppmmmStage0CutData16 ++ (mmpm_node_rmmpppmmmStage0CutData17))))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmpppmmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpppmmmStage0CutBox17 = mmpm_node_rmmpppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0Input updates = some mmpm_node_rmmpppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut13_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut14_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut15_checked (fastRefineBox_compose mmpm_node_rmmpppmmmStage0Cut16_checked (mmpm_node_rmmpppmmmStage0Cut17_checked))))))))))))))))))

theorem mmpm_node_rmmpppmmmStage0Coordinate_checked :
    mmpm_node_rmmpppmmmStage0.coordinate.check .mmpm mmpm_node_rmmpppmmmStage0Input mmpm_node_rmmpppmmmStage0Facts4 mmpm_node_rmmpppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpppmmmStage0Factors_checked mmpm_node_rmmpppmmmStage0Cuts_checked

theorem mmpm_node_rmmpppmmmStage0_checked : mmpm_node_rmmpppmmmStage0.check .mmpm mmpm_node_rmmpppmmmStage0Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpppmmmStage0Signs_checked mmpm_node_rmmpppmmmStage0Area_checked (mmpm_node_rmmpppmmmStage0Records_eq ▸ mmpm_node_rmmpppmmmStage0Coordinate_checked)

def mmpm_node_rmmpppmmmEndInput : Box := [((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (241963) 500000), (mkRat (126593) 200000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (29217) 200000), (mkRat (187273) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (47951) 125000), (mkRat (259413) 500000)), ((mkRat (565739) 1000000), (mkRat (164133) 250000)), ((mkRat (239703) 250000), 1), ((mkRat (239703) 250000), 1), ((mkRat (379623) 500000), (mkRat (89109) 100000)), ((mkRat (445759) 1000000), (mkRat (5913) 10000)), ((mkRat (461879) 1000000), (mkRat (307737) 500000)), ((mkRat (50567) 62500), (mkRat (89109) 100000))]

def mmpm_node_rmmpppmmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmpppmmmEndSignData1 : List SignStep := (mmpm_node_rmmpppmmmEnd.signs.drop 0).take 8
def mmpm_node_rmmpppmmmEndFacts1 : List SFact := mmpm_node_rmmpppmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmEndFacts0
theorem mmpm_node_rmmpppmmmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts0 mmpm_node_rmmpppmmmEndSignData1 = some mmpm_node_rmmpppmmmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmpppmmmEndSignData2 : List SignStep := (mmpm_node_rmmpppmmmEnd.signs.drop 8).take 8
def mmpm_node_rmmpppmmmEndFacts2 : List SFact := mmpm_node_rmmpppmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmEndFacts1
theorem mmpm_node_rmmpppmmmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts1 mmpm_node_rmmpppmmmEndSignData2 = some mmpm_node_rmmpppmmmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmpppmmmEndSignData3 : List SignStep := (mmpm_node_rmmpppmmmEnd.signs.drop 16).take 8
def mmpm_node_rmmpppmmmEndFacts3 : List SFact := mmpm_node_rmmpppmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmEndFacts2
theorem mmpm_node_rmmpppmmmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts2 mmpm_node_rmmpppmmmEndSignData3 = some mmpm_node_rmmpppmmmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmpppmmmEndSignData4 : List SignStep := (mmpm_node_rmmpppmmmEnd.signs.drop 24).take 6
def mmpm_node_rmmpppmmmEndFacts4 : List SFact := mmpm_node_rmmpppmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmmEndFacts3
theorem mmpm_node_rmmpppmmmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts3 mmpm_node_rmmpppmmmEndSignData4 = some mmpm_node_rmmpppmmmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts0 mmpm_node_rmmpppmmmEnd.signs = some mmpm_node_rmmpppmmmEndFacts4 := by
  let chunks := mmpm_node_rmmpppmmmEndSignData1 ++ (mmpm_node_rmmpppmmmEndSignData2 ++ (mmpm_node_rmmpppmmmEndSignData3 ++ (mmpm_node_rmmpppmmmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmpppmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts0 steps = some mmpm_node_rmmpppmmmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppmmmEndSigns1_checked (replaySigns_compose mmpm_node_rmmpppmmmEndSigns2_checked (replaySigns_compose mmpm_node_rmmpppmmmEndSigns3_checked (mmpm_node_rmmpppmmmEndSigns4_checked))))

theorem mmpm_node_rmmpppmmmEndSeeds0_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds1_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds2_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds3_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds4_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds5_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds6_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds7_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds8_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds9_checked :
    (listSlice mmpm_node_rmmpppmmmEnd.area.seeds (72,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndSeeds_checked : mmpm_node_rmmpppmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmmmEndSeeds0_checked, mmpm_node_rmmpppmmmEndSeeds1_checked, mmpm_node_rmmpppmmmEndSeeds2_checked, mmpm_node_rmmpppmmmEndSeeds3_checked, mmpm_node_rmmpppmmmEndSeeds4_checked, mmpm_node_rmmpppmmmEndSeeds5_checked, mmpm_node_rmmpppmmmEndSeeds6_checked, mmpm_node_rmmpppmmmEndSeeds7_checked, mmpm_node_rmmpppmmmEndSeeds8_checked, mmpm_node_rmmpppmmmEndSeeds9_checked]

def mmpm_node_rmmpppmmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (58546093369) 250000000000))⟩,
    ⟨13, true, ((mkRat (241963) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (11602367813) 62500000000))⟩,
    ⟨17, true, ((mkRat (57999256989) 125000000000))⟩,
    ⟨18, true, ((mkRat (91854719949) 250000000000))⟩,
    ⟨19, true, ((mkRat (111757628477) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (241963) 500000))⟩,
    ⟨26, true, ((mkRat (136887905657) 500000000000))⟩,
    ⟨27, true, ((mkRat (57999256989) 125000000000))⟩,
    ⟨28, true, ((mkRat (107857184917) 500000000000))⟩,
    ⟨34, true, ((mkRat (964928823471) 1000000000000))⟩,
    ⟨36, true, ((mkRat (234288449251) 500000000000))⟩,
    ⟨37, true, ((mkRat (771539) 1000000))⟩,
    ⟨39, true, ((mkRat (346905168799) 500000000000))⟩,
    ⟨47, true, ((mkRat (771539) 1000000))⟩,
    ⟨48, true, ((mkRat (6485114751) 10000000000))⟩,
    ⟨49, true, ((mkRat (29500190243) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (54016894287) 200000000000))⟩,
    ⟨124, true, ((mkRat (54016894287) 200000000000))⟩,
    ⟨126, true, ((mkRat (20025873263) 100000000000))⟩,
    ⟨127, true, ((mkRat (173450934587) 250000000000))⟩,
    ⟨128, true, ((mkRat (343260504641) 1000000000000))⟩,
    ⟨134, true, ((mkRat (21607195791) 50000000000))⟩,
    ⟨137, true, ((mkRat (47073864869) 62500000000))⟩,
    ⟨139, true, ((mkRat (95490693817) 250000000000))⟩,
    ⟨149, true, ((mkRat (3029647891) 25000000000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (21607195791) 50000000000))⟩,
    ⟨236, true, ((mkRat (2804000121) 12500000000))⟩,
    ⟨237, true, ((mkRat (56636363373) 200000000000))⟩,
    ⟨239, true, ((mkRat (59902582851) 200000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (47073864869) 62500000000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (23707450889) 200000000000))⟩,
    ⟨23, false, ((mkRat (23707450889) 200000000000))⟩,
    ⟨24, false, ((mkRat (126593) 200000))⟩,
    ⟨27, false, ((mkRat (126593) 200000))⟩,
    ⟨29, false, ((mkRat (11280575637) 20000000000))⟩,
    ⟨34, false, ((mkRat (39146366911) 40000000000))⟩,
    ⟨36, false, ((mkRat (15012315633) 25000000000))⟩,
    ⟨37, false, ((mkRat (42996597449) 50000000000))⟩,
    ⟨39, false, ((mkRat (164723281257) 200000000000))⟩,
    ⟨47, false, ((mkRat (42996597449) 50000000000))⟩,
    ⟨48, false, ((mkRat (165194259297) 200000000000))⟩,
    ⟨79, false, ((mkRat (112058718063) 250000000000))⟩,
    ⟨134, false, ((mkRat (579342497593) 1000000000000))⟩,
    ⟨137, false, ((mkRat (170783) 200000))⟩,
    ⟨147, false, ((mkRat (44670027869) 100000000000))⟩,
    ⟨148, false, ((mkRat (467016029251) 1000000000000))⟩,
    ⟨189, false, ((mkRat (193155282459) 500000000000))⟩,
    ⟨237, false, ((mkRat (44670027869) 100000000000))⟩,
    ⟨247, false, ((mkRat (170783) 200000))⟩,
    ⟨347, false, ((mkRat (29166833089) 40000000000))⟩,
    ⟨379, false, ((mkRat (91901918743) 200000000000))⟩,
    ⟨469, false, ((mkRat (177968706599) 1000000000000))⟩,
    ⟨478, false, ((mkRat (94654940703) 200000000000))⟩,
    ⟨479, false, ((mkRat (2037953539) 12500000000))⟩,
    ⟨29, true, ((mkRat (18391) 40000))⟩,
    ⟨26, false, ((mkRat (378029) 1000000))⟩,
    ⟨129, true, ((mkRat (193129) 500000))⟩,
    ⟨147, true, ((mkRat (61437) 200000))⟩,
    ⟨279, false, ((mkRat (96383) 200000))⟩,
    ⟨46, true, ((mkRat (27679) 100000))⟩,
    ⟨136, false, ((mkRat (62779) 200000))⟩,
    ⟨367, true, ((mkRat (405601) 1000000))⟩,
    ⟨369, true, ((mkRat (110459) 1000000))⟩,
    ⟨38, true, ((mkRat (296571) 1000000))⟩,
    ⟨138, true, ((mkRat (229741) 1000000))⟩,
    ⟨238, true, ((mkRat (117931) 1000000))⟩,
    ⟨348, true, ((mkRat (1991) 12500))⟩,
    ⟨368, true, ((mkRat (20889) 200000))⟩,
    ⟨49, true, ((mkRat (304789) 1000000))⟩,
    ⟨468, true, ((mkRat (4267) 40000))⟩,
    ⟨149, true, ((mkRat (129781) 1000000))⟩,
    ⟨349, true, ((mkRat (20959) 125000))⟩,
    ⟨369, true, ((mkRat (170461) 1000000))⟩,
    ⟨678, true, ((mkRat (30223) 200000))⟩,
    ⟨379, true, ((mkRat (77151) 250000))⟩,
    ⟨169, true, ((mkRat (50271) 500000))⟩,
    ⟨469, true, ((mkRat (48129) 500000))⟩,
    ⟨178, true, ((mkRat (143601) 500000))⟩,
    ⟨136, true, ((mkRat (197393) 1000000))⟩,
    ⟨126, true, ((mkRat (100783) 500000))⟩,
    ⟨146, true, ((mkRat (73541) 500000))⟩,
    ⟨789, true, ((mkRat (74387) 500000))⟩,
    ⟨26, true, ((mkRat (281773) 1000000))⟩,
    ⟨68, true, ((mkRat (52983) 200000))⟩,
    ⟨679, true, ((mkRat (21679) 200000))⟩,
    ⟨678, true, ((mkRat (183077) 1000000))⟩,
    ⟨138, true, ((mkRat (57797) 250000))⟩,
    ⟨467, true, ((mkRat (37233) 125000))⟩,
    ⟨169, true, ((mkRat (104861) 1000000))⟩,
    ⟨369, true, ((mkRat (171939) 1000000))⟩,
    ⟨689, true, ((mkRat (13587) 125000))⟩,
    ⟨29, true, ((mkRat (467773) 1000000))⟩,
    ⟨47, true, ((mkRat (199749) 250000))⟩,
    ⟨37, true, ((mkRat (199749) 250000))⟩,
    ⟨38, true, ((mkRat (298237) 1000000))⟩,
    ⟨49, true, ((mkRat (38623) 125000))⟩,
    ⟨39, true, ((mkRat (146703) 200000))⟩,
    ⟨79, true, ((mkRat (58879) 200000))⟩,
    ⟨89, true, ((mkRat (466611) 1000000))⟩,
    ⟨129, true, ((mkRat (399427) 1000000))⟩,
    ⟨134, true, ((mkRat (17499) 40000))⟩,
    ⟨178, true, ((mkRat (369077) 1000000))⟩,
    ⟨249, true, ((mkRat (141129) 500000))⟩,
    ⟨379, true, ((mkRat (167387) 500000))⟩,
    ⟨36, false, ((mkRat (268339) 500000))⟩,
    ⟨368, true, ((mkRat (130951) 1000000))⟩,
    ⟨467, true, ((mkRat (159131) 500000))⟩,
    ⟨469, true, ((mkRat (97487) 1000000))⟩,
    ⟨689, true, ((mkRat (128503) 1000000))⟩,
    ⟨67, false, ((mkRat (53457) 250000))⟩,
    ⟨146, true, ((mkRat (76411) 500000))⟩,
    ⟨279, true, ((mkRat (308029) 1000000))⟩,
    ⟨789, true, ((mkRat (154823) 1000000))⟩,
    ⟨239, true, ((mkRat (307629) 1000000))⟩,
    ⟨36, true, ((mkRat (236707) 500000))⟩,
    ⟨26, true, ((mkRat (141269) 500000))⟩,
    ⟨19, true, ((mkRat (115503) 500000))⟩,
    ⟨39, false, ((mkRat (8227) 10000))⟩,
    ⟨49, true, ((mkRat (316809) 1000000))⟩,
    ⟨79, false, ((mkRat (431497) 1000000))⟩,
    ⟨379, false, ((mkRat (457383) 1000000))⟩,
    ⟨28, true, ((mkRat (244637) 1000000))⟩,
    ⟨38, true, ((mkRat (155803) 500000))⟩,
    ⟨68, false, ((mkRat (343) 1000))⟩,
    ⟨89, false, ((mkRat (575877) 1000000))⟩,
    ⟨128, true, ((mkRat (191269) 500000))⟩,
    ⟨178, false, ((mkRat (487751) 1000000))⟩,
    ⟨248, true, ((mkRat (428747) 1000000))⟩,
    ⟨348, true, ((mkRat (43801) 250000))⟩,
    ⟨468, true, ((mkRat (27943) 200000))⟩,
    ⟨478, false, ((mkRat (116449) 250000))⟩,
    ⟨789, false, ((mkRat (271383) 1000000))⟩,
    ⟨189, false, ((mkRat (95869) 250000))⟩,
    ⟨349, true, ((mkRat (173543) 1000000))⟩,
    ⟨29, true, ((mkRat (234269) 500000))⟩,
    ⟨39, true, ((mkRat (738353) 1000000))⟩,
    ⟨89, true, ((mkRat (243209) 500000))⟩,
    ⟨148, true, ((mkRat (385537) 1000000))⟩,
    ⟨189, true, ((mkRat (81591) 250000))⟩,
    ⟨249, true, ((mkRat (283487) 1000000))⟩,
    ⟨379, true, ((mkRat (340823) 1000000))⟩,
    ⟨17, true, ((mkRat (471013) 1000000))⟩,
    ⟨16, true, ((mkRat (93817) 500000))⟩,
    ⟨18, true, ((mkRat (74723) 200000))⟩,
    ⟨27, true, ((mkRat (488317) 1000000))⟩,
    ⟨46, true, ((mkRat (145691) 500000))⟩,
    ⟨136, false, ((mkRat (275581) 1000000))⟩,
    ⟨38, true, ((mkRat (6301) 20000))⟩,
    ⟨348, true, ((mkRat (35107) 200000))⟩,
    ⟨238, true, ((mkRat (123287) 1000000))⟩,
    ⟨348, true, ((mkRat (88199) 500000))⟩,
    ⟨49, true, ((mkRat (317959) 1000000))⟩,
    ⟨349, true, ((mkRat (3531) 20000))⟩,
    ⟨268, true, ((mkRat (199821) 1000000))⟩,
    ⟨369, true, ((mkRat (86233) 500000))⟩,
    ⟨469, true, ((mkRat (99169) 1000000))⟩,
    ⟨149, true, ((mkRat (143711) 1000000))⟩,
    ⟨126, true, ((mkRat (108799) 500000))⟩,
    ⟨146, true, ((mkRat (84827) 500000))⟩,
    ⟨136, true, ((mkRat (53357) 250000))⟩,
    ⟨789, true, ((mkRat (181789) 1000000))⟩,
    ⟨26, true, ((mkRat (29701) 100000))⟩,
    ⟨679, true, ((mkRat (55351) 500000))⟩,
    ⟨134, true, ((mkRat (123563) 250000))⟩,
    ⟨68, true, ((mkRat (146311) 500000))⟩,
    ⟨268, true, ((mkRat (207241) 1000000))⟩,
    ⟨169, true, ((mkRat (112393) 1000000))⟩,
    ⟨369, true, ((mkRat (87633) 500000))⟩,
    ⟨13, false, ((mkRat (120589) 200000))⟩,
    ⟨29, true, ((mkRat (48301) 100000))⟩,
    ⟨38, true, ((mkRat (63071) 200000))⟩,
    ⟨49, true, ((mkRat (159389) 500000))⟩,
    ⟨79, true, ((mkRat (148351) 500000))⟩,
    ⟨89, true, ((mkRat (4113) 8000))⟩,
    ⟨129, true, ((mkRat (422991) 1000000))⟩,
    ⟨139, true, ((mkRat (501087) 1000000))⟩,
    ⟨249, true, ((mkRat (285169) 1000000))⟩,
    ⟨478, false, ((mkRat (459773) 1000000))⟩,
    ⟨379, true, ((mkRat (367789) 1000000))⟩,
    ⟨478, true, ((mkRat (367789) 1000000))⟩,
    ⟨24, false, ((mkRat (120589) 200000))⟩,
    ⟨36, false, ((mkRat (8376) 15625))⟩,
    ⟨368, true, ((mkRat (2104) 15625))⟩,
    ⟨469, true, ((mkRat (99581) 1000000))⟩,
    ⟨689, true, ((mkRat (66509) 500000))⟩,
    ⟨67, false, ((mkRat (8019) 40000))⟩,
    ⟨279, true, ((mkRat (7817) 25000))⟩,
    ⟨189, false, ((mkRat (5967) 15625))⟩,
    ⟨36, true, ((mkRat (495139) 1000000))⟩,
    ⟨236, true, ((mkRat (57177) 250000))⟩,
    ⟨467, false, ((mkRat (72861) 200000))⟩,
    ⟨26, true, ((mkRat (4654) 15625))⟩,
    ⟨346, false, ((mkRat (86421) 500000))⟩,
    ⟨19, true, ((mkRat (46923) 200000))⟩,
    ⟨39, false, ((mkRat (102787) 125000))⟩,
    ⟨49, true, ((mkRat (79883) 250000))⟩,
    ⟨79, false, ((mkRat (106479) 250000))⟩,
    ⟨379, false, ((mkRat (454897) 1000000))⟩,
    ⟨38, true, ((mkRat (158179) 500000))⟩,
    ⟨48, false, ((mkRat (825117) 1000000))⟩,
    ⟨29, false, ((mkRat (138053) 250000))⟩,
    ⟨49, false, ((mkRat (114071) 250000))⟩,
    ⟨469, false, ((mkRat (156133) 1000000))⟩,
    ⟨68, false, ((mkRat (338849) 1000000))⟩,
    ⟨89, false, ((mkRat (143287) 250000))⟩,
    ⟨128, true, ((mkRat (38797) 100000))⟩,
    ⟨138, true, ((mkRat (10257) 40000))⟩,
    ⟨178, false, ((mkRat (1943) 4000))⟩,
    ⟨348, true, ((mkRat (22247) 125000))⟩,
    ⟨468, true, ((mkRat (70199) 500000))⟩,
    ⟨189, false, ((mkRat (380089) 1000000))⟩,
    ⟨29, true, ((mkRat (30241) 62500))⟩,
    ⟨26, false, ((mkRat (91553) 250000))⟩,
    ⟨39, true, ((mkRat (152681) 200000))⟩,
    ⟨89, true, ((mkRat (6483) 12500))⟩,
    ⟨148, true, ((mkRat (100763) 250000))⟩,
    ⟨249, true, ((mkRat (285581) 1000000))⟩,
    ⟨478, false, ((mkRat (91639) 200000))⟩,
    ⟨18, true, ((mkRat (98871) 250000))⟩,
    ⟨24, true, ((mkRat (62751) 125000))⟩,
    ⟨27, true, ((mkRat (251851) 500000))⟩,
    ⟨46, true, ((mkRat (60307) 200000))⟩,
    ⟨136, false, ((mkRat (68803) 250000))⟩,
    ⟨38, true, ((mkRat (15971) 50000))⟩,
    ⟨238, true, ((mkRat (24847) 200000))⟩,
    ⟨49, true, ((mkRat (321887) 1000000))⟩,
    ⟨349, true, ((mkRat (44547) 250000))⟩,
    ⟨369, true, ((mkRat (183821) 1000000))⟩,
    ⟨279, true, ((mkRat (82417) 250000))⟩,
    ⟨469, true, ((mkRat (20461) 200000))⟩,
    ⟨126, true, ((mkRat (28287) 125000))⟩,
    ⟨136, true, ((mkRat (1103) 5000))⟩,
    ⟨146, true, ((mkRat (175101) 1000000))⟩,
    ⟨789, true, ((mkRat (19369) 100000))⟩,
    ⟨26, true, ((mkRat (77521) 250000))⟩,
    ⟨679, true, ((mkRat (111077) 1000000))⟩,
    ⟨134, true, ((mkRat (502299) 1000000))⟩,
    ⟨68, true, ((mkRat (293787) 1000000))⟩,
    ⟨169, true, ((mkRat (28947) 250000))⟩,
    ⟨369, true, ((mkRat (184793) 1000000))⟩,
    ⟨13, false, ((mkRat (297449) 500000))⟩,
    ⟨234, true, ((mkRat (454983) 1000000))⟩,
    ⟨29, true, ((mkRat (124021) 250000))⟩,
    ⟨39, true, ((mkRat (193233) 250000))⟩,
    ⟨79, true, ((mkRat (297077) 1000000))⟩,
    ⟨89, true, ((mkRat (103961) 200000))⟩,
    ⟨129, true, ((mkRat (108771) 250000))⟩,
    ⟨139, true, ((mkRat (521181) 1000000))⟩,
    ⟨237, true, ((mkRat (73767) 250000))⟩,
    ⟨249, true, ((mkRat (57661) 200000))⟩,
    ⟨379, true, ((mkRat (37969) 100000))⟩,
    ⟨13, true, ((mkRat (62751) 125000))⟩,
    ⟨24, false, ((mkRat (297449) 500000))⟩,
    ⟨36, false, ((mkRat (264831) 500000))⟩,
    ⟨368, true, ((mkRat (17049) 125000))⟩,
    ⟨467, true, ((mkRat (161541) 500000))⟩,
    ⟨469, true, ((mkRat (25691) 250000))⟩,
    ⟨689, true, ((mkRat (66779) 500000))⟩,
    ⟨67, false, ((mkRat (95833) 500000))⟩,
    ⟨36, true, ((mkRat (100571) 200000))⟩,
    ⟨467, false, ((mkRat (45437) 125000))⟩,
    ⟨346, false, ((mkRat (81643) 500000))⟩,
    ⟨39, false, ((mkRat (41093) 50000))⟩,
    ⟨49, true, ((mkRat (81109) 250000))⟩,
    ⟨79, false, ((mkRat (210541) 500000))⟩,
    ⟨379, false, ((mkRat (452219) 1000000))⟩,
    ⟨29, false, ((mkRat (136883) 250000))⟩,
    ⟨49, false, ((mkRat (110011) 250000))⟩,
    ⟨139, false, ((mkRat (602031) 1000000))⟩,
    ⟨349, false, ((mkRat (256481) 1000000))⟩,
    ⟨469, false, ((mkRat (37171) 250000))⟩,
    ⟨38, true, ((mkRat (323271) 1000000))⟩,
    ⟨68, false, ((mkRat (332101) 1000000))⟩,
    ⟨89, false, ((mkRat (285211) 500000))⟩,
    ⟨128, true, ((mkRat (97789) 250000))⟩,
    ⟨178, false, ((mkRat (48357) 100000))⟩,
    ⟨348, true, ((mkRat (179367) 1000000))⟩,
    ⟨468, true, ((mkRat (35581) 250000))⟩,
    ⟨489, false, ((mkRat (16483) 125000))⟩,
    ⟨189, false, ((mkRat (189211) 500000))⟩,
    ⟨39, true, ((mkRat (97581) 125000))⟩,
    ⟨89, true, ((mkRat (104069) 200000))⟩,
    ⟨249, true, ((mkRat (72191) 250000))⟩,
    ⟨478, false, ((mkRat (114201) 250000))⟩,
    ⟨17, true, ((mkRat (19431) 40000))⟩,
    ⟨19, true, ((mkRat (60151) 250000))⟩,
    ⟨18, true, ((mkRat (103119) 250000))⟩,
    ⟨24, true, ((mkRat (259487) 500000))⟩,
    ⟨27, true, ((mkRat (515899) 1000000))⟩,
    ⟨67, false, ((mkRat (38103) 200000))⟩,
    ⟨123, true, ((mkRat (140559) 500000))⟩,
    ⟨136, false, ((mkRat (134813) 500000))⟩,
    ⟨137, true, ((mkRat (766077) 1000000))⟩,
    ⟨239, true, ((mkRat (331861) 1000000))⟩,
    ⟨367, true, ((mkRat (216259) 500000))⟩,
    ⟨38, true, ((mkRat (324857) 1000000))⟩,
    ⟨138, true, ((mkRat (264727) 1000000))⟩,
    ⟨238, true, ((mkRat (32653) 250000))⟩,
    ⟨49, true, ((mkRat (326713) 1000000))⟩,
    ⟨79, true, ((mkRat (37877) 125000))⟩,
    ⟨279, true, ((mkRat (17577) 50000))⟩,
    ⟨289, true, ((mkRat (266247) 1000000))⟩,
    ⟨469, true, ((mkRat (5227) 50000))⟩,
    ⟨689, true, ((mkRat (26721) 200000))⟩,
    ⟨349, true, ((mkRat (180541) 1000000))⟩,
    ⟨148, true, ((mkRat (411713) 1000000))⟩,
    ⟨136, true, ((mkRat (45593) 200000))⟩,
    ⟨146, true, ((mkRat (180423) 1000000))⟩,
    ⟨789, true, ((mkRat (202979) 1000000))⟩,
    ⟨26, true, ((mkRat (159707) 500000))⟩,
    ⟨167, true, ((mkRat (94047) 1000000))⟩,
    ⟨134, true, ((mkRat (523547) 1000000))⟩,
    ⟨68, true, ((mkRat (300117) 1000000))⟩,
    ⟨369, true, ((mkRat (192347) 1000000))⟩,
    ⟨179, false, ((mkRat (1049) 6250))⟩,
    ⟨289, true, ((mkRat (34407) 125000))⟩,
    ⟨13, false, ((mkRat (11473) 20000))⟩,
    ⟨234, true, ((mkRat (46303) 100000))⟩,
    ⟨29, true, ((mkRat (252707) 500000))⟩,
    ⟨39, true, ((mkRat (394101) 500000))⟩,
    ⟨89, true, ((mkRat (263361) 500000))⟩,
    ⟨147, true, ((mkRat (22727) 62500))⟩,
    ⟨237, true, ((mkRat (60623) 200000))⟩,
    ⟨249, true, ((mkRat (14527) 50000))⟩,
    ⟨379, true, ((mkRat (388979) 1000000))⟩,
    ⟨13, true, ((mkRat (259487) 500000))⟩,
    ⟨24, false, ((mkRat (11473) 20000))⟩,
    ⟨36, false, ((mkRat (526873) 1000000))⟩,
    ⟨136, false, ((mkRat (13081) 50000))⟩,
    ⟨368, true, ((mkRat (13877) 100000))⟩,
    ⟨469, true, ((mkRat (52421) 500000))⟩,
    ⟨689, true, ((mkRat (68109) 500000))⟩,
    ⟨26, true, ((mkRat (319761) 1000000))⟩,
    ⟨67, false, ((mkRat (23059) 125000))⟩,
    ⟨467, true, ((mkRat (163119) 500000))⟩,
    ⟨36, true, ((mkRat (127869) 250000))⟩,
    ⟨39, false, ((mkRat (821549) 1000000))⟩,
    ⟨49, true, ((mkRat (2627) 8000))⟩,
    ⟨79, false, ((mkRat (417503) 1000000))⟩,
    ⟨379, false, ((mkRat (450311) 1000000))⟩,
    ⟨29, false, ((mkRat (16741) 31250))⟩,
    ⟨49, false, ((mkRat (213597) 500000))⟩,
    ⟨139, false, ((mkRat (299267) 500000))⟩,
    ⟨38, true, ((mkRat (163897) 500000))⟩,
    ⟨68, false, ((mkRat (328141) 1000000))⟩,
    ⟨89, false, ((mkRat (113687) 200000))⟩,
    ⟨178, false, ((mkRat (482001) 1000000))⟩,
    ⟨468, true, ((mkRat (71807) 500000))⟩,
    ⟨189, false, ((mkRat (377213) 1000000))⟩,
    ⟨29, true, ((mkRat (505761) 1000000))⟩,
    ⟨26, false, ((mkRat (21857) 62500))⟩,
    ⟨46, false, ((mkRat (46773) 125000))⟩,
    ⟨39, true, ((mkRat (796823) 1000000))⟩,
    ⟨369, false, ((mkRat (217073) 1000000))⟩,
    ⟨89, true, ((mkRat (105867) 200000))⟩,
    ⟨249, true, ((mkRat (145421) 500000))⟩,
    ⟨17, true, ((mkRat (499627) 1000000))⟩,
    ⟨19, true, ((mkRat (124927) 500000))⟩,
    ⟨18, true, ((mkRat (54259) 125000))⟩,
    ⟨24, true, ((mkRat (53239) 100000))⟩,
    ⟨46, true, ((mkRat (78417) 250000))⟩,
    ⟨67, false, ((mkRat (182807) 1000000))⟩,
    ⟨123, true, ((mkRat (73823) 250000))⟩,
    ⟨137, true, ((mkRat (159091) 200000))⟩,
    ⟨138, true, ((mkRat (278517) 1000000))⟩,
    ⟨236, true, ((mkRat (25083) 100000))⟩,
    ⟨367, true, ((mkRat (438631) 1000000))⟩,
    ⟨348, true, ((mkRat (36253) 200000))⟩,
    ⟨38, true, ((mkRat (164787) 500000))⟩,
    ⟨238, true, ((mkRat (134407) 1000000))⟩,
    ⟨124, true, ((mkRat (32881) 100000))⟩,
    ⟨149, true, ((mkRat (159663) 1000000))⟩,
    ⟨369, true, ((mkRat (101361) 500000))⟩,
    ⟨469, true, ((mkRat (54073) 500000))⟩,
    ⟨469, false, ((mkRat (17737) 125000))⟩,
    ⟨678, true, ((mkRat (12863) 62500))⟩,
    ⟨167, true, ((mkRat (18917) 200000))⟩,
    ⟨689, true, ((mkRat (17643) 125000))⟩,
    ⟨178, true, ((mkRat (402921) 1000000))⟩,
    ⟨128, true, ((mkRat (402597) 1000000))⟩,
    ⟨136, true, ((mkRat (236929) 1000000))⟩,
    ⟨167, true, ((mkRat (105693) 1000000))⟩,
    ⟨26, true, ((mkRat (330969) 1000000))⟩,
    ⟨678, true, ((mkRat (21333) 100000))⟩,
    ⟨467, true, ((mkRat (333617) 1000000))⟩,
    ⟨167, true, ((mkRat (55189) 500000))⟩,
    ⟨134, true, ((mkRat (269969) 500000))⟩,
    ⟨68, true, ((mkRat (152911) 500000))⟩,
    ⟨169, true, ((mkRat (63961) 500000))⟩,
    ⟨24, true, ((mkRat (534291) 1000000))⟩,
    ⟨39, true, ((mkRat (403599) 500000))⟩,
    ⟨38, true, ((mkRat (331763) 1000000))⟩,
    ⟨89, true, ((mkRat (269983) 500000))⟩,
    ⟨139, true, ((mkRat (567573) 1000000))⟩,
    ⟨179, true, ((mkRat (102637) 1000000))⟩,
    ⟨138, true, ((mkRat (1771) 6250))⟩,
    ⟨178, true, ((mkRat (104177) 250000))⟩,
    ⟨13, true, ((mkRat (534291) 1000000))⟩,
    ⟨36, false, ((mkRat (260081) 500000))⟩,
    ⟨689, true, ((mkRat (143767) 1000000))⟩,
    ⟨178, false, ((mkRat (95511) 200000))⟩,
    ⟨189, false, ((mkRat (37571) 100000))⟩,
    ⟨36, true, ((mkRat (263473) 500000))⟩]
theorem mmpm_node_rmmpppmmmEndRecords_eq : mmpm_node_rmmpppmmmEndRecords = mmpm_node_rmmpppmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppmmmEndArea0_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea1_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea2_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea3_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea4_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea5_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea6_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea7_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea8_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea9_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea10_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea11_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea12_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea13_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea14_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea15_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea16_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea17_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea18_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea19_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea20_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea21_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea22_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea23_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea24_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea25_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea26_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea27_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea28_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea29_checked :
    mmpm_node_rmmpppmmmEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 mmpm_node_rmmpppmmmEndRecords (348,1) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmmEndArea_checked :
    mmpm_node_rmmpppmmmEnd.area.check .mmpm mmpm_node_rmmpppmmmEndInput mmpm_node_rmmpppmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 1)] mmpm_node_rmmpppmmmEndRecords_eq (by decide +kernel) mmpm_node_rmmpppmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmmmEndArea0_checked, mmpm_node_rmmpppmmmEndArea1_checked, mmpm_node_rmmpppmmmEndArea2_checked, mmpm_node_rmmpppmmmEndArea3_checked, mmpm_node_rmmpppmmmEndArea4_checked, mmpm_node_rmmpppmmmEndArea5_checked, mmpm_node_rmmpppmmmEndArea6_checked, mmpm_node_rmmpppmmmEndArea7_checked, mmpm_node_rmmpppmmmEndArea8_checked, mmpm_node_rmmpppmmmEndArea9_checked, mmpm_node_rmmpppmmmEndArea10_checked, mmpm_node_rmmpppmmmEndArea11_checked, mmpm_node_rmmpppmmmEndArea12_checked, mmpm_node_rmmpppmmmEndArea13_checked, mmpm_node_rmmpppmmmEndArea14_checked, mmpm_node_rmmpppmmmEndArea15_checked, mmpm_node_rmmpppmmmEndArea16_checked, mmpm_node_rmmpppmmmEndArea17_checked, mmpm_node_rmmpppmmmEndArea18_checked, mmpm_node_rmmpppmmmEndArea19_checked, mmpm_node_rmmpppmmmEndArea20_checked, mmpm_node_rmmpppmmmEndArea21_checked, mmpm_node_rmmpppmmmEndArea22_checked, mmpm_node_rmmpppmmmEndArea23_checked, mmpm_node_rmmpppmmmEndArea24_checked, mmpm_node_rmmpppmmmEndArea25_checked, mmpm_node_rmmpppmmmEndArea26_checked, mmpm_node_rmmpppmmmEndArea27_checked, mmpm_node_rmmpppmmmEndArea28_checked, mmpm_node_rmmpppmmmEndArea29_checked]

theorem mmpm_node_rmmpppmmmEnd_checked : mmpm_node_rmmpppmmmEnd.check .mmpm mmpm_node_rmmpppmmmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmpppmmmEndSigns_checked mmpm_node_rmmpppmmmEndArea_checked
  rw [← mmpm_node_rmmpppmmmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmpppmmm : Branch :=
  .refine mmpm_node_rmmpppmmmStage0 (.area mmpm_node_rmmpppmmmEnd)

theorem mmpm_node_rmmpppmmm_checked : mmpm_node_rmmpppmmm.check .mmpm [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))] (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmpppmmmStage0.check .mmpm mmpm_node_rmmpppmmmStage0Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) && (mmpm_node_rmmpppmmmEnd.check .mmpm mmpm_node_rmmpppmmmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmpppmmmStage0_checked, mmpm_node_rmmpppmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
