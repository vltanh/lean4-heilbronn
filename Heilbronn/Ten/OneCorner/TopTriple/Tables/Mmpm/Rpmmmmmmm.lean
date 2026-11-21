module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmmmm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11889439313) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-4769391337) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-3818151639) 7812500000)),
    .box (0, 4, 6) false ((mkRat (-23313257701) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-3334933311) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-107232932361) 500000000000)),
    .box (0, 7, 8) false ((mkRat (52210447481) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (-365045893) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-96180921133) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-72868434133) 500000000000)),
    .box (1, 3, 8) true ((mkRat (56121594973) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-700369711) 200000000000)),
    .box (1, 6, 7) true ((mkRat (4492940127) 250000000000)),
    .box (1, 6, 9) true ((mkRat (26636321213) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-46146597337) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-4725948543) 50000000000)),
    .box (2, 4, 9) false ((mkRat (7178667727) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-3302354913) 62500000000)),
    .box (2, 8, 9) true ((mkRat (31466929319) 500000000000)),
    .box (3, 6, 8) false ((mkRat (8019266773) 125000000000)),
    .box (4, 6, 9) true ((mkRat (5179495289) 62500000000)),
    .box (6, 8, 9) true ((mkRat (3182724781) 62500000000)),
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (992172923857) 1000000000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (9084334451) 50000000000))),
    (.floor (0, 1, 3) false, ((mkRat (88807) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (122820081) 312500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (102293) 250000))),
    (.floor (0, 2, 6) true, ((mkRat (24910698239) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (59420936863) 62500000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (4769391337) 25000000000))),
    (.floor (0, 4, 7) false, ((mkRat (334169) 500000))),
    (.floor (0, 4, 8) false, ((mkRat (3334933311) 6250000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (12874602901) 100000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (78602347331) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (745085060533) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (912637) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (912637) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (23191730463) 125000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (816409) 1000000))),
    (.cap (0, 2, 9) true .box, ((mkRat (716259291561) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494196018737) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1404958321) 1562500000))),
    (.cap (0, 4, 7) false .box, ((mkRat (454823939193) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (21371931741) 25000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (74409176251) 125000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (341342749) 625000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (158049571367) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (983960939467) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (709518412141) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (886087) 1000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (119330163267) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (8258211889) 12500000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (134152833869) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449049) 500000))),
    (.cap (2, 4, 9) false .box, ((mkRat (52077288183) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (397896481263) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (105505493003) 200000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (13602143259) 25000000000)))], #[⟨.relation (.fan (0, 2, 9) 6), [34, 6, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (142821) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [51, 38, 15], ⟨areaIndex (0, 3, 8), false, ((mkRat (263587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [8, 13, 9, 12, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (75331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [31, 68, 34, 5, 64], ⟨areaIndex (0, 2, 6), true, ((mkRat (1551) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 70, 22, 7, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (61417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (183389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [37, 23, 39, 21, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (68109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 74, 40, 23, 66], ⟨areaIndex (1, 3, 8), true, ((mkRat (73181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [36, 40, 37, 38, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (138743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [36, 2, 25, 7, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (168153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [42, 2, 26, 11, 54], ⟨areaIndex (1, 4, 8), true, ((mkRat (24473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [31, 7, 72, 5, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (20991) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [33, 10, 41, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (124997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [76, 80, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (144001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [36, 28, 39, 25, 59], ⟨areaIndex (4, 7, 9), true, ((mkRat (51061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 17, 40, 15, 69], ⟨areaIndex (7, 8, 9), true, ((mkRat (49219) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 79, 76, 12, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (178219) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [31, 16, 34, 10, 33, 12, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (29627) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [12, 75, 15, 22, 13, 23, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (22813) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [82, 22, 39, 24, 81, 27, 65], ⟨areaIndex (1, 6, 9), true, ((mkRat (3801) 40000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [76, 28, 42, 23, 40, 25, 60], ⟨areaIndex (3, 4, 9), true, ((mkRat (28859) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 31, 22, 5, 84, 18, 61], ⟨areaIndex (0, 1, 6), true, ((mkRat (30967) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 88, 28, 7, 16, 77, 65], ⟨areaIndex (0, 1, 9), true, ((mkRat (101011) 500000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [23, 42, 39, 78, 28, 76, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (192537) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 2 3 4 7), [73, 43, 36, 34, 29, 85, 63], ⟨areaIndex (3, 6, 9), true, ((mkRat (146661) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 82, 73, 16, 5, 39, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (159619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [73, 47, 50], ⟨areaIndex (0, 2, 4), false, ((mkRat (201787) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [29, 47, 51], ⟨areaIndex (0, 2, 7), false, ((mkRat (201427) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 71, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (969) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [36, 7, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (745561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [36, 7, 52], ⟨areaIndex (0, 3, 7), true, ((mkRat (735087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [76, 7, 53], ⟨areaIndex (0, 3, 8), true, ((mkRat (1173) 5000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (60013) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [34, 19, 87], ⟨areaIndex (1, 2, 9), true, ((mkRat (11241) 40000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 87, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (11241) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [31, 34, 85], ⟨areaIndex (2, 4, 9), true, ((mkRat (76127) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 83], ⟨areaIndex (3, 7, 9), true, ((mkRat (142219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [45, 22, 84, 89, 7, 77], ⟨areaIndex (3, 4, 6), true, ((mkRat (129719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [46, 28, 16, 90, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (816657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [49, 34, 14, 71, 98, 29, 104], ⟨areaIndex (3, 6, 7), true, ((mkRat (8479) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [49, 34, 14, 71, 99, 30, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (22277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 7, 8, true⟩, [49, 34, 14, 71, 100, 35, 83], ⟨areaIndex (6, 7, 8), true, ((mkRat (120827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [50, 105, 79, 84, 17, 40, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (117411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 107, 12, 84, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (49221) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [51, 38, 100, 99, 51], ⟨areaIndex (0, 3, 8), false, ((mkRat (506109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [51, 38, 100, 99, 97, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (77177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [51, 38, 100, 99, 16, 104], ⟨areaIndex (7, 8, 9), true, ((mkRat (104539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [106, 92, 14, 84, 2, 77, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (50779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [55, 109, 13, 12, 4, 29, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (1948) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [56, 116, 22, 19, 26, 103, 88], ⟨areaIndex (4, 6, 9), true, ((mkRat (131659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [57, 93, 28, 101, 45, 4, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (813743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 104, 28, 91, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (25673) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [63, 119, 93, 103, 94, 95], ⟨areaIndex (0, 2, 9), false, ((mkRat (11162) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 119, 93, 103, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (496337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [64, 117, 34, 31, 5, 96], ⟨areaIndex (0, 2, 6), true, ((mkRat (32111) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [64, 117, 34, 31, 32, 93], ⟨areaIndex (2, 6, 7), true, ((mkRat (152439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [64, 117, 34, 31, 29, 36, 104], ⟨areaIndex (3, 6, 7), true, ((mkRat (177041) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [64, 117, 34, 31, 35, 113, 114], ⟨areaIndex (6, 7, 8), true, ((mkRat (133581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 119, 104, 88, 22, 115, 102], ⟨areaIndex (1, 6, 9), true, ((mkRat (130151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 7, false⟩, [121, 114, 40, 38, 51, 16], ⟨areaIndex (0, 7, 8), false, ((mkRat (544787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [121, 114, 40, 38, 23, 91], ⟨areaIndex (1, 3, 8), true, ((mkRat (5191) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [121, 114, 40, 38, 22, 102, 126], ⟨areaIndex (1, 6, 8), true, ((mkRat (135191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [121, 114, 40, 38, 36, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (157073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [67, 114, 42, 119, 77, 23, 128], ⟨areaIndex (1, 3, 9), true, ((mkRat (51347) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [67, 114, 42, 119, 115, 102, 129], ⟨areaIndex (1, 6, 9), true, ((mkRat (69291) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [67, 114, 42, 119, 36, 130], ⟨areaIndex (3, 4, 9), true, ((mkRat (148271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [67, 114, 42, 119, 105, 124, 108], ⟨areaIndex (3, 6, 9), true, ((mkRat (156391) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [104, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (166163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 122, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (78611) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 125], ⟨areaIndex (0, 7, 8), true, ((mkRat (319581) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 110], ⟨areaIndex (0, 8, 9), true, ((mkRat (303411) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 132, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (162291) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 117], ⟨areaIndex (2, 4, 9), true, ((mkRat (317659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [98, 2, 97, 1, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (404109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [31, 136, 34, 5, 64], ⟨areaIndex (0, 2, 6), true, ((mkRat (129223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 123, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (93717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [32, 34, 31, 135, 64], ⟨areaIndex (2, 6, 7), true, ((mkRat (19201) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [130, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (128099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [36, 22, 124, 77, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (140033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [73, 38, 29, 130, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (24483) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [36, 40, 133, 38, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (78909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [133, 2, 26, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (85849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [140, 97, 119, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (77623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [148, 150, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (160747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [36, 12, 124, 97, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (36537) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 137, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (323771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 138, 40, 137, 112], ⟨areaIndex (7, 8, 9), true, ((mkRat (114477) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 111, 148, 12, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (93833) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [31, 16, 34, 97, 140, 12, 95], ⟨areaIndex (4, 6, 9), true, ((mkRat (66729) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 154, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (309801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 142, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (315223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 137], ⟨areaIndex (0, 3, 8), false, ((mkRat (486593) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [147, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (70983) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [31, 34, 156], ⟨areaIndex (2, 4, 9), true, ((mkRat (159729) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 154], ⟨areaIndex (3, 7, 9), true, ((mkRat (300477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [120, 34, 14, 142, 145, 147, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (14361) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 124, 12, 155, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (126969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 137, 145, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (678499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [51, 38, 137, 145, 16, 162], ⟨areaIndex (7, 8, 9), true, ((mkRat (116413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [118, 134, 14, 155, 2, 149, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (50997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [127, 125, 13, 12, 4, 160, 147], ⟨areaIndex (2, 3, 6), true, ((mkRat (25287) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [56, 168, 22, 143, 26, 161, 151], ⟨areaIndex (4, 6, 9), true, ((mkRat (34089) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 162, 28, 131, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (16259) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 162, 28, 131, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (13047) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [63, 152, 144, 31, 0, 2, 141], ⟨areaIndex (0, 1, 6), true, ((mkRat (10081) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 2, false⟩, [63, 152, 144, 31, 18, 20], ⟨areaIndex (1, 2, 6), true, ((mkRat (18777) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 171, 135, 161, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (120651) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [64, 169, 34, 31, 5, 158], ⟨areaIndex (0, 2, 6), true, ((mkRat (64681) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [64, 169, 34, 31, 160, 36, 162], ⟨areaIndex (3, 6, 7), true, ((mkRat (90029) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [64, 169, 34, 31, 35, 153, 166], ⟨areaIndex (6, 7, 8), true, ((mkRat (17299) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [65, 153, 38, 148, 51, 97], ⟨areaIndex (0, 7, 8), false, ((mkRat (528643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 153, 38, 148, 73, 160], ⟨areaIndex (2, 3, 8), true, ((mkRat (99171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [65, 171, 162, 151, 22, 167, 139], ⟨areaIndex (1, 6, 9), true, ((mkRat (71587) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [174, 166, 40, 38, 23, 131], ⟨areaIndex (1, 3, 8), true, ((mkRat (18321) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [174, 166, 40, 38, 22, 139, 180], ⟨areaIndex (1, 6, 8), true, ((mkRat (29459) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [174, 166, 40, 38, 168, 144, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (14093) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [174, 166, 40, 38, 36, 151], ⟨areaIndex (3, 4, 8), true, ((mkRat (164713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [67, 166, 42, 171, 149, 23, 181], ⟨areaIndex (1, 3, 9), true, ((mkRat (131591) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [67, 166, 42, 171, 167, 139, 182], ⟨areaIndex (1, 6, 9), true, ((mkRat (148731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [67, 166, 42, 171, 146, 176, 163], ⟨areaIndex (3, 6, 9), true, ((mkRat (20273) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [162, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (175533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [182, 172, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (401591) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 175, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (157681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 177], ⟨areaIndex (0, 7, 8), true, ((mkRat (40549) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 186, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (334731) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [179, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (285171) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 169], ⟨areaIndex (2, 4, 9), true, ((mkRat (80589) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 184, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (3363) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [31, 190, 34, 5, 64], ⟨areaIndex (0, 2, 6), true, ((mkRat (129387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [193, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (186651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [184, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (52651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [36, 22, 176, 149, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (142619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [197, 38, 193, 184, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (2053) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [151, 2, 26, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (173647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [194, 97, 171, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (315159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [184, 202, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (164151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 191, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (81871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 157, 40, 191, 159], ⟨areaIndex (7, 8, 9), true, ((mkRat (12121) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 164, 184, 12, 195], ⟨areaIndex (0, 3, 6), true, ((mkRat (96153) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [182, 5, 13, 18, 189, 31, 165], ⟨areaIndex (0, 1, 6), true, ((mkRat (80759) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [141, 203, 28, 7, 16, 201, 65], ⟨areaIndex (0, 1, 9), true, ((mkRat (214757) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 205, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (63569) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [22, 206, 207], ⟨areaIndex (0, 1, 3), true, ((mkRat (55853) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [197, 47, 50], ⟨areaIndex (0, 2, 4), false, ((mkRat (50039) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [193, 47, 51], ⟨areaIndex (0, 2, 7), false, ((mkRat (799537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 196, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (315387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 191], ⟨areaIndex (0, 3, 8), false, ((mkRat (240891) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [200, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (5773) 20000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 205], ⟨areaIndex (3, 7, 9), true, ((mkRat (30721) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 2, true⟩, [46, 28, 16, 208, 44, 212], ⟨areaIndex (0, 2, 9), false, ((mkRat (356257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [217, 34, 14, 196, 198, 200, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (116481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 176, 12, 206, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (51557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 191, 198, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (677229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [170, 187, 14, 206, 2, 201, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (4089) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [178, 177, 13, 12, 4, 215, 200], ⟨areaIndex (2, 3, 6), true, ((mkRat (32279) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 183, 182, 173, 26, 194, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (140613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 216, 28, 185, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (203213) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [59, 216, 28, 185, 2, 50, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (590081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 216, 28, 185, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (517167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 216, 28, 185, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (52541) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [61, 199, 31, 222, 0, 210, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (5061) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [63, 227, 188, 194, 211, 212], ⟨areaIndex (0, 2, 9), false, ((mkRat (706557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 227, 188, 194, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (59979) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [226, 223, 34, 31, 5, 213], ⟨areaIndex (0, 2, 6), true, ((mkRat (65147) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [226, 223, 34, 31, 32, 188], ⟨areaIndex (2, 6, 7), true, ((mkRat (39091) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [226, 223, 34, 31, 215, 36, 216], ⟨areaIndex (3, 6, 7), true, ((mkRat (364879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [226, 223, 34, 31, 35, 204, 205], ⟨areaIndex (6, 7, 8), true, ((mkRat (140239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [65, 204, 38, 184, 51, 97], ⟨areaIndex (0, 7, 8), false, ((mkRat (130213) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 204, 38, 184, 197, 215], ⟨areaIndex (2, 3, 8), true, ((mkRat (10337) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [230, 205, 40, 38, 23, 185], ⟨areaIndex (1, 3, 8), true, ((mkRat (92759) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [230, 205, 40, 38, 22, 192, 186], ⟨areaIndex (1, 6, 8), true, ((mkRat (150653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [230, 205, 40, 38, 222, 232, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (28601) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [230, 205, 40, 38, 36, 203], ⟨areaIndex (3, 4, 8), true, ((mkRat (41581) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [195, 205, 42, 227, 201, 23, 237], ⟨areaIndex (1, 3, 9), true, ((mkRat (265901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [195, 205, 42, 227, 221, 192, 238], ⟨areaIndex (1, 6, 9), true, ((mkRat (37967) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [195, 205, 42, 227, 199, 233, 218], ⟨areaIndex (3, 6, 9), true, ((mkRat (165301) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [216, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (89733) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [238, 228, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (81121) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 231, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (158147) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 234], ⟨areaIndex (0, 7, 8), true, ((mkRat (326239) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 242, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (84467) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [236, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (28937) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 223], ⟨areaIndex (2, 4, 9), true, ((mkRat (326613) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 240, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (536469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [31, 246, 34, 5, 226], ⟨areaIndex (0, 2, 6), true, ((mkRat (130457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 232, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (2357) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [249, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (188871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [240, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (264743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [36, 22, 233, 201, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (18043) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [254, 38, 249, 240, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (6539) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [203, 2, 26, 7, 225], ⟨areaIndex (1, 3, 4), true, ((mkRat (5491) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [250, 97, 227, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (159507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [240, 259, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (33099) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 247, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (328909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 209, 40, 247, 214], ⟨areaIndex (7, 8, 9), true, ((mkRat (124329) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 219, 240, 12, 251], ⟨areaIndex (0, 3, 6), true, ((mkRat (19383) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [238, 5, 13, 18, 245, 31, 220], ⟨areaIndex (0, 1, 6), true, ((mkRat (164401) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 262, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (321571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [254, 47, 50], ⟨areaIndex (0, 2, 4), false, ((mkRat (99523) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [249, 47, 51], ⟨areaIndex (0, 2, 7), false, ((mkRat (397669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 252, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (316457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 247], ⟨areaIndex (0, 3, 8), false, ((mkRat (95987) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [257, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (4541) 15625))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 262], ⟨areaIndex (3, 7, 9), true, ((mkRat (310329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [229, 34, 14, 252, 255, 257, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (23427) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 233, 12, 263, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (259049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 247, 255, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (676741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [224, 243, 14, 263, 2, 258, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (102463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [235, 234, 13, 12, 4, 270, 257], ⟨areaIndex (2, 3, 6), true, ((mkRat (130361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 239, 238, 253, 26, 250, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (142603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 271, 28, 241, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (812811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [59, 271, 28, 241, 2, 50, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (586033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 271, 28, 241, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (32097) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 271, 28, 241, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (10541) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [63, 281, 244, 250, 266, 267], ⟨areaIndex (0, 2, 9), false, ((mkRat (702429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 281, 244, 250, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (237983) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [280, 277, 34, 31, 5, 268], ⟨areaIndex (0, 2, 6), true, ((mkRat (26281) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [280, 277, 34, 31, 32, 244], ⟨areaIndex (2, 6, 7), true, ((mkRat (158177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [280, 277, 34, 31, 270, 36, 271], ⟨areaIndex (3, 6, 7), true, ((mkRat (9181) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [280, 277, 34, 31, 35, 261, 262], ⟨areaIndex (6, 7, 8), true, ((mkRat (70697) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [65, 261, 38, 240, 51, 97], ⟨areaIndex (0, 7, 8), false, ((mkRat (64879) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 261, 38, 240, 254, 270], ⟨areaIndex (2, 3, 8), true, ((mkRat (52443) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [283, 262, 40, 38, 23, 241], ⟨areaIndex (1, 3, 8), true, ((mkRat (187557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [283, 262, 40, 38, 22, 248, 242], ⟨areaIndex (1, 6, 8), true, ((mkRat (152347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [283, 262, 40, 38, 276, 285, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (57747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [283, 262, 40, 38, 36, 260], ⟨areaIndex (3, 4, 8), true, ((mkRat (83969) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [251, 262, 42, 281, 258, 23, 290], ⟨areaIndex (1, 3, 9), true, ((mkRat (267887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [251, 262, 42, 281, 275, 248, 291], ⟨areaIndex (1, 6, 9), true, ((mkRat (153073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [251, 262, 42, 281, 256, 286, 272], ⟨areaIndex (3, 6, 9), true, ((mkRat (166797) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [271, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (22661) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [291, 264, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (102437) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 284, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (63481) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 287], ⟨areaIndex (0, 7, 8), true, ((mkRat (163697) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 295, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (339073) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [289, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (145443) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 277], ⟨areaIndex (2, 4, 9), true, ((mkRat (328603) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 293, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (106971) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [31, 299, 34, 5, 280], ⟨areaIndex (0, 2, 6), true, ((mkRat (131577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 285, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (4727) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [302, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (75869) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [293, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (133117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [36, 22, 286, 258, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (145663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [307, 38, 302, 293, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (52859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [260, 2, 26, 7, 279], ⟨areaIndex (1, 3, 4), true, ((mkRat (177139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [303, 97, 281, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (20051) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [293, 312, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (166451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 300, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (329801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 265, 40, 300, 269], ⟨areaIndex (7, 8, 9), true, ((mkRat (125753) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 273, 293, 12, 304], ⟨areaIndex (0, 3, 6), true, ((mkRat (38983) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [291, 5, 13, 18, 298, 31, 274], ⟨areaIndex (0, 1, 6), true, ((mkRat (166113) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 315, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (40409) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [307, 47, 50], ⟨areaIndex (0, 2, 4), false, ((mkRat (794581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [302, 47, 51], ⟨areaIndex (0, 2, 7), false, ((mkRat (396911) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 305, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (317577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 300], ⟨areaIndex (0, 3, 8), false, ((mkRat (23939) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [310, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (145859) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 315], ⟨areaIndex (3, 7, 9), true, ((mkRat (311753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [282, 34, 14, 305, 308, 310, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (117619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 286, 12, 316, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (259949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 300, 308, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (169109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [278, 296, 14, 316, 2, 311, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (51313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [288, 287, 13, 12, 4, 323, 310], ⟨areaIndex (2, 3, 6), true, ((mkRat (26177) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 292, 291, 306, 26, 303, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (35897) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 324, 28, 294, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (812781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [59, 324, 28, 294, 2, 50, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (584119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 324, 28, 294, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (255951) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 324, 28, 294, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (105559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [63, 334, 297, 303, 319, 320], ⟨areaIndex (0, 2, 9), false, ((mkRat (43807) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 334, 297, 303, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (474159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [333, 330, 34, 31, 5, 321], ⟨areaIndex (0, 2, 6), true, ((mkRat (2063) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [333, 330, 34, 31, 32, 297], ⟨areaIndex (2, 6, 7), true, ((mkRat (79509) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [333, 330, 34, 31, 323, 36, 324], ⟨areaIndex (3, 6, 7), true, ((mkRat (184221) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [333, 330, 34, 31, 35, 314, 315], ⟨areaIndex (6, 7, 8), true, ((mkRat (141971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [65, 314, 38, 293, 51, 97], ⟨areaIndex (0, 7, 8), false, ((mkRat (64651) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 314, 38, 293, 307, 323], ⟨areaIndex (2, 3, 8), true, ((mkRat (105893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [336, 315, 40, 38, 23, 294], ⟨areaIndex (1, 3, 8), true, ((mkRat (188661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [336, 315, 40, 38, 22, 301, 295], ⟨areaIndex (1, 6, 8), true, ((mkRat (76523) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [336, 315, 40, 38, 329, 338, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (28999) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [336, 315, 40, 38, 36, 313], ⟨areaIndex (3, 4, 8), true, ((mkRat (84383) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [304, 315, 42, 334, 311, 23, 343], ⟨areaIndex (1, 3, 9), true, ((mkRat (67321) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [304, 315, 42, 334, 328, 301, 344], ⟨areaIndex (1, 6, 9), true, ((mkRat (15369) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [304, 315, 42, 334, 309, 339, 325], ⟨areaIndex (3, 6, 9), true, ((mkRat (6713) 40000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [324, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (4553) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [344, 317, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (412159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 337, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (19877) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 340], ⟨areaIndex (0, 7, 8), true, ((mkRat (327971) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 348, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (33969) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [342, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (291893) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 330], ⟨areaIndex (2, 4, 9), true, ((mkRat (82397) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 346, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (534027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [31, 352, 34, 5, 333], ⟨areaIndex (0, 2, 6), true, ((mkRat (26423) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 338, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (94661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [355, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (38041) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [346, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (266999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [36, 22, 339, 311, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (29299) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [360, 38, 355, 346, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (106359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [313, 2, 26, 7, 332], ⟨areaIndex (1, 3, 4), true, ((mkRat (177871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [356, 97, 334, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (321701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [346, 365, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (20867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 353, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (165123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 318, 40, 353, 322], ⟨areaIndex (7, 8, 9), true, ((mkRat (126499) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 326, 346, 12, 357], ⟨areaIndex (0, 3, 6), true, ((mkRat (195519) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [344, 5, 13, 18, 351, 31, 327], ⟨areaIndex (0, 1, 6), true, ((mkRat (166943) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 368, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (324163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [360, 47, 50], ⟨areaIndex (0, 2, 4), false, ((mkRat (198379) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [355, 47, 51], ⟨areaIndex (0, 2, 7), false, ((mkRat (158563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 358, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (63623) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 353], ⟨areaIndex (0, 3, 8), false, ((mkRat (478203) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [363, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (292359) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 368], ⟨areaIndex (3, 7, 9), true, ((mkRat (312499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [335, 34, 14, 358, 361, 363, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (117859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 339, 12, 369, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (5209) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 353, 361, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (169071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [331, 349, 14, 369, 2, 364, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (102711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [341, 340, 13, 12, 4, 376, 363], ⟨areaIndex (2, 3, 6), true, ((mkRat (131249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 345, 344, 359, 26, 356, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (4501) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 377, 28, 347, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (812759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [59, 377, 28, 347, 2, 50, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (145771) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 377, 28, 347, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (511037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 377, 28, 347, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (105637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 2, true⟩, [63, 387, 350, 356, 372, 373], ⟨areaIndex (0, 2, 9), false, ((mkRat (699923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 387, 350, 356, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (29579) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [386, 383, 34, 31, 5, 374], ⟨areaIndex (0, 2, 6), true, ((mkRat (132353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [386, 383, 34, 31, 32, 350], ⟨areaIndex (2, 6, 7), true, ((mkRat (79719) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [386, 383, 34, 31, 376, 36, 377], ⟨areaIndex (3, 6, 7), true, ((mkRat (73823) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [386, 383, 34, 31, 35, 367, 368], ⟨areaIndex (6, 7, 8), true, ((mkRat (14227) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [65, 367, 38, 346, 51, 97], ⟨areaIndex (0, 7, 8), false, ((mkRat (516273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 367, 38, 346, 360, 376], ⟨areaIndex (2, 3, 8), true, ((mkRat (106457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [389, 368, 40, 38, 23, 347], ⟨areaIndex (1, 3, 8), true, ((mkRat (47323) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [389, 368, 40, 38, 22, 354, 348], ⟨areaIndex (1, 6, 8), true, ((mkRat (76701) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [389, 368, 40, 38, 382, 391, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (116279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [389, 368, 40, 38, 36, 366], ⟨areaIndex (3, 4, 8), true, ((mkRat (8459) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [357, 368, 42, 387, 364, 23, 396], ⟨areaIndex (1, 3, 9), true, ((mkRat (270013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [357, 368, 42, 387, 381, 354, 397], ⟨areaIndex (1, 6, 9), true, ((mkRat (154007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [357, 368, 42, 387, 362, 392, 378], ⟨areaIndex (3, 6, 9), true, ((mkRat (84199) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [377, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (45639) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [397, 370, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (82669) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 390, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (318353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 393], ⟨areaIndex (0, 7, 8), true, ((mkRat (32827) 100000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 401, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (340007) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [395, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (292457) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 383], ⟨areaIndex (2, 4, 9), true, ((mkRat (20627) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 399, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (533613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [31, 405, 34, 5, 386], ⟨areaIndex (0, 2, 6), true, ((mkRat (132397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 391, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (94721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [408, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (190503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [399, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (267381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [36, 22, 392, 364, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (73467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [413, 38, 408, 399, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (1067) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [366, 2, 26, 7, 385], ⟨areaIndex (1, 3, 4), true, ((mkRat (22283) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [409, 97, 387, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (64421) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [399, 418, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (41793) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 406, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (330477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 371, 40, 406, 375], ⟨areaIndex (7, 8, 9), true, ((mkRat (126883) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 379, 399, 12, 410], ⟨areaIndex (0, 3, 6), true, ((mkRat (19583) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [397, 5, 13, 18, 404, 31, 380], ⟨areaIndex (0, 1, 6), true, ((mkRat (167359) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 421, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (162311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 406], ⟨areaIndex (0, 3, 8), false, ((mkRat (29869) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [416, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (2927) 10000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 421], ⟨areaIndex (3, 7, 9), true, ((mkRat (312883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [388, 34, 14, 411, 414, 416, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (11799) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 392, 12, 422, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (260707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 406, 414, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (135241) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [384, 402, 14, 422, 2, 417, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (25689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [394, 393, 13, 12, 4, 426, 416], ⟨areaIndex (2, 3, 6), true, ((mkRat (131441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 398, 397, 412, 26, 409, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (144247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 427, 28, 400, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (203187) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [59, 427, 28, 400, 2, 50, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (582551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 427, 28, 400, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (7978) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 427, 28, 400, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (52839) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 437, 403, 409, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (472859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [436, 433, 34, 31, 32, 403], ⟨areaIndex (2, 6, 7), true, ((mkRat (159657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [436, 433, 34, 31, 426, 36, 427], ⟨areaIndex (3, 6, 7), true, ((mkRat (369469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [436, 433, 34, 31, 35, 420, 421], ⟨areaIndex (6, 7, 8), true, ((mkRat (5697) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [65, 420, 38, 399, 51, 97], ⟨areaIndex (0, 7, 8), false, ((mkRat (103161) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 420, 38, 399, 413, 426], ⟨areaIndex (2, 3, 8), true, ((mkRat (1668) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [438, 421, 40, 38, 23, 400], ⟨areaIndex (1, 3, 8), true, ((mkRat (94799) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [438, 421, 40, 38, 22, 407, 401], ⟨areaIndex (1, 6, 8), true, ((mkRat (76789) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [438, 421, 40, 38, 432, 439, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (14553) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [438, 421, 40, 38, 36, 419], ⟨areaIndex (3, 4, 8), true, ((mkRat (169371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [410, 421, 42, 437, 417, 23, 444], ⟨areaIndex (1, 3, 9), true, ((mkRat (33799) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [410, 421, 42, 437, 431, 407, 445], ⟨areaIndex (1, 6, 9), true, ((mkRat (154169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [410, 421, 42, 437, 415, 440, 428], ⟨areaIndex (3, 6, 9), true, ((mkRat (1687) 10000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [427, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (9139) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [445, 423, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (413937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 441], ⟨areaIndex (0, 7, 8), true, ((mkRat (13137) 40000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 449, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (340169) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [443, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (18297) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 433], ⟨areaIndex (2, 4, 9), true, ((mkRat (330247) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 447, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (266711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 439, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (2961) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [455, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (190659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [447, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (133779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [459, 38, 455, 447, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (106869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [419, 2, 26, 7, 435], ⟨areaIndex (1, 3, 4), true, ((mkRat (35693) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [456, 97, 437, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (322303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [447, 463, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (167283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 453, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (330597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 424, 40, 453, 425], ⟨areaIndex (7, 8, 9), true, ((mkRat (63541) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 429, 447, 12, 457], ⟨areaIndex (0, 3, 6), true, ((mkRat (97989) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [445, 5, 13, 18, 452, 31, 430], ⟨areaIndex (0, 1, 6), true, ((mkRat (83783) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 466, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (16243) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 453], ⟨areaIndex (0, 3, 8), false, ((mkRat (477749) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [461, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (292869) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 466], ⟨areaIndex (3, 7, 9), true, ((mkRat (156541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 440, 12, 467, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (26083) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 453, 460, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (169041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [434, 450, 14, 467, 2, 462, 26], ⟨areaIndex (1, 4, 6), true, ((mkRat (102779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [442, 441, 13, 12, 4, 471, 461], ⟨areaIndex (2, 3, 6), true, ((mkRat (131537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 446, 445, 458, 26, 456, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (144353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [59, 472, 28, 448, 2, 50, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (291137) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 472, 28, 448, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (255181) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 472, 28, 448, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (105699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 480, 451, 456, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (236331) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [479, 477, 34, 31, 32, 451], ⟨areaIndex (2, 6, 7), true, ((mkRat (15977) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [479, 477, 34, 31, 471, 36, 472], ⟨areaIndex (3, 6, 7), true, ((mkRat (369647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [479, 477, 34, 31, 35, 465, 466], ⟨areaIndex (6, 7, 8), true, ((mkRat (71253) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [65, 465, 38, 447, 51, 97], ⟨areaIndex (0, 7, 8), false, ((mkRat (515589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 465, 38, 447, 459, 471], ⟨areaIndex (2, 3, 8), true, ((mkRat (53447) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [481, 466, 40, 38, 23, 448], ⟨areaIndex (1, 3, 8), true, ((mkRat (189751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [481, 466, 40, 38, 22, 454, 449], ⟨areaIndex (1, 6, 8), true, ((mkRat (153667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [481, 466, 40, 38, 476, 482, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (58249) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [481, 466, 40, 38, 36, 464], ⟨areaIndex (3, 4, 8), true, ((mkRat (21183) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [457, 466, 42, 480, 462, 23, 487], ⟨areaIndex (1, 3, 9), true, ((mkRat (135291) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [457, 466, 42, 480, 475, 454, 488], ⟨areaIndex (1, 6, 9), true, ((mkRat (617) 4000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [472, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (11431) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [488, 468, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (414233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 484], ⟨areaIndex (0, 7, 8), true, ((mkRat (164253) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 492, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (1361) 4000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [486, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (146447) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 477], ⟨areaIndex (2, 4, 9), true, ((mkRat (330353) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 490, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (533329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 482, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (5923) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [497, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (95367) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [490, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (267643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [501, 38, 497, 490, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (106951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [464, 2, 26, 7, 478], ⟨areaIndex (1, 3, 4), true, ((mkRat (22321) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [498, 97, 480, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (403) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [490, 505, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (83669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 495, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (330659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 469, 40, 495, 470], ⟨areaIndex (7, 8, 9), true, ((mkRat (63593) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 473, 490, 12, 499], ⟨areaIndex (0, 3, 6), true, ((mkRat (3921) 20000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [488, 5, 13, 18, 494, 31, 474], ⟨areaIndex (0, 1, 6), true, ((mkRat (167671) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 508, 97, 40, 98, 42, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (40623) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 495], ⟨areaIndex (0, 3, 8), false, ((mkRat (119417) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [503, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (292951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 508], ⟨areaIndex (3, 7, 9), true, ((mkRat (156593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [51, 483, 12, 509, 7, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (26089) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [51, 38, 495, 502, 5, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (338071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 3, false⟩, [485, 484, 13, 12, 4, 513, 503], ⟨areaIndex (2, 3, 6), true, ((mkRat (65791) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 489, 488, 500, 26, 498, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (28881) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [59, 514, 28, 491, 2, 50, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (58213) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 514, 28, 491, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (510241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 514, 28, 491, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (10571) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 521, 493, 498, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (94513) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [520, 518, 34, 31, 32, 493], ⟨areaIndex (2, 6, 7), true, ((mkRat (159829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [520, 518, 34, 31, 513, 36, 514], ⟨areaIndex (3, 6, 7), true, ((mkRat (369737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [520, 518, 34, 31, 35, 507, 508], ⟨areaIndex (6, 7, 8), true, ((mkRat (35637) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [65, 507, 38, 490, 501, 513], ⟨areaIndex (2, 3, 8), true, ((mkRat (106963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [522, 508, 40, 38, 23, 491], ⟨areaIndex (1, 3, 8), true, ((mkRat (47457) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [522, 508, 40, 38, 22, 496, 492], ⟨areaIndex (1, 6, 8), true, ((mkRat (9607) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [522, 508, 40, 38, 517, 523, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (23307) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [522, 508, 40, 38, 36, 506], ⟨areaIndex (3, 4, 8), true, ((mkRat (169509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [499, 508, 42, 521, 504, 23, 527], ⟨areaIndex (1, 3, 9), true, ((mkRat (270679) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (572823708439) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (129844263441) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [514, 62], ⟨areaIndex (2, 7, 9), true, ((mkRat (182957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [528, 510, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (414383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 525], ⟨areaIndex (0, 7, 8), true, ((mkRat (82137) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [526, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (292963) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [31, 34, 518], ⟨areaIndex (2, 4, 9), true, ((mkRat (66081) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [65, 530, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (133321) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [31, 20, 523, 18, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (94777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [535, 7, 36, 4, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (381541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [530, 98, 38, 7, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (53537) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [539, 38, 535, 530, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (106991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [506, 2, 26, 7, 519], ⟨areaIndex (1, 3, 4), true, ((mkRat (178621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [536, 97, 521, 5, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (20153) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [530, 543, 42, 7, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (41841) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [36, 12, 524, 97, 51], ⟨areaIndex (4, 6, 7), true, ((mkRat (378351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 534, 38, 97, 51], ⟨areaIndex (4, 7, 8), true, ((mkRat (82673) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 511, 40, 534, 512], ⟨areaIndex (7, 8, 9), true, ((mkRat (127239) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [36, 13, 38, 515, 530, 12, 537], ⟨areaIndex (0, 3, 6), true, ((mkRat (39217) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [528, 5, 13, 18, 533, 31, 516], ⟨areaIndex (0, 1, 6), true, ((mkRat (41931) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [22, 548, 549], ⟨areaIndex (0, 1, 3), true, ((mkRat (456809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [528, 549, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (103609) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [539, 47, 50], ⟨areaIndex (0, 2, 4), false, ((mkRat (158477) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 51, 534], ⟨areaIndex (0, 3, 8), false, ((mkRat (238813) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [541, 35, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (292991) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 547], ⟨areaIndex (3, 7, 9), true, ((mkRat (313239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [51, 38, 534, 540, 7, 65], ⟨areaIndex (3, 4, 8), false, ((mkRat (324379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [58, 529, 528, 538, 26, 536, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (9027) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [59, 555, 28, 531, 45, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (406369) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [59, 555, 28, 531, 18, 61, 63], ⟨areaIndex (2, 4, 9), false, ((mkRat (25509) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [59, 555, 28, 531, 542, 65], ⟨areaIndex (3, 4, 9), false, ((mkRat (367807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [59, 555, 28, 531, 25, 36], ⟨areaIndex (4, 7, 9), true, ((mkRat (21143) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [63, 561, 532, 536, 5, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (322451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [63, 561, 532, 536, 62, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (236259) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [559, 557, 34, 31, 554, 36, 555], ⟨areaIndex (3, 6, 7), true, ((mkRat (369781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [563, 547, 40, 38, 36, 544], ⟨areaIndex (3, 4, 8), true, ((mkRat (169531) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 552 (0, 2, 4) true, [((mkRat (158477) 200000), []), (-1, [1])]⟩,
    ⟨.endpoint 550 (0, 1, 3) false, [((mkRat (-456809) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 554 (2, 3, 7) true, [((mkRat (-292991) 1000000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 564 (3, 6, 7) false, [((mkRat (-369781) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 545 (4, 6, 7) true, [((mkRat (-378351) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 546 (4, 7, 8) false, [((mkRat (-82673) 250000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 565 (3, 4, 8) false, [((mkRat (-1169531) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 551 (0, 1, 8) false, [((mkRat (-103609) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 555 (3, 7, 9) true, [((mkRat (-313239) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 544 (3, 4, 9) false, [((mkRat (-291841) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 13 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 28 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 31 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 34 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 35 (2, 7, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 9]), (1, [1, 11]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 536 (2, 4, 9) false, [((mkRat (-66081) 200000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (5173) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 540, (mkRat (53537) 200000)⟩, ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 42, (mkRat (93) 1000)⟩, ⟨.record 7, (mkRat (59420936863) 62500000000)⟩, ⟨.record 558, (mkRat (406369) 500000)⟩, ⟨.record 562, (mkRat (322451) 1000000)⟩, ⟨.record 560, (mkRat (367807) 1000000)⟩⟩, true, ⟨.record 50, (mkRat (494196018737) 500000000000)⟩⟩, [((mkRat (-11002745311) 7812500000), []), ((mkRat (11002745311) 7812500000), [2, 3]), ((mkRat (-11002745311) 7812500000), [2, 12]), ((mkRat (-494196018737) 500000000000), [3, 13]), ((mkRat (494196018737) 500000000000), [12]), ((mkRat (11002745311) 7812500000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2839) 5000)), ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 42, (mkRat (93) 1000)⟩, ⟨.record 562, (mkRat (322451) 1000000)⟩, ⟨.record 540, (mkRat (53537) 200000)⟩, ⟨.record 556, (mkRat (324379) 1000000)⟩, ⟨.record 7, (mkRat (59420936863) 62500000000)⟩, ⟨.record 53, (mkRat (21371931741) 25000000000)⟩⟩, true, ⟨.record 553, (mkRat (238813) 500000)⟩⟩, [((mkRat (-125621685021) 125000000000), []), ((mkRat (125621685021) 125000000000), [2, 3]), ((mkRat (-185324935021) 125000000000), [3, 11]), ((mkRat (185324935021) 125000000000), [10])]⟩,
    ⟨.endpoint 36 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 25 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 38 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 534 (0, 7, 8) false, [((mkRat (-82137) 250000), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 1, true, ((mkRat (40923) 100000))⟩,
    ⟨1, 1, false, ((mkRat (158477) 200000))⟩,
    ⟨2, 0, true, ((mkRat (456809) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (42757) 62500))⟩,
    ⟨4, 6, false, ((mkRat (582681) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (3617) 6250))⟩,
    ⟨6, 11, false, ((mkRat (631787) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (406231) 1000000))⟩,
    ⟨8, 0, true, ((mkRat (463033) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (161623) 250000))⟩,
    ⟨10, 12, true, ((mkRat (83023) 200000))⟩,
    ⟨10, 13, true, ((mkRat (649047) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (553237) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (12391) 50000))⟩,
    ⟨13, 13, false, ((mkRat (876117) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (83051) 250000))⟩,
    ⟨15, 6, false, ((mkRat (567321) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (695551) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (470379) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (327589) 500000))⟩,
    ⟨19, 10, true, ((mkRat (703543) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (67971) 500000))⟩,
    ⟨3, 1, false, ((mkRat (678987) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (98407) 500000))⟩,
    ⟨20, 8, true, ((mkRat (14142) 15625))⟩,
    ⟨20, 9, true, ((mkRat (454343) 500000))⟩,
    ⟨21, 0, false, ((mkRat (906809) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (892369) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (21413) 50000))⟩,
    ⟨8, 0, true, ((mkRat (232211) 500000))⟩,
    ⟨9, 12, false, ((mkRat (15937) 25000))⟩,
    ⟨10, 13, true, ((mkRat (26843) 40000))⟩,
    ⟨11, 7, false, ((mkRat (524061) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (131823) 500000))⟩,
    ⟨13, 13, false, ((mkRat (873217) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (341171) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (559953) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (357293) 500000))⟩,
    ⟨23, 10, true, ((mkRat (2238) 3125))⟩,
    ⟨23, 11, false, ((mkRat (622947) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (47127) 100000))⟩,
    ⟨18, 13, true, ((mkRat (673591) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (17121) 125000))⟩,
    ⟨24, 0, true, ((mkRat (472527) 1000000))⟩,
    ⟨24, 3, true, ((mkRat (102557) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (675573) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (56673) 250000))⟩,
    ⟨20, 3, false, ((mkRat (195859) 1000000))⟩,
    ⟨20, 8, true, ((mkRat (453349) 500000))⟩,
    ⟨20, 9, true, ((mkRat (227569) 250000))⟩,
    ⟨21, 0, false, ((mkRat (453313) 500000))⟩,
    ⟨22, 10, false, ((mkRat (892241) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (429499) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (637049) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (128751) 250000))⟩,
    ⟨12, 7, true, ((mkRat (268461) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (87311) 100000))⟩,
    ⟨14, 6, true, ((mkRat (86073) 250000))⟩,
    ⟨15, 6, false, ((mkRat (139303) 250000))⟩,
    ⟨23, 10, true, ((mkRat (717973) 1000000))⟩,
    ⟨23, 11, false, ((mkRat (621699) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (151) 320))⟩,
    ⟨18, 13, true, ((mkRat (337341) 500000))⟩],
    [((mkRat (472527) 1000000), (mkRat (453313) 500000)), ((mkRat (40923) 100000), (mkRat (675573) 1000000)), ((mkRat (17121) 125000), (mkRat (56673) 250000)), ((mkRat (102557) 1000000), (mkRat (195859) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (139303) 250000)), ((mkRat (268461) 1000000), (mkRat (128751) 250000)), ((mkRat (453349) 500000), 1), ((mkRat (227569) 250000), 1), ((mkRat (717973) 1000000), (mkRat (892241) 1000000)), ((mkRat (429499) 1000000), (mkRat (621699) 1000000)), ((mkRat (151) 320), (mkRat (637049) 1000000)), ((mkRat (337341) 500000), (mkRat (87311) 100000))]⟩⟩

def mmpm_node_rpmmmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-8884093581) 62500000000)),
    .box (0, 3, 8) true ((mkRat (-56808775807) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-132567022023) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-60855957891) 250000000000)),
    .box (0, 4, 8) false ((mkRat (-596207655559) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-30086854851) 100000000000)),
    .box (0, 7, 8) false ((mkRat (-7963647637) 250000000000)),
    .box (0, 7, 9) true ((mkRat (6329044991) 250000000000)),
    .box (0, 8, 9) true ((mkRat (-17670146667) 200000000000)),
    .box (1, 2, 8) true ((mkRat (-310193072727) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-135559519919) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-5523626891) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-14223977) 160000000)),
    .box (1, 6, 7) true ((mkRat (-27059119677) 250000000000)),
    .box (1, 6, 8) true ((mkRat (61875438893) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-42540418887) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-165119962777) 1000000000000)),
    .box (1, 8, 9) true ((mkRat (72500018379) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-124218341643) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-29989100237) 250000000000)),
    .box (2, 6, 8) false ((mkRat (1822961379) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-13476713147) 125000000000)),
    .box (2, 8, 9) true ((mkRat (-11288134069) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-2122184373) 250000000000)),
    .box (3, 6, 9) false ((mkRat (-9610761033) 250000000000)),
    .box (4, 6, 8) true ((mkRat (-39093166181) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-8156010341) 500000000000)),
    .box (6, 7, 8) false ((mkRat (53230726329) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (1630690897) 31250000000)),
    .box (6, 8, 9) true ((mkRat (-17151786243) 1000000000000)),
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (19337222421) 100000000000))),
    (.floor (0, 1, 3) false, ((mkRat (472527) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (214219642923) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (40923) 100000))),
    (.floor (0, 2, 6) true, ((mkRat (10986229503) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (238900082893) 250000000000))),
    (.floor (0, 4, 6) false, ((mkRat (60855957891) 250000000000))),
    (.floor (0, 4, 7) false, ((mkRat (710839) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (596207655559) 1000000000000))),
    (.floor (0, 4, 9) false, ((mkRat (30086854851) 100000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (65596142351) 500000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (81552995619) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (24383279197) 62500000000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.floor (2, 3, 9) true, ((mkRat (112080806223) 500000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (453313) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (453313) 500000))),
    (.cap (0, 2, 7) true .box, ((mkRat (675573) 1000000))),
    (.cap (0, 2, 9) true .box, ((mkRat (58984954203) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123244121603) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (54738211771) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (226661206067) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (848192871057) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (283927819063) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (107879) 125000))),
    (.cap (2, 3, 4) true .box, ((mkRat (165072578929) 250000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (16332275093) 31250000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (897443) 1000000))),
    (.cap (2, 4, 9) false .box, ((mkRat (49557826303) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (96815253397) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (68403795509) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (18231551) 40000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (511992128943) 1000000000000)))], #[⟨.relation (.fan (0, 2, 9) 6), [31, 6, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (147931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 58, 31, 5, 53], ⟨areaIndex (0, 2, 6), true, ((mkRat (132317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [34, 22, 36, 20, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (28417) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [35, 60, 37, 22, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (42649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [27, 37, 28, 35, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (51333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [33, 37, 34, 35, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (8029) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 2, 24, 7, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (171733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [38, 2, 24, 10, 48], ⟨areaIndex (1, 4, 8), true, ((mkRat (56437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [63, 11, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (161737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 15, 35, 9, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (296563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 25, 36, 23, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (2097) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [35, 38, 37, 67, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (105927) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 35, 8, 63, 12, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (39889) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [18, 16, 31, 3, 19, 12, 42], ⟨areaIndex (1, 6, 9), true, ((mkRat (110189) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [29, 16, 31, 9, 30, 12, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (18633) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [12, 61, 15, 21, 13, 22, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (117307) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 29, 21, 5, 70, 17, 50], ⟨areaIndex (0, 1, 6), true, ((mkRat (8191) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 66, 25, 7, 16, 64, 54], ⟨areaIndex (0, 1, 9), true, ((mkRat (22483) 100000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [22, 38, 36, 65, 25, 63, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (216737) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 2 3 4 7), [26, 39, 33, 31, 27, 72, 52], ⟨areaIndex (3, 6, 9), true, ((mkRat (158687) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [4, 68, 26, 16, 5, 36, 44], ⟨areaIndex (2, 7, 9), true, ((mkRat (162491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 59, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (318317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 7, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (193447) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (148591) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [63, 7, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (267987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 13, 73], ⟨areaIndex (0, 7, 8), true, ((mkRat (303307) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [25, 71, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (296189) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [62, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (144333) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 31, 72], ⟨areaIndex (2, 4, 9), true, ((mkRat (41883) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 69], ⟨areaIndex (3, 7, 9), true, ((mkRat (291927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [40, 21, 70, 74, 7, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (67901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [41, 25, 16, 75, 40, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (161197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [43, 31, 14, 59, 81, 85, 87], ⟨areaIndex (3, 6, 7), true, ((mkRat (5641) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [43, 31, 14, 59, 82, 62, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (122113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [45, 90, 12, 70, 7, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (69421) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [45, 35, 83, 82, 7, 54], ⟨areaIndex (3, 4, 8), false, ((mkRat (322577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [45, 35, 83, 82, 80, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (322509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [45, 35, 83, 82, 16, 87], ⟨areaIndex (7, 8, 9), true, ((mkRat (55487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [89, 77, 14, 70, 2, 64, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (25521) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [49, 87, 25, 76, 40, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (80119) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 87, 25, 76, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (106243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 98, 78, 86, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (337343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 98, 78, 86, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (113883) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [53, 72, 31, 29, 5, 79], ⟨areaIndex (0, 2, 6), true, ((mkRat (136531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [53, 72, 31, 29, 85, 33, 87], ⟨areaIndex (3, 6, 7), true, ((mkRat (182671) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [53, 72, 31, 29, 32, 94, 95], ⟨areaIndex (6, 7, 8), true, ((mkRat (69721) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 94, 35, 63, 26, 85], ⟨areaIndex (2, 3, 8), true, ((mkRat (106693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 98, 87, 66, 21, 96, 84], ⟨areaIndex (1, 6, 9), true, ((mkRat (69427) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [100, 95, 37, 35, 22, 76], ⟨areaIndex (1, 3, 8), true, ((mkRat (185933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [100, 95, 37, 35, 21, 84, 105], ⟨areaIndex (1, 6, 8), true, ((mkRat (143843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [100, 95, 37, 35, 33, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (10919) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [57, 95, 38, 98, 64, 22, 106], ⟨areaIndex (1, 3, 9), true, ((mkRat (53909) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [57, 95, 38, 98, 96, 84, 107], ⟨areaIndex (1, 6, 9), true, ((mkRat (146007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [57, 95, 38, 98, 33, 108], ⟨areaIndex (3, 4, 9), true, ((mkRat (162313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [57, 95, 38, 98, 88, 102, 91], ⟨areaIndex (3, 6, 9), true, ((mkRat (169261) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [87, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (1737) 10000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 101, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (322531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 103], ⟨areaIndex (0, 7, 8), true, ((mkRat (162721) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [25, 110, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (332007) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [104, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (292693) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 108, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (506819) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [35, 37, 95], ⟨areaIndex (3, 7, 9), true, ((mkRat (148487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [81, 2, 80, 1, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (110231) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 114, 31, 5, 53], ⟨areaIndex (0, 2, 6), true, ((mkRat (137321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [117, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (98263) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [108, 81, 35, 7, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (141163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [33, 21, 102, 64, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (147483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [122, 35, 117, 108, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (1769) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [33, 37, 111, 35, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (87411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [111, 2, 24, 7, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (36617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [126, 99, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (87153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 115, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (340049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 25, 119, 23, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (53393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [35, 38, 37, 129, 93], ⟨areaIndex (7, 8, 9), true, ((mkRat (124849) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 35, 92, 126, 12, 118], ⟨areaIndex (0, 3, 6), true, ((mkRat (10519) 50000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [29, 16, 31, 80, 86, 12, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (20681) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [80, 31, 130, 121, 16, 29, 48], ⟨areaIndex (2, 6, 7), true, ((mkRat (8389) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 131, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (336159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 121, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (323321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 115], ⟨areaIndex (0, 3, 8), false, ((mkRat (45737) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [125, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (18701) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 31, 133], ⟨areaIndex (2, 4, 9), true, ((mkRat (43931) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [54, 126, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (506701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 131], ⟨areaIndex (3, 7, 9), true, ((mkRat (310849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [43, 31, 14, 121, 81, 138, 141], ⟨areaIndex (3, 6, 7), true, ((mkRat (371887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [43, 31, 14, 121, 123, 125, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (126037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [45, 142, 12, 132, 7, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (57469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 7, true⟩, [45, 142, 12, 132, 80, 33], ⟨areaIndex (4, 6, 7), true, ((mkRat (402259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [45, 35, 115, 123, 16, 141], ⟨areaIndex (7, 8, 9), true, ((mkRat (125383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [97, 112, 14, 132, 2, 127, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (3233) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [49, 141, 25, 109, 40, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (159861) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 141, 25, 109, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (54141) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [52, 145, 134, 29, 0, 2, 120], ⟨areaIndex (0, 1, 6), true, ((mkRat (43511) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 149, 113, 139, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (352399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 149, 113, 139, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (22041) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [53, 133, 31, 29, 5, 136], ⟨areaIndex (0, 2, 6), true, ((mkRat (13747) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [53, 133, 31, 29, 138, 33, 141], ⟨areaIndex (3, 6, 7), true, ((mkRat (93871) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [53, 133, 31, 29, 32, 129, 146], ⟨areaIndex (6, 7, 8), true, ((mkRat (72719) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 129, 35, 126, 122, 138], ⟨areaIndex (2, 3, 8), true, ((mkRat (114733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [54, 149, 141, 128, 21, 147, 116], ⟨areaIndex (1, 6, 9), true, ((mkRat (18873) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [152, 146, 37, 35, 22, 109], ⟨areaIndex (1, 3, 8), true, ((mkRat (203279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [152, 146, 37, 35, 21, 116, 157], ⟨areaIndex (1, 6, 8), true, ((mkRat (19457) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [152, 146, 37, 35, 33, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (91593) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [140, 146, 38, 149, 127, 22, 158], ⟨areaIndex (1, 3, 9), true, ((mkRat (281173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [140, 146, 38, 149, 147, 116, 159], ⟨areaIndex (1, 6, 9), true, ((mkRat (156559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [140, 146, 38, 149, 124, 154, 143], ⟨areaIndex (3, 6, 9), true, ((mkRat (177127) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [141, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (184959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 132, 150], ⟨areaIndex (0, 1, 3), true, ((mkRat (29839) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 153, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (32347) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 155], ⟨areaIndex (0, 7, 8), true, ((mkRat (165719) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [25, 162, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (342559) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [156, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (300733) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 160, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (498337) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [35, 37, 146], ⟨areaIndex (3, 7, 9), true, ((mkRat (311383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [81, 2, 80, 165, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (444767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 166, 31, 5, 53], ⟨areaIndex (0, 2, 6), true, ((mkRat (68749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [169, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (12557) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [33, 21, 154, 127, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (3861) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [174, 35, 169, 160, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (7461) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [128, 2, 24, 7, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (185049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [160, 151, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (36177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 167, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (431) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [33, 25, 171, 23, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (108339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 135, 37, 167, 137], ⟨areaIndex (7, 8, 9), true, ((mkRat (67873) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 35, 144, 160, 12, 170], ⟨areaIndex (0, 3, 6), true, ((mkRat (8693) 40000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [29, 16, 31, 80, 139, 12, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (167703) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [80, 31, 180, 173, 16, 29, 48], ⟨areaIndex (2, 6, 7), true, ((mkRat (16819) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 181, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (87401) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 173, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (161749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [160, 7, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (290593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 167], ⟨areaIndex (0, 3, 8), false, ((mkRat (225687) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [176, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (9543) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 31, 183], ⟨areaIndex (2, 4, 9), true, ((mkRat (353703) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 181], ⟨areaIndex (3, 7, 9), true, ((mkRat (160873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [43, 31, 14, 173, 81, 189, 191], ⟨areaIndex (3, 6, 7), true, ((mkRat (378183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [43, 31, 14, 173, 187, 176, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (16039) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [45, 192, 12, 182, 7, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (293481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 7, true⟩, [45, 192, 12, 182, 80, 33], ⟨areaIndex (4, 6, 7), true, ((mkRat (203911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [148, 163, 14, 182, 2, 177, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (10371) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [49, 191, 25, 161, 40, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (79889) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 191, 25, 161, 17, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (122101) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 191, 25, 161, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (6841) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [52, 195, 184, 29, 0, 2, 172], ⟨areaIndex (0, 1, 6), true, ((mkRat (21883) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 199, 164, 190, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (354879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 199, 164, 190, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (27409) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [198, 183, 31, 29, 5, 186], ⟨areaIndex (0, 2, 6), true, ((mkRat (139523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [198, 183, 31, 29, 189, 33, 191], ⟨areaIndex (3, 6, 7), true, ((mkRat (382493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [198, 183, 31, 29, 32, 179, 181], ⟨areaIndex (6, 7, 8), true, ((mkRat (74543) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 179, 35, 160, 174, 189], ⟨areaIndex (2, 3, 8), true, ((mkRat (60237) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [54, 199, 191, 178, 44, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (111571) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [202, 181, 37, 35, 22, 161], ⟨areaIndex (1, 3, 8), true, ((mkRat (517) 2500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [202, 181, 37, 35, 21, 168, 162], ⟨areaIndex (1, 6, 8), true, ((mkRat (159401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [202, 181, 37, 35, 33, 178], ⟨areaIndex (3, 4, 8), true, ((mkRat (46383) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [170, 181, 38, 199, 177, 22, 208], ⟨areaIndex (1, 3, 9), true, ((mkRat (284807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [170, 181, 38, 199, 196, 168, 209], ⟨areaIndex (1, 6, 9), true, ((mkRat (40129) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [170, 181, 38, 199, 175, 204, 193], ⟨areaIndex (3, 6, 9), true, ((mkRat (11429) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [191, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (191443) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 182, 200], ⟨areaIndex (0, 1, 3), true, ((mkRat (485389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 203, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (325523) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 205], ⟨areaIndex (0, 7, 8), true, ((mkRat (167543) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [191, 211, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (699553) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [25, 212, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (86629) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [206, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (153237) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 210, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (495991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [81, 2, 80, 215, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (225509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 216, 31, 5, 198], ⟨areaIndex (0, 2, 6), true, ((mkRat (34977) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [220, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (51011) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [224, 35, 220, 210, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (61207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [178, 2, 24, 7, 207], ⟨areaIndex (1, 3, 4), true, ((mkRat (189463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [210, 201, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (91201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [33, 12, 204, 80, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (41163) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 217, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (347691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 185, 37, 217, 188], ⟨areaIndex (7, 8, 9), true, ((mkRat (141071) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 35, 194, 210, 12, 221], ⟨areaIndex (0, 3, 6), true, ((mkRat (219943) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [29, 16, 31, 80, 190, 12, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (168013) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [80, 31, 199, 223, 16, 29, 207], ⟨areaIndex (2, 6, 7), true, ((mkRat (171953) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 230, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (356173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 223, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (81477) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [210, 7, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (292939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 217], ⟨areaIndex (0, 3, 8), false, ((mkRat (223863) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [225, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (154207) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 31, 232], ⟨areaIndex (2, 4, 9), true, ((mkRat (354013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 230], ⟨areaIndex (3, 7, 9), true, ((mkRat (327071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [45, 204, 12, 231, 7, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (147897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [45, 35, 217, 236, 5, 50, 52], ⟨areaIndex (2, 4, 8), false, ((mkRat (667957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [197, 213, 14, 231, 2, 226, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (104229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [49, 240, 25, 211, 2, 44, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (550881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 240, 25, 211, 17, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (482057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 240, 25, 211, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (11003) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [52, 228, 233, 29, 0, 2, 222], ⟨areaIndex (0, 1, 6), true, ((mkRat (88069) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 246, 214, 239, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (22213) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 246, 214, 239, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (87623) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [245, 232, 31, 29, 5, 235], ⟨areaIndex (0, 2, 6), true, ((mkRat (5673) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [245, 232, 31, 29, 238, 33, 240], ⟨areaIndex (3, 6, 7), true, ((mkRat (386401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [245, 232, 31, 29, 32, 229, 230], ⟨areaIndex (6, 7, 8), true, ((mkRat (151409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 229, 35, 210, 224, 238], ⟨areaIndex (2, 3, 8), true, ((mkRat (122879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [249, 230, 37, 35, 218, 211], ⟨areaIndex (1, 3, 8), true, ((mkRat (208953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [249, 230, 37, 35, 21, 219, 212], ⟨areaIndex (1, 6, 8), true, ((mkRat (80573) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [249, 230, 37, 35, 33, 227], ⟨areaIndex (3, 4, 8), true, ((mkRat (46509) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [221, 230, 38, 246, 226, 218, 254], ⟨areaIndex (1, 3, 9), true, ((mkRat (28943) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [221, 230, 38, 246, 243, 219, 255], ⟨areaIndex (1, 6, 9), true, ((mkRat (32457) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [240, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (194611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 231, 247], ⟨areaIndex (0, 1, 3), true, ((mkRat (489081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [255, 247, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (107571) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 250, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (13113) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 252], ⟨areaIndex (0, 7, 8), true, ((mkRat (337409) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [240, 257, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (709501) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [25, 258, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (69657) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [253, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (308879) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 256, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (495487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [81, 2, 80, 260, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (90783) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 262, 31, 5, 245], ⟨areaIndex (0, 2, 6), true, ((mkRat (28439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [266, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (51339) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [270, 35, 266, 256, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (61753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [227, 2, 24, 7, 244], ⟨areaIndex (1, 3, 4), true, ((mkRat (96059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [256, 248, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (182729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 263, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (87383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 234, 37, 263, 237], ⟨areaIndex (7, 8, 9), true, ((mkRat (36017) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 35, 241, 256, 12, 267], ⟨areaIndex (0, 3, 6), true, ((mkRat (27587) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [29, 16, 31, 80, 239, 12, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (21007) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [255, 5, 13, 17, 261, 29, 242], ⟨areaIndex (0, 1, 6), true, ((mkRat (88451) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 275, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (359871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 276, 278], ⟨areaIndex (0, 1, 3), true, ((mkRat (245299) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 269, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (65639) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [256, 7, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (293443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 263], ⟨areaIndex (0, 3, 8), false, ((mkRat (445403) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [271, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (154753) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 31, 277], ⟨areaIndex (2, 4, 9), true, ((mkRat (44257) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 275], ⟨areaIndex (3, 7, 9), true, ((mkRat (82517) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [45, 251, 12, 276, 7, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (296459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [45, 35, 263, 282, 5, 50, 52], ⟨areaIndex (2, 4, 8), false, ((mkRat (10427) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [49, 286, 25, 257, 2, 44, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (546709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [49, 286, 25, 257, 49], ⟨areaIndex (1, 3, 9), false, ((mkRat (109991) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 286, 25, 257, 17, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (95697) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 286, 25, 257, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (110353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [52, 292, 259, 285, 0, 2, 268], ⟨areaIndex (0, 1, 9), true, ((mkRat (247729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 292, 259, 285, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (44449) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 292, 259, 285, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (109497) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [291, 277, 31, 29, 5, 281], ⟨areaIndex (0, 2, 6), true, ((mkRat (4479) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [291, 277, 31, 29, 32, 274, 275], ⟨areaIndex (6, 7, 8), true, ((mkRat (76393) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 274, 35, 256, 270, 284], ⟨areaIndex (2, 3, 8), true, ((mkRat (123657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [295, 275, 37, 35, 264, 257], ⟨areaIndex (1, 3, 8), true, ((mkRat (212107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [295, 275, 37, 35, 21, 265, 258], ⟨areaIndex (1, 6, 8), true, ((mkRat (161917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [295, 275, 37, 35, 290, 25], ⟨areaIndex (1, 8, 9), false, ((mkRat (116689) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [295, 275, 37, 35, 33, 273], ⟨areaIndex (3, 4, 8), true, ((mkRat (186159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [267, 275, 38, 292, 272, 264, 299], ⟨areaIndex (1, 3, 9), true, ((mkRat (293679) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [286, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (39279) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [300, 278, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (431819) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 296, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (20583) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 297], ⟨areaIndex (0, 7, 8), true, ((mkRat (169393) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [286, 303, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (716747) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [298, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (309657) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 302, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (123841) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [81, 2, 80, 280, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (227553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 306, 31, 5, 291], ⟨areaIndex (0, 2, 6), true, ((mkRat (35887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [309, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (411561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [313, 35, 309, 302, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (30961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [273, 2, 24, 7, 289], ⟨areaIndex (1, 3, 4), true, ((mkRat (193639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [302, 294, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (182821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 307, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (350623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 279, 37, 307, 283], ⟨areaIndex (7, 8, 9), true, ((mkRat (145879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [301, 289, 38, 293, 279], ⟨areaIndex (1, 4, 9), false, ((mkRat (72631) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [33, 13, 35, 287, 302, 12, 310], ⟨areaIndex (0, 3, 6), true, ((mkRat (220899) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [29, 16, 31, 80, 285, 12, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (84031) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [300, 5, 13, 17, 305, 29, 288], ⟨areaIndex (0, 1, 6), true, ((mkRat (35551) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 318, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (181053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [21, 320, 322], ⟨areaIndex (0, 1, 3), true, ((mkRat (245827) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 312, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (82387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 307], ⟨areaIndex (0, 3, 8), false, ((mkRat (222013) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [316, 290, 319], ⟨areaIndex (1, 3, 4), false, ((mkRat (547667) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [314, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (77461) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 31, 321], ⟨areaIndex (2, 4, 9), true, ((mkRat (177031) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 318], ⟨areaIndex (3, 7, 9), true, ((mkRat (331879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [49, 330, 25, 303, 2, 44, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (272027) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [49, 330, 25, 303, 49], ⟨areaIndex (1, 3, 9), false, ((mkRat (438153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 330, 25, 303, 17, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (238163) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 330, 25, 303, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (27637) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [52, 334, 304, 329, 0, 2, 311], ⟨areaIndex (0, 1, 9), true, ((mkRat (248223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 334, 304, 329, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (177843) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 334, 304, 329, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (54741) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [333, 321, 31, 29, 5, 325], ⟨areaIndex (0, 2, 6), true, ((mkRat (72121) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [333, 321, 31, 29, 32, 317, 318], ⟨areaIndex (6, 7, 8), true, ((mkRat (153623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 317, 35, 302, 313, 328], ⟨areaIndex (2, 3, 8), true, ((mkRat (123889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [337, 318, 37, 35, 308, 303], ⟨areaIndex (1, 3, 8), true, ((mkRat (214577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [337, 318, 37, 35, 332, 25], ⟨areaIndex (1, 8, 9), false, ((mkRat (58077) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [337, 318, 37, 35, 33, 316], ⟨areaIndex (3, 4, 8), true, ((mkRat (46551) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [310, 318, 38, 334, 315, 308, 341], ⟨areaIndex (1, 3, 9), true, ((mkRat (7413) 25000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [330, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (6171) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 338, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (165121) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 339], ⟨areaIndex (0, 7, 8), true, ((mkRat (339623) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [330, 344, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (721399) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [340, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (309889) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 343, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (495319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [81, 2, 80, 324, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (91187) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 346, 31, 5, 333], ⟨areaIndex (0, 2, 6), true, ((mkRat (144377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [349, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (205907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [353, 35, 349, 343, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (123949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [316, 2, 24, 7, 331], ⟨areaIndex (1, 3, 4), true, ((mkRat (973) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [343, 336, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (9143) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 347, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (175643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 323, 37, 347, 326], ⟨areaIndex (7, 8, 9), true, ((mkRat (5879) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [342, 331, 38, 335, 323], ⟨areaIndex (1, 4, 9), false, ((mkRat (57057) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [29, 16, 31, 80, 329, 12, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (168063) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [46, 342, 2, 358, 351, 38, 323], ⟨areaIndex (1, 4, 7), false, ((mkRat (42681) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 358, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (181729) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [327, 7, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (500933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 352, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (330377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 347], ⟨areaIndex (0, 3, 8), false, ((mkRat (443189) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [356, 332, 359], ⟨areaIndex (1, 3, 4), false, ((mkRat (270289) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [354, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (309949) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 31, 360], ⟨areaIndex (2, 4, 9), true, ((mkRat (354063) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 358], ⟨areaIndex (3, 7, 9), true, ((mkRat (13319) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [49, 369, 25, 344, 2, 44, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (542423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [49, 369, 25, 344, 49], ⟨areaIndex (1, 3, 9), false, ((mkRat (437057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 369, 25, 344, 17, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (23751) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 369, 25, 344, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (55333) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 373, 345, 368, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (355741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 373, 345, 368, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (218947) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [372, 360, 31, 29, 5, 364], ⟨areaIndex (0, 2, 6), true, ((mkRat (144801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [372, 360, 31, 29, 32, 357, 358], ⟨areaIndex (6, 7, 8), true, ((mkRat (77067) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 357, 35, 343, 353, 367], ⟨areaIndex (2, 3, 8), true, ((mkRat (123963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, false⟩, [54, 373, 369, 356, 366, 361], ⟨areaIndex (1, 4, 9), false, ((mkRat (281319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [375, 358, 37, 35, 348, 344], ⟨areaIndex (1, 3, 8), true, ((mkRat (43237) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [375, 358, 37, 35, 371, 25], ⟨areaIndex (1, 8, 9), false, ((mkRat (115831) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [375, 358, 37, 35, 33, 356], ⟨areaIndex (3, 4, 8), true, ((mkRat (186227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [350, 358, 38, 373, 355, 348, 380], ⟨areaIndex (1, 3, 9), true, ((mkRat (298333) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [369, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (49531) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 376, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (330801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 377], ⟨areaIndex (0, 7, 8), true, ((mkRat (170067) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [369, 383, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (181077) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [378, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (309963) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 382, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (7739) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [81, 2, 80, 363, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (463217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 385, 31, 5, 372], ⟨areaIndex (0, 2, 6), true, ((mkRat (36221) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [388, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (82379) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [392, 35, 388, 382, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (24797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [356, 2, 24, 7, 370], ⟨areaIndex (1, 3, 4), true, ((mkRat (24399) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [382, 374, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (91441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 386, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (351691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 362, 37, 386, 365], ⟨areaIndex (7, 8, 9), true, ((mkRat (147643) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [46, 381, 2, 397, 390, 38, 362], ⟨areaIndex (1, 4, 7), false, ((mkRat (421577) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 397, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (182141) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 391, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (82721) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 386], ⟨areaIndex (0, 3, 8), false, ((mkRat (221339) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [395, 371, 379], ⟨areaIndex (1, 3, 4), false, ((mkRat (267747) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [393, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (61997) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 397], ⟨areaIndex (3, 7, 9), true, ((mkRat (333643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [49, 404, 25, 383, 2, 44, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (541421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [49, 404, 25, 383, 49], ⟨areaIndex (1, 3, 9), false, ((mkRat (436389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 404, 25, 383, 17, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (29639) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 404, 25, 383, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (55369) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 408, 384, 368, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (177887) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 408, 384, 368, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (218937) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [407, 360, 31, 29, 5, 400], ⟨areaIndex (0, 2, 6), true, ((mkRat (145143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [407, 360, 31, 29, 32, 396, 397], ⟨areaIndex (6, 7, 8), true, ((mkRat (154447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 396, 35, 382, 392, 403], ⟨areaIndex (2, 3, 8), true, ((mkRat (123991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, false⟩, [54, 408, 404, 395, 402, 398], ⟨areaIndex (1, 4, 9), false, ((mkRat (1737) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [410, 397, 37, 35, 387, 383], ⟨areaIndex (1, 3, 8), true, ((mkRat (108599) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [410, 397, 37, 35, 33, 395], ⟨areaIndex (3, 4, 8), true, ((mkRat (582) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [389, 397, 38, 408, 394, 387, 415], ⟨areaIndex (1, 3, 9), true, ((mkRat (149731) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [404, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (99261) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 411, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (331143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 412], ⟨areaIndex (0, 7, 8), true, ((mkRat (340447) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [404, 417, 25], ⟨areaIndex (1, 3, 7), true, ((mkRat (145221) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [413, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (309991) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [54, 416, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (495283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 419, 31, 5, 407], ⟨areaIndex (0, 2, 6), true, ((mkRat (72597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [422, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (205963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [425, 35, 422, 416, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (124001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [395, 2, 24, 7, 405], ⟨areaIndex (1, 3, 4), true, ((mkRat (195557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [416, 409, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (91447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 420, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (351939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 399, 37, 420, 401], ⟨areaIndex (7, 8, 9), true, ((mkRat (37013) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 430, 80, 37, 81, 38, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (364787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [31, 424, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (165597) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [35, 45, 420], ⟨areaIndex (0, 3, 8), false, ((mkRat (88473) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [428, 406, 414], ⟨areaIndex (1, 3, 4), false, ((mkRat (106283) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [426, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (310001) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 430], ⟨areaIndex (3, 7, 9), true, ((mkRat (83513) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [49, 436, 25, 417, 2, 44, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (270403) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 436, 25, 417, 17, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (59217) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 436, 25, 417, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (55391) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [52, 439, 418, 368, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (177897) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 439, 418, 368, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (437861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [438, 360, 31, 29, 5, 432], ⟨areaIndex (0, 2, 6), true, ((mkRat (72677) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [438, 360, 31, 29, 32, 429, 430], ⟨areaIndex (6, 7, 8), true, ((mkRat (1933) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [54, 429, 35, 416, 425, 435], ⟨areaIndex (2, 3, 8), true, ((mkRat (124003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [441, 430, 37, 35, 421, 417], ⟨areaIndex (1, 3, 8), true, ((mkRat (108913) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [441, 430, 37, 35, 33, 428], ⟨areaIndex (3, 4, 8), true, ((mkRat (23281) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [423, 430, 38, 439, 427, 421, 445], ⟨areaIndex (1, 3, 9), true, ((mkRat (300159) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (48695845797) 100000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (25361341717) 50000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [436, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (39753) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [31, 442, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (165677) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [12, 13, 443], ⟨areaIndex (0, 7, 8), true, ((mkRat (2129) 6250))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [444, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (310003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 449, 31, 5, 438], ⟨areaIndex (0, 2, 6), true, ((mkRat (29077) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [451, 7, 33, 4, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (411939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [453, 35, 451, 446, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (124009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [368, 2, 24, 5, 437], ⟨areaIndex (1, 2, 4), true, ((mkRat (6563) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [446, 440, 38, 7, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (91451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [33, 450, 35, 80, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (88023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [35, 431, 37, 450, 433], ⟨areaIndex (7, 8, 9), true, ((mkRat (9269) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [80, 31, 439, 452, 16, 29, 437], ⟨areaIndex (2, 6, 7), true, ((mkRat (178839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [434, 7, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (103437) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [459, 452, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (52153) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [446, 7, 433], ⟨areaIndex (0, 4, 8), true, ((mkRat (699483) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [454, 32, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (310009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [35, 37, 458], ⟨areaIndex (3, 7, 9), true, ((mkRat (10447) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [49, 464, 25, 447, 455, 50, 52], ⟨areaIndex (2, 4, 9), false, ((mkRat (47341) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [49, 464, 25, 447, 23, 33], ⟨areaIndex (4, 7, 9), true, ((mkRat (110809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [52, 466, 448, 368, 51, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (218927) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [465, 360, 31, 29, 463, 33, 464], ⟨areaIndex (3, 6, 7), true, ((mkRat (78043) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [467, 458, 37, 35, 33, 456], ⟨areaIndex (3, 4, 8), true, ((mkRat (186253) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 461 (0, 2, 7) true, [((mkRat (-52153) 125000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 460 (0, 1, 3) false, [((mkRat (-103437) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 463 (2, 3, 7) true, [((mkRat (-310009) 1000000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 33 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 23 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 468 (3, 6, 7) false, [((mkRat (-78043) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 457 (4, 7, 8) false, [((mkRat (-88023) 250000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 469 (3, 4, 8) false, [((mkRat (-1186253) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 464 (3, 7, 9) true, [((mkRat (-10447) 31250), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 456 (3, 4, 9) false, [((mkRat (-591451) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 37 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 13 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 25 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 29 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 31 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 462 (0, 4, 8) false, [((mkRat (-699483) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 450 (0, 7, 8) false, [((mkRat (-2129) 6250), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 368 (2, 4, 9) false, [((mkRat (-354063) 1000000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (51281) 125000))⟩,
    ⟨0, 2, true, ((mkRat (6883) 50000))⟩,
    ⟨1, 1, true, ((mkRat (52153) 125000))⟩,
    ⟨2, 0, true, ((mkRat (103437) 200000))⟩,
    ⟨3, 3, true, ((mkRat (51289) 500000))⟩,
    ⟨4, 1, false, ((mkRat (655397) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (113337) 500000))⟩,
    ⟨5, 3, false, ((mkRat (97607) 500000))⟩,
    ⟨5, 8, true, ((mkRat (226841) 250000))⟩,
    ⟨5, 9, true, ((mkRat (455493) 500000))⟩,
    ⟨6, 0, false, ((mkRat (181309) 200000))⟩,
    ⟨7, 6, false, ((mkRat (547493) 1000000))⟩,
    ⟨8, 10, false, ((mkRat (446077) 500000))⟩,
    ⟨9, 11, false, ((mkRat (607663) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (726861) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (7013) 15625))⟩,
    ⟨11, 12, false, ((mkRat (61233) 100000))⟩,
    ⟨12, 13, true, ((mkRat (713983) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (730671) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (250447) 500000))⟩,
    ⟨15, 7, true, ((mkRat (277451) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (870771) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (352619) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (534873) 1000000))⟩,
    ⟨19, 10, true, ((mkRat (745523) 1000000))⟩,
    ⟨20, 10, true, ((mkRat (747893) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (248651) 500000))⟩,
    ⟨0, 2, true, ((mkRat (70949) 500000))⟩,
    ⟨4, 1, false, ((mkRat (327023) 500000))⟩,
    ⟨5, 3, false, ((mkRat (191239) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (911339) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (114403) 125000))⟩,
    ⟨6, 0, false, ((mkRat (45303) 50000))⟩,
    ⟨8, 10, false, ((mkRat (445811) 500000))⟩,
    ⟨10, 11, true, ((mkRat (453069) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (122083) 200000))⟩,
    ⟨12, 13, true, ((mkRat (718221) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (23597) 31250))⟩,
    ⟨14, 7, false, ((mkRat (242431) 500000))⟩,
    ⟨15, 7, true, ((mkRat (70871) 250000))⟩,
    ⟨16, 13, false, ((mkRat (870403) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (11177) 31250))⟩,
    ⟨18, 6, false, ((mkRat (532989) 1000000))⟩,
    ⟨20, 11, false, ((mkRat (302293) 500000))⟩,
    ⟨21, 12, true, ((mkRat (248709) 500000))⟩,
    ⟨0, 2, true, ((mkRat (142191) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (51321) 500000))⟩,
    ⟨4, 1, false, ((mkRat (653301) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (226619) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (190963) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (911679) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (228893) 250000))⟩,
    ⟨6, 0, false, ((mkRat (45301) 50000))⟩,
    ⟨8, 10, false, ((mkRat (178317) 200000))⟩,
    ⟨10, 11, true, ((mkRat (56673) 125000))⟩,
    ⟨11, 12, false, ((mkRat (305141) 500000))⟩,
    ⟨12, 13, true, ((mkRat (143711) 200000))⟩,
    ⟨13, 10, true, ((mkRat (758153) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (241307) 500000))⟩,
    ⟨15, 7, true, ((mkRat (57237) 200000))⟩,
    ⟨16, 13, false, ((mkRat (6963) 8000))⟩,
    ⟨17, 6, true, ((mkRat (179201) 500000))⟩,
    ⟨18, 6, false, ((mkRat (266153) 500000))⟩,
    ⟨20, 11, false, ((mkRat (3777) 6250))⟩,
    ⟨21, 12, true, ((mkRat (248741) 500000))⟩],
    [((mkRat (103437) 200000), (mkRat (45301) 50000)), ((mkRat (52153) 125000), (mkRat (653301) 1000000)), ((mkRat (142191) 1000000), (mkRat (226619) 1000000)), ((mkRat (51321) 500000), (mkRat (190963) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (179201) 500000), (mkRat (266153) 500000)), ((mkRat (57237) 200000), (mkRat (241307) 500000)), ((mkRat (911679) 1000000), 1), ((mkRat (228893) 250000), 1), ((mkRat (758153) 1000000), (mkRat (178317) 200000)), ((mkRat (56673) 125000), (mkRat (3777) 6250)), ((mkRat (248741) 500000), (mkRat (305141) 500000)), ((mkRat (143711) 200000), (mkRat (6963) 8000))]⟩⟩

def mmpm_node_rpmmmmmmmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-82777173293) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-50266779777) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-290126751721) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-133120291359) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-4017188999) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-2650180631) 8000000000)),
    .box (0, 6, 9) true ((mkRat (18499544019) 500000000000)),
    .box (0, 7, 8) false ((mkRat (-22455914629) 250000000000)),
    .box (0, 7, 9) true ((mkRat (-8961900769) 200000000000)),
    .box (0, 8, 9) true ((mkRat (-7038760427) 40000000000)),
    .box (1, 2, 8) true ((mkRat (-87606025551) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-13130302787) 40000000000)),
    .box (1, 3, 8) true ((mkRat (-62453906353) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-75262384141) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-174300352283) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (7751547743) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-44684930481) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-214903299211) 1000000000000)),
    .box (1, 8, 9) true ((mkRat (136405301) 8000000000)),
    .box (2, 4, 8) false ((mkRat (-19654290737) 62500000000)),
    .box (2, 4, 9) false ((mkRat (-17639628159) 100000000000)),
    .box (2, 6, 8) false ((mkRat (-224179293) 8000000000)),
    .box (2, 7, 9) true ((mkRat (-6489404501) 40000000000)),
    .box (2, 8, 9) true ((mkRat (-23711513789) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-8829001429) 200000000000)),
    .box (3, 6, 9) false ((mkRat (-49246649751) 500000000000)),
    .box (4, 6, 8) true ((mkRat (-52145498611) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-62519358699) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (6644664901) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (-221542977) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (-43796419971) 1000000000000))], ⟨[(.floor (0, 1, 2) false, ((mkRat (5394549861) 25000000000))),
    (.floor (0, 1, 3) false, ((mkRat (103437) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (52153) 125000))),
    (.floor (0, 2, 6) true, ((mkRat (2985081261) 25000000000))),
    (.floor (0, 3, 4) true, ((mkRat (956724155903) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (180179) 250000))),
    (.floor (0, 4, 8) false, ((mkRat (4017188999) 6250000000))),
    (.floor (0, 4, 9) false, ((mkRat (2650180631) 8000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (81857538721) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (206219651279) 500000000000))),
    (.floor (2, 3, 8) true, ((mkRat (5159404881) 50000000000))),
    (.floor (2, 3, 9) true, ((mkRat (127619607287) 500000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 6, 7) false, ((mkRat (299609449987) 1000000000000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (8650814863) 50000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (148050419319) 1000000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (653301) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (492702615689) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (870367451311) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (113252982347) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (52815547467) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (53652807769) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (857809) 1000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (327033129129) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (102493789819) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (448679) 500000))),
    (.cap (2, 4, 9) false .box, ((mkRat (1867449233) 4000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (384880884311) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (321695792447) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (215532231531) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (30656890033) 62500000000)))], #[⟨.relation (.fan (0, 2, 9) 6), [26, 5, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (305403) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [22, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (72297) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 52, 26, 4, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (35987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [28, 16, 30, 15, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (132421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [53, 33, 23, 31, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (117457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [28, 33, 29, 31, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (169791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 19, 6, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (36391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [34, 2, 19, 8, 42], ⟨areaIndex (1, 4, 8), true, ((mkRat (31883) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [57, 9, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (3437) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 13, 31, 7, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (149737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [28, 20, 32, 18, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (6593) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [31, 34, 33, 61, 49], ⟨areaIndex (7, 8, 9), true, ((mkRat (113461) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 7, 25, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (4861) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 57, 13, 55, 11, 28, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (23803) 200000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [17, 34, 32, 59, 20, 57, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (236313) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 62, 21, 14, 4, 32, 38], ⟨areaIndex (2, 7, 9), true, ((mkRat (16701) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 54, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (82487) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 6, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (195089) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 6, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (7447) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [57, 6, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (140733) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 65], ⟨areaIndex (0, 7, 8), true, ((mkRat (61003) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [56, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (303457) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (21347) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (299461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [39, 31, 72, 71, 6, 48], ⟨areaIndex (3, 4, 8), false, ((mkRat (157763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 31, 72, 71, 69, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (32659) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [39, 31, 72, 71, 14, 75], ⟨areaIndex (7, 8, 9), true, ((mkRat (114881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [43, 75, 20, 66, 18, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (53853) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 79, 67, 74, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (43387) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [47, 64, 26, 24, 4, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (74419) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [47, 64, 26, 24, 27, 77, 78], ⟨areaIndex (6, 7, 8), true, ((mkRat (14389) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [50, 78, 33, 31, 17, 66], ⟨areaIndex (1, 3, 8), true, ((mkRat (20071) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 3, false⟩, [50, 78, 33, 31, 73, 23], ⟨areaIndex (2, 3, 8), true, ((mkRat (24107) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [50, 78, 33, 31, 28, 60], ⟨areaIndex (3, 4, 8), true, ((mkRat (93401) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [51, 78, 34, 79, 58, 17, 83], ⟨areaIndex (1, 3, 9), true, ((mkRat (70789) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [51, 78, 34, 79, 28, 85], ⟨areaIndex (3, 4, 9), true, ((mkRat (172599) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [75, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (92211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 81, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (167419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 82], ⟨areaIndex (0, 7, 8), true, ((mkRat (32989) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [84, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (61307) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [70, 2, 69, 1, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (59981) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 89, 26, 4, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (37453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [21, 31, 91, 85, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (124217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [28, 33, 87, 31, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (46741) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [87, 2, 19, 6, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (195753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [95, 80, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (182083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 90, 31, 69, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (43303) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [31, 34, 33, 98, 76], ⟨areaIndex (7, 8, 9), true, ((mkRat (64759) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 69, 74, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (86473) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 99, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (345227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 93, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (83953) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [95, 6, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (298639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 90], ⟨areaIndex (0, 3, 8), false, ((mkRat (223739) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [94, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (310217) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 100], ⟨areaIndex (2, 4, 9), true, ((mkRat (179473) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [48, 95, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (244899) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 99], ⟨areaIndex (3, 7, 9), true, ((mkRat (157759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [39, 31, 90, 103, 14, 108], ⟨areaIndex (7, 8, 9), true, ((mkRat (64763) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [43, 108, 20, 86, 18, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (109447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 110, 88, 106, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (363031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 110, 88, 106, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (215237) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [47, 100, 26, 24, 4, 102], ⟨areaIndex (0, 2, 6), true, ((mkRat (75003) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [47, 100, 26, 24, 27, 98, 109], ⟨areaIndex (6, 7, 8), true, ((mkRat (75379) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [48, 98, 31, 95, 21, 105], ⟨areaIndex (2, 3, 8), true, ((mkRat (15647) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [112, 109, 33, 31, 17, 86], ⟨areaIndex (1, 3, 8), true, ((mkRat (42221) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [112, 109, 33, 31, 28, 97], ⟨areaIndex (3, 4, 8), true, ((mkRat (189269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [107, 109, 34, 110, 96, 17, 116], ⟨areaIndex (1, 3, 9), true, ((mkRat (293787) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [108, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (19431) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 113, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (168003) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 114], ⟨areaIndex (0, 7, 8), true, ((mkRat (168379) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [115, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (38897) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 117, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (487493) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [31, 33, 109], ⟨areaIndex (3, 7, 9), true, ((mkRat (157763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 120, 26, 4, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (30009) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [122, 6, 28, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (83241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [126, 31, 122, 117, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (31699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [97, 2, 19, 6, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (197397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [117, 111, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (186599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 121, 31, 69, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (3519) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 101, 33, 121, 104], ⟨areaIndex (7, 8, 9), true, ((mkRat (141737) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 69, 106, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (175423) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 131, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (180207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 125, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (67209) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 121], ⟨areaIndex (0, 3, 8), false, ((mkRat (44061) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [124, 118, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (702313) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [127, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (78199) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 132], ⟨areaIndex (2, 4, 9), true, ((mkRat (361423) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 131], ⟨areaIndex (3, 7, 9), true, ((mkRat (327737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [43, 139, 20, 118, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (27317) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [43, 139, 20, 118, 18, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (27693) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [46, 141, 119, 138, 0, 2, 92], ⟨areaIndex (0, 1, 9), true, ((mkRat (65991) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 141, 119, 138, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (365801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 141, 119, 138, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (42797) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [47, 132, 26, 24, 4, 134], ⟨areaIndex (0, 2, 6), true, ((mkRat (37513) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [47, 132, 26, 24, 27, 130, 131], ⟨areaIndex (6, 7, 8), true, ((mkRat (154281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [48, 130, 31, 117, 39, 69], ⟨areaIndex (0, 7, 8), false, ((mkRat (456927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [48, 130, 31, 117, 126, 137], ⟨areaIndex (2, 3, 8), true, ((mkRat (63597) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [144, 131, 33, 31, 136, 118], ⟨areaIndex (1, 3, 8), true, ((mkRat (216457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [144, 131, 33, 31, 140, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (226907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [144, 131, 33, 31, 28, 129], ⟨areaIndex (3, 4, 8), true, ((mkRat (95679) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [123, 131, 34, 141, 128, 136, 149], ⟨areaIndex (1, 3, 9), true, ((mkRat (298051) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [139, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (50459) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 145, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (84013) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 146], ⟨areaIndex (0, 7, 8), true, ((mkRat (340281) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [139, 152, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (179697) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [148, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (156597) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 151, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (121351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 154, 26, 4, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (75027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [157, 6, 28, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (418423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [160, 31, 157, 151, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (12841) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [129, 2, 19, 6, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (198179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [151, 143, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (47031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 155, 31, 69, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (35471) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 133, 33, 155, 135], ⟨areaIndex (7, 8, 9), true, ((mkRat (18487) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [150, 42, 34, 142, 133], ⟨areaIndex (1, 4, 9), false, ((mkRat (33709) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 69, 138, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (7031) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 165, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (368069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 155], ⟨areaIndex (0, 3, 8), false, ((mkRat (437087) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [163, 140, 166], ⟨areaIndex (1, 3, 4), false, ((mkRat (25931) 50000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [161, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (31441) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 167], ⟨areaIndex (2, 4, 9), true, ((mkRat (14471) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 165], ⟨areaIndex (3, 7, 9), true, ((mkRat (41737) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 9, true⟩, [147, 146, 11, 10, 14, 168], ⟨areaIndex (0, 6, 9), true, ((mkRat (93843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [43, 173, 20, 152, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (430913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [43, 173, 20, 152, 18, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (1393) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [46, 176, 153, 172, 0, 2, 92], ⟨areaIndex (0, 1, 9), true, ((mkRat (264207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 176, 153, 172, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (183209) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 176, 153, 172, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (106869) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [47, 167, 26, 24, 27, 164, 165], ⟨areaIndex (6, 7, 8), true, ((mkRat (39017) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [48, 164, 31, 151, 39, 69], ⟨areaIndex (0, 7, 8), false, ((mkRat (90913) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [48, 164, 31, 151, 160, 171], ⟨areaIndex (2, 3, 8), true, ((mkRat (16089) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [179, 165, 33, 31, 156, 152], ⟨areaIndex (1, 3, 8), true, ((mkRat (221219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [179, 165, 33, 31, 175, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (44637) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [179, 165, 33, 31, 28, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (191911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [158, 165, 34, 176, 162, 156, 183], ⟨areaIndex (1, 3, 9), true, ((mkRat (303213) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [173, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (205629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 159, 174], ⟨areaIndex (0, 2, 9), true, ((mkRat (336897) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 180], ⟨areaIndex (0, 7, 8), true, ((mkRat (85517) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [173, 186, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (730109) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [182, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (39339) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 185, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (484851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [14, 11, 168, 10, 181], ⟨areaIndex (0, 6, 9), true, ((mkRat (9433) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 188, 26, 4, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (75111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [191, 6, 28, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (105023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [195, 31, 191, 185, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (25843) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [172, 2, 19, 4, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (135029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [163, 2, 19, 6, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (49611) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [185, 178, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (188503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 168, 33, 189, 169], ⟨areaIndex (7, 8, 9), true, ((mkRat (151097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [184, 42, 34, 177, 168], ⟨areaIndex (1, 4, 9), false, ((mkRat (16161) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [199, 20, 173, 19, 175], ⟨areaIndex (4, 7, 9), true, ((mkRat (14093) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 69, 172, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (7033) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [40, 184, 2, 200, 92, 34, 168], ⟨areaIndex (1, 4, 7), false, ((mkRat (389963) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 200, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (23253) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [170, 6, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (16597) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [204, 69, 2], ⟨areaIndex (0, 1, 7), true, ((mkRat (483393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 194, 193], ⟨areaIndex (0, 2, 9), true, ((mkRat (21097) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 189], ⟨areaIndex (0, 3, 8), false, ((mkRat (4353) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [199, 175, 201], ⟨areaIndex (1, 3, 4), false, ((mkRat (250493) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [196, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (63043) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 203], ⟨areaIndex (2, 4, 9), true, ((mkRat (14473) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 200], ⟨areaIndex (3, 7, 9), true, ((mkRat (337097) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [202, 34, 200], ⟨areaIndex (4, 7, 8), true, ((mkRat (356841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 9, true⟩, [181, 180, 11, 10, 14, 205], ⟨areaIndex (0, 6, 9), true, ((mkRat (11893) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [43, 213, 20, 186, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (533561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [43, 213, 20, 186, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (6683) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [43, 213, 20, 186, 197, 44, 46], ⟨areaIndex (2, 4, 9), false, ((mkRat (1454) 3125))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [46, 202, 187, 212, 0, 2, 207], ⟨areaIndex (0, 1, 9), true, ((mkRat (265837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 202, 187, 212, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (91767) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 202, 187, 212, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (427059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [218, 203, 26, 24, 4, 208], ⟨areaIndex (0, 2, 6), true, ((mkRat (9429) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [218, 203, 26, 24, 27, 214, 200], ⟨areaIndex (6, 7, 8), true, ((mkRat (39337) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [48, 214, 31, 185, 39, 69], ⟨areaIndex (0, 7, 8), false, ((mkRat (22697) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [48, 214, 31, 185, 195, 211], ⟨areaIndex (2, 3, 8), true, ((mkRat (129341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [221, 200, 33, 31, 190, 186], ⟨areaIndex (1, 3, 8), true, ((mkRat (3516) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [221, 200, 33, 31, 217, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (27647) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [221, 200, 33, 31, 28, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (192181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [192, 200, 34, 202, 198, 190, 226], ⟨areaIndex (1, 3, 9), true, ((mkRat (76651) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [213, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (519) 2500))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 222, 215], ⟨areaIndex (0, 2, 9), true, ((mkRat (5297) 15625))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 223], ⟨areaIndex (0, 7, 8), true, ((mkRat (85837) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [213, 229, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (736701) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [225, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (315341) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 228, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (484581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [70, 2, 69, 206, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (490871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [14, 11, 205, 10, 224], ⟨areaIndex (0, 6, 9), true, ((mkRat (3811) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 231, 26, 4, 218], ⟨areaIndex (0, 2, 6), true, ((mkRat (30231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [234, 6, 28, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (420783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [239, 31, 234, 228, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (64783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [212, 2, 19, 4, 216], ⟨areaIndex (1, 2, 4), true, ((mkRat (33947) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [199, 2, 19, 6, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (199613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [228, 220, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (5899) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 205, 33, 232, 209], ⟨areaIndex (7, 8, 9), true, ((mkRat (152841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [227, 216, 34, 219, 205], ⟨areaIndex (1, 4, 9), false, ((mkRat (125371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [243, 20, 213, 19, 217], ⟨areaIndex (4, 7, 9), true, ((mkRat (114341) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 69, 212, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (21979) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [40, 227, 2, 244, 236, 34, 205], ⟨areaIndex (1, 4, 7), false, ((mkRat (377709) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 244, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (74843) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [210, 6, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (274369) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [248, 69, 2], ⟨areaIndex (0, 1, 7), true, ((mkRat (495647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 238, 237], ⟨areaIndex (0, 2, 9), true, ((mkRat (33943) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 232], ⟨areaIndex (0, 3, 8), false, ((mkRat (21701) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [243, 217, 245], ⟨areaIndex (1, 3, 4), false, ((mkRat (244843) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [240, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (157783) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 247], ⟨areaIndex (2, 4, 9), true, ((mkRat (45229) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 244], ⟨areaIndex (3, 7, 9), true, ((mkRat (338841) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [246, 34, 244], ⟨areaIndex (4, 7, 8), true, ((mkRat (180091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 9, true⟩, [224, 223, 11, 10, 14, 249], ⟨areaIndex (0, 6, 9), true, ((mkRat (95719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [43, 257, 20, 229, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (106211) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [43, 257, 20, 229, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (26623) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [43, 257, 20, 229, 241, 44, 46], ⟨areaIndex (2, 4, 9), false, ((mkRat (462881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [46, 246, 230, 256, 0, 2, 251], ⟨areaIndex (0, 1, 9), true, ((mkRat (270999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 246, 230, 256, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (367817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 246, 230, 256, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (85319) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [262, 247, 26, 24, 4, 252], ⟨areaIndex (0, 2, 6), true, ((mkRat (152023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [262, 247, 26, 24, 27, 258, 244], ⟨areaIndex (6, 7, 8), true, ((mkRat (9919) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [48, 258, 31, 228, 39, 69], ⟨areaIndex (0, 7, 8), false, ((mkRat (90727) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [48, 258, 31, 228, 239, 255], ⟨areaIndex (2, 3, 8), true, ((mkRat (64811) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [265, 244, 33, 31, 233, 229], ⟨areaIndex (1, 3, 8), true, ((mkRat (113723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [265, 244, 33, 31, 261, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (219967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [265, 244, 33, 31, 28, 243], ⟨areaIndex (3, 4, 8), true, ((mkRat (3007) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [235, 244, 34, 246, 242, 233, 270], ⟨areaIndex (1, 3, 9), true, ((mkRat (309257) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [257, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (104337) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 266, 259], ⟨areaIndex (0, 2, 9), true, ((mkRat (170371) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 267], ⟨areaIndex (0, 7, 8), true, ((mkRat (5386) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [257, 273, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (370549) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [269, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (157811) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 272, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (242157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [70, 2, 69, 250, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (126209) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [14, 11, 249, 10, 268], ⟨areaIndex (0, 6, 9), true, ((mkRat (11973) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 275, 26, 4, 262], ⟨areaIndex (0, 2, 6), true, ((mkRat (152287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [278, 6, 28, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (105273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [283, 31, 278, 272, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (129783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [256, 2, 19, 4, 260], ⟨areaIndex (1, 2, 4), true, ((mkRat (13643) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [243, 2, 19, 6, 260], ⟨areaIndex (1, 3, 4), true, ((mkRat (100301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [272, 264, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (37811) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 249, 33, 276, 253], ⟨areaIndex (7, 8, 9), true, ((mkRat (77023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [271, 260, 34, 263, 249], ⟨areaIndex (1, 4, 9), false, ((mkRat (244811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [287, 20, 257, 19, 261], ⟨areaIndex (4, 7, 9), true, ((mkRat (115253) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 69, 256, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (175833) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 288, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (375713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [254, 6, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (280019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 282, 281], ⟨areaIndex (0, 2, 9), true, ((mkRat (341071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 276], ⟨areaIndex (0, 3, 8), false, ((mkRat (54083) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [287, 261, 289], ⟨areaIndex (1, 3, 4), false, ((mkRat (120431) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [284, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (315783) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 291], ⟨areaIndex (2, 4, 9), true, ((mkRat (361833) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 288], ⟨areaIndex (3, 7, 9), true, ((mkRat (170023) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [290, 34, 288], ⟨areaIndex (4, 7, 8), true, ((mkRat (362299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 9, true⟩, [268, 267, 11, 10, 14, 292], ⟨areaIndex (0, 6, 9), true, ((mkRat (96091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [43, 299, 20, 273, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (264647) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [43, 299, 20, 273, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (424763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [43, 299, 20, 273, 285, 44, 46], ⟨areaIndex (2, 4, 9), false, ((mkRat (57647) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [46, 290, 274, 298, 0, 2, 280], ⟨areaIndex (0, 1, 9), true, ((mkRat (27483) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 290, 274, 298, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (368241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 290, 274, 298, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (426333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [304, 291, 26, 24, 4, 294], ⟨areaIndex (0, 2, 6), true, ((mkRat (38229) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [304, 291, 26, 24, 27, 300, 288], ⟨areaIndex (6, 7, 8), true, ((mkRat (2494) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [48, 300, 31, 272, 39, 69], ⟨areaIndex (0, 7, 8), false, ((mkRat (453333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [48, 300, 31, 272, 283, 297], ⟨areaIndex (2, 3, 8), true, ((mkRat (129823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [307, 288, 33, 31, 277, 273], ⟨areaIndex (1, 3, 8), true, ((mkRat (229123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [307, 288, 33, 31, 303, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (219161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [307, 288, 33, 31, 28, 287], ⟨areaIndex (3, 4, 8), true, ((mkRat (192629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [279, 288, 34, 290, 286, 277, 312], ⟨areaIndex (1, 3, 9), true, ((mkRat (311177) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [299, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (26177) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 308, 301], ⟨areaIndex (0, 2, 9), true, ((mkRat (342007) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 309], ⟨areaIndex (0, 7, 8), true, ((mkRat (21601) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [299, 315, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (744223) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [311, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (315823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 314, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (484133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [70, 2, 69, 293, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (64223) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [14, 11, 292, 10, 310], ⟨areaIndex (0, 6, 9), true, ((mkRat (19231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 317, 26, 4, 304], ⟨areaIndex (0, 2, 6), true, ((mkRat (30621) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [320, 6, 28, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (421313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [325, 31, 320, 314, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (64967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [298, 2, 19, 4, 302], ⟨areaIndex (1, 2, 4), true, ((mkRat (34221) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [287, 2, 19, 6, 302], ⟨areaIndex (1, 3, 4), true, ((mkRat (201319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [314, 306, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (18923) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 292, 33, 318, 295], ⟨areaIndex (7, 8, 9), true, ((mkRat (155047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [313, 302, 34, 305, 292], ⟨areaIndex (1, 4, 9), false, ((mkRat (3009) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [329, 20, 299, 19, 303], ⟨areaIndex (4, 7, 9), true, ((mkRat (57941) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [24, 14, 26, 69, 298, 10, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (87917) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 330, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (376957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [296, 6, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (71) 125))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 324, 323], ⟨areaIndex (0, 2, 9), true, ((mkRat (17113) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 318], ⟨areaIndex (0, 3, 8), false, ((mkRat (53969) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [329, 303, 331], ⟨areaIndex (1, 3, 4), false, ((mkRat (476253) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [326, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (157967) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [24, 26, 333], ⟨areaIndex (2, 4, 9), true, ((mkRat (180917) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 330], ⟨areaIndex (3, 7, 9), true, ((mkRat (341047) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [332, 34, 330], ⟨areaIndex (4, 7, 8), true, ((mkRat (363929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 9, true⟩, [310, 309, 11, 10, 14, 334], ⟨areaIndex (0, 6, 9), true, ((mkRat (9641) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [43, 341, 20, 315, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (263929) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [43, 341, 20, 315, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (211881) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [43, 341, 20, 315, 327, 44, 46], ⟨areaIndex (2, 4, 9), false, ((mkRat (459789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [46, 332, 316, 340, 0, 2, 322], ⟨areaIndex (0, 1, 9), true, ((mkRat (69631) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 332, 316, 340, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (73707) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 332, 316, 340, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (53269) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [346, 333, 26, 24, 4, 336], ⟨areaIndex (0, 2, 6), true, ((mkRat (76809) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [346, 333, 26, 24, 339, 28, 341], ⟨areaIndex (3, 6, 7), true, ((mkRat (397483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [346, 333, 26, 24, 27, 342, 330], ⟨areaIndex (6, 7, 8), true, ((mkRat (160349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [48, 342, 31, 314, 39, 69], ⟨areaIndex (0, 7, 8), false, ((mkRat (56641) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 2, 3, false⟩, [48, 342, 31, 314, 325, 339], ⟨areaIndex (2, 3, 8), true, ((mkRat (64981) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [349, 330, 33, 31, 319, 315], ⟨areaIndex (1, 3, 8), true, ((mkRat (115161) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [349, 330, 33, 31, 345, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (21851) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [349, 330, 33, 31, 28, 329], ⟨areaIndex (3, 4, 8), true, ((mkRat (192749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [321, 330, 34, 332, 328, 319, 355], ⟨areaIndex (1, 3, 9), true, ((mkRat (6251) 20000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [341, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (13127) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 350, 343], ⟨areaIndex (0, 2, 9), true, ((mkRat (85757) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 352], ⟨areaIndex (0, 7, 8), true, ((mkRat (346349) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [341, 358, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (746597) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [354, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (157981) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [48, 357, 31], ⟨areaIndex (4, 7, 8), false, ((mkRat (484013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [70, 2, 69, 335, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (520089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [14, 11, 334, 10, 353], ⟨areaIndex (0, 6, 9), true, ((mkRat (96453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 360, 26, 4, 346], ⟨areaIndex (0, 2, 6), true, ((mkRat (153773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [363, 6, 28, 3, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (210733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [28, 16, 351, 328, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (6741) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [368, 31, 363, 357, 48], ⟨areaIndex (2, 3, 8), true, ((mkRat (130037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [340, 2, 19, 4, 344], ⟨areaIndex (1, 2, 4), true, ((mkRat (137257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [329, 2, 19, 6, 344], ⟨areaIndex (1, 3, 4), true, ((mkRat (100949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [357, 348, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (3787) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 10, 351, 69, 39], ⟨areaIndex (4, 6, 7), true, ((mkRat (430531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 334, 33, 361, 337], ⟨areaIndex (7, 8, 9), true, ((mkRat (155801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [356, 344, 34, 347, 334], ⟨areaIndex (1, 4, 9), false, ((mkRat (59317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [373, 20, 341, 19, 345], ⟨areaIndex (4, 7, 9), true, ((mkRat (58201) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [40, 356, 2, 375, 365, 34, 334], ⟨areaIndex (1, 4, 7), false, ((mkRat (358443) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 375, 69, 33, 70, 34, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (188947) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [338, 6, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (573471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 367, 366], ⟨areaIndex (0, 2, 9), true, ((mkRat (171613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [373, 6, 344], ⟨areaIndex (0, 3, 9), true, ((mkRat (77277) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [31, 39, 361], ⟨areaIndex (0, 3, 8), false, ((mkRat (431019) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [373, 345, 376], ⟨areaIndex (1, 3, 4), false, ((mkRat (1474) 3125))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [370, 27, 31], ⟨areaIndex (2, 3, 7), true, ((mkRat (316037) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 375], ⟨areaIndex (3, 7, 9), true, ((mkRat (341801) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [377, 34, 375], ⟨areaIndex (4, 7, 8), true, ((mkRat (365203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 9, true⟩, [353, 352, 11, 10, 14, 379], ⟨areaIndex (0, 6, 9), true, ((mkRat (48323) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [43, 386, 20, 358, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (526783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [43, 386, 20, 358, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (13219) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [43, 386, 20, 358, 371, 44, 46], ⟨areaIndex (2, 4, 9), false, ((mkRat (458731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [46, 377, 359, 340, 4, 69], ⟨areaIndex (0, 4, 9), true, ((mkRat (368777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 377, 359, 340, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (426003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [391, 333, 26, 24, 4, 381], ⟨areaIndex (0, 2, 6), true, ((mkRat (19271) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [391, 333, 26, 24, 36, 6, 382], ⟨areaIndex (0, 3, 6), true, ((mkRat (231271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [391, 333, 26, 24, 385, 28, 386], ⟨areaIndex (3, 6, 7), true, ((mkRat (79577) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [391, 333, 26, 24, 27, 387, 375], ⟨areaIndex (6, 7, 8), true, ((mkRat (40229) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [48, 387, 31, 357, 39, 69], ⟨areaIndex (0, 7, 8), false, ((mkRat (7078) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, false⟩, [48, 377, 386, 373, 384, 378], ⟨areaIndex (1, 4, 9), false, ((mkRat (14649) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [393, 375, 33, 31, 362, 358], ⟨areaIndex (1, 3, 8), true, ((mkRat (11561) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [393, 375, 33, 31, 390, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (218013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [393, 375, 33, 31, 28, 373], ⟨areaIndex (3, 4, 8), true, ((mkRat (96421) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [393, 375, 33, 31, 369, 374, 333], ⟨areaIndex (4, 6, 8), true, ((mkRat (113659) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [364, 375, 34, 377, 372, 362, 400], ⟨areaIndex (1, 3, 9), true, ((mkRat (31361) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (547) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (7494959783) 25000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (3660617137) 8000000000))⟩, ⟨.seed (.cost (2, 3, 7) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (247910847861) 500000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (53361) 40000)⟩, [386, 45], ⟨areaIndex (2, 7, 9), true, ((mkRat (210497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [26, 394, 388], ⟨areaIndex (0, 2, 9), true, ((mkRat (171907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [10, 11, 397], ⟨areaIndex (0, 7, 8), true, ((mkRat (86729) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [398, 10, 11], ⟨areaIndex (6, 7, 8), false, ((mkRat (16687) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [70, 2, 69, 380, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (262211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 10, 395, 69, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (15479) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [24, 406, 26, 4, 391], ⟨areaIndex (0, 2, 6), true, ((mkRat (154287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [340, 2, 19, 4, 389], ⟨areaIndex (1, 2, 4), true, ((mkRat (137537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [373, 2, 19, 6, 389], ⟨areaIndex (1, 3, 4), true, ((mkRat (202331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [402, 392, 34, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (37889) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 379, 33, 407, 383], ⟨areaIndex (7, 8, 9), true, ((mkRat (15639) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [414, 20, 386, 19, 390], ⟨areaIndex (4, 7, 9), true, ((mkRat (29199) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [69, 26, 416, 411, 14, 24, 389], ⟨areaIndex (2, 6, 7), true, ((mkRat (23549) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [40, 401, 2, 415, 409, 34, 379], ⟨areaIndex (1, 4, 7), false, ((mkRat (22197) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [417, 411, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (435679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [402, 6, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (304517) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [414, 390, 399], ⟨areaIndex (1, 3, 4), false, ((mkRat (467947) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [31, 33, 415], ⟨areaIndex (3, 7, 9), true, ((mkRat (34239) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [416, 34, 415], ⟨areaIndex (4, 7, 8), true, ((mkRat (183093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [39, 396, 10, 395, 420, 398], ⟨areaIndex (0, 6, 8), false, ((mkRat (20621) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [39, 396, 10, 395, 36, 45], ⟨areaIndex (2, 3, 6), false, ((mkRat (291119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 3, true⟩, [39, 31, 407, 420, 36, 45], ⟨areaIndex (2, 3, 8), false, ((mkRat (67317) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 7, false⟩, [39, 31, 407, 420, 419, 45], ⟨areaIndex (2, 7, 8), false, ((mkRat (11593) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [39, 31, 407, 420, 6, 48], ⟨areaIndex (3, 4, 8), false, ((mkRat (278469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [41, 403, 11, 410, 69, 398], ⟨areaIndex (0, 6, 7), false, ((mkRat (48851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 2, 7, true⟩, [398, 397, 11, 10, 37, 27], ⟨areaIndex (2, 6, 7), false, ((mkRat (365961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [43, 422, 20, 404, 412, 44, 46], ⟨areaIndex (2, 4, 9), false, ((mkRat (457909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [43, 422, 20, 404, 413, 48], ⟨areaIndex (3, 4, 9), false, ((mkRat (149151) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [46, 416, 405, 340, 45, 48], ⟨areaIndex (3, 7, 9), false, ((mkRat (42589) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 8, true⟩, [46, 416, 405, 340, 426, 428, 31], ⟨areaIndex (3, 8, 9), false, ((mkRat (1992) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 4, false⟩, [431, 333, 26, 24, 431], ⟨areaIndex (2, 4, 6), false, ((mkRat (7563) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [431, 333, 26, 24, 27, 423, 415], ⟨areaIndex (6, 7, 8), true, ((mkRat (161357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, false⟩, [48, 416, 422, 414, 421, 418], ⟨areaIndex (1, 4, 9), false, ((mkRat (46409) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, false⟩, [48, 416, 422, 414, 425, 24, 430], ⟨areaIndex (2, 6, 9), false, ((mkRat (7523) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 7, true⟩, [433, 415, 33, 31, 433], ⟨areaIndex (3, 7, 8), false, ((mkRat (353) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 9, false⟩, [433, 415, 33, 31, 432, 416], ⟨areaIndex (4, 8, 9), false, ((mkRat (3563) 25000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 false true,
    .rectangle 1 9 false false,
    .rectangle 2 8 true true,
    .rectangle 1 11 false true,
    .rectangle 2 10 true false,
    .rectangle 1 13 true false,
    .rectangle 2 12 true false,
    .rectangle 1 7 false false,
    .rectangle 3 11 true false,
    .rectangle 3 13 true true,
    .rectangle 3 7 true true,
    .rectangle 8 11 false true,
    .rectangle 9 10 false false,
    .rectangle 10 13 false true,
    .rectangle 11 12 false false,
    .rectangle 6 9 true false,
    .rectangle 7 8 false false,
    .rectangle 6 13 false false,
    .rectangle 7 12 true false,
    .rectangle 7 12 false true,
    .rectangle 0 3 false true,
    .rectangle 0 12 false false,
    .identity [(-1, [.coordinate 1]), (1, [.coordinate 1, .coordinate 7]), (-1, [.coordinate 3, .coordinate 7]), (1, [.coordinate 6]), (-1, [.area (2, 4, 6) false])],
    .identity [(-1, [.coordinate 1, .coordinate 9]), (1, [.coordinate 1, .coordinate 11]), (-1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9, .coordinate 10]), (-1, [.area (2, 7, 8) false])],
    .identity [(-1, [.coordinate 1, .coordinate 7]), (1, [.coordinate 1, .coordinate 13]), (-1, [.coordinate 6, .coordinate 13]), (1, [.coordinate 7, .coordinate 12]), (-1, [.area (2, 6, 9) false])],
    .identity [(-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.coordinate 11]), (-1, [.area (3, 7, 8) true])],
    .identity [(-1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 2, .coordinate 12]), (1, [.coordinate 10, .coordinate 13]), (1, [.coordinate 11]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.coordinate 13]), (-1, [.area (3, 8, 9) true])],
    .identity [(1, [.coordinate 3, .coordinate 11]), (-1, [.coordinate 3, .coordinate 13]), (-1, [.coordinate 10]), (1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (1, [.coordinate 12]), (-1, [.area (4, 8, 9) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 12]), (-1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 12]), (-1, [.area (1, 4, 9) false])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(-1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9, .coordinate 10]), (-1, [.area (0, 7, 8) false])],
    .identity [(1, [.coordinate 6, .coordinate 9]), (-1, [.coordinate 7, .coordinate 8]), (-1, [.area (0, 6, 7) true])],
    .identity [(-1, [.area (0, 6, 7) true]), (1, [.area (0, 7, 8) false]), (-1, [.area (0, 6, 8) false]), (-1, [.area (6, 7, 8) false])]], [36, 21, 81, 21, 4, 83, 77, 33, 23, 27, 50, 49, 49, 100, 100, 22, 22, 83, 71, 12, 21, 4, 50, 21, 83, 81, 77, 23, 4, 36, 18, 11, 22, 11], [((mkRat (10215179779391) 1000000000000), []), ((mkRat (-142823) 500000), [0]), (1, [0, 3]), ((mkRat (-45197) 1000000), [1]), ((mkRat (230891) 1000000), [2]), ((mkRat (-156891) 200000), [3]), ((mkRat (-1929) 8000), [6]), ((mkRat (608773) 1000000), [7]), ((mkRat (80837) 1000000), [8]), ((mkRat (15738929) 500000), [9]), ((mkRat (53033) 125000), [10]), ((mkRat (51887) 1000000), [11]), ((mkRat (313) 100000), [12]), ((mkRat (-1029) 6250), [13]), (-18, [28]), (-36, [37]), (-33, [81]), (-11, [82]), (-4, [163]), (-50, [260]), (-83, [283]), (-21, [292]), (-81, [392]), (-77, [403]), (-23, [503]), (-11, [692])], [2, 3, 10, 11, 19, 24, 26, 27, 31, 33, 34, 35, 36, 408, 424, 427, 429, 434, 435, 436, 437, 438, 439, 440]⟩⟩

def mmpm_node_rpmmmmmmmStage0Input : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]

def mmpm_node_rpmmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rpmmmmmmmStage0SignData1 : List SignStep := (mmpm_node_rpmmmmmmmStage0.signs.drop 0).take 8
def mmpm_node_rpmmmmmmmStage0Facts1 : List SFact := mmpm_node_rpmmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage0Facts0
theorem mmpm_node_rpmmmmmmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts0 mmpm_node_rpmmmmmmmStage0SignData1 = some mmpm_node_rpmmmmmmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0SignData2 : List SignStep := (mmpm_node_rpmmmmmmmStage0.signs.drop 8).take 8
def mmpm_node_rpmmmmmmmStage0Facts2 : List SFact := mmpm_node_rpmmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage0Facts1
theorem mmpm_node_rpmmmmmmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts1 mmpm_node_rpmmmmmmmStage0SignData2 = some mmpm_node_rpmmmmmmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0SignData3 : List SignStep := (mmpm_node_rpmmmmmmmStage0.signs.drop 16).take 8
def mmpm_node_rpmmmmmmmStage0Facts3 : List SFact := mmpm_node_rpmmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage0Facts2
theorem mmpm_node_rpmmmmmmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts2 mmpm_node_rpmmmmmmmStage0SignData3 = some mmpm_node_rpmmmmmmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0SignData4 : List SignStep := (mmpm_node_rpmmmmmmmStage0.signs.drop 24).take 7
def mmpm_node_rpmmmmmmmStage0Facts4 : List SFact := mmpm_node_rpmmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage0Facts3
theorem mmpm_node_rpmmmmmmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts3 mmpm_node_rpmmmmmmmStage0SignData4 = some mmpm_node_rpmmmmmmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts0 mmpm_node_rpmmmmmmmStage0.signs = some mmpm_node_rpmmmmmmmStage0Facts4 := by
  let chunks := mmpm_node_rpmmmmmmmStage0SignData1 ++ (mmpm_node_rpmmmmmmmStage0SignData2 ++ (mmpm_node_rpmmmmmmmStage0SignData3 ++ (mmpm_node_rpmmmmmmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rpmmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts0 steps = some mmpm_node_rpmmmmmmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmmmmmmmStage0Signs1_checked (replaySigns_compose mmpm_node_rpmmmmmmmStage0Signs2_checked (replaySigns_compose mmpm_node_rpmmmmmmmStage0Signs3_checked (mmpm_node_rpmmmmmmmStage0Signs4_checked))))

theorem mmpm_node_rpmmmmmmmStage0Seeds0_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds1_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds2_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds3_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds4_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds5_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds6_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds7_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds8_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.area.seeds (64,4)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Seeds_checked : mmpm_node_rpmmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmStage0Seeds0_checked, mmpm_node_rpmmmmmmmStage0Seeds1_checked, mmpm_node_rpmmmmmmmStage0Seeds2_checked, mmpm_node_rpmmmmmmmStage0Seeds3_checked, mmpm_node_rpmmmmmmmStage0Seeds4_checked, mmpm_node_rpmmmmmmmStage0Seeds5_checked, mmpm_node_rpmmmmmmmStage0Seeds6_checked, mmpm_node_rpmmmmmmmStage0Seeds7_checked, mmpm_node_rpmmmmmmmStage0Seeds8_checked]

def mmpm_node_rpmmmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (9084334451) 50000000000))⟩,
    ⟨13, true, ((mkRat (88807) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (122820081) 312500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (102293) 250000))⟩,
    ⟨26, true, ((mkRat (24910698239) 250000000000))⟩,
    ⟨34, true, ((mkRat (59420936863) 62500000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (4769391337) 25000000000))⟩,
    ⟨47, true, ((mkRat (334169) 500000))⟩,
    ⟨48, true, ((mkRat (3334933311) 6250000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (12874602901) 100000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (78602347331) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (745085060533) 1000000000000))⟩,
    ⟨13, false, ((mkRat (912637) 1000000))⟩,
    ⟨17, false, ((mkRat (912637) 1000000))⟩,
    ⟨23, false, ((mkRat (23191730463) 125000000000))⟩,
    ⟨27, false, ((mkRat (816409) 1000000))⟩,
    ⟨29, false, ((mkRat (716259291561) 1000000000000))⟩,
    ⟨34, false, ((mkRat (494196018737) 500000000000))⟩,
    ⟨37, false, ((mkRat (1404958321) 1562500000))⟩,
    ⟨47, false, ((mkRat (454823939193) 500000000000))⟩,
    ⟨48, false, ((mkRat (21371931741) 25000000000))⟩,
    ⟨49, false, ((mkRat (74409176251) 125000000000))⟩,
    ⟨78, false, ((mkRat (341342749) 625000000))⟩,
    ⟨123, false, ((mkRat (158049571367) 250000000000))⟩,
    ⟨127, false, ((mkRat (983960939467) 1000000000000))⟩,
    ⟨128, false, ((mkRat (709518412141) 1000000000000))⟩,
    ⟨137, false, ((mkRat (886087) 1000000))⟩,
    ⟨178, false, ((mkRat (119330163267) 200000000000))⟩,
    ⟨234, false, ((mkRat (8258211889) 12500000000))⟩,
    ⟨237, false, ((mkRat (134152833869) 250000000000))⟩,
    ⟨247, false, ((mkRat (449049) 500000))⟩,
    ⟨249, false, ((mkRat (52077288183) 100000000000))⟩,
    ⟨347, false, ((mkRat (397896481263) 500000000000))⟩,
    ⟨379, false, ((mkRat (105505493003) 200000000000))⟩,
    ⟨478, false, ((mkRat (13602143259) 25000000000))⟩,
    ⟨29, true, ((mkRat (142821) 500000))⟩,
    ⟨38, false, ((mkRat (263587) 500000))⟩,
    ⟨36, true, ((mkRat (75331) 500000))⟩,
    ⟨26, true, ((mkRat (1551) 12500))⟩,
    ⟨346, true, ((mkRat (61417) 500000))⟩,
    ⟨234, true, ((mkRat (183389) 500000))⟩,
    ⟨139, true, ((mkRat (68109) 500000))⟩,
    ⟨138, true, ((mkRat (73181) 500000))⟩,
    ⟨348, true, ((mkRat (138743) 1000000))⟩,
    ⟨134, true, ((mkRat (168153) 1000000))⟩,
    ⟨148, true, ((mkRat (24473) 250000))⟩,
    ⟨46, true, ((mkRat (20991) 100000))⟩,
    ⟨49, true, ((mkRat (124997) 500000))⟩,
    ⟨349, true, ((mkRat (144001) 1000000))⟩,
    ⟨479, true, ((mkRat (51061) 500000))⟩,
    ⟨789, true, ((mkRat (49219) 500000))⟩,
    ⟨36, true, ((mkRat (178219) 1000000))⟩,
    ⟨469, true, ((mkRat (29627) 250000))⟩,
    ⟨678, true, ((mkRat (22813) 200000))⟩,
    ⟨169, true, ((mkRat (3801) 40000))⟩,
    ⟨349, true, ((mkRat (28859) 200000))⟩,
    ⟨16, true, ((mkRat (30967) 200000))⟩,
    ⟨19, true, ((mkRat (101011) 500000))⟩,
    ⟨139, true, ((mkRat (192537) 1000000))⟩,
    ⟨369, true, ((mkRat (146661) 1000000))⟩,
    ⟨279, true, ((mkRat (159619) 1000000))⟩,
    ⟨24, false, ((mkRat (201787) 250000))⟩,
    ⟨27, false, ((mkRat (201427) 250000))⟩,
    ⟨29, true, ((mkRat (969) 3125))⟩,
    ⟨47, true, ((mkRat (745561) 1000000))⟩,
    ⟨37, true, ((mkRat (735087) 1000000))⟩,
    ⟨38, true, ((mkRat (1173) 5000))⟩,
    ⟨78, true, ((mkRat (60013) 200000))⟩,
    ⟨129, true, ((mkRat (11241) 40000))⟩,
    ⟨167, true, ((mkRat (11241) 40000))⟩,
    ⟨249, true, ((mkRat (76127) 250000))⟩,
    ⟨379, true, ((mkRat (142219) 500000))⟩,
    ⟨346, true, ((mkRat (129719) 1000000))⟩,
    ⟨39, false, ((mkRat (816657) 1000000))⟩,
    ⟨367, true, ((mkRat (8479) 25000))⟩,
    ⟨368, true, ((mkRat (22277) 200000))⟩,
    ⟨678, true, ((mkRat (120827) 1000000))⟩,
    ⟨689, true, ((mkRat (117411) 1000000))⟩,
    ⟨46, true, ((mkRat (49221) 200000))⟩,
    ⟨38, false, ((mkRat (506109) 1000000))⟩,
    ⟨478, true, ((mkRat (77177) 250000))⟩,
    ⟨789, true, ((mkRat (104539) 1000000))⟩,
    ⟨146, true, ((mkRat (50779) 500000))⟩,
    ⟨236, true, ((mkRat (1948) 15625))⟩,
    ⟨469, true, ((mkRat (131659) 1000000))⟩,
    ⟨39, false, ((mkRat (813743) 1000000))⟩,
    ⟨479, true, ((mkRat (25673) 250000))⟩,
    ⟨29, false, ((mkRat (11162) 15625))⟩,
    ⟨379, false, ((mkRat (496337) 1000000))⟩,
    ⟨26, true, ((mkRat (32111) 250000))⟩,
    ⟨267, true, ((mkRat (152439) 1000000))⟩,
    ⟨367, true, ((mkRat (177041) 500000))⟩,
    ⟨678, true, ((mkRat (133581) 1000000))⟩,
    ⟨169, true, ((mkRat (130151) 1000000))⟩,
    ⟨78, false, ((mkRat (544787) 1000000))⟩,
    ⟨138, true, ((mkRat (5191) 31250))⟩,
    ⟨168, true, ((mkRat (135191) 1000000))⟩,
    ⟨348, true, ((mkRat (157073) 1000000))⟩,
    ⟨139, true, ((mkRat (51347) 200000))⟩,
    ⟨169, true, ((mkRat (69291) 500000))⟩,
    ⟨349, true, ((mkRat (148271) 1000000))⟩,
    ⟨369, true, ((mkRat (156391) 1000000))⟩,
    ⟨279, true, ((mkRat (166163) 1000000))⟩,
    ⟨29, true, ((mkRat (78611) 250000))⟩,
    ⟨78, true, ((mkRat (319581) 1000000))⟩,
    ⟨89, true, ((mkRat (303411) 1000000))⟩,
    ⟨167, true, ((mkRat (162291) 500000))⟩,
    ⟨249, true, ((mkRat (317659) 1000000))⟩,
    ⟨17, true, ((mkRat (404109) 1000000))⟩,
    ⟨26, true, ((mkRat (129223) 1000000))⟩,
    ⟨126, true, ((mkRat (93717) 1000000))⟩,
    ⟨267, true, ((mkRat (19201) 125000))⟩,
    ⟨38, true, ((mkRat (128099) 500000))⟩,
    ⟨346, true, ((mkRat (140033) 1000000))⟩,
    ⟨238, true, ((mkRat (24483) 250000))⟩,
    ⟨348, true, ((mkRat (78909) 500000))⟩,
    ⟨134, true, ((mkRat (85849) 500000))⟩,
    ⟨49, true, ((mkRat (77623) 250000))⟩,
    ⟨349, true, ((mkRat (160747) 1000000))⟩,
    ⟨467, true, ((mkRat (36537) 100000))⟩,
    ⟨478, true, ((mkRat (323771) 1000000))⟩,
    ⟨789, true, ((mkRat (114477) 1000000))⟩,
    ⟨36, true, ((mkRat (93833) 500000))⟩,
    ⟨469, true, ((mkRat (66729) 500000))⟩,
    ⟨89, true, ((mkRat (309801) 1000000))⟩,
    ⟨29, true, ((mkRat (315223) 1000000))⟩,
    ⟨38, false, ((mkRat (486593) 1000000))⟩,
    ⟨237, true, ((mkRat (70983) 250000))⟩,
    ⟨249, true, ((mkRat (159729) 500000))⟩,
    ⟨379, true, ((mkRat (300477) 1000000))⟩,
    ⟨368, true, ((mkRat (14361) 125000))⟩,
    ⟨46, true, ((mkRat (126969) 500000))⟩,
    ⟨248, false, ((mkRat (678499) 1000000))⟩,
    ⟨789, true, ((mkRat (116413) 1000000))⟩,
    ⟨146, true, ((mkRat (50997) 500000))⟩,
    ⟨236, true, ((mkRat (25287) 200000))⟩,
    ⟨469, true, ((mkRat (34089) 250000))⟩,
    ⟨39, false, ((mkRat (16259) 20000))⟩,
    ⟨479, true, ((mkRat (13047) 125000))⟩,
    ⟨16, true, ((mkRat (10081) 62500))⟩,
    ⟨126, true, ((mkRat (18777) 200000))⟩,
    ⟨379, false, ((mkRat (120651) 250000))⟩,
    ⟨26, true, ((mkRat (64681) 500000))⟩,
    ⟨367, true, ((mkRat (90029) 250000))⟩,
    ⟨678, true, ((mkRat (17299) 125000))⟩,
    ⟨78, false, ((mkRat (528643) 1000000))⟩,
    ⟨238, true, ((mkRat (99171) 1000000))⟩,
    ⟨169, true, ((mkRat (71587) 500000))⟩,
    ⟨138, true, ((mkRat (18321) 100000))⟩,
    ⟨168, true, ((mkRat (29459) 200000))⟩,
    ⟨268, true, ((mkRat (14093) 125000))⟩,
    ⟨348, true, ((mkRat (164713) 1000000))⟩,
    ⟨139, true, ((mkRat (131591) 500000))⟩,
    ⟨169, true, ((mkRat (148731) 1000000))⟩,
    ⟨369, true, ((mkRat (20273) 125000))⟩,
    ⟨279, true, ((mkRat (175533) 1000000))⟩,
    ⟨18, true, ((mkRat (401591) 1000000))⟩,
    ⟨29, true, ((mkRat (157681) 500000))⟩,
    ⟨78, true, ((mkRat (40549) 125000))⟩,
    ⟨167, true, ((mkRat (334731) 1000000))⟩,
    ⟨237, true, ((mkRat (285171) 1000000))⟩,
    ⟨249, true, ((mkRat (80589) 250000))⟩,
    ⟨478, false, ((mkRat (3363) 6250))⟩,
    ⟨26, true, ((mkRat (129387) 1000000))⟩,
    ⟨234, true, ((mkRat (186651) 500000))⟩,
    ⟨38, true, ((mkRat (52651) 200000))⟩,
    ⟨346, true, ((mkRat (142619) 1000000))⟩,
    ⟨238, true, ((mkRat (2053) 20000))⟩,
    ⟨134, true, ((mkRat (173647) 1000000))⟩,
    ⟨49, true, ((mkRat (315159) 1000000))⟩,
    ⟨349, true, ((mkRat (164151) 1000000))⟩,
    ⟨478, true, ((mkRat (81871) 250000))⟩,
    ⟨789, true, ((mkRat (12121) 100000))⟩,
    ⟨36, true, ((mkRat (96153) 500000))⟩,
    ⟨16, true, ((mkRat (80759) 500000))⟩,
    ⟨19, true, ((mkRat (214757) 1000000))⟩,
    ⟨89, true, ((mkRat (63569) 200000))⟩,
    ⟨13, true, ((mkRat (55853) 125000))⟩,
    ⟨24, false, ((mkRat (50039) 62500))⟩,
    ⟨27, false, ((mkRat (799537) 1000000))⟩,
    ⟨29, true, ((mkRat (315387) 1000000))⟩,
    ⟨38, false, ((mkRat (240891) 500000))⟩,
    ⟨237, true, ((mkRat (5773) 20000))⟩,
    ⟨379, true, ((mkRat (30721) 100000))⟩,
    ⟨29, false, ((mkRat (356257) 500000))⟩,
    ⟨368, true, ((mkRat (116481) 1000000))⟩,
    ⟨46, true, ((mkRat (51557) 200000))⟩,
    ⟨248, false, ((mkRat (677229) 1000000))⟩,
    ⟨146, true, ((mkRat (4089) 40000))⟩,
    ⟨236, true, ((mkRat (32279) 250000))⟩,
    ⟨469, true, ((mkRat (140613) 1000000))⟩,
    ⟨39, false, ((mkRat (203213) 250000))⟩,
    ⟨49, false, ((mkRat (590081) 1000000))⟩,
    ⟨249, false, ((mkRat (517167) 1000000))⟩,
    ⟨479, true, ((mkRat (52541) 500000))⟩,
    ⟨16, true, ((mkRat (5061) 31250))⟩,
    ⟨29, false, ((mkRat (706557) 1000000))⟩,
    ⟨379, false, ((mkRat (59979) 125000))⟩,
    ⟨26, true, ((mkRat (65147) 500000))⟩,
    ⟨267, true, ((mkRat (39091) 250000))⟩,
    ⟨367, true, ((mkRat (364879) 1000000))⟩,
    ⟨678, true, ((mkRat (140239) 1000000))⟩,
    ⟨78, false, ((mkRat (130213) 250000))⟩,
    ⟨238, true, ((mkRat (10337) 100000))⟩,
    ⟨138, true, ((mkRat (92759) 500000))⟩,
    ⟨168, true, ((mkRat (150653) 1000000))⟩,
    ⟨268, true, ((mkRat (28601) 250000))⟩,
    ⟨348, true, ((mkRat (41581) 250000))⟩,
    ⟨139, true, ((mkRat (265901) 1000000))⟩,
    ⟨169, true, ((mkRat (37967) 250000))⟩,
    ⟨369, true, ((mkRat (165301) 1000000))⟩,
    ⟨279, true, ((mkRat (89733) 500000))⟩,
    ⟨18, true, ((mkRat (81121) 200000))⟩,
    ⟨29, true, ((mkRat (158147) 500000))⟩,
    ⟨78, true, ((mkRat (326239) 1000000))⟩,
    ⟨167, true, ((mkRat (84467) 250000))⟩,
    ⟨237, true, ((mkRat (28937) 100000))⟩,
    ⟨249, true, ((mkRat (326613) 1000000))⟩,
    ⟨478, false, ((mkRat (536469) 1000000))⟩,
    ⟨26, true, ((mkRat (130457) 1000000))⟩,
    ⟨126, true, ((mkRat (2357) 25000))⟩,
    ⟨234, true, ((mkRat (188871) 500000))⟩,
    ⟨38, true, ((mkRat (264743) 1000000))⟩,
    ⟨346, true, ((mkRat (18043) 125000))⟩,
    ⟨238, true, ((mkRat (6539) 62500))⟩,
    ⟨134, true, ((mkRat (5491) 31250))⟩,
    ⟨49, true, ((mkRat (159507) 500000))⟩,
    ⟨349, true, ((mkRat (33099) 200000))⟩,
    ⟨478, true, ((mkRat (328909) 1000000))⟩,
    ⟨789, true, ((mkRat (124329) 1000000))⟩,
    ⟨36, true, ((mkRat (19383) 100000))⟩,
    ⟨16, true, ((mkRat (164401) 1000000))⟩,
    ⟨89, true, ((mkRat (321571) 1000000))⟩,
    ⟨24, false, ((mkRat (99523) 125000))⟩,
    ⟨27, false, ((mkRat (397669) 500000))⟩,
    ⟨29, true, ((mkRat (316457) 1000000))⟩,
    ⟨38, false, ((mkRat (95987) 200000))⟩,
    ⟨237, true, ((mkRat (4541) 15625))⟩,
    ⟨379, true, ((mkRat (310329) 1000000))⟩,
    ⟨368, true, ((mkRat (23427) 200000))⟩,
    ⟨46, true, ((mkRat (259049) 1000000))⟩,
    ⟨248, false, ((mkRat (676741) 1000000))⟩,
    ⟨146, true, ((mkRat (102463) 1000000))⟩,
    ⟨236, true, ((mkRat (130361) 1000000))⟩,
    ⟨469, true, ((mkRat (142603) 1000000))⟩,
    ⟨39, false, ((mkRat (812811) 1000000))⟩,
    ⟨49, false, ((mkRat (586033) 1000000))⟩,
    ⟨249, false, ((mkRat (32097) 62500))⟩,
    ⟨479, true, ((mkRat (10541) 100000))⟩,
    ⟨29, false, ((mkRat (702429) 1000000))⟩,
    ⟨379, false, ((mkRat (237983) 500000))⟩,
    ⟨26, true, ((mkRat (26281) 200000))⟩,
    ⟨267, true, ((mkRat (158177) 1000000))⟩,
    ⟨367, true, ((mkRat (9181) 25000))⟩,
    ⟨678, true, ((mkRat (70697) 500000))⟩,
    ⟨78, false, ((mkRat (64879) 125000))⟩,
    ⟨238, true, ((mkRat (52443) 500000))⟩,
    ⟨138, true, ((mkRat (187557) 1000000))⟩,
    ⟨168, true, ((mkRat (152347) 1000000))⟩,
    ⟨268, true, ((mkRat (57747) 500000))⟩,
    ⟨348, true, ((mkRat (83969) 500000))⟩,
    ⟨139, true, ((mkRat (267887) 1000000))⟩,
    ⟨169, true, ((mkRat (153073) 1000000))⟩,
    ⟨369, true, ((mkRat (166797) 1000000))⟩,
    ⟨279, true, ((mkRat (22661) 125000))⟩,
    ⟨18, true, ((mkRat (102437) 250000))⟩,
    ⟨29, true, ((mkRat (63481) 200000))⟩,
    ⟨78, true, ((mkRat (163697) 500000))⟩,
    ⟨167, true, ((mkRat (339073) 1000000))⟩,
    ⟨237, true, ((mkRat (145443) 500000))⟩,
    ⟨249, true, ((mkRat (328603) 1000000))⟩,
    ⟨478, false, ((mkRat (106971) 200000))⟩,
    ⟨26, true, ((mkRat (131577) 1000000))⟩,
    ⟨126, true, ((mkRat (4727) 50000))⟩,
    ⟨234, true, ((mkRat (75869) 200000))⟩,
    ⟨38, true, ((mkRat (133117) 500000))⟩,
    ⟨346, true, ((mkRat (145663) 1000000))⟩,
    ⟨238, true, ((mkRat (52859) 500000))⟩,
    ⟨134, true, ((mkRat (177139) 1000000))⟩,
    ⟨49, true, ((mkRat (20051) 62500))⟩,
    ⟨349, true, ((mkRat (166451) 1000000))⟩,
    ⟨478, true, ((mkRat (329801) 1000000))⟩,
    ⟨789, true, ((mkRat (125753) 1000000))⟩,
    ⟨36, true, ((mkRat (38983) 200000))⟩,
    ⟨16, true, ((mkRat (166113) 1000000))⟩,
    ⟨89, true, ((mkRat (40409) 125000))⟩,
    ⟨24, false, ((mkRat (794581) 1000000))⟩,
    ⟨27, false, ((mkRat (396911) 500000))⟩,
    ⟨29, true, ((mkRat (317577) 1000000))⟩,
    ⟨38, false, ((mkRat (23939) 50000))⟩,
    ⟨237, true, ((mkRat (145859) 500000))⟩,
    ⟨379, true, ((mkRat (311753) 1000000))⟩,
    ⟨368, true, ((mkRat (117619) 1000000))⟩,
    ⟨46, true, ((mkRat (259949) 1000000))⟩,
    ⟨248, false, ((mkRat (169109) 250000))⟩,
    ⟨146, true, ((mkRat (51313) 500000))⟩,
    ⟨236, true, ((mkRat (26177) 200000))⟩,
    ⟨469, true, ((mkRat (35897) 250000))⟩,
    ⟨39, false, ((mkRat (812781) 1000000))⟩,
    ⟨49, false, ((mkRat (584119) 1000000))⟩,
    ⟨249, false, ((mkRat (255951) 500000))⟩,
    ⟨479, true, ((mkRat (105559) 1000000))⟩,
    ⟨29, false, ((mkRat (43807) 62500))⟩,
    ⟨379, false, ((mkRat (474159) 1000000))⟩,
    ⟨26, true, ((mkRat (2063) 15625))⟩,
    ⟨267, true, ((mkRat (79509) 500000))⟩,
    ⟨367, true, ((mkRat (184221) 500000))⟩,
    ⟨678, true, ((mkRat (141971) 1000000))⟩,
    ⟨78, false, ((mkRat (64651) 125000))⟩,
    ⟨238, true, ((mkRat (105893) 1000000))⟩,
    ⟨138, true, ((mkRat (188661) 1000000))⟩,
    ⟨168, true, ((mkRat (76523) 500000))⟩,
    ⟨268, true, ((mkRat (28999) 250000))⟩,
    ⟨348, true, ((mkRat (84383) 500000))⟩,
    ⟨139, true, ((mkRat (67321) 250000))⟩,
    ⟨169, true, ((mkRat (15369) 100000))⟩,
    ⟨369, true, ((mkRat (6713) 40000))⟩,
    ⟨279, true, ((mkRat (4553) 25000))⟩,
    ⟨18, true, ((mkRat (412159) 1000000))⟩,
    ⟨29, true, ((mkRat (19877) 62500))⟩,
    ⟨78, true, ((mkRat (327971) 1000000))⟩,
    ⟨167, true, ((mkRat (33969) 100000))⟩,
    ⟨237, true, ((mkRat (291893) 1000000))⟩,
    ⟨249, true, ((mkRat (82397) 250000))⟩,
    ⟨478, false, ((mkRat (534027) 1000000))⟩,
    ⟨26, true, ((mkRat (26423) 200000))⟩,
    ⟨126, true, ((mkRat (94661) 1000000))⟩,
    ⟨234, true, ((mkRat (38041) 100000))⟩,
    ⟨38, true, ((mkRat (266999) 1000000))⟩,
    ⟨346, true, ((mkRat (29299) 200000))⟩,
    ⟨238, true, ((mkRat (106359) 1000000))⟩,
    ⟨134, true, ((mkRat (177871) 1000000))⟩,
    ⟨49, true, ((mkRat (321701) 1000000))⟩,
    ⟨349, true, ((mkRat (20867) 125000))⟩,
    ⟨478, true, ((mkRat (165123) 500000))⟩,
    ⟨789, true, ((mkRat (126499) 1000000))⟩,
    ⟨36, true, ((mkRat (195519) 1000000))⟩,
    ⟨16, true, ((mkRat (166943) 1000000))⟩,
    ⟨89, true, ((mkRat (324163) 1000000))⟩,
    ⟨24, false, ((mkRat (198379) 250000))⟩,
    ⟨27, false, ((mkRat (158563) 200000))⟩,
    ⟨29, true, ((mkRat (63623) 200000))⟩,
    ⟨38, false, ((mkRat (478203) 1000000))⟩,
    ⟨237, true, ((mkRat (292359) 1000000))⟩,
    ⟨379, true, ((mkRat (312499) 1000000))⟩,
    ⟨368, true, ((mkRat (117859) 1000000))⟩,
    ⟨46, true, ((mkRat (5209) 20000))⟩,
    ⟨248, false, ((mkRat (169071) 250000))⟩,
    ⟨146, true, ((mkRat (102711) 1000000))⟩,
    ⟨236, true, ((mkRat (131249) 1000000))⟩,
    ⟨469, true, ((mkRat (4501) 31250))⟩,
    ⟨39, false, ((mkRat (812759) 1000000))⟩,
    ⟨49, false, ((mkRat (145771) 250000))⟩,
    ⟨249, false, ((mkRat (511037) 1000000))⟩,
    ⟨479, true, ((mkRat (105637) 1000000))⟩,
    ⟨29, false, ((mkRat (699923) 1000000))⟩,
    ⟨379, false, ((mkRat (29579) 62500))⟩,
    ⟨26, true, ((mkRat (132353) 1000000))⟩,
    ⟨267, true, ((mkRat (79719) 500000))⟩,
    ⟨367, true, ((mkRat (73823) 200000))⟩,
    ⟨678, true, ((mkRat (14227) 100000))⟩,
    ⟨78, false, ((mkRat (516273) 1000000))⟩,
    ⟨238, true, ((mkRat (106457) 1000000))⟩,
    ⟨138, true, ((mkRat (47323) 250000))⟩,
    ⟨168, true, ((mkRat (76701) 500000))⟩,
    ⟨268, true, ((mkRat (116279) 1000000))⟩,
    ⟨348, true, ((mkRat (8459) 50000))⟩,
    ⟨139, true, ((mkRat (270013) 1000000))⟩,
    ⟨169, true, ((mkRat (154007) 1000000))⟩,
    ⟨369, true, ((mkRat (84199) 500000))⟩,
    ⟨279, true, ((mkRat (45639) 250000))⟩,
    ⟨18, true, ((mkRat (82669) 200000))⟩,
    ⟨29, true, ((mkRat (318353) 1000000))⟩,
    ⟨78, true, ((mkRat (32827) 100000))⟩,
    ⟨167, true, ((mkRat (340007) 1000000))⟩,
    ⟨237, true, ((mkRat (292457) 1000000))⟩,
    ⟨249, true, ((mkRat (20627) 62500))⟩,
    ⟨478, false, ((mkRat (533613) 1000000))⟩,
    ⟨26, true, ((mkRat (132397) 1000000))⟩,
    ⟨126, true, ((mkRat (94721) 1000000))⟩,
    ⟨234, true, ((mkRat (190503) 500000))⟩,
    ⟨38, true, ((mkRat (267381) 1000000))⟩,
    ⟨346, true, ((mkRat (73467) 500000))⟩,
    ⟨238, true, ((mkRat (1067) 10000))⟩,
    ⟨134, true, ((mkRat (22283) 125000))⟩,
    ⟨49, true, ((mkRat (64421) 200000))⟩,
    ⟨349, true, ((mkRat (41793) 250000))⟩,
    ⟨478, true, ((mkRat (330477) 1000000))⟩,
    ⟨789, true, ((mkRat (126883) 1000000))⟩,
    ⟨36, true, ((mkRat (19583) 100000))⟩,
    ⟨16, true, ((mkRat (167359) 1000000))⟩,
    ⟨89, true, ((mkRat (162311) 500000))⟩,
    ⟨38, false, ((mkRat (29869) 62500))⟩,
    ⟨237, true, ((mkRat (2927) 10000))⟩,
    ⟨379, true, ((mkRat (312883) 1000000))⟩,
    ⟨368, true, ((mkRat (11799) 100000))⟩,
    ⟨46, true, ((mkRat (260707) 1000000))⟩,
    ⟨248, false, ((mkRat (135241) 200000))⟩,
    ⟨146, true, ((mkRat (25689) 250000))⟩,
    ⟨236, true, ((mkRat (131441) 1000000))⟩,
    ⟨469, true, ((mkRat (144247) 1000000))⟩,
    ⟨39, false, ((mkRat (203187) 250000))⟩,
    ⟨49, false, ((mkRat (582551) 1000000))⟩,
    ⟨249, false, ((mkRat (7978) 15625))⟩,
    ⟨479, true, ((mkRat (52839) 500000))⟩,
    ⟨379, false, ((mkRat (472859) 1000000))⟩,
    ⟨267, true, ((mkRat (159657) 1000000))⟩,
    ⟨367, true, ((mkRat (369469) 1000000))⟩,
    ⟨678, true, ((mkRat (5697) 40000))⟩,
    ⟨78, false, ((mkRat (103161) 200000))⟩,
    ⟨238, true, ((mkRat (1668) 15625))⟩,
    ⟨138, true, ((mkRat (94799) 500000))⟩,
    ⟨168, true, ((mkRat (76789) 500000))⟩,
    ⟨268, true, ((mkRat (14553) 125000))⟩,
    ⟨348, true, ((mkRat (169371) 1000000))⟩,
    ⟨139, true, ((mkRat (33799) 125000))⟩,
    ⟨169, true, ((mkRat (154169) 1000000))⟩,
    ⟨369, true, ((mkRat (1687) 10000))⟩,
    ⟨279, true, ((mkRat (9139) 50000))⟩,
    ⟨18, true, ((mkRat (413937) 1000000))⟩,
    ⟨78, true, ((mkRat (13137) 40000))⟩,
    ⟨167, true, ((mkRat (340169) 1000000))⟩,
    ⟨237, true, ((mkRat (18297) 62500))⟩,
    ⟨249, true, ((mkRat (330247) 1000000))⟩,
    ⟨478, false, ((mkRat (266711) 500000))⟩,
    ⟨126, true, ((mkRat (2961) 31250))⟩,
    ⟨234, true, ((mkRat (190659) 500000))⟩,
    ⟨38, true, ((mkRat (133779) 500000))⟩,
    ⟨238, true, ((mkRat (106869) 1000000))⟩,
    ⟨134, true, ((mkRat (35693) 200000))⟩,
    ⟨49, true, ((mkRat (322303) 1000000))⟩,
    ⟨349, true, ((mkRat (167283) 1000000))⟩,
    ⟨478, true, ((mkRat (330597) 1000000))⟩,
    ⟨789, true, ((mkRat (63541) 500000))⟩,
    ⟨36, true, ((mkRat (97989) 500000))⟩,
    ⟨16, true, ((mkRat (83783) 500000))⟩,
    ⟨89, true, ((mkRat (16243) 50000))⟩,
    ⟨38, false, ((mkRat (477749) 1000000))⟩,
    ⟨237, true, ((mkRat (292869) 1000000))⟩,
    ⟨379, true, ((mkRat (156541) 500000))⟩,
    ⟨46, true, ((mkRat (26083) 100000))⟩,
    ⟨248, false, ((mkRat (169041) 250000))⟩,
    ⟨146, true, ((mkRat (102779) 1000000))⟩,
    ⟨236, true, ((mkRat (131537) 1000000))⟩,
    ⟨469, true, ((mkRat (144353) 1000000))⟩,
    ⟨49, false, ((mkRat (291137) 500000))⟩,
    ⟨249, false, ((mkRat (255181) 500000))⟩,
    ⟨479, true, ((mkRat (105699) 1000000))⟩,
    ⟨379, false, ((mkRat (236331) 500000))⟩,
    ⟨267, true, ((mkRat (15977) 100000))⟩,
    ⟨367, true, ((mkRat (369647) 1000000))⟩,
    ⟨678, true, ((mkRat (71253) 500000))⟩,
    ⟨78, false, ((mkRat (515589) 1000000))⟩,
    ⟨238, true, ((mkRat (53447) 500000))⟩,
    ⟨138, true, ((mkRat (189751) 1000000))⟩,
    ⟨168, true, ((mkRat (153667) 1000000))⟩,
    ⟨268, true, ((mkRat (58249) 500000))⟩,
    ⟨348, true, ((mkRat (21183) 125000))⟩,
    ⟨139, true, ((mkRat (135291) 500000))⟩,
    ⟨169, true, ((mkRat (617) 4000))⟩,
    ⟨279, true, ((mkRat (11431) 62500))⟩,
    ⟨18, true, ((mkRat (414233) 1000000))⟩,
    ⟨78, true, ((mkRat (164253) 500000))⟩,
    ⟨167, true, ((mkRat (1361) 4000))⟩,
    ⟨237, true, ((mkRat (146447) 500000))⟩,
    ⟨249, true, ((mkRat (330353) 1000000))⟩,
    ⟨478, false, ((mkRat (533329) 1000000))⟩,
    ⟨126, true, ((mkRat (5923) 62500))⟩,
    ⟨234, true, ((mkRat (95367) 250000))⟩,
    ⟨38, true, ((mkRat (267643) 1000000))⟩,
    ⟨238, true, ((mkRat (106951) 1000000))⟩,
    ⟨134, true, ((mkRat (22321) 125000))⟩,
    ⟨49, true, ((mkRat (403) 1250))⟩,
    ⟨349, true, ((mkRat (83669) 500000))⟩,
    ⟨478, true, ((mkRat (330659) 1000000))⟩,
    ⟨789, true, ((mkRat (63593) 500000))⟩,
    ⟨36, true, ((mkRat (3921) 20000))⟩,
    ⟨16, true, ((mkRat (167671) 1000000))⟩,
    ⟨89, true, ((mkRat (40623) 125000))⟩,
    ⟨38, false, ((mkRat (119417) 250000))⟩,
    ⟨237, true, ((mkRat (292951) 1000000))⟩,
    ⟨379, true, ((mkRat (156593) 500000))⟩,
    ⟨46, true, ((mkRat (26089) 100000))⟩,
    ⟨248, false, ((mkRat (338071) 500000))⟩,
    ⟨236, true, ((mkRat (65791) 500000))⟩,
    ⟨469, true, ((mkRat (28881) 200000))⟩,
    ⟨49, false, ((mkRat (58213) 100000))⟩,
    ⟨249, false, ((mkRat (510241) 1000000))⟩,
    ⟨479, true, ((mkRat (10571) 100000))⟩,
    ⟨379, false, ((mkRat (94513) 200000))⟩,
    ⟨267, true, ((mkRat (159829) 1000000))⟩,
    ⟨367, true, ((mkRat (369737) 1000000))⟩,
    ⟨678, true, ((mkRat (35637) 250000))⟩,
    ⟨238, true, ((mkRat (106963) 1000000))⟩,
    ⟨138, true, ((mkRat (47457) 250000))⟩,
    ⟨168, true, ((mkRat (9607) 62500))⟩,
    ⟨268, true, ((mkRat (23307) 200000))⟩,
    ⟨348, true, ((mkRat (169509) 1000000))⟩,
    ⟨139, true, ((mkRat (270679) 1000000))⟩,
    ⟨279, true, ((mkRat (182957) 1000000))⟩,
    ⟨18, true, ((mkRat (414383) 1000000))⟩,
    ⟨78, true, ((mkRat (82137) 250000))⟩,
    ⟨237, true, ((mkRat (292963) 1000000))⟩,
    ⟨249, true, ((mkRat (66081) 200000))⟩,
    ⟨478, false, ((mkRat (133321) 250000))⟩,
    ⟨126, true, ((mkRat (94777) 1000000))⟩,
    ⟨234, true, ((mkRat (381541) 1000000))⟩,
    ⟨38, true, ((mkRat (53537) 200000))⟩,
    ⟨238, true, ((mkRat (106991) 1000000))⟩,
    ⟨134, true, ((mkRat (178621) 1000000))⟩,
    ⟨49, true, ((mkRat (20153) 62500))⟩,
    ⟨349, true, ((mkRat (41841) 250000))⟩,
    ⟨467, true, ((mkRat (378351) 1000000))⟩,
    ⟨478, true, ((mkRat (82673) 250000))⟩,
    ⟨789, true, ((mkRat (127239) 1000000))⟩,
    ⟨36, true, ((mkRat (39217) 200000))⟩,
    ⟨16, true, ((mkRat (41931) 250000))⟩,
    ⟨13, true, ((mkRat (456809) 1000000))⟩,
    ⟨18, true, ((mkRat (103609) 250000))⟩,
    ⟨24, false, ((mkRat (158477) 200000))⟩,
    ⟨38, false, ((mkRat (238813) 500000))⟩,
    ⟨237, true, ((mkRat (292991) 1000000))⟩,
    ⟨379, true, ((mkRat (313239) 1000000))⟩,
    ⟨348, false, ((mkRat (324379) 1000000))⟩,
    ⟨469, true, ((mkRat (9027) 62500))⟩,
    ⟨39, false, ((mkRat (406369) 500000))⟩,
    ⟨249, false, ((mkRat (25509) 50000))⟩,
    ⟨349, false, ((mkRat (367807) 1000000))⟩,
    ⟨479, true, ((mkRat (21143) 200000))⟩,
    ⟨49, true, ((mkRat (322451) 1000000))⟩,
    ⟨379, false, ((mkRat (236259) 500000))⟩,
    ⟨367, true, ((mkRat (369781) 1000000))⟩,
    ⟨348, true, ((mkRat (169531) 1000000))⟩]
theorem mmpm_node_rpmmmmmmmStage0Records_eq : mmpm_node_rpmmmmmmmStage0Records = mmpm_node_rpmmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmmmmmStage0Area0_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area1_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area2_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area3_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area4_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area5_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area6_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area7_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area8_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area9_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area10_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area11_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area12_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area13_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area14_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area15_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area16_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area17_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area18_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area19_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area20_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area21_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area22_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area23_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area24_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area25_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area26_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area27_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area28_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area29_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area30_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area31_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area32_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area33_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (396,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area34_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (408,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area35_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (420,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area36_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (432,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area37_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (444,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area38_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (456,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area39_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (468,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area40_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (480,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area41_checked :
    mmpm_node_rpmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records (492,6) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Area_checked :
    mmpm_node_rpmmmmmmmStage0.area.check .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 6)] mmpm_node_rpmmmmmmmStage0Records_eq (by decide +kernel) mmpm_node_rpmmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmStage0Area0_checked, mmpm_node_rpmmmmmmmStage0Area1_checked, mmpm_node_rpmmmmmmmStage0Area2_checked, mmpm_node_rpmmmmmmmStage0Area3_checked, mmpm_node_rpmmmmmmmStage0Area4_checked, mmpm_node_rpmmmmmmmStage0Area5_checked, mmpm_node_rpmmmmmmmStage0Area6_checked, mmpm_node_rpmmmmmmmStage0Area7_checked, mmpm_node_rpmmmmmmmStage0Area8_checked, mmpm_node_rpmmmmmmmStage0Area9_checked, mmpm_node_rpmmmmmmmStage0Area10_checked, mmpm_node_rpmmmmmmmStage0Area11_checked, mmpm_node_rpmmmmmmmStage0Area12_checked, mmpm_node_rpmmmmmmmStage0Area13_checked, mmpm_node_rpmmmmmmmStage0Area14_checked, mmpm_node_rpmmmmmmmStage0Area15_checked, mmpm_node_rpmmmmmmmStage0Area16_checked, mmpm_node_rpmmmmmmmStage0Area17_checked, mmpm_node_rpmmmmmmmStage0Area18_checked, mmpm_node_rpmmmmmmmStage0Area19_checked, mmpm_node_rpmmmmmmmStage0Area20_checked, mmpm_node_rpmmmmmmmStage0Area21_checked, mmpm_node_rpmmmmmmmStage0Area22_checked, mmpm_node_rpmmmmmmmStage0Area23_checked, mmpm_node_rpmmmmmmmStage0Area24_checked, mmpm_node_rpmmmmmmmStage0Area25_checked, mmpm_node_rpmmmmmmmStage0Area26_checked, mmpm_node_rpmmmmmmmStage0Area27_checked, mmpm_node_rpmmmmmmmStage0Area28_checked, mmpm_node_rpmmmmmmmStage0Area29_checked, mmpm_node_rpmmmmmmmStage0Area30_checked, mmpm_node_rpmmmmmmmStage0Area31_checked, mmpm_node_rpmmmmmmmStage0Area32_checked, mmpm_node_rpmmmmmmmStage0Area33_checked, mmpm_node_rpmmmmmmmStage0Area34_checked, mmpm_node_rpmmmmmmmStage0Area35_checked, mmpm_node_rpmmmmmmmStage0Area36_checked, mmpm_node_rpmmmmmmmStage0Area37_checked, mmpm_node_rpmmmmmmmStage0Area38_checked, mmpm_node_rpmmmmmmmStage0Area39_checked, mmpm_node_rpmmmmmmmStage0Area40_checked, mmpm_node_rpmmmmmmmStage0Area41_checked]

theorem mmpm_node_rpmmmmmmmStage0Factors0_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Factors1_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Factors2_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Factors3_checked :
    (listSlice mmpm_node_rpmmmmmmmStage0.coordinate.factors (24,1)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Factors_checked : mmpm_node_rpmmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmStage0Factors0_checked, mmpm_node_rpmmmmmmmStage0Factors1_checked, mmpm_node_rpmmmmmmmStage0Factors2_checked, mmpm_node_rpmmmmmmmStage0Factors3_checked]

def mmpm_node_rpmmmmmmmStage0CutData1 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmmmmmmStage0CutBox1 : Box := [((mkRat (456809) 1000000), (mkRat (912637) 1000000)), ((mkRat (40923) 100000), (mkRat (42757) 62500)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (582681) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut1_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0CutData1 = some mmpm_node_rpmmmmmmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData2 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmmmmmmStage0CutBox2 : Box := [((mkRat (463033) 1000000), (mkRat (912637) 1000000)), ((mkRat (40923) 100000), (mkRat (42757) 62500)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (582681) 1000000)), ((mkRat (243523) 1000000), (mkRat (3617) 6250)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (406231) 1000000), (mkRat (631787) 1000000)), ((mkRat (80931) 200000), (mkRat (161623) 250000)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut2_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox1 mmpm_node_rpmmmmmmmStage0CutData2 = some mmpm_node_rpmmmmmmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData3 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmmmmmmStage0CutBox3 : Box := [((mkRat (463033) 1000000), (mkRat (912637) 1000000)), ((mkRat (40923) 100000), (mkRat (42757) 62500)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (582681) 1000000)), ((mkRat (12391) 50000), (mkRat (553237) 1000000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (406231) 1000000), (mkRat (631787) 1000000)), ((mkRat (83023) 200000), (mkRat (161623) 250000)), ((mkRat (649047) 1000000), (mkRat (876117) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut3_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox2 mmpm_node_rpmmmmmmmStage0CutData3 = some mmpm_node_rpmmmmmmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData4 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmmmmmmStage0CutBox4 : Box := [((mkRat (463033) 1000000), (mkRat (912637) 1000000)), ((mkRat (40923) 100000), (mkRat (42757) 62500)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (83051) 250000), (mkRat (567321) 1000000)), ((mkRat (12391) 50000), (mkRat (553237) 1000000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (695551) 1000000), (mkRat (179009) 200000)), ((mkRat (406231) 1000000), (mkRat (631787) 1000000)), ((mkRat (470379) 1000000), (mkRat (161623) 250000)), ((mkRat (327589) 500000), (mkRat (876117) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut4_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox3 mmpm_node_rpmmmmmmmStage0CutData4 = some mmpm_node_rpmmmmmmmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData5 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmmmmmmStage0CutBox5 : Box := [((mkRat (463033) 1000000), (mkRat (912637) 1000000)), ((mkRat (40923) 100000), (mkRat (678987) 1000000)), ((mkRat (67971) 500000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (98407) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (83051) 250000), (mkRat (567321) 1000000)), ((mkRat (12391) 50000), (mkRat (553237) 1000000)), ((mkRat (14142) 15625), 1), ((mkRat (886657) 1000000), 1), ((mkRat (703543) 1000000), (mkRat (179009) 200000)), ((mkRat (406231) 1000000), (mkRat (631787) 1000000)), ((mkRat (470379) 1000000), (mkRat (161623) 250000)), ((mkRat (327589) 500000), (mkRat (876117) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut5_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox4 mmpm_node_rpmmmmmmmStage0CutData5 = some mmpm_node_rpmmmmmmmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData6 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmmmmmmStage0CutBox6 : Box := [((mkRat (232211) 500000), (mkRat (906809) 1000000)), ((mkRat (40923) 100000), (mkRat (678987) 1000000)), ((mkRat (67971) 500000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (98407) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (83051) 250000), (mkRat (567321) 1000000)), ((mkRat (12391) 50000), (mkRat (553237) 1000000)), ((mkRat (14142) 15625), 1), ((mkRat (454343) 500000), 1), ((mkRat (703543) 1000000), (mkRat (892369) 1000000)), ((mkRat (21413) 50000), (mkRat (631787) 1000000)), ((mkRat (470379) 1000000), (mkRat (161623) 250000)), ((mkRat (327589) 500000), (mkRat (876117) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut6_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox5 mmpm_node_rpmmmmmmmStage0CutData6 = some mmpm_node_rpmmmmmmmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData7 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmmmmmmStage0CutBox7 : Box := [((mkRat (232211) 500000), (mkRat (906809) 1000000)), ((mkRat (40923) 100000), (mkRat (678987) 1000000)), ((mkRat (67971) 500000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (98407) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (83051) 250000), (mkRat (567321) 1000000)), ((mkRat (131823) 500000), (mkRat (524061) 1000000)), ((mkRat (14142) 15625), 1), ((mkRat (454343) 500000), 1), ((mkRat (703543) 1000000), (mkRat (892369) 1000000)), ((mkRat (21413) 50000), (mkRat (631787) 1000000)), ((mkRat (470379) 1000000), (mkRat (15937) 25000)), ((mkRat (26843) 40000), (mkRat (873217) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut7_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox6 mmpm_node_rpmmmmmmmStage0CutData7 = some mmpm_node_rpmmmmmmmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData8 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmmmmmmStage0CutBox8 : Box := [((mkRat (232211) 500000), (mkRat (906809) 1000000)), ((mkRat (40923) 100000), (mkRat (678987) 1000000)), ((mkRat (67971) 500000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (98407) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (341171) 1000000), (mkRat (559953) 1000000)), ((mkRat (131823) 500000), (mkRat (524061) 1000000)), ((mkRat (14142) 15625), 1), ((mkRat (454343) 500000), 1), ((mkRat (2238) 3125), (mkRat (892369) 1000000)), ((mkRat (21413) 50000), (mkRat (622947) 1000000)), ((mkRat (470379) 1000000), (mkRat (15937) 25000)), ((mkRat (26843) 40000), (mkRat (873217) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut8_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox7 mmpm_node_rpmmmmmmmStage0CutData8 = some mmpm_node_rpmmmmmmmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData9 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmmmmmmStage0CutBox9 : Box := [((mkRat (472527) 1000000), (mkRat (906809) 1000000)), ((mkRat (40923) 100000), (mkRat (678987) 1000000)), ((mkRat (17121) 125000), (mkRat (28407) 125000)), ((mkRat (102557) 1000000), (mkRat (98407) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (341171) 1000000), (mkRat (559953) 1000000)), ((mkRat (131823) 500000), (mkRat (524061) 1000000)), ((mkRat (14142) 15625), 1), ((mkRat (454343) 500000), 1), ((mkRat (2238) 3125), (mkRat (892369) 1000000)), ((mkRat (21413) 50000), (mkRat (622947) 1000000)), ((mkRat (47127) 100000), (mkRat (15937) 25000)), ((mkRat (673591) 1000000), (mkRat (873217) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut9_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox8 mmpm_node_rpmmmmmmmStage0CutData9 = some mmpm_node_rpmmmmmmmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData10 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rpmmmmmmmStage0CutBox10 : Box := [((mkRat (472527) 1000000), (mkRat (906809) 1000000)), ((mkRat (40923) 100000), (mkRat (675573) 1000000)), ((mkRat (17121) 125000), (mkRat (56673) 250000)), ((mkRat (102557) 1000000), (mkRat (195859) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (341171) 1000000), (mkRat (559953) 1000000)), ((mkRat (131823) 500000), (mkRat (524061) 1000000)), ((mkRat (453349) 500000), 1), ((mkRat (227569) 250000), 1), ((mkRat (2238) 3125), (mkRat (892369) 1000000)), ((mkRat (21413) 50000), (mkRat (622947) 1000000)), ((mkRat (47127) 100000), (mkRat (15937) 25000)), ((mkRat (673591) 1000000), (mkRat (873217) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut10_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox9 mmpm_node_rpmmmmmmmStage0CutData10 = some mmpm_node_rpmmmmmmmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData11 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rpmmmmmmmStage0CutBox11 : Box := [((mkRat (472527) 1000000), (mkRat (453313) 500000)), ((mkRat (40923) 100000), (mkRat (675573) 1000000)), ((mkRat (17121) 125000), (mkRat (56673) 250000)), ((mkRat (102557) 1000000), (mkRat (195859) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (341171) 1000000), (mkRat (559953) 1000000)), ((mkRat (131823) 500000), (mkRat (128751) 250000)), ((mkRat (453349) 500000), 1), ((mkRat (227569) 250000), 1), ((mkRat (2238) 3125), (mkRat (892241) 1000000)), ((mkRat (429499) 1000000), (mkRat (622947) 1000000)), ((mkRat (47127) 100000), (mkRat (637049) 1000000)), ((mkRat (673591) 1000000), (mkRat (873217) 1000000))]
theorem mmpm_node_rpmmmmmmmStage0Cut11_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox10 mmpm_node_rpmmmmmmmStage0CutData11 = some mmpm_node_rpmmmmmmmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData12 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rpmmmmmmmStage0CutBox12 : Box := [((mkRat (472527) 1000000), (mkRat (453313) 500000)), ((mkRat (40923) 100000), (mkRat (675573) 1000000)), ((mkRat (17121) 125000), (mkRat (56673) 250000)), ((mkRat (102557) 1000000), (mkRat (195859) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (139303) 250000)), ((mkRat (268461) 1000000), (mkRat (128751) 250000)), ((mkRat (453349) 500000), 1), ((mkRat (227569) 250000), 1), ((mkRat (717973) 1000000), (mkRat (892241) 1000000)), ((mkRat (429499) 1000000), (mkRat (622947) 1000000)), ((mkRat (47127) 100000), (mkRat (637049) 1000000)), ((mkRat (673591) 1000000), (mkRat (87311) 100000))]
theorem mmpm_node_rpmmmmmmmStage0Cut12_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox11 mmpm_node_rpmmmmmmmStage0CutData12 = some mmpm_node_rpmmmmmmmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage0CutData13 : List Cut := (mmpm_node_rpmmmmmmmStage0.coordinate.updates.drop 60).take 3
def mmpm_node_rpmmmmmmmStage0CutBox13 : Box := [((mkRat (472527) 1000000), (mkRat (453313) 500000)), ((mkRat (40923) 100000), (mkRat (675573) 1000000)), ((mkRat (17121) 125000), (mkRat (56673) 250000)), ((mkRat (102557) 1000000), (mkRat (195859) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (139303) 250000)), ((mkRat (268461) 1000000), (mkRat (128751) 250000)), ((mkRat (453349) 500000), 1), ((mkRat (227569) 250000), 1), ((mkRat (717973) 1000000), (mkRat (892241) 1000000)), ((mkRat (429499) 1000000), (mkRat (621699) 1000000)), ((mkRat (151) 320), (mkRat (637049) 1000000)), ((mkRat (337341) 500000), (mkRat (87311) 100000))]
theorem mmpm_node_rpmmmmmmmStage0Cut13_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0CutBox12 mmpm_node_rpmmmmmmmStage0CutData13 = some mmpm_node_rpmmmmmmmStage0CutBox13 := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0.coordinate.updates = some mmpm_node_rpmmmmmmmStage0.coordinate.final := by
  let chunks := mmpm_node_rpmmmmmmmStage0CutData1 ++ (mmpm_node_rpmmmmmmmStage0CutData2 ++ (mmpm_node_rpmmmmmmmStage0CutData3 ++ (mmpm_node_rpmmmmmmmStage0CutData4 ++ (mmpm_node_rpmmmmmmmStage0CutData5 ++ (mmpm_node_rpmmmmmmmStage0CutData6 ++ (mmpm_node_rpmmmmmmmStage0CutData7 ++ (mmpm_node_rpmmmmmmmStage0CutData8 ++ (mmpm_node_rpmmmmmmmStage0CutData9 ++ (mmpm_node_rpmmmmmmmStage0CutData10 ++ (mmpm_node_rpmmmmmmmStage0CutData11 ++ (mmpm_node_rpmmmmmmmStage0CutData12 ++ (mmpm_node_rpmmmmmmmStage0CutData13))))))))))))
  have hUpdates : chunks = mmpm_node_rpmmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmmmmmmStage0CutBox13 = mmpm_node_rpmmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0Input updates = some mmpm_node_rpmmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage0Cut12_checked (mmpm_node_rpmmmmmmmStage0Cut13_checked))))))))))))))

theorem mmpm_node_rpmmmmmmmStage0Coordinate_checked :
    mmpm_node_rpmmmmmmmStage0.coordinate.check .mmpm mmpm_node_rpmmmmmmmStage0Input mmpm_node_rpmmmmmmmStage0Facts4 mmpm_node_rpmmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmmmmmmStage0Factors_checked mmpm_node_rpmmmmmmmStage0Cuts_checked

theorem mmpm_node_rpmmmmmmmStage0_checked : mmpm_node_rpmmmmmmmStage0.check .mmpm mmpm_node_rpmmmmmmmStage0Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmmmmmmStage0Signs_checked mmpm_node_rpmmmmmmmStage0Area_checked (mmpm_node_rpmmmmmmmStage0Records_eq ▸ mmpm_node_rpmmmmmmmStage0Coordinate_checked)

def mmpm_node_rpmmmmmmmStage1Input : Box := [((mkRat (472527) 1000000), (mkRat (453313) 500000)), ((mkRat (40923) 100000), (mkRat (675573) 1000000)), ((mkRat (17121) 125000), (mkRat (56673) 250000)), ((mkRat (102557) 1000000), (mkRat (195859) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (139303) 250000)), ((mkRat (268461) 1000000), (mkRat (128751) 250000)), ((mkRat (453349) 500000), 1), ((mkRat (227569) 250000), 1), ((mkRat (717973) 1000000), (mkRat (892241) 1000000)), ((mkRat (429499) 1000000), (mkRat (621699) 1000000)), ((mkRat (151) 320), (mkRat (637049) 1000000)), ((mkRat (337341) 500000), (mkRat (87311) 100000))]

def mmpm_node_rpmmmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rpmmmmmmmStage1SignData1 : List SignStep := (mmpm_node_rpmmmmmmmStage1.signs.drop 0).take 8
def mmpm_node_rpmmmmmmmStage1Facts1 : List SFact := mmpm_node_rpmmmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage1Facts0
theorem mmpm_node_rpmmmmmmmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts0 mmpm_node_rpmmmmmmmStage1SignData1 = some mmpm_node_rpmmmmmmmStage1Facts1 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1SignData2 : List SignStep := (mmpm_node_rpmmmmmmmStage1.signs.drop 8).take 8
def mmpm_node_rpmmmmmmmStage1Facts2 : List SFact := mmpm_node_rpmmmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage1Facts1
theorem mmpm_node_rpmmmmmmmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts1 mmpm_node_rpmmmmmmmStage1SignData2 = some mmpm_node_rpmmmmmmmStage1Facts2 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1SignData3 : List SignStep := (mmpm_node_rpmmmmmmmStage1.signs.drop 16).take 8
def mmpm_node_rpmmmmmmmStage1Facts3 : List SFact := mmpm_node_rpmmmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage1Facts2
theorem mmpm_node_rpmmmmmmmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts2 mmpm_node_rpmmmmmmmStage1SignData3 = some mmpm_node_rpmmmmmmmStage1Facts3 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1SignData4 : List SignStep := (mmpm_node_rpmmmmmmmStage1.signs.drop 24).take 7
def mmpm_node_rpmmmmmmmStage1Facts4 : List SFact := mmpm_node_rpmmmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmStage1Facts3
theorem mmpm_node_rpmmmmmmmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts3 mmpm_node_rpmmmmmmmStage1SignData4 = some mmpm_node_rpmmmmmmmStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts0 mmpm_node_rpmmmmmmmStage1.signs = some mmpm_node_rpmmmmmmmStage1Facts4 := by
  let chunks := mmpm_node_rpmmmmmmmStage1SignData1 ++ (mmpm_node_rpmmmmmmmStage1SignData2 ++ (mmpm_node_rpmmmmmmmStage1SignData3 ++ (mmpm_node_rpmmmmmmmStage1SignData4)))
  have hSteps : chunks = mmpm_node_rpmmmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts0 steps = some mmpm_node_rpmmmmmmmStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmmmmmmmStage1Signs1_checked (replaySigns_compose mmpm_node_rpmmmmmmmStage1Signs2_checked (replaySigns_compose mmpm_node_rpmmmmmmmStage1Signs3_checked (mmpm_node_rpmmmmmmmStage1Signs4_checked))))

theorem mmpm_node_rpmmmmmmmStage1Seeds0_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds1_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds2_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds3_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds4_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds5_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds6_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds7_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Seeds_checked : mmpm_node_rpmmmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmStage1Seeds0_checked, mmpm_node_rpmmmmmmmStage1Seeds1_checked, mmpm_node_rpmmmmmmmStage1Seeds2_checked, mmpm_node_rpmmmmmmmStage1Seeds3_checked, mmpm_node_rpmmmmmmmStage1Seeds4_checked, mmpm_node_rpmmmmmmmStage1Seeds5_checked, mmpm_node_rpmmmmmmmStage1Seeds6_checked, mmpm_node_rpmmmmmmmStage1Seeds7_checked]

def mmpm_node_rpmmmmmmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (19337222421) 100000000000))⟩,
    ⟨13, true, ((mkRat (472527) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (214219642923) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (40923) 100000))⟩,
    ⟨26, true, ((mkRat (10986229503) 100000000000))⟩,
    ⟨34, true, ((mkRat (238900082893) 250000000000))⟩,
    ⟨46, true, ((mkRat (60855957891) 250000000000))⟩,
    ⟨47, true, ((mkRat (710839) 1000000))⟩,
    ⟨48, true, ((mkRat (596207655559) 1000000000000))⟩,
    ⟨49, true, ((mkRat (30086854851) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (65596142351) 500000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (81552995619) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (24383279197) 62500000000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (112080806223) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (453313) 500000))⟩,
    ⟨17, false, ((mkRat (453313) 500000))⟩,
    ⟨27, false, ((mkRat (675573) 1000000))⟩,
    ⟨29, false, ((mkRat (58984954203) 100000000000))⟩,
    ⟨34, false, ((mkRat (123244121603) 125000000000))⟩,
    ⟨37, false, ((mkRat (54738211771) 62500000000))⟩,
    ⟨47, false, ((mkRat (226661206067) 250000000000))⟩,
    ⟨48, false, ((mkRat (848192871057) 1000000000000))⟩,
    ⟨49, false, ((mkRat (283927819063) 500000000000))⟩,
    ⟨137, false, ((mkRat (107879) 125000))⟩,
    ⟨234, false, ((mkRat (165072578929) 250000000000))⟩,
    ⟨237, false, ((mkRat (16332275093) 31250000000))⟩,
    ⟨247, false, ((mkRat (897443) 1000000))⟩,
    ⟨249, false, ((mkRat (49557826303) 100000000000))⟩,
    ⟨347, false, ((mkRat (96815253397) 125000000000))⟩,
    ⟨348, false, ((mkRat (68403795509) 200000000000))⟩,
    ⟨379, false, ((mkRat (18231551) 40000000))⟩,
    ⟨478, false, ((mkRat (511992128943) 1000000000000))⟩,
    ⟨29, true, ((mkRat (147931) 500000))⟩,
    ⟨26, true, ((mkRat (132317) 1000000))⟩,
    ⟨139, true, ((mkRat (28417) 200000))⟩,
    ⟨138, true, ((mkRat (42649) 250000))⟩,
    ⟨238, true, ((mkRat (51333) 500000))⟩,
    ⟨348, true, ((mkRat (8029) 50000))⟩,
    ⟨134, true, ((mkRat (171733) 1000000))⟩,
    ⟨148, true, ((mkRat (56437) 500000))⟩,
    ⟨349, true, ((mkRat (161737) 1000000))⟩,
    ⟨478, true, ((mkRat (296563) 1000000))⟩,
    ⟨479, true, ((mkRat (2097) 20000))⟩,
    ⟨789, true, ((mkRat (105927) 1000000))⟩,
    ⟨36, true, ((mkRat (39889) 200000))⟩,
    ⟨169, true, ((mkRat (110189) 1000000))⟩,
    ⟨469, true, ((mkRat (18633) 125000))⟩,
    ⟨678, true, ((mkRat (117307) 1000000))⟩,
    ⟨16, true, ((mkRat (8191) 50000))⟩,
    ⟨19, true, ((mkRat (22483) 100000))⟩,
    ⟨139, true, ((mkRat (216737) 1000000))⟩,
    ⟨369, true, ((mkRat (158687) 1000000))⟩,
    ⟨279, true, ((mkRat (162491) 1000000))⟩,
    ⟨29, true, ((mkRat (318317) 1000000))⟩,
    ⟨47, true, ((mkRat (193447) 250000))⟩,
    ⟨37, true, ((mkRat (148591) 200000))⟩,
    ⟨38, true, ((mkRat (267987) 1000000))⟩,
    ⟨78, true, ((mkRat (303307) 1000000))⟩,
    ⟨167, true, ((mkRat (296189) 1000000))⟩,
    ⟨237, true, ((mkRat (144333) 500000))⟩,
    ⟨249, true, ((mkRat (41883) 125000))⟩,
    ⟨379, true, ((mkRat (291927) 1000000))⟩,
    ⟨346, true, ((mkRat (67901) 500000))⟩,
    ⟨39, false, ((mkRat (161197) 200000))⟩,
    ⟨367, true, ((mkRat (5641) 15625))⟩,
    ⟨368, true, ((mkRat (122113) 1000000))⟩,
    ⟨46, true, ((mkRat (69421) 250000))⟩,
    ⟨348, false, ((mkRat (322577) 1000000))⟩,
    ⟨478, true, ((mkRat (322509) 1000000))⟩,
    ⟨789, true, ((mkRat (55487) 500000))⟩,
    ⟨146, true, ((mkRat (25521) 250000))⟩,
    ⟨39, false, ((mkRat (80119) 100000))⟩,
    ⟨479, true, ((mkRat (106243) 1000000))⟩,
    ⟨49, true, ((mkRat (337343) 1000000))⟩,
    ⟨379, false, ((mkRat (113883) 250000))⟩,
    ⟨26, true, ((mkRat (136531) 1000000))⟩,
    ⟨367, true, ((mkRat (182671) 500000))⟩,
    ⟨678, true, ((mkRat (69721) 500000))⟩,
    ⟨238, true, ((mkRat (106693) 1000000))⟩,
    ⟨169, true, ((mkRat (69427) 500000))⟩,
    ⟨138, true, ((mkRat (185933) 1000000))⟩,
    ⟨168, true, ((mkRat (143843) 1000000))⟩,
    ⟨348, true, ((mkRat (10919) 62500))⟩,
    ⟨139, true, ((mkRat (53909) 200000))⟩,
    ⟨169, true, ((mkRat (146007) 1000000))⟩,
    ⟨349, true, ((mkRat (162313) 1000000))⟩,
    ⟨369, true, ((mkRat (169261) 1000000))⟩,
    ⟨279, true, ((mkRat (1737) 10000))⟩,
    ⟨29, true, ((mkRat (322531) 1000000))⟩,
    ⟨78, true, ((mkRat (162721) 500000))⟩,
    ⟨167, true, ((mkRat (332007) 1000000))⟩,
    ⟨237, true, ((mkRat (292693) 1000000))⟩,
    ⟨478, false, ((mkRat (506819) 1000000))⟩,
    ⟨379, true, ((mkRat (148487) 500000))⟩,
    ⟨17, true, ((mkRat (110231) 250000))⟩,
    ⟨26, true, ((mkRat (137321) 1000000))⟩,
    ⟨234, true, ((mkRat (98263) 250000))⟩,
    ⟨38, true, ((mkRat (141163) 500000))⟩,
    ⟨346, true, ((mkRat (147483) 1000000))⟩,
    ⟨238, true, ((mkRat (1769) 15625))⟩,
    ⟨348, true, ((mkRat (87411) 500000))⟩,
    ⟨134, true, ((mkRat (36617) 200000))⟩,
    ⟨349, true, ((mkRat (87153) 500000))⟩,
    ⟨478, true, ((mkRat (340049) 1000000))⟩,
    ⟨479, true, ((mkRat (53393) 500000))⟩,
    ⟨789, true, ((mkRat (124849) 1000000))⟩,
    ⟨36, true, ((mkRat (10519) 50000))⟩,
    ⟨469, true, ((mkRat (20681) 125000))⟩,
    ⟨267, true, ((mkRat (8389) 50000))⟩,
    ⟨89, true, ((mkRat (336159) 1000000))⟩,
    ⟨29, true, ((mkRat (323321) 1000000))⟩,
    ⟨38, false, ((mkRat (45737) 100000))⟩,
    ⟨237, true, ((mkRat (18701) 62500))⟩,
    ⟨249, true, ((mkRat (43931) 125000))⟩,
    ⟨478, false, ((mkRat (506701) 1000000))⟩,
    ⟨379, true, ((mkRat (310849) 1000000))⟩,
    ⟨367, true, ((mkRat (371887) 1000000))⟩,
    ⟨368, true, ((mkRat (126037) 1000000))⟩,
    ⟨46, true, ((mkRat (57469) 200000))⟩,
    ⟨467, true, ((mkRat (402259) 1000000))⟩,
    ⟨789, true, ((mkRat (125383) 1000000))⟩,
    ⟨146, true, ((mkRat (3233) 31250))⟩,
    ⟨39, false, ((mkRat (159861) 200000))⟩,
    ⟨479, true, ((mkRat (54141) 500000))⟩,
    ⟨16, true, ((mkRat (43511) 250000))⟩,
    ⟨49, true, ((mkRat (352399) 1000000))⟩,
    ⟨379, false, ((mkRat (22041) 50000))⟩,
    ⟨26, true, ((mkRat (13747) 100000))⟩,
    ⟨367, true, ((mkRat (93871) 250000))⟩,
    ⟨678, true, ((mkRat (72719) 500000))⟩,
    ⟨238, true, ((mkRat (114733) 1000000))⟩,
    ⟨169, true, ((mkRat (18873) 125000))⟩,
    ⟨138, true, ((mkRat (203279) 1000000))⟩,
    ⟨168, true, ((mkRat (19457) 125000))⟩,
    ⟨348, true, ((mkRat (91593) 500000))⟩,
    ⟨139, true, ((mkRat (281173) 1000000))⟩,
    ⟨169, true, ((mkRat (156559) 1000000))⟩,
    ⟨369, true, ((mkRat (177127) 1000000))⟩,
    ⟨279, true, ((mkRat (184959) 1000000))⟩,
    ⟨13, true, ((mkRat (29839) 62500))⟩,
    ⟨29, true, ((mkRat (32347) 100000))⟩,
    ⟨78, true, ((mkRat (165719) 500000))⟩,
    ⟨167, true, ((mkRat (342559) 1000000))⟩,
    ⟨237, true, ((mkRat (300733) 1000000))⟩,
    ⟨478, false, ((mkRat (498337) 1000000))⟩,
    ⟨379, true, ((mkRat (311383) 1000000))⟩,
    ⟨17, true, ((mkRat (444767) 1000000))⟩,
    ⟨26, true, ((mkRat (68749) 500000))⟩,
    ⟨234, true, ((mkRat (12557) 31250))⟩,
    ⟨346, true, ((mkRat (3861) 25000))⟩,
    ⟨238, true, ((mkRat (7461) 62500))⟩,
    ⟨134, true, ((mkRat (185049) 1000000))⟩,
    ⟨349, true, ((mkRat (36177) 200000))⟩,
    ⟨478, true, ((mkRat (431) 1250))⟩,
    ⟨479, true, ((mkRat (108339) 1000000))⟩,
    ⟨789, true, ((mkRat (67873) 500000))⟩,
    ⟨36, true, ((mkRat (8693) 40000))⟩,
    ⟨469, true, ((mkRat (167703) 1000000))⟩,
    ⟨267, true, ((mkRat (16819) 100000))⟩,
    ⟨89, true, ((mkRat (87401) 250000))⟩,
    ⟨29, true, ((mkRat (161749) 500000))⟩,
    ⟨38, true, ((mkRat (290593) 1000000))⟩,
    ⟨38, false, ((mkRat (225687) 500000))⟩,
    ⟨237, true, ((mkRat (9543) 31250))⟩,
    ⟨249, true, ((mkRat (353703) 1000000))⟩,
    ⟨379, true, ((mkRat (160873) 500000))⟩,
    ⟨367, true, ((mkRat (378183) 1000000))⟩,
    ⟨368, true, ((mkRat (16039) 125000))⟩,
    ⟨46, true, ((mkRat (293481) 1000000))⟩,
    ⟨467, true, ((mkRat (203911) 500000))⟩,
    ⟨146, true, ((mkRat (10371) 100000))⟩,
    ⟨39, false, ((mkRat (79889) 100000))⟩,
    ⟨249, false, ((mkRat (122101) 250000))⟩,
    ⟨479, true, ((mkRat (6841) 62500))⟩,
    ⟨16, true, ((mkRat (21883) 125000))⟩,
    ⟨49, true, ((mkRat (354879) 1000000))⟩,
    ⟨379, false, ((mkRat (27409) 62500))⟩,
    ⟨26, true, ((mkRat (139523) 1000000))⟩,
    ⟨367, true, ((mkRat (382493) 1000000))⟩,
    ⟨678, true, ((mkRat (74543) 500000))⟩,
    ⟨238, true, ((mkRat (60237) 500000))⟩,
    ⟨49, false, ((mkRat (111571) 200000))⟩,
    ⟨138, true, ((mkRat (517) 2500))⟩,
    ⟨168, true, ((mkRat (159401) 1000000))⟩,
    ⟨348, true, ((mkRat (46383) 250000))⟩,
    ⟨139, true, ((mkRat (284807) 1000000))⟩,
    ⟨169, true, ((mkRat (40129) 250000))⟩,
    ⟨369, true, ((mkRat (11429) 62500))⟩,
    ⟨279, true, ((mkRat (191443) 1000000))⟩,
    ⟨13, true, ((mkRat (485389) 1000000))⟩,
    ⟨29, true, ((mkRat (325523) 1000000))⟩,
    ⟨78, true, ((mkRat (167543) 500000))⟩,
    ⟨137, true, ((mkRat (699553) 1000000))⟩,
    ⟨167, true, ((mkRat (86629) 250000))⟩,
    ⟨237, true, ((mkRat (153237) 500000))⟩,
    ⟨478, false, ((mkRat (495991) 1000000))⟩,
    ⟨17, true, ((mkRat (225509) 500000))⟩,
    ⟨26, true, ((mkRat (34977) 250000))⟩,
    ⟨234, true, ((mkRat (51011) 125000))⟩,
    ⟨238, true, ((mkRat (61207) 500000))⟩,
    ⟨134, true, ((mkRat (189463) 1000000))⟩,
    ⟨349, true, ((mkRat (91201) 500000))⟩,
    ⟨467, true, ((mkRat (41163) 100000))⟩,
    ⟨478, true, ((mkRat (347691) 1000000))⟩,
    ⟨789, true, ((mkRat (141071) 1000000))⟩,
    ⟨36, true, ((mkRat (219943) 1000000))⟩,
    ⟨469, true, ((mkRat (168013) 1000000))⟩,
    ⟨267, true, ((mkRat (171953) 1000000))⟩,
    ⟨89, true, ((mkRat (356173) 1000000))⟩,
    ⟨29, true, ((mkRat (81477) 250000))⟩,
    ⟨38, true, ((mkRat (292939) 1000000))⟩,
    ⟨38, false, ((mkRat (223863) 500000))⟩,
    ⟨237, true, ((mkRat (154207) 500000))⟩,
    ⟨249, true, ((mkRat (354013) 1000000))⟩,
    ⟨379, true, ((mkRat (327071) 1000000))⟩,
    ⟨46, true, ((mkRat (147897) 500000))⟩,
    ⟨248, false, ((mkRat (667957) 1000000))⟩,
    ⟨146, true, ((mkRat (104229) 1000000))⟩,
    ⟨49, false, ((mkRat (550881) 1000000))⟩,
    ⟨249, false, ((mkRat (482057) 1000000))⟩,
    ⟨479, true, ((mkRat (11003) 100000))⟩,
    ⟨16, true, ((mkRat (88069) 500000))⟩,
    ⟨49, true, ((mkRat (22213) 62500))⟩,
    ⟨379, false, ((mkRat (87623) 200000))⟩,
    ⟨26, true, ((mkRat (5673) 40000))⟩,
    ⟨367, true, ((mkRat (386401) 1000000))⟩,
    ⟨678, true, ((mkRat (151409) 1000000))⟩,
    ⟨238, true, ((mkRat (122879) 1000000))⟩,
    ⟨138, true, ((mkRat (208953) 1000000))⟩,
    ⟨168, true, ((mkRat (80573) 500000))⟩,
    ⟨348, true, ((mkRat (46509) 250000))⟩,
    ⟨139, true, ((mkRat (28943) 100000))⟩,
    ⟨169, true, ((mkRat (32457) 200000))⟩,
    ⟨279, true, ((mkRat (194611) 1000000))⟩,
    ⟨13, true, ((mkRat (489081) 1000000))⟩,
    ⟨18, true, ((mkRat (107571) 250000))⟩,
    ⟨29, true, ((mkRat (13113) 40000))⟩,
    ⟨78, true, ((mkRat (337409) 1000000))⟩,
    ⟨137, true, ((mkRat (709501) 1000000))⟩,
    ⟨167, true, ((mkRat (69657) 200000))⟩,
    ⟨237, true, ((mkRat (308879) 1000000))⟩,
    ⟨478, false, ((mkRat (495487) 1000000))⟩,
    ⟨17, true, ((mkRat (90783) 200000))⟩,
    ⟨26, true, ((mkRat (28439) 200000))⟩,
    ⟨234, true, ((mkRat (51339) 125000))⟩,
    ⟨238, true, ((mkRat (61753) 500000))⟩,
    ⟨134, true, ((mkRat (96059) 500000))⟩,
    ⟨349, true, ((mkRat (182729) 1000000))⟩,
    ⟨478, true, ((mkRat (87383) 250000))⟩,
    ⟨789, true, ((mkRat (36017) 250000))⟩,
    ⟨36, true, ((mkRat (27587) 125000))⟩,
    ⟨469, true, ((mkRat (21007) 125000))⟩,
    ⟨16, true, ((mkRat (88451) 500000))⟩,
    ⟨89, true, ((mkRat (359871) 1000000))⟩,
    ⟨13, true, ((mkRat (245299) 500000))⟩,
    ⟨29, true, ((mkRat (65639) 200000))⟩,
    ⟨38, true, ((mkRat (293443) 1000000))⟩,
    ⟨38, false, ((mkRat (445403) 1000000))⟩,
    ⟨237, true, ((mkRat (154753) 500000))⟩,
    ⟨249, true, ((mkRat (44257) 125000))⟩,
    ⟨379, true, ((mkRat (82517) 250000))⟩,
    ⟨46, true, ((mkRat (296459) 1000000))⟩,
    ⟨248, false, ((mkRat (10427) 15625))⟩,
    ⟨49, false, ((mkRat (546709) 1000000))⟩,
    ⟨139, false, ((mkRat (109991) 250000))⟩,
    ⟨249, false, ((mkRat (95697) 200000))⟩,
    ⟨479, true, ((mkRat (110353) 1000000))⟩,
    ⟨19, true, ((mkRat (247729) 1000000))⟩,
    ⟨49, true, ((mkRat (44449) 125000))⟩,
    ⟨379, false, ((mkRat (109497) 250000))⟩,
    ⟨26, true, ((mkRat (4479) 31250))⟩,
    ⟨678, true, ((mkRat (76393) 500000))⟩,
    ⟨238, true, ((mkRat (123657) 1000000))⟩,
    ⟨138, true, ((mkRat (212107) 1000000))⟩,
    ⟨168, true, ((mkRat (161917) 1000000))⟩,
    ⟨189, false, ((mkRat (116689) 500000))⟩,
    ⟨348, true, ((mkRat (186159) 1000000))⟩,
    ⟨139, true, ((mkRat (293679) 1000000))⟩,
    ⟨279, true, ((mkRat (39279) 200000))⟩,
    ⟨18, true, ((mkRat (431819) 1000000))⟩,
    ⟨29, true, ((mkRat (20583) 62500))⟩,
    ⟨78, true, ((mkRat (169393) 500000))⟩,
    ⟨137, true, ((mkRat (716747) 1000000))⟩,
    ⟨237, true, ((mkRat (309657) 1000000))⟩,
    ⟨478, false, ((mkRat (123841) 250000))⟩,
    ⟨17, true, ((mkRat (227553) 500000))⟩,
    ⟨26, true, ((mkRat (35887) 250000))⟩,
    ⟨234, true, ((mkRat (411561) 1000000))⟩,
    ⟨238, true, ((mkRat (30961) 250000))⟩,
    ⟨134, true, ((mkRat (193639) 1000000))⟩,
    ⟨349, true, ((mkRat (182821) 1000000))⟩,
    ⟨478, true, ((mkRat (350623) 1000000))⟩,
    ⟨789, true, ((mkRat (145879) 1000000))⟩,
    ⟨149, false, ((mkRat (72631) 250000))⟩,
    ⟨36, true, ((mkRat (220899) 1000000))⟩,
    ⟨469, true, ((mkRat (84031) 500000))⟩,
    ⟨16, true, ((mkRat (35551) 200000))⟩,
    ⟨89, true, ((mkRat (181053) 500000))⟩,
    ⟨13, true, ((mkRat (245827) 500000))⟩,
    ⟨29, true, ((mkRat (82387) 250000))⟩,
    ⟨38, false, ((mkRat (222013) 500000))⟩,
    ⟨134, false, ((mkRat (547667) 1000000))⟩,
    ⟨237, true, ((mkRat (77461) 250000))⟩,
    ⟨249, true, ((mkRat (177031) 500000))⟩,
    ⟨379, true, ((mkRat (331879) 1000000))⟩,
    ⟨49, false, ((mkRat (272027) 500000))⟩,
    ⟨139, false, ((mkRat (438153) 1000000))⟩,
    ⟨249, false, ((mkRat (238163) 500000))⟩,
    ⟨479, true, ((mkRat (27637) 250000))⟩,
    ⟨19, true, ((mkRat (248223) 1000000))⟩,
    ⟨49, true, ((mkRat (177843) 500000))⟩,
    ⟨379, false, ((mkRat (54741) 125000))⟩,
    ⟨26, true, ((mkRat (72121) 500000))⟩,
    ⟨678, true, ((mkRat (153623) 1000000))⟩,
    ⟨238, true, ((mkRat (123889) 1000000))⟩,
    ⟨138, true, ((mkRat (214577) 1000000))⟩,
    ⟨189, false, ((mkRat (58077) 250000))⟩,
    ⟨348, true, ((mkRat (46551) 250000))⟩,
    ⟨139, true, ((mkRat (7413) 25000))⟩,
    ⟨279, true, ((mkRat (6171) 31250))⟩,
    ⟨29, true, ((mkRat (165121) 500000))⟩,
    ⟨78, true, ((mkRat (339623) 1000000))⟩,
    ⟨137, true, ((mkRat (721399) 1000000))⟩,
    ⟨237, true, ((mkRat (309889) 1000000))⟩,
    ⟨478, false, ((mkRat (495319) 1000000))⟩,
    ⟨17, true, ((mkRat (91187) 200000))⟩,
    ⟨26, true, ((mkRat (144377) 1000000))⟩,
    ⟨234, true, ((mkRat (205907) 500000))⟩,
    ⟨238, true, ((mkRat (123949) 1000000))⟩,
    ⟨134, true, ((mkRat (973) 5000))⟩,
    ⟨349, true, ((mkRat (9143) 50000))⟩,
    ⟨478, true, ((mkRat (175643) 500000))⟩,
    ⟨789, true, ((mkRat (5879) 40000))⟩,
    ⟨149, false, ((mkRat (57057) 200000))⟩,
    ⟨469, true, ((mkRat (168063) 1000000))⟩,
    ⟨147, false, ((mkRat (42681) 100000))⟩,
    ⟨89, true, ((mkRat (181729) 500000))⟩,
    ⟨13, true, ((mkRat (500933) 1000000))⟩,
    ⟨29, true, ((mkRat (330377) 1000000))⟩,
    ⟨38, false, ((mkRat (443189) 1000000))⟩,
    ⟨134, false, ((mkRat (270289) 500000))⟩,
    ⟨237, true, ((mkRat (309949) 1000000))⟩,
    ⟨249, true, ((mkRat (354063) 1000000))⟩,
    ⟨379, true, ((mkRat (13319) 40000))⟩,
    ⟨49, false, ((mkRat (542423) 1000000))⟩,
    ⟨139, false, ((mkRat (437057) 1000000))⟩,
    ⟨249, false, ((mkRat (23751) 50000))⟩,
    ⟨479, true, ((mkRat (55333) 500000))⟩,
    ⟨49, true, ((mkRat (355741) 1000000))⟩,
    ⟨379, false, ((mkRat (218947) 500000))⟩,
    ⟨26, true, ((mkRat (144801) 1000000))⟩,
    ⟨678, true, ((mkRat (77067) 500000))⟩,
    ⟨238, true, ((mkRat (123963) 1000000))⟩,
    ⟨149, false, ((mkRat (281319) 1000000))⟩,
    ⟨138, true, ((mkRat (43237) 200000))⟩,
    ⟨189, false, ((mkRat (115831) 500000))⟩,
    ⟨348, true, ((mkRat (186227) 1000000))⟩,
    ⟨139, true, ((mkRat (298333) 1000000))⟩,
    ⟨279, true, ((mkRat (49531) 250000))⟩,
    ⟨29, true, ((mkRat (330801) 1000000))⟩,
    ⟨78, true, ((mkRat (170067) 500000))⟩,
    ⟨137, true, ((mkRat (181077) 250000))⟩,
    ⟨237, true, ((mkRat (309963) 1000000))⟩,
    ⟨478, false, ((mkRat (7739) 15625))⟩,
    ⟨17, true, ((mkRat (463217) 1000000))⟩,
    ⟨26, true, ((mkRat (36221) 250000))⟩,
    ⟨234, true, ((mkRat (82379) 200000))⟩,
    ⟨238, true, ((mkRat (24797) 200000))⟩,
    ⟨134, true, ((mkRat (24399) 125000))⟩,
    ⟨349, true, ((mkRat (91441) 500000))⟩,
    ⟨478, true, ((mkRat (351691) 1000000))⟩,
    ⟨789, true, ((mkRat (147643) 1000000))⟩,
    ⟨147, false, ((mkRat (421577) 1000000))⟩,
    ⟨89, true, ((mkRat (182141) 500000))⟩,
    ⟨29, true, ((mkRat (82721) 250000))⟩,
    ⟨38, false, ((mkRat (221339) 500000))⟩,
    ⟨134, false, ((mkRat (267747) 500000))⟩,
    ⟨237, true, ((mkRat (61997) 200000))⟩,
    ⟨379, true, ((mkRat (333643) 1000000))⟩,
    ⟨49, false, ((mkRat (541421) 1000000))⟩,
    ⟨139, false, ((mkRat (436389) 1000000))⟩,
    ⟨249, false, ((mkRat (29639) 62500))⟩,
    ⟨479, true, ((mkRat (55369) 500000))⟩,
    ⟨49, true, ((mkRat (177887) 500000))⟩,
    ⟨379, false, ((mkRat (218937) 500000))⟩,
    ⟨26, true, ((mkRat (145143) 1000000))⟩,
    ⟨678, true, ((mkRat (154447) 1000000))⟩,
    ⟨238, true, ((mkRat (123991) 1000000))⟩,
    ⟨149, false, ((mkRat (1737) 6250))⟩,
    ⟨138, true, ((mkRat (108599) 500000))⟩,
    ⟨348, true, ((mkRat (582) 3125))⟩,
    ⟨139, true, ((mkRat (149731) 500000))⟩,
    ⟨279, true, ((mkRat (99261) 500000))⟩,
    ⟨29, true, ((mkRat (331143) 1000000))⟩,
    ⟨78, true, ((mkRat (340447) 1000000))⟩,
    ⟨137, true, ((mkRat (145221) 200000))⟩,
    ⟨237, true, ((mkRat (309991) 1000000))⟩,
    ⟨478, false, ((mkRat (495283) 1000000))⟩,
    ⟨26, true, ((mkRat (72597) 500000))⟩,
    ⟨234, true, ((mkRat (205963) 500000))⟩,
    ⟨238, true, ((mkRat (124001) 1000000))⟩,
    ⟨134, true, ((mkRat (195557) 1000000))⟩,
    ⟨349, true, ((mkRat (91447) 500000))⟩,
    ⟨478, true, ((mkRat (351939) 1000000))⟩,
    ⟨789, true, ((mkRat (37013) 250000))⟩,
    ⟨89, true, ((mkRat (364787) 1000000))⟩,
    ⟨29, true, ((mkRat (165597) 500000))⟩,
    ⟨38, false, ((mkRat (88473) 200000))⟩,
    ⟨134, false, ((mkRat (106283) 200000))⟩,
    ⟨237, true, ((mkRat (310001) 1000000))⟩,
    ⟨379, true, ((mkRat (83513) 250000))⟩,
    ⟨49, false, ((mkRat (270403) 500000))⟩,
    ⟨249, false, ((mkRat (59217) 125000))⟩,
    ⟨479, true, ((mkRat (55391) 500000))⟩,
    ⟨49, true, ((mkRat (177897) 500000))⟩,
    ⟨379, false, ((mkRat (437861) 1000000))⟩,
    ⟨26, true, ((mkRat (72677) 500000))⟩,
    ⟨678, true, ((mkRat (1933) 12500))⟩,
    ⟨238, true, ((mkRat (124003) 1000000))⟩,
    ⟨138, true, ((mkRat (108913) 500000))⟩,
    ⟨348, true, ((mkRat (23281) 125000))⟩,
    ⟨139, true, ((mkRat (300159) 1000000))⟩,
    ⟨279, true, ((mkRat (39753) 200000))⟩,
    ⟨29, true, ((mkRat (165677) 500000))⟩,
    ⟨78, true, ((mkRat (2129) 6250))⟩,
    ⟨237, true, ((mkRat (310003) 1000000))⟩,
    ⟨26, true, ((mkRat (29077) 200000))⟩,
    ⟨234, true, ((mkRat (411939) 1000000))⟩,
    ⟨238, true, ((mkRat (124009) 1000000))⟩,
    ⟨124, true, ((mkRat (6563) 50000))⟩,
    ⟨349, true, ((mkRat (91451) 500000))⟩,
    ⟨478, true, ((mkRat (88023) 250000))⟩,
    ⟨789, true, ((mkRat (9269) 62500))⟩,
    ⟨267, true, ((mkRat (178839) 1000000))⟩,
    ⟨13, true, ((mkRat (103437) 200000))⟩,
    ⟨27, true, ((mkRat (52153) 125000))⟩,
    ⟨48, true, ((mkRat (699483) 1000000))⟩,
    ⟨237, true, ((mkRat (310009) 1000000))⟩,
    ⟨379, true, ((mkRat (10447) 31250))⟩,
    ⟨249, false, ((mkRat (47341) 100000))⟩,
    ⟨479, true, ((mkRat (110809) 1000000))⟩,
    ⟨379, false, ((mkRat (218927) 500000))⟩,
    ⟨367, true, ((mkRat (78043) 200000))⟩,
    ⟨348, true, ((mkRat (186253) 1000000))⟩]
theorem mmpm_node_rpmmmmmmmStage1Records_eq : mmpm_node_rpmmmmmmmStage1Records = mmpm_node_rpmmmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmmmmmStage1Area0_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area1_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area2_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area3_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area4_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area5_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area6_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area7_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area8_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area9_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area10_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area11_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area12_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area13_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area14_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area15_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area16_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area17_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area18_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area19_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area20_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area21_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area22_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area23_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area24_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area25_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area26_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area27_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area28_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area29_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area30_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area31_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area32_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area33_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (396,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area34_checked :
    mmpm_node_rpmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records (408,4) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Area_checked :
    mmpm_node_rpmmmmmmmStage1.area.check .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 4)] mmpm_node_rpmmmmmmmStage1Records_eq (by decide +kernel) mmpm_node_rpmmmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmStage1Area0_checked, mmpm_node_rpmmmmmmmStage1Area1_checked, mmpm_node_rpmmmmmmmStage1Area2_checked, mmpm_node_rpmmmmmmmStage1Area3_checked, mmpm_node_rpmmmmmmmStage1Area4_checked, mmpm_node_rpmmmmmmmStage1Area5_checked, mmpm_node_rpmmmmmmmStage1Area6_checked, mmpm_node_rpmmmmmmmStage1Area7_checked, mmpm_node_rpmmmmmmmStage1Area8_checked, mmpm_node_rpmmmmmmmStage1Area9_checked, mmpm_node_rpmmmmmmmStage1Area10_checked, mmpm_node_rpmmmmmmmStage1Area11_checked, mmpm_node_rpmmmmmmmStage1Area12_checked, mmpm_node_rpmmmmmmmStage1Area13_checked, mmpm_node_rpmmmmmmmStage1Area14_checked, mmpm_node_rpmmmmmmmStage1Area15_checked, mmpm_node_rpmmmmmmmStage1Area16_checked, mmpm_node_rpmmmmmmmStage1Area17_checked, mmpm_node_rpmmmmmmmStage1Area18_checked, mmpm_node_rpmmmmmmmStage1Area19_checked, mmpm_node_rpmmmmmmmStage1Area20_checked, mmpm_node_rpmmmmmmmStage1Area21_checked, mmpm_node_rpmmmmmmmStage1Area22_checked, mmpm_node_rpmmmmmmmStage1Area23_checked, mmpm_node_rpmmmmmmmStage1Area24_checked, mmpm_node_rpmmmmmmmStage1Area25_checked, mmpm_node_rpmmmmmmmStage1Area26_checked, mmpm_node_rpmmmmmmmStage1Area27_checked, mmpm_node_rpmmmmmmmStage1Area28_checked, mmpm_node_rpmmmmmmmStage1Area29_checked, mmpm_node_rpmmmmmmmStage1Area30_checked, mmpm_node_rpmmmmmmmStage1Area31_checked, mmpm_node_rpmmmmmmmStage1Area32_checked, mmpm_node_rpmmmmmmmStage1Area33_checked, mmpm_node_rpmmmmmmmStage1Area34_checked]

theorem mmpm_node_rpmmmmmmmStage1Factors0_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Factors1_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Factors2_checked :
    (listSlice mmpm_node_rpmmmmmmmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Factors_checked : mmpm_node_rpmmmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmStage1Factors0_checked, mmpm_node_rpmmmmmmmStage1Factors1_checked, mmpm_node_rpmmmmmmmStage1Factors2_checked]

def mmpm_node_rpmmmmmmmStage1CutData1 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmmmmmmStage1CutBox1 : Box := [((mkRat (103437) 200000), (mkRat (453313) 500000)), ((mkRat (52153) 125000), (mkRat (675573) 1000000)), ((mkRat (6883) 50000), (mkRat (56673) 250000)), ((mkRat (51289) 500000), (mkRat (195859) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (139303) 250000)), ((mkRat (268461) 1000000), (mkRat (128751) 250000)), ((mkRat (453349) 500000), 1), ((mkRat (227569) 250000), 1), ((mkRat (717973) 1000000), (mkRat (892241) 1000000)), ((mkRat (429499) 1000000), (mkRat (621699) 1000000)), ((mkRat (151) 320), (mkRat (637049) 1000000)), ((mkRat (337341) 500000), (mkRat (87311) 100000))]
theorem mmpm_node_rpmmmmmmmStage1Cut1_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1CutData1 = some mmpm_node_rpmmmmmmmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData2 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmmmmmmStage1CutBox2 : Box := [((mkRat (103437) 200000), (mkRat (453313) 500000)), ((mkRat (52153) 125000), (mkRat (655397) 1000000)), ((mkRat (6883) 50000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (97607) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (139303) 250000)), ((mkRat (268461) 1000000), (mkRat (128751) 250000)), ((mkRat (226841) 250000), 1), ((mkRat (455493) 500000), 1), ((mkRat (717973) 1000000), (mkRat (892241) 1000000)), ((mkRat (429499) 1000000), (mkRat (621699) 1000000)), ((mkRat (151) 320), (mkRat (637049) 1000000)), ((mkRat (337341) 500000), (mkRat (87311) 100000))]
theorem mmpm_node_rpmmmmmmmStage1Cut2_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox1 mmpm_node_rpmmmmmmmStage1CutData2 = some mmpm_node_rpmmmmmmmStage1CutBox2 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData3 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmmmmmmStage1CutBox3 : Box := [((mkRat (103437) 200000), (mkRat (181309) 200000)), ((mkRat (52153) 125000), (mkRat (655397) 1000000)), ((mkRat (6883) 50000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (97607) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (547493) 1000000)), ((mkRat (268461) 1000000), (mkRat (128751) 250000)), ((mkRat (226841) 250000), 1), ((mkRat (455493) 500000), 1), ((mkRat (726861) 1000000), (mkRat (446077) 500000)), ((mkRat (429499) 1000000), (mkRat (607663) 1000000)), ((mkRat (151) 320), (mkRat (637049) 1000000)), ((mkRat (337341) 500000), (mkRat (87311) 100000))]
theorem mmpm_node_rpmmmmmmmStage1Cut3_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox2 mmpm_node_rpmmmmmmmStage1CutData3 = some mmpm_node_rpmmmmmmmStage1CutBox3 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData4 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmmmmmmStage1CutBox4 : Box := [((mkRat (103437) 200000), (mkRat (181309) 200000)), ((mkRat (52153) 125000), (mkRat (655397) 1000000)), ((mkRat (6883) 50000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (97607) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (86073) 250000), (mkRat (547493) 1000000)), ((mkRat (268461) 1000000), (mkRat (250447) 500000)), ((mkRat (226841) 250000), 1), ((mkRat (455493) 500000), 1), ((mkRat (730671) 1000000), (mkRat (446077) 500000)), ((mkRat (7013) 15625), (mkRat (607663) 1000000)), ((mkRat (151) 320), (mkRat (61233) 100000)), ((mkRat (713983) 1000000), (mkRat (87311) 100000))]
theorem mmpm_node_rpmmmmmmmStage1Cut4_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox3 mmpm_node_rpmmmmmmmStage1CutData4 = some mmpm_node_rpmmmmmmmStage1CutBox4 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData5 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmmmmmmStage1CutBox5 : Box := [((mkRat (103437) 200000), (mkRat (181309) 200000)), ((mkRat (52153) 125000), (mkRat (655397) 1000000)), ((mkRat (6883) 50000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (97607) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352619) 1000000), (mkRat (534873) 1000000)), ((mkRat (277451) 1000000), (mkRat (250447) 500000)), ((mkRat (226841) 250000), 1), ((mkRat (455493) 500000), 1), ((mkRat (745523) 1000000), (mkRat (446077) 500000)), ((mkRat (7013) 15625), (mkRat (607663) 1000000)), ((mkRat (151) 320), (mkRat (61233) 100000)), ((mkRat (713983) 1000000), (mkRat (870771) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut5_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox4 mmpm_node_rpmmmmmmmStage1CutData5 = some mmpm_node_rpmmmmmmmStage1CutBox5 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData6 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmmmmmmStage1CutBox6 : Box := [((mkRat (103437) 200000), (mkRat (181309) 200000)), ((mkRat (52153) 125000), (mkRat (327023) 500000)), ((mkRat (70949) 500000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (191239) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352619) 1000000), (mkRat (534873) 1000000)), ((mkRat (277451) 1000000), (mkRat (250447) 500000)), ((mkRat (226841) 250000), 1), ((mkRat (455493) 500000), 1), ((mkRat (747893) 1000000), (mkRat (446077) 500000)), ((mkRat (7013) 15625), (mkRat (607663) 1000000)), ((mkRat (248651) 500000), (mkRat (61233) 100000)), ((mkRat (713983) 1000000), (mkRat (870771) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut6_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox5 mmpm_node_rpmmmmmmmStage1CutData6 = some mmpm_node_rpmmmmmmmStage1CutBox6 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData7 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmmmmmmStage1CutBox7 : Box := [((mkRat (103437) 200000), (mkRat (45303) 50000)), ((mkRat (52153) 125000), (mkRat (327023) 500000)), ((mkRat (70949) 500000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (191239) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352619) 1000000), (mkRat (534873) 1000000)), ((mkRat (277451) 1000000), (mkRat (250447) 500000)), ((mkRat (911339) 1000000), 1), ((mkRat (114403) 125000), 1), ((mkRat (747893) 1000000), (mkRat (445811) 500000)), ((mkRat (453069) 1000000), (mkRat (607663) 1000000)), ((mkRat (248651) 500000), (mkRat (61233) 100000)), ((mkRat (713983) 1000000), (mkRat (870771) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut7_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox6 mmpm_node_rpmmmmmmmStage1CutData7 = some mmpm_node_rpmmmmmmmStage1CutBox7 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData8 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmmmmmmStage1CutBox8 : Box := [((mkRat (103437) 200000), (mkRat (45303) 50000)), ((mkRat (52153) 125000), (mkRat (327023) 500000)), ((mkRat (70949) 500000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (191239) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (352619) 1000000), (mkRat (534873) 1000000)), ((mkRat (70871) 250000), (mkRat (242431) 500000)), ((mkRat (911339) 1000000), 1), ((mkRat (114403) 125000), 1), ((mkRat (23597) 31250), (mkRat (445811) 500000)), ((mkRat (453069) 1000000), (mkRat (607663) 1000000)), ((mkRat (248651) 500000), (mkRat (122083) 200000)), ((mkRat (718221) 1000000), (mkRat (870771) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut8_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox7 mmpm_node_rpmmmmmmmStage1CutData8 = some mmpm_node_rpmmmmmmmStage1CutBox8 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData9 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmmmmmmStage1CutBox9 : Box := [((mkRat (103437) 200000), (mkRat (45303) 50000)), ((mkRat (52153) 125000), (mkRat (327023) 500000)), ((mkRat (70949) 500000), (mkRat (113337) 500000)), ((mkRat (51289) 500000), (mkRat (191239) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11177) 31250), (mkRat (532989) 1000000)), ((mkRat (70871) 250000), (mkRat (242431) 500000)), ((mkRat (911339) 1000000), 1), ((mkRat (114403) 125000), 1), ((mkRat (23597) 31250), (mkRat (445811) 500000)), ((mkRat (453069) 1000000), (mkRat (302293) 500000)), ((mkRat (248709) 500000), (mkRat (122083) 200000)), ((mkRat (718221) 1000000), (mkRat (870403) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut9_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox8 mmpm_node_rpmmmmmmmStage1CutData9 = some mmpm_node_rpmmmmmmmStage1CutBox9 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData10 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 45).take 5
def mmpm_node_rpmmmmmmmStage1CutBox10 : Box := [((mkRat (103437) 200000), (mkRat (45303) 50000)), ((mkRat (52153) 125000), (mkRat (653301) 1000000)), ((mkRat (142191) 1000000), (mkRat (226619) 1000000)), ((mkRat (51321) 500000), (mkRat (190963) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11177) 31250), (mkRat (532989) 1000000)), ((mkRat (70871) 250000), (mkRat (242431) 500000)), ((mkRat (911339) 1000000), 1), ((mkRat (114403) 125000), 1), ((mkRat (23597) 31250), (mkRat (445811) 500000)), ((mkRat (453069) 1000000), (mkRat (302293) 500000)), ((mkRat (248709) 500000), (mkRat (122083) 200000)), ((mkRat (718221) 1000000), (mkRat (870403) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut10_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox9 mmpm_node_rpmmmmmmmStage1CutData10 = some mmpm_node_rpmmmmmmmStage1CutBox10 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData11 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 50).take 5
def mmpm_node_rpmmmmmmmStage1CutBox11 : Box := [((mkRat (103437) 200000), (mkRat (45301) 50000)), ((mkRat (52153) 125000), (mkRat (653301) 1000000)), ((mkRat (142191) 1000000), (mkRat (226619) 1000000)), ((mkRat (51321) 500000), (mkRat (190963) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11177) 31250), (mkRat (532989) 1000000)), ((mkRat (70871) 250000), (mkRat (242431) 500000)), ((mkRat (911679) 1000000), 1), ((mkRat (228893) 250000), 1), ((mkRat (23597) 31250), (mkRat (178317) 200000)), ((mkRat (56673) 125000), (mkRat (302293) 500000)), ((mkRat (248709) 500000), (mkRat (122083) 200000)), ((mkRat (718221) 1000000), (mkRat (870403) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut11_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox10 mmpm_node_rpmmmmmmmStage1CutData11 = some mmpm_node_rpmmmmmmmStage1CutBox11 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData12 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 55).take 5
def mmpm_node_rpmmmmmmmStage1CutBox12 : Box := [((mkRat (103437) 200000), (mkRat (45301) 50000)), ((mkRat (52153) 125000), (mkRat (653301) 1000000)), ((mkRat (142191) 1000000), (mkRat (226619) 1000000)), ((mkRat (51321) 500000), (mkRat (190963) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11177) 31250), (mkRat (532989) 1000000)), ((mkRat (57237) 200000), (mkRat (241307) 500000)), ((mkRat (911679) 1000000), 1), ((mkRat (228893) 250000), 1), ((mkRat (758153) 1000000), (mkRat (178317) 200000)), ((mkRat (56673) 125000), (mkRat (302293) 500000)), ((mkRat (248709) 500000), (mkRat (305141) 500000)), ((mkRat (143711) 200000), (mkRat (870403) 1000000))]
theorem mmpm_node_rpmmmmmmmStage1Cut12_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox11 mmpm_node_rpmmmmmmmStage1CutData12 = some mmpm_node_rpmmmmmmmStage1CutBox12 := by
  decide +kernel

def mmpm_node_rpmmmmmmmStage1CutData13 : List Cut := (mmpm_node_rpmmmmmmmStage1.coordinate.updates.drop 60).take 5
def mmpm_node_rpmmmmmmmStage1CutBox13 : Box := [((mkRat (103437) 200000), (mkRat (45301) 50000)), ((mkRat (52153) 125000), (mkRat (653301) 1000000)), ((mkRat (142191) 1000000), (mkRat (226619) 1000000)), ((mkRat (51321) 500000), (mkRat (190963) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (179201) 500000), (mkRat (266153) 500000)), ((mkRat (57237) 200000), (mkRat (241307) 500000)), ((mkRat (911679) 1000000), 1), ((mkRat (228893) 250000), 1), ((mkRat (758153) 1000000), (mkRat (178317) 200000)), ((mkRat (56673) 125000), (mkRat (3777) 6250)), ((mkRat (248741) 500000), (mkRat (305141) 500000)), ((mkRat (143711) 200000), (mkRat (6963) 8000))]
theorem mmpm_node_rpmmmmmmmStage1Cut13_checked : fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1CutBox12 mmpm_node_rpmmmmmmmStage1CutData13 = some mmpm_node_rpmmmmmmmStage1CutBox13 := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1.coordinate.updates = some mmpm_node_rpmmmmmmmStage1.coordinate.final := by
  let chunks := mmpm_node_rpmmmmmmmStage1CutData1 ++ (mmpm_node_rpmmmmmmmStage1CutData2 ++ (mmpm_node_rpmmmmmmmStage1CutData3 ++ (mmpm_node_rpmmmmmmmStage1CutData4 ++ (mmpm_node_rpmmmmmmmStage1CutData5 ++ (mmpm_node_rpmmmmmmmStage1CutData6 ++ (mmpm_node_rpmmmmmmmStage1CutData7 ++ (mmpm_node_rpmmmmmmmStage1CutData8 ++ (mmpm_node_rpmmmmmmmStage1CutData9 ++ (mmpm_node_rpmmmmmmmStage1CutData10 ++ (mmpm_node_rpmmmmmmmStage1CutData11 ++ (mmpm_node_rpmmmmmmmStage1CutData12 ++ (mmpm_node_rpmmmmmmmStage1CutData13))))))))))))
  have hUpdates : chunks = mmpm_node_rpmmmmmmmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmmmmmmStage1CutBox13 = mmpm_node_rpmmmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1Input updates = some mmpm_node_rpmmmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut1_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut2_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut3_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut4_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut5_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut6_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut7_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut8_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut9_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut10_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut11_checked (fastRefineBox_compose mmpm_node_rpmmmmmmmStage1Cut12_checked (mmpm_node_rpmmmmmmmStage1Cut13_checked))))))))))))))

theorem mmpm_node_rpmmmmmmmStage1Coordinate_checked :
    mmpm_node_rpmmmmmmmStage1.coordinate.check .mmpm mmpm_node_rpmmmmmmmStage1Input mmpm_node_rpmmmmmmmStage1Facts4 mmpm_node_rpmmmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmmmmmmStage1Factors_checked mmpm_node_rpmmmmmmmStage1Cuts_checked

theorem mmpm_node_rpmmmmmmmStage1_checked : mmpm_node_rpmmmmmmmStage1.check .mmpm mmpm_node_rpmmmmmmmStage1Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmmmmmmStage1Signs_checked mmpm_node_rpmmmmmmmStage1Area_checked (mmpm_node_rpmmmmmmmStage1Records_eq ▸ mmpm_node_rpmmmmmmmStage1Coordinate_checked)

def mmpm_node_rpmmmmmmmEndInput : Box := [((mkRat (103437) 200000), (mkRat (45301) 50000)), ((mkRat (52153) 125000), (mkRat (653301) 1000000)), ((mkRat (142191) 1000000), (mkRat (226619) 1000000)), ((mkRat (51321) 500000), (mkRat (190963) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (179201) 500000), (mkRat (266153) 500000)), ((mkRat (57237) 200000), (mkRat (241307) 500000)), ((mkRat (911679) 1000000), 1), ((mkRat (228893) 250000), 1), ((mkRat (758153) 1000000), (mkRat (178317) 200000)), ((mkRat (56673) 125000), (mkRat (3777) 6250)), ((mkRat (248741) 500000), (mkRat (305141) 500000)), ((mkRat (143711) 200000), (mkRat (6963) 8000))]

def mmpm_node_rpmmmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rpmmmmmmmEndSignData1 : List SignStep := (mmpm_node_rpmmmmmmmEnd.signs.drop 0).take 8
def mmpm_node_rpmmmmmmmEndFacts1 : List SFact := mmpm_node_rpmmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmEndFacts0
theorem mmpm_node_rpmmmmmmmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts0 mmpm_node_rpmmmmmmmEndSignData1 = some mmpm_node_rpmmmmmmmEndFacts1 := by
  decide +kernel

def mmpm_node_rpmmmmmmmEndSignData2 : List SignStep := (mmpm_node_rpmmmmmmmEnd.signs.drop 8).take 8
def mmpm_node_rpmmmmmmmEndFacts2 : List SFact := mmpm_node_rpmmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmEndFacts1
theorem mmpm_node_rpmmmmmmmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts1 mmpm_node_rpmmmmmmmEndSignData2 = some mmpm_node_rpmmmmmmmEndFacts2 := by
  decide +kernel

def mmpm_node_rpmmmmmmmEndSignData3 : List SignStep := (mmpm_node_rpmmmmmmmEnd.signs.drop 16).take 8
def mmpm_node_rpmmmmmmmEndFacts3 : List SFact := mmpm_node_rpmmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmEndFacts2
theorem mmpm_node_rpmmmmmmmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts2 mmpm_node_rpmmmmmmmEndSignData3 = some mmpm_node_rpmmmmmmmEndFacts3 := by
  decide +kernel

def mmpm_node_rpmmmmmmmEndSignData4 : List SignStep := (mmpm_node_rpmmmmmmmEnd.signs.drop 24).take 7
def mmpm_node_rpmmmmmmmEndFacts4 : List SFact := mmpm_node_rpmmmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmmEndFacts3
theorem mmpm_node_rpmmmmmmmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts3 mmpm_node_rpmmmmmmmEndSignData4 = some mmpm_node_rpmmmmmmmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts0 mmpm_node_rpmmmmmmmEnd.signs = some mmpm_node_rpmmmmmmmEndFacts4 := by
  let chunks := mmpm_node_rpmmmmmmmEndSignData1 ++ (mmpm_node_rpmmmmmmmEndSignData2 ++ (mmpm_node_rpmmmmmmmEndSignData3 ++ (mmpm_node_rpmmmmmmmEndSignData4)))
  have hSteps : chunks = mmpm_node_rpmmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts0 steps = some mmpm_node_rpmmmmmmmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rpmmmmmmmEndSigns1_checked (replaySigns_compose mmpm_node_rpmmmmmmmEndSigns2_checked (replaySigns_compose mmpm_node_rpmmmmmmmEndSigns3_checked (mmpm_node_rpmmmmmmmEndSigns4_checked))))

theorem mmpm_node_rpmmmmmmmEndSeeds0_checked :
    (listSlice mmpm_node_rpmmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSeeds1_checked :
    (listSlice mmpm_node_rpmmmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSeeds2_checked :
    (listSlice mmpm_node_rpmmmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSeeds3_checked :
    (listSlice mmpm_node_rpmmmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSeeds4_checked :
    (listSlice mmpm_node_rpmmmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSeeds5_checked :
    (listSlice mmpm_node_rpmmmmmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSeeds6_checked :
    (listSlice mmpm_node_rpmmmmmmmEnd.area.seeds (48,4)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndSeeds_checked : mmpm_node_rpmmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmEndSeeds0_checked, mmpm_node_rpmmmmmmmEndSeeds1_checked, mmpm_node_rpmmmmmmmEndSeeds2_checked, mmpm_node_rpmmmmmmmEndSeeds3_checked, mmpm_node_rpmmmmmmmEndSeeds4_checked, mmpm_node_rpmmmmmmmEndSeeds5_checked, mmpm_node_rpmmmmmmmEndSeeds6_checked]

def mmpm_node_rpmmmmmmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (5394549861) 25000000000))⟩,
    ⟨13, true, ((mkRat (103437) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (52153) 125000))⟩,
    ⟨26, true, ((mkRat (2985081261) 25000000000))⟩,
    ⟨34, true, ((mkRat (956724155903) 1000000000000))⟩,
    ⟨47, true, ((mkRat (180179) 250000))⟩,
    ⟨48, true, ((mkRat (4017188999) 6250000000))⟩,
    ⟨49, true, ((mkRat (2650180631) 8000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (81857538721) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (206219651279) 500000000000))⟩,
    ⟨238, true, ((mkRat (5159404881) 50000000000))⟩,
    ⟨239, true, ((mkRat (127619607287) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (299609449987) 1000000000000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (8650814863) 50000000000))⟩,
    ⟨23, false, ((mkRat (148050419319) 1000000000000))⟩,
    ⟨27, false, ((mkRat (653301) 1000000))⟩,
    ⟨34, false, ((mkRat (492702615689) 500000000000))⟩,
    ⟨37, false, ((mkRat (870367451311) 1000000000000))⟩,
    ⟨47, false, ((mkRat (113252982347) 125000000000))⟩,
    ⟨48, false, ((mkRat (52815547467) 62500000000))⟩,
    ⟨49, false, ((mkRat (53652807769) 100000000000))⟩,
    ⟨137, false, ((mkRat (857809) 1000000))⟩,
    ⟨234, false, ((mkRat (327033129129) 500000000000))⟩,
    ⟨237, false, ((mkRat (102493789819) 200000000000))⟩,
    ⟨247, false, ((mkRat (448679) 500000))⟩,
    ⟨249, false, ((mkRat (1867449233) 4000000000))⟩,
    ⟨347, false, ((mkRat (384880884311) 500000000000))⟩,
    ⟨348, false, ((mkRat (321695792447) 1000000000000))⟩,
    ⟨379, false, ((mkRat (215532231531) 500000000000))⟩,
    ⟨478, false, ((mkRat (30656890033) 62500000000))⟩,
    ⟨29, true, ((mkRat (305403) 1000000))⟩,
    ⟨237, true, ((mkRat (72297) 250000))⟩,
    ⟨26, true, ((mkRat (35987) 250000))⟩,
    ⟨346, true, ((mkRat (132421) 1000000))⟩,
    ⟨238, true, ((mkRat (117457) 1000000))⟩,
    ⟨348, true, ((mkRat (169791) 1000000))⟩,
    ⟨134, true, ((mkRat (36391) 200000))⟩,
    ⟨148, true, ((mkRat (31883) 250000))⟩,
    ⟨349, true, ((mkRat (3437) 20000))⟩,
    ⟨478, true, ((mkRat (149737) 500000))⟩,
    ⟨479, true, ((mkRat (6593) 62500))⟩,
    ⟨789, true, ((mkRat (113461) 1000000))⟩,
    ⟨469, true, ((mkRat (4861) 31250))⟩,
    ⟨678, true, ((mkRat (23803) 200000))⟩,
    ⟨139, true, ((mkRat (236313) 1000000))⟩,
    ⟨279, true, ((mkRat (16701) 100000))⟩,
    ⟨29, true, ((mkRat (82487) 250000))⟩,
    ⟨47, true, ((mkRat (195089) 250000))⟩,
    ⟨37, true, ((mkRat (7447) 10000))⟩,
    ⟨38, true, ((mkRat (140733) 500000))⟩,
    ⟨78, true, ((mkRat (61003) 200000))⟩,
    ⟨237, true, ((mkRat (303457) 1000000))⟩,
    ⟨249, true, ((mkRat (21347) 62500))⟩,
    ⟨379, true, ((mkRat (299461) 1000000))⟩,
    ⟨348, false, ((mkRat (157763) 500000))⟩,
    ⟨478, true, ((mkRat (32659) 100000))⟩,
    ⟨789, true, ((mkRat (114881) 1000000))⟩,
    ⟨479, true, ((mkRat (53853) 500000))⟩,
    ⟨49, true, ((mkRat (43387) 125000))⟩,
    ⟨26, true, ((mkRat (74419) 500000))⟩,
    ⟨678, true, ((mkRat (14389) 100000))⟩,
    ⟨138, true, ((mkRat (20071) 100000))⟩,
    ⟨238, true, ((mkRat (24107) 200000))⟩,
    ⟨348, true, ((mkRat (93401) 500000))⟩,
    ⟨139, true, ((mkRat (70789) 250000))⟩,
    ⟨349, true, ((mkRat (172599) 1000000))⟩,
    ⟨279, true, ((mkRat (92211) 500000))⟩,
    ⟨29, true, ((mkRat (167419) 500000))⟩,
    ⟨78, true, ((mkRat (32989) 100000))⟩,
    ⟨237, true, ((mkRat (61307) 200000))⟩,
    ⟨17, true, ((mkRat (59981) 125000))⟩,
    ⟨26, true, ((mkRat (37453) 250000))⟩,
    ⟨238, true, ((mkRat (124217) 1000000))⟩,
    ⟨348, true, ((mkRat (46741) 250000))⟩,
    ⟨134, true, ((mkRat (195753) 1000000))⟩,
    ⟨349, true, ((mkRat (182083) 1000000))⟩,
    ⟨478, true, ((mkRat (43303) 125000))⟩,
    ⟨789, true, ((mkRat (64759) 500000))⟩,
    ⟨469, true, ((mkRat (86473) 500000))⟩,
    ⟨89, true, ((mkRat (345227) 1000000))⟩,
    ⟨29, true, ((mkRat (83953) 250000))⟩,
    ⟨38, true, ((mkRat (298639) 1000000))⟩,
    ⟨38, false, ((mkRat (223739) 500000))⟩,
    ⟨237, true, ((mkRat (310217) 1000000))⟩,
    ⟨249, true, ((mkRat (179473) 500000))⟩,
    ⟨478, false, ((mkRat (244899) 500000))⟩,
    ⟨379, true, ((mkRat (157759) 500000))⟩,
    ⟨789, true, ((mkRat (64763) 500000))⟩,
    ⟨479, true, ((mkRat (109447) 1000000))⟩,
    ⟨49, true, ((mkRat (363031) 1000000))⟩,
    ⟨379, false, ((mkRat (215237) 500000))⟩,
    ⟨26, true, ((mkRat (75003) 500000))⟩,
    ⟨678, true, ((mkRat (75379) 500000))⟩,
    ⟨238, true, ((mkRat (15647) 125000))⟩,
    ⟨138, true, ((mkRat (42221) 200000))⟩,
    ⟨348, true, ((mkRat (189269) 1000000))⟩,
    ⟨139, true, ((mkRat (293787) 1000000))⟩,
    ⟨279, true, ((mkRat (19431) 100000))⟩,
    ⟨29, true, ((mkRat (168003) 500000))⟩,
    ⟨78, true, ((mkRat (168379) 500000))⟩,
    ⟨237, true, ((mkRat (38897) 125000))⟩,
    ⟨478, false, ((mkRat (487493) 1000000))⟩,
    ⟨379, true, ((mkRat (157763) 500000))⟩,
    ⟨26, true, ((mkRat (30009) 200000))⟩,
    ⟨234, true, ((mkRat (83241) 200000))⟩,
    ⟨238, true, ((mkRat (31699) 250000))⟩,
    ⟨134, true, ((mkRat (197397) 1000000))⟩,
    ⟨349, true, ((mkRat (186599) 1000000))⟩,
    ⟨478, true, ((mkRat (3519) 10000))⟩,
    ⟨789, true, ((mkRat (141737) 1000000))⟩,
    ⟨469, true, ((mkRat (175423) 1000000))⟩,
    ⟨89, true, ((mkRat (180207) 500000))⟩,
    ⟨29, true, ((mkRat (67209) 200000))⟩,
    ⟨38, false, ((mkRat (44061) 100000))⟩,
    ⟨137, true, ((mkRat (702313) 1000000))⟩,
    ⟨237, true, ((mkRat (78199) 250000))⟩,
    ⟨249, true, ((mkRat (361423) 1000000))⟩,
    ⟨379, true, ((mkRat (327737) 1000000))⟩,
    ⟨139, false, ((mkRat (27317) 62500))⟩,
    ⟨479, true, ((mkRat (27693) 250000))⟩,
    ⟨19, true, ((mkRat (65991) 250000))⟩,
    ⟨49, true, ((mkRat (365801) 1000000))⟩,
    ⟨379, false, ((mkRat (42797) 100000))⟩,
    ⟨26, true, ((mkRat (37513) 250000))⟩,
    ⟨678, true, ((mkRat (154281) 1000000))⟩,
    ⟨78, false, ((mkRat (456927) 1000000))⟩,
    ⟨238, true, ((mkRat (63597) 500000))⟩,
    ⟨138, true, ((mkRat (216457) 1000000))⟩,
    ⟨189, false, ((mkRat (226907) 1000000))⟩,
    ⟨348, true, ((mkRat (95679) 500000))⟩,
    ⟨139, true, ((mkRat (298051) 1000000))⟩,
    ⟨279, true, ((mkRat (50459) 250000))⟩,
    ⟨29, true, ((mkRat (84013) 250000))⟩,
    ⟨78, true, ((mkRat (340281) 1000000))⟩,
    ⟨137, true, ((mkRat (179697) 250000))⟩,
    ⟨237, true, ((mkRat (156597) 500000))⟩,
    ⟨478, false, ((mkRat (121351) 250000))⟩,
    ⟨26, true, ((mkRat (75027) 500000))⟩,
    ⟨234, true, ((mkRat (418423) 1000000))⟩,
    ⟨238, true, ((mkRat (12841) 100000))⟩,
    ⟨134, true, ((mkRat (198179) 1000000))⟩,
    ⟨349, true, ((mkRat (47031) 250000))⟩,
    ⟨478, true, ((mkRat (35471) 100000))⟩,
    ⟨789, true, ((mkRat (18487) 125000))⟩,
    ⟨149, false, ((mkRat (33709) 125000))⟩,
    ⟨469, true, ((mkRat (7031) 40000))⟩,
    ⟨89, true, ((mkRat (368069) 1000000))⟩,
    ⟨38, false, ((mkRat (437087) 1000000))⟩,
    ⟨134, false, ((mkRat (25931) 50000))⟩,
    ⟨237, true, ((mkRat (31441) 100000))⟩,
    ⟨249, true, ((mkRat (14471) 40000))⟩,
    ⟨379, true, ((mkRat (41737) 125000))⟩,
    ⟨69, true, ((mkRat (93843) 1000000))⟩,
    ⟨139, false, ((mkRat (430913) 1000000))⟩,
    ⟨479, true, ((mkRat (1393) 12500))⟩,
    ⟨19, true, ((mkRat (264207) 1000000))⟩,
    ⟨49, true, ((mkRat (183209) 500000))⟩,
    ⟨379, false, ((mkRat (106869) 250000))⟩,
    ⟨678, true, ((mkRat (39017) 250000))⟩,
    ⟨78, false, ((mkRat (90913) 200000))⟩,
    ⟨238, true, ((mkRat (16089) 125000))⟩,
    ⟨138, true, ((mkRat (221219) 1000000))⟩,
    ⟨189, false, ((mkRat (44637) 200000))⟩,
    ⟨348, true, ((mkRat (191911) 1000000))⟩,
    ⟨139, true, ((mkRat (303213) 1000000))⟩,
    ⟨279, true, ((mkRat (205629) 1000000))⟩,
    ⟨29, true, ((mkRat (336897) 1000000))⟩,
    ⟨78, true, ((mkRat (85517) 250000))⟩,
    ⟨137, true, ((mkRat (730109) 1000000))⟩,
    ⟨237, true, ((mkRat (39339) 125000))⟩,
    ⟨478, false, ((mkRat (484851) 1000000))⟩,
    ⟨69, true, ((mkRat (9433) 100000))⟩,
    ⟨26, true, ((mkRat (75111) 500000))⟩,
    ⟨234, true, ((mkRat (105023) 250000))⟩,
    ⟨238, true, ((mkRat (25843) 200000))⟩,
    ⟨124, true, ((mkRat (135029) 1000000))⟩,
    ⟨134, true, ((mkRat (49611) 250000))⟩,
    ⟨349, true, ((mkRat (188503) 1000000))⟩,
    ⟨789, true, ((mkRat (151097) 1000000))⟩,
    ⟨149, false, ((mkRat (16161) 62500))⟩,
    ⟨479, true, ((mkRat (14093) 125000))⟩,
    ⟨469, true, ((mkRat (7033) 40000))⟩,
    ⟨147, false, ((mkRat (389963) 1000000))⟩,
    ⟨89, true, ((mkRat (23253) 62500))⟩,
    ⟨13, true, ((mkRat (16597) 31250))⟩,
    ⟨17, true, ((mkRat (483393) 1000000))⟩,
    ⟨29, true, ((mkRat (21097) 62500))⟩,
    ⟨38, false, ((mkRat (4353) 10000))⟩,
    ⟨134, false, ((mkRat (250493) 500000))⟩,
    ⟨237, true, ((mkRat (63043) 200000))⟩,
    ⟨249, true, ((mkRat (14473) 40000))⟩,
    ⟨379, true, ((mkRat (337097) 1000000))⟩,
    ⟨478, true, ((mkRat (356841) 1000000))⟩,
    ⟨69, true, ((mkRat (11893) 125000))⟩,
    ⟨49, false, ((mkRat (533561) 1000000))⟩,
    ⟨139, false, ((mkRat (6683) 15625))⟩,
    ⟨249, false, ((mkRat (1454) 3125))⟩,
    ⟨19, true, ((mkRat (265837) 1000000))⟩,
    ⟨49, true, ((mkRat (91767) 250000))⟩,
    ⟨379, false, ((mkRat (427059) 1000000))⟩,
    ⟨26, true, ((mkRat (9429) 62500))⟩,
    ⟨678, true, ((mkRat (39337) 250000))⟩,
    ⟨78, false, ((mkRat (22697) 50000))⟩,
    ⟨238, true, ((mkRat (129341) 1000000))⟩,
    ⟨138, true, ((mkRat (3516) 15625))⟩,
    ⟨189, false, ((mkRat (27647) 125000))⟩,
    ⟨348, true, ((mkRat (192181) 1000000))⟩,
    ⟨139, true, ((mkRat (76651) 250000))⟩,
    ⟨279, true, ((mkRat (519) 2500))⟩,
    ⟨29, true, ((mkRat (5297) 15625))⟩,
    ⟨78, true, ((mkRat (85837) 250000))⟩,
    ⟨137, true, ((mkRat (736701) 1000000))⟩,
    ⟨237, true, ((mkRat (315341) 1000000))⟩,
    ⟨478, false, ((mkRat (484581) 1000000))⟩,
    ⟨17, true, ((mkRat (490871) 1000000))⟩,
    ⟨69, true, ((mkRat (3811) 40000))⟩,
    ⟨26, true, ((mkRat (30231) 200000))⟩,
    ⟨234, true, ((mkRat (420783) 1000000))⟩,
    ⟨238, true, ((mkRat (64783) 500000))⟩,
    ⟨124, true, ((mkRat (33947) 250000))⟩,
    ⟨134, true, ((mkRat (199613) 1000000))⟩,
    ⟨349, true, ((mkRat (5899) 31250))⟩,
    ⟨789, true, ((mkRat (152841) 1000000))⟩,
    ⟨149, false, ((mkRat (125371) 500000))⟩,
    ⟨479, true, ((mkRat (114341) 1000000))⟩,
    ⟨469, true, ((mkRat (21979) 125000))⟩,
    ⟨147, false, ((mkRat (377709) 1000000))⟩,
    ⟨89, true, ((mkRat (74843) 200000))⟩,
    ⟨13, true, ((mkRat (274369) 500000))⟩,
    ⟨17, true, ((mkRat (495647) 1000000))⟩,
    ⟨29, true, ((mkRat (33943) 100000))⟩,
    ⟨38, false, ((mkRat (21701) 50000))⟩,
    ⟨134, false, ((mkRat (244843) 500000))⟩,
    ⟨237, true, ((mkRat (157783) 500000))⟩,
    ⟨249, true, ((mkRat (45229) 125000))⟩,
    ⟨379, true, ((mkRat (338841) 1000000))⟩,
    ⟨478, true, ((mkRat (180091) 500000))⟩,
    ⟨69, true, ((mkRat (95719) 1000000))⟩,
    ⟨49, false, ((mkRat (106211) 200000))⟩,
    ⟨139, false, ((mkRat (26623) 62500))⟩,
    ⟨249, false, ((mkRat (462881) 1000000))⟩,
    ⟨19, true, ((mkRat (270999) 1000000))⟩,
    ⟨49, true, ((mkRat (367817) 1000000))⟩,
    ⟨379, false, ((mkRat (85319) 200000))⟩,
    ⟨26, true, ((mkRat (152023) 1000000))⟩,
    ⟨678, true, ((mkRat (9919) 62500))⟩,
    ⟨78, false, ((mkRat (90727) 200000))⟩,
    ⟨238, true, ((mkRat (64811) 500000))⟩,
    ⟨138, true, ((mkRat (113723) 500000))⟩,
    ⟨189, false, ((mkRat (219967) 1000000))⟩,
    ⟨348, true, ((mkRat (3007) 15625))⟩,
    ⟨139, true, ((mkRat (309257) 1000000))⟩,
    ⟨279, true, ((mkRat (104337) 500000))⟩,
    ⟨29, true, ((mkRat (170371) 500000))⟩,
    ⟨78, true, ((mkRat (5386) 15625))⟩,
    ⟨137, true, ((mkRat (370549) 500000))⟩,
    ⟨237, true, ((mkRat (157811) 500000))⟩,
    ⟨478, false, ((mkRat (242157) 500000))⟩,
    ⟨17, true, ((mkRat (126209) 250000))⟩,
    ⟨69, true, ((mkRat (11973) 125000))⟩,
    ⟨26, true, ((mkRat (152287) 1000000))⟩,
    ⟨234, true, ((mkRat (105273) 250000))⟩,
    ⟨238, true, ((mkRat (129783) 1000000))⟩,
    ⟨124, true, ((mkRat (13643) 100000))⟩,
    ⟨134, true, ((mkRat (100301) 500000))⟩,
    ⟨349, true, ((mkRat (37811) 200000))⟩,
    ⟨789, true, ((mkRat (77023) 500000))⟩,
    ⟨149, false, ((mkRat (244811) 1000000))⟩,
    ⟨479, true, ((mkRat (115253) 1000000))⟩,
    ⟨469, true, ((mkRat (175833) 1000000))⟩,
    ⟨89, true, ((mkRat (375713) 1000000))⟩,
    ⟨13, true, ((mkRat (280019) 500000))⟩,
    ⟨29, true, ((mkRat (341071) 1000000))⟩,
    ⟨38, false, ((mkRat (54083) 125000))⟩,
    ⟨134, false, ((mkRat (120431) 250000))⟩,
    ⟨237, true, ((mkRat (315783) 1000000))⟩,
    ⟨249, true, ((mkRat (361833) 1000000))⟩,
    ⟨379, true, ((mkRat (170023) 500000))⟩,
    ⟨478, true, ((mkRat (362299) 1000000))⟩,
    ⟨69, true, ((mkRat (96091) 1000000))⟩,
    ⟨49, false, ((mkRat (264647) 500000))⟩,
    ⟨139, false, ((mkRat (424763) 1000000))⟩,
    ⟨249, false, ((mkRat (57647) 125000))⟩,
    ⟨19, true, ((mkRat (27483) 100000))⟩,
    ⟨49, true, ((mkRat (368241) 1000000))⟩,
    ⟨379, false, ((mkRat (426333) 1000000))⟩,
    ⟨26, true, ((mkRat (38229) 250000))⟩,
    ⟨678, true, ((mkRat (2494) 15625))⟩,
    ⟨78, false, ((mkRat (453333) 1000000))⟩,
    ⟨238, true, ((mkRat (129823) 1000000))⟩,
    ⟨138, true, ((mkRat (229123) 1000000))⟩,
    ⟨189, false, ((mkRat (219161) 1000000))⟩,
    ⟨348, true, ((mkRat (192629) 1000000))⟩,
    ⟨139, true, ((mkRat (311177) 1000000))⟩,
    ⟨279, true, ((mkRat (26177) 125000))⟩,
    ⟨29, true, ((mkRat (342007) 1000000))⟩,
    ⟨78, true, ((mkRat (21601) 62500))⟩,
    ⟨137, true, ((mkRat (744223) 1000000))⟩,
    ⟨237, true, ((mkRat (315823) 1000000))⟩,
    ⟨478, false, ((mkRat (484133) 1000000))⟩,
    ⟨17, true, ((mkRat (64223) 125000))⟩,
    ⟨69, true, ((mkRat (19231) 200000))⟩,
    ⟨26, true, ((mkRat (30621) 200000))⟩,
    ⟨234, true, ((mkRat (421313) 1000000))⟩,
    ⟨238, true, ((mkRat (64967) 500000))⟩,
    ⟨124, true, ((mkRat (34221) 250000))⟩,
    ⟨134, true, ((mkRat (201319) 1000000))⟩,
    ⟨349, true, ((mkRat (18923) 100000))⟩,
    ⟨789, true, ((mkRat (155047) 1000000))⟩,
    ⟨149, false, ((mkRat (3009) 12500))⟩,
    ⟨479, true, ((mkRat (57941) 500000))⟩,
    ⟨469, true, ((mkRat (87917) 500000))⟩,
    ⟨89, true, ((mkRat (376957) 1000000))⟩,
    ⟨13, true, ((mkRat (71) 125))⟩,
    ⟨29, true, ((mkRat (17113) 50000))⟩,
    ⟨38, false, ((mkRat (53969) 125000))⟩,
    ⟨134, false, ((mkRat (476253) 1000000))⟩,
    ⟨237, true, ((mkRat (157967) 500000))⟩,
    ⟨249, true, ((mkRat (180917) 500000))⟩,
    ⟨379, true, ((mkRat (341047) 1000000))⟩,
    ⟨478, true, ((mkRat (363929) 1000000))⟩,
    ⟨69, true, ((mkRat (9641) 100000))⟩,
    ⟨49, false, ((mkRat (263929) 500000))⟩,
    ⟨139, false, ((mkRat (211881) 500000))⟩,
    ⟨249, false, ((mkRat (459789) 1000000))⟩,
    ⟨19, true, ((mkRat (69631) 250000))⟩,
    ⟨49, true, ((mkRat (73707) 200000))⟩,
    ⟨379, false, ((mkRat (53269) 125000))⟩,
    ⟨26, true, ((mkRat (76809) 500000))⟩,
    ⟨367, true, ((mkRat (397483) 1000000))⟩,
    ⟨678, true, ((mkRat (160349) 1000000))⟩,
    ⟨78, false, ((mkRat (56641) 125000))⟩,
    ⟨238, true, ((mkRat (64981) 500000))⟩,
    ⟨138, true, ((mkRat (115161) 500000))⟩,
    ⟨189, false, ((mkRat (21851) 100000))⟩,
    ⟨348, true, ((mkRat (192749) 1000000))⟩,
    ⟨139, true, ((mkRat (6251) 20000))⟩,
    ⟨279, true, ((mkRat (13127) 62500))⟩,
    ⟨29, true, ((mkRat (85757) 250000))⟩,
    ⟨78, true, ((mkRat (346349) 1000000))⟩,
    ⟨137, true, ((mkRat (746597) 1000000))⟩,
    ⟨237, true, ((mkRat (157981) 500000))⟩,
    ⟨478, false, ((mkRat (484013) 1000000))⟩,
    ⟨17, true, ((mkRat (520089) 1000000))⟩,
    ⟨69, true, ((mkRat (96453) 1000000))⟩,
    ⟨26, true, ((mkRat (153773) 1000000))⟩,
    ⟨234, true, ((mkRat (210733) 500000))⟩,
    ⟨346, true, ((mkRat (6741) 40000))⟩,
    ⟨238, true, ((mkRat (130037) 1000000))⟩,
    ⟨124, true, ((mkRat (137257) 1000000))⟩,
    ⟨134, true, ((mkRat (100949) 500000))⟩,
    ⟨349, true, ((mkRat (3787) 20000))⟩,
    ⟨467, true, ((mkRat (430531) 1000000))⟩,
    ⟨789, true, ((mkRat (155801) 1000000))⟩,
    ⟨149, false, ((mkRat (59317) 250000))⟩,
    ⟨479, true, ((mkRat (58201) 500000))⟩,
    ⟨147, false, ((mkRat (358443) 1000000))⟩,
    ⟨89, true, ((mkRat (188947) 500000))⟩,
    ⟨13, true, ((mkRat (573471) 1000000))⟩,
    ⟨29, true, ((mkRat (171613) 500000))⟩,
    ⟨39, true, ((mkRat (77277) 125000))⟩,
    ⟨38, false, ((mkRat (431019) 1000000))⟩,
    ⟨134, false, ((mkRat (1474) 3125))⟩,
    ⟨237, true, ((mkRat (316037) 1000000))⟩,
    ⟨379, true, ((mkRat (341801) 1000000))⟩,
    ⟨478, true, ((mkRat (365203) 1000000))⟩,
    ⟨69, true, ((mkRat (48323) 500000))⟩,
    ⟨49, false, ((mkRat (526783) 1000000))⟩,
    ⟨139, false, ((mkRat (13219) 31250))⟩,
    ⟨249, false, ((mkRat (458731) 1000000))⟩,
    ⟨49, true, ((mkRat (368777) 1000000))⟩,
    ⟨379, false, ((mkRat (426003) 1000000))⟩,
    ⟨26, true, ((mkRat (19271) 125000))⟩,
    ⟨36, true, ((mkRat (231271) 1000000))⟩,
    ⟨367, true, ((mkRat (79577) 200000))⟩,
    ⟨678, true, ((mkRat (40229) 250000))⟩,
    ⟨78, false, ((mkRat (7078) 15625))⟩,
    ⟨149, false, ((mkRat (14649) 62500))⟩,
    ⟨138, true, ((mkRat (11561) 50000))⟩,
    ⟨189, false, ((mkRat (218013) 1000000))⟩,
    ⟨348, true, ((mkRat (96421) 500000))⟩,
    ⟨468, true, ((mkRat (113659) 500000))⟩,
    ⟨139, true, ((mkRat (31361) 100000))⟩,
    ⟨279, true, ((mkRat (210497) 1000000))⟩,
    ⟨29, true, ((mkRat (171907) 500000))⟩,
    ⟨78, true, ((mkRat (86729) 250000))⟩,
    ⟨678, false, ((mkRat (16687) 62500))⟩,
    ⟨17, true, ((mkRat (262211) 500000))⟩,
    ⟨46, true, ((mkRat (15479) 50000))⟩,
    ⟨26, true, ((mkRat (154287) 1000000))⟩,
    ⟨124, true, ((mkRat (137537) 1000000))⟩,
    ⟨134, true, ((mkRat (202331) 1000000))⟩,
    ⟨349, true, ((mkRat (37889) 200000))⟩,
    ⟨789, true, ((mkRat (15639) 100000))⟩,
    ⟨479, true, ((mkRat (29199) 250000))⟩,
    ⟨267, true, ((mkRat (23549) 125000))⟩,
    ⟨147, false, ((mkRat (22197) 62500))⟩,
    ⟨27, true, ((mkRat (435679) 1000000))⟩,
    ⟨38, true, ((mkRat (304517) 1000000))⟩,
    ⟨134, false, ((mkRat (467947) 1000000))⟩,
    ⟨379, true, ((mkRat (34239) 100000))⟩,
    ⟨478, true, ((mkRat (183093) 500000))⟩,
    ⟨68, false, ((mkRat (20621) 125000))⟩,
    ⟨236, false, ((mkRat (291119) 1000000))⟩,
    ⟨238, false, ((mkRat (67317) 250000))⟩,
    ⟨278, false, ((mkRat (11593) 50000))⟩,
    ⟨348, false, ((mkRat (278469) 1000000))⟩,
    ⟨67, false, ((mkRat (48851) 250000))⟩,
    ⟨267, false, ((mkRat (365961) 1000000))⟩,
    ⟨249, false, ((mkRat (457909) 1000000))⟩,
    ⟨349, false, ((mkRat (149151) 500000))⟩,
    ⟨379, false, ((mkRat (42589) 100000))⟩,
    ⟨389, false, ((mkRat (1992) 15625))⟩,
    ⟨246, false, ((mkRat (7563) 40000))⟩,
    ⟨678, true, ((mkRat (161357) 1000000))⟩,
    ⟨149, false, ((mkRat (46409) 200000))⟩,
    ⟨269, false, ((mkRat (7523) 50000))⟩,
    ⟨378, false, ((mkRat (353) 2000))⟩,
    ⟨489, false, ((mkRat (3563) 25000))⟩]
theorem mmpm_node_rpmmmmmmmEndRecords_eq : mmpm_node_rpmmmmmmmEndRecords = mmpm_node_rpmmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmmmmmEndArea0_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea1_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea2_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea3_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea4_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea5_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea6_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea7_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea8_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea9_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea10_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea11_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea12_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea13_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea14_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea15_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea16_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea17_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea18_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea19_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea20_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea21_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea22_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea23_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea24_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea25_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea26_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea27_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea28_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea29_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea30_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (360,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea31_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (372,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea32_checked :
    mmpm_node_rpmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 mmpm_node_rpmmmmmmmEndRecords (384,5) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmmEndArea_checked :
    mmpm_node_rpmmmmmmmEnd.area.check .mmpm mmpm_node_rpmmmmmmmEndInput mmpm_node_rpmmmmmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 5)] mmpm_node_rpmmmmmmmEndRecords_eq (by decide +kernel) mmpm_node_rpmmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmmEndArea0_checked, mmpm_node_rpmmmmmmmEndArea1_checked, mmpm_node_rpmmmmmmmEndArea2_checked, mmpm_node_rpmmmmmmmEndArea3_checked, mmpm_node_rpmmmmmmmEndArea4_checked, mmpm_node_rpmmmmmmmEndArea5_checked, mmpm_node_rpmmmmmmmEndArea6_checked, mmpm_node_rpmmmmmmmEndArea7_checked, mmpm_node_rpmmmmmmmEndArea8_checked, mmpm_node_rpmmmmmmmEndArea9_checked, mmpm_node_rpmmmmmmmEndArea10_checked, mmpm_node_rpmmmmmmmEndArea11_checked, mmpm_node_rpmmmmmmmEndArea12_checked, mmpm_node_rpmmmmmmmEndArea13_checked, mmpm_node_rpmmmmmmmEndArea14_checked, mmpm_node_rpmmmmmmmEndArea15_checked, mmpm_node_rpmmmmmmmEndArea16_checked, mmpm_node_rpmmmmmmmEndArea17_checked, mmpm_node_rpmmmmmmmEndArea18_checked, mmpm_node_rpmmmmmmmEndArea19_checked, mmpm_node_rpmmmmmmmEndArea20_checked, mmpm_node_rpmmmmmmmEndArea21_checked, mmpm_node_rpmmmmmmmEndArea22_checked, mmpm_node_rpmmmmmmmEndArea23_checked, mmpm_node_rpmmmmmmmEndArea24_checked, mmpm_node_rpmmmmmmmEndArea25_checked, mmpm_node_rpmmmmmmmEndArea26_checked, mmpm_node_rpmmmmmmmEndArea27_checked, mmpm_node_rpmmmmmmmEndArea28_checked, mmpm_node_rpmmmmmmmEndArea29_checked, mmpm_node_rpmmmmmmmEndArea30_checked, mmpm_node_rpmmmmmmmEndArea31_checked, mmpm_node_rpmmmmmmmEndArea32_checked]

theorem mmpm_node_rpmmmmmmmEnd_checked : mmpm_node_rpmmmmmmmEnd.check .mmpm mmpm_node_rpmmmmmmmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  apply WeightedLeaf.check_of_parts mmpm_node_rpmmmmmmmEndSigns_checked mmpm_node_rpmmmmmmmEndArea_checked
  rw [← mmpm_node_rpmmmmmmmEndRecords_eq]
  decide +kernel

def mmpm_node_rpmmmmmmm : Branch :=
  .refine mmpm_node_rpmmmmmmmStage0 (.refine mmpm_node_rpmmmmmmmStage1 (.weighted mmpm_node_rpmmmmmmmEnd))

theorem mmpm_node_rpmmmmmmm_checked : mmpm_node_rpmmmmmmm.check .mmpm [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))] (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rpmmmmmmmStage0.check .mmpm mmpm_node_rpmmmmmmmStage0Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) && (mmpm_node_rpmmmmmmmStage1.check .mmpm mmpm_node_rpmmmmmmmStage1Input (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) && (mmpm_node_rpmmmmmmmEnd.check .mmpm mmpm_node_rpmmmmmmmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))) = true
  rw [mmpm_node_rpmmmmmmmStage0_checked, mmpm_node_rpmmmmmmmStage1_checked, mmpm_node_rpmmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
