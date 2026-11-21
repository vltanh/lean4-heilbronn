module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-35825045213) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-17499205177) 1000000000000)),
    .box (0, 4, 5) false ((mkRat (-194108409279) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (10083746857) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-137890929351) 1000000000000)),
    .box (0, 5, 8) true ((mkRat (3480312939) 250000000000)),
    .box (1, 2, 9) true ((mkRat (4269152443) 62500000000)),
    .box (1, 3, 5) false ((mkRat (7894299379) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-1044286529) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-52367845669) 250000000000)),
    .box (1, 6, 8) true ((mkRat (39903467183) 500000000000)),
    .box (1, 8, 9) false ((mkRat (23209645657) 500000000000)),
    .box (2, 5, 7) false ((mkRat (217298191) 12500000000)),
    .box (2, 5, 8) false ((mkRat (35252790963) 500000000000)),
    .box (2, 5, 9) false ((mkRat (17987184463) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-31397628249) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-27218184097) 250000000000)),
    .box (3, 5, 9) false ((mkRat (1256234767) 25000000000)),
    .box (4, 5, 7) true ((mkRat (17931478473) 1000000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(0, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (38550842161) 62500000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), false),
    .mesh (0, 3, 8, 9, 5, 6) false],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (77820649) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (843980681831) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (71346327657) 500000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (358276628567) 1000000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (99692126639) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (910073) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989559043239) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (50796965643) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (477084173673) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (478902995473) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (3061700663) 4000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (405779506737) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (695058250497) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (513958299907) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (16407501279) 25000000000)))], #[⟨.relation (.fan (0, 3, 8) 5), [48, 6, 11], ⟨areaIndex (3, 5, 8), false, ((mkRat (582169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [48, 29, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (582169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 32, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (582169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [3, 11, 4, 6, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (18967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 7⟩), [44, 56, 3, 13, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (8207) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 12, 6, 17, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (125721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [27, 0, 19, 8, 46], ⟨areaIndex (1, 3, 8), true, ((mkRat (39293) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 0, 19, 9, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (52727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [23, 5, 28, 3, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (1871) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 9, 32, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (18967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [27, 2, 20, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (50331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [32, 2, 61, 18, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (61127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [27, 18, 32, 65, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (50601) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [25, 13, 33, 7, 26, 60, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (53341) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 8), [6, 35, 11, 26, 8, 33, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (95449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [68, 6, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (146341) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 62, 66], ⟨areaIndex (1, 3, 8), true, ((mkRat (80177) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 32, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (143601) 500000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [45], ⟨areaIndex (2, 3, 8), true, ((mkRat (22381) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 24, 10, 58, 9, 23, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (59673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [47, 64, 17, 9, 2, 71, 21], ⟨areaIndex (1, 8, 9), true, ((mkRat (5781) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [47, 64, 17, 9, 65, 72, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (127861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [48, 29, 14, 70, 43, 45], ⟨areaIndex (0, 2, 6), false, ((mkRat (118037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [48, 32, 18, 9, 46, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (827573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [78, 36, 15, 69, 16, 37, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (56951) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 2, 3, false⟩, [54, 38, 35, 33, 63, 22, 73], ⟨areaIndex (2, 3, 6), true, ((mkRat (10371) 100000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [6], ⟨areaIndex (0, 3, 8), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [74, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (152673) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (149951) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 32, 76], ⟨areaIndex (3, 4, 8), true, ((mkRat (313861) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 74, 39], ⟨areaIndex (3, 5, 8), true, ((mkRat (152673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 0, 19, 83, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (109253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 83, 32, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (97403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 8, 9⟩), [33, 41, 36, 38, 82], ⟨areaIndex (4, 6, 8), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [22, 13, 24, 7, 80, 60, 44], ⟨areaIndex (3, 5, 6), true, ((mkRat (108119) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 8), [6, 89, 11, 26, 81, 33, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (194679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 87, 75], ⟨areaIndex (1, 3, 8), true, ((mkRat (173389) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 90, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (294119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [77, 24, 10, 58, 83, 23, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (6323) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [47, 88, 17, 83, 2, 92, 21], ⟨areaIndex (1, 8, 9), true, ((mkRat (74099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [48, 86, 11, 6, 46, 85], ⟨areaIndex (3, 4, 5), false, ((mkRat (573171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [48, 32, 18, 83, 46, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (102673) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 36, 15, 91, 84, 37, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (58213) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [96, 33, 90, 26, 52, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (552897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [99, 40, 88, 30, 85, 89, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (26849) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [54, 38, 89, 33, 5, 6, 81], ⟨areaIndex (0, 3, 6), true, ((mkRat (302919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [94, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (15623) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (151213) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 32, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (64049) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 94, 39], ⟨areaIndex (3, 5, 8), true, ((mkRat (15623) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 0, 19, 102, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (110279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 102, 32, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (6131) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [93, 13, 33, 7, 26, 60, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (2163) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 106, 95], ⟨areaIndex (1, 3, 8), true, ((mkRat (351477) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [26, 108, 33], ⟨areaIndex (3, 4, 5), true, ((mkRat (5883) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [77, 24, 10, 58, 102, 23, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (63791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [47, 107, 17, 102, 2, 109, 21], ⟨areaIndex (1, 8, 9), true, ((mkRat (74461) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [48, 105, 11, 6, 46, 104], ⟨areaIndex (3, 4, 5), false, ((mkRat (143137) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [48, 32, 18, 102, 46, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (819713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [114, 36, 15, 91, 103, 37, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (2919) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [113, 33, 108, 26, 52, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (552743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [116, 40, 107, 30, 104, 89, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (423) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [111, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (156791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (7569) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 32, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (4017) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 111, 39], ⟨areaIndex (3, 5, 8), true, ((mkRat (156791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 0, 19, 118, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (2761) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 118, 32, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (49103) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [110, 13, 33, 7, 26, 60, 49], ⟨areaIndex (3, 5, 6), true, ((mkRat (108153) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 122, 112], ⟨areaIndex (1, 3, 8), true, ((mkRat (176181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [77, 24, 10, 58, 118, 23, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (63879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [47, 123, 17, 118, 2, 125, 21], ⟨areaIndex (1, 8, 9), true, ((mkRat (149053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [48, 121, 11, 6, 46, 120], ⟨areaIndex (3, 4, 5), false, ((mkRat (14311) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [48, 32, 18, 118, 46, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (16389) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [129, 36, 15, 91, 119, 37, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (23361) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [128, 33, 124, 26, 52, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (138179) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [131, 40, 123, 30, 120, 89, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (67777) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [126, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (156879) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 130], ⟨areaIndex (0, 7, 8), true, ((mkRat (60561) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 32, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (160777) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 126, 39], ⟨areaIndex (3, 5, 8), true, ((mkRat (156879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 0, 19, 133, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (55233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 133, 32, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (98223) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 137, 127], ⟨areaIndex (1, 3, 8), true, ((mkRat (352519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [77, 24, 10, 58, 133, 23, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (63893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [47, 138, 17, 133, 2, 139, 21], ⟨areaIndex (1, 8, 9), true, ((mkRat (5963) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [48, 136, 11, 6, 46, 135], ⟨areaIndex (3, 4, 5), false, ((mkRat (572421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [48, 32, 18, 133, 46, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (51213) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [143, 36, 15, 91, 134, 37, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (29203) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [142, 33, 124, 26, 52, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (552711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [145, 40, 138, 30, 135, 89, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (33897) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [140, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (156893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 144], ⟨areaIndex (0, 7, 8), true, ((mkRat (75703) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 32, 146], ⟨areaIndex (3, 4, 8), true, ((mkRat (80397) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 140, 39], ⟨areaIndex (3, 5, 8), true, ((mkRat (156893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 8⟩), [3, 148, 4, 7, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (133571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 0, 19, 147, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (11047) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 147, 32, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (3929) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 152, 141], ⟨areaIndex (1, 3, 8), true, ((mkRat (70509) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [77, 24, 10, 58, 147, 23, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (12779) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [47, 153, 17, 147, 2, 154, 21], ⟨areaIndex (1, 8, 9), true, ((mkRat (149079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [48, 150, 11, 6, 46, 149], ⟨areaIndex (3, 4, 5), false, ((mkRat (286209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [48, 32, 18, 147, 46, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (409701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [158, 36, 15, 91, 148, 37, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (116813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [157, 33, 124, 26, 52, 53], ⟨areaIndex (3, 6, 7), false, ((mkRat (55271) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [160, 40, 153, 30, 149, 89, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (67797) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [155, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (31379) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 159], ⟨areaIndex (0, 7, 8), true, ((mkRat (302813) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [32, 152, 156], ⟨areaIndex (1, 3, 8), true, ((mkRat (352549) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 32, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (160797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 162, 32, 7, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (49113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [165, 2, 20, 81, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (21771) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 42, 164, 17, 2, 166, 48], ⟨areaIndex (1, 7, 9), true, ((mkRat (4189) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 42, 165, 17, 167, 166, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (136017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [166, 30, 40], ⟨areaIndex (3, 6, 7), true, ((mkRat (142113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [77, 24, 10, 58, 162, 23, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (127791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [160, 40, 166, 30, 165, 89, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (27119) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [171, 6, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (313791) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 32, 172], ⟨areaIndex (3, 4, 8), true, ((mkRat (64319) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 151 (0, 2, 7) true, [((mkRat (-133571) 250000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 7 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 163 (0, 7, 8) true, [((mkRat (-302813) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 174 (3, 4, 8) false, [((mkRat (-264319) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 170 (3, 6, 7) false, [((mkRat (-142113) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 166 (3, 7, 9) true, [((mkRat (-49113) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 172 (4, 8, 9) false, [((mkRat (-27119) 200000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 169 (4, 7, 9) false, [((mkRat (-136017) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 14 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 101 (0, 3, 6) true, [((mkRat (-302919) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 56 (0, 3, 6) true, [((mkRat (582169) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 173 (0, 3, 9) true, [((mkRat (-313791) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 5, 8) true, [((mkRat (-279) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 168 (1, 7, 9) false, [((mkRat (-4189) 31250), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 34 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [((mkRat (-365211) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [5]), (1, [11])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 3, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 10]), (-1, [6, 11]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 9, true, ((mkRat (293539) 500000))⟩,
    ⟨1, 2, false, ((mkRat (4578) 15625))⟩,
    ⟨1, 9, true, ((mkRat (94699) 125000))⟩,
    ⟨2, 8, true, ((mkRat (321309) 500000))⟩,
    ⟨3, 10, true, ((mkRat (57547) 125000))⟩,
    ⟨4, 10, true, ((mkRat (485831) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (632861) 1000000))⟩,
    ⟨6, 12, false, ((mkRat (5457) 6250))⟩,
    ⟨7, 13, false, ((mkRat (102463) 125000))⟩,
    ⟨8, 13, false, ((mkRat (398721) 500000))⟩,
    ⟨9, 12, false, ((mkRat (42711) 50000))⟩,
    ⟨10, 6, true, ((mkRat (251883) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (252609) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (32873) 100000))⟩,
    ⟨13, 7, false, ((mkRat (767593) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (181057) 500000))⟩,
    ⟨15, 4, true, ((mkRat (340863) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (30403) 40000))⟩,
    ⟨17, 12, true, ((mkRat (487513) 1000000))⟩,
    ⟨18, 10, false, ((mkRat (835061) 1000000))⟩,
    ⟨18, 11, true, ((mkRat (448839) 500000))⟩,
    ⟨19, 4, false, ((mkRat (621279) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (19329) 62500))⟩,
    ⟨21, 9, false, ((mkRat (54569) 62500))⟩,
    ⟨22, 8, true, ((mkRat (7029) 10000))⟩,
    ⟨23, 8, true, ((mkRat (709911) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (252291) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (766539) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (250267) 500000))⟩,
    ⟨24, 0, false, ((mkRat (88737) 100000))⟩,
    ⟨5, 6, false, ((mkRat (315659) 500000))⟩,
    ⟨9, 12, false, ((mkRat (425697) 500000))⟩,
    ⟨10, 6, true, ((mkRat (68079) 250000))⟩,
    ⟨25, 5, true, ((mkRat (127829) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (41343) 125000))⟩,
    ⟨13, 7, false, ((mkRat (148289) 200000))⟩,
    ⟨14, 13, true, ((mkRat (72721) 200000))⟩,
    ⟨15, 4, true, ((mkRat (171491) 500000))⟩,
    ⟨16, 13, false, ((mkRat (11662) 15625))⟩,
    ⟨17, 12, true, ((mkRat (246049) 500000))⟩,
    ⟨26, 1, false, ((mkRat (88737) 100000))⟩,
    ⟨18, 10, false, ((mkRat (800257) 1000000))⟩,
    ⟨18, 11, true, ((mkRat (462191) 500000))⟩,
    ⟨19, 4, false, ((mkRat (599147) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (618927) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (147229) 500000))⟩,
    ⟨21, 9, false, ((mkRat (866777) 1000000))⟩,
    ⟨28, 2, true, ((mkRat (26201) 250000))⟩,
    ⟨1, 2, false, ((mkRat (243379) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (768401) 1000000))⟩,
    ⟨29, 3, true, ((mkRat (26201) 250000))⟩,
    ⟨4, 9, false, ((mkRat (34651) 40000))⟩,
    ⟨4, 10, true, ((mkRat (12659) 25000))⟩,
    ⟨24, 0, false, ((mkRat (87767) 100000))⟩,
    ⟨9, 12, false, ((mkRat (845347) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (141021) 500000))⟩,
    ⟨25, 5, true, ((mkRat (25789) 200000))⟩,
    ⟨12, 7, true, ((mkRat (166239) 500000))⟩,
    ⟨13, 7, false, ((mkRat (732803) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (91341) 250000))⟩,
    ⟨15, 4, true, ((mkRat (86073) 250000))⟩,
    ⟨16, 13, false, ((mkRat (147603) 200000))⟩,
    ⟨17, 12, true, ((mkRat (99427) 200000))⟩,
    ⟨26, 1, false, ((mkRat (87767) 100000))⟩,
    ⟨30, 3, false, ((mkRat (197271) 500000))⟩,
    ⟨18, 10, false, ((mkRat (787367) 1000000))⟩,
    ⟨18, 11, true, ((mkRat (116451) 125000))⟩,
    ⟨19, 4, false, ((mkRat (593491) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (121927) 200000))⟩,
    ⟨20, 5, false, ((mkRat (9087) 31250))⟩,
    ⟨21, 3, false, ((mkRat (385811) 1000000))⟩,
    ⟨21, 9, false, ((mkRat (863749) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (712213) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (26201) 250000), (mkRat (385811) 1000000)), ((mkRat (86073) 250000), (mkRat (593491) 1000000)), ((mkRat (25789) 200000), (mkRat (9087) 31250)), ((mkRat (141021) 500000), (mkRat (121927) 200000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (712213) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (863749) 1000000)), ((mkRat (12659) 25000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (99427) 200000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (147603) 200000))]⟩⟩

def bittt_node_rpmpmmpppmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-36821128667) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-159624292487) 1000000000000)),
    .box (0, 4, 5) false ((mkRat (-7253260443) 31250000000)),
    .box (0, 4, 6) false ((mkRat (681458233) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-42480138967) 200000000000)),
    .box (0, 5, 8) true ((mkRat (-1434241497) 15625000000)),
    .box (1, 2, 9) true ((mkRat (1331513157) 100000000000)),
    .box (1, 3, 5) false ((mkRat (-13383369191) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-3127913461) 10000000000)),
    .box (1, 5, 8) true ((mkRat (-8936843353) 31250000000)),
    .box (1, 5, 9) true ((mkRat (3071857159) 250000000000)),
    .box (1, 6, 7) true ((mkRat (8909396579) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-7292646767) 200000000000)),
    .box (1, 7, 9) false ((mkRat (1405531773) 200000000000)),
    .box (1, 8, 9) false ((mkRat (-3338691783) 40000000000)),
    .box (2, 4, 5) true ((mkRat (1106558901) 15625000000)),
    .box (2, 5, 6) false ((mkRat (8637376377) 100000000000)),
    .box (2, 5, 7) false ((mkRat (-39789845697) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-4884034839) 125000000000)),
    .box (2, 5, 9) false ((mkRat (5130705471) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-70881572179) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (29454023) 500000000)),
    .box (3, 4, 5) true ((mkRat (-49354169671) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-61074025009) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-619857617) 50000000000)),
    .box (3, 6, 8) false ((mkRat (-127499171) 10000000000)),
    .box (4, 5, 7) true ((mkRat (-179092813) 976562500)),
    .box (4, 5, 9) true ((mkRat (412878457) 7812500000)),
    .box (4, 6, 7) true ((mkRat (-17688110309) 500000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (64315920901) 100000000000)),
    .capacity ⟨(0, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (2640992049) 5000000000)),
    .capacity ⟨(2, 3, 7), [], 9, ((2, 7, 9), true)⟩ true ((mkRat (65599599687) 250000000000)),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), false),
    .mesh (0, 3, 8, 9, 5, 6) false],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (4392673) 12500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (906101704631) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (378969134561) 1000000000000))),
    (.floor (0, 4, 8) false, ((mkRat (120549) 1000000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 8) true, ((mkRat (1204624883) 2500000000))),
    (.floor (1, 3, 4) true, ((mkRat (47201558491) 250000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (43469697659) 250000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (7703046289) 10000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (87767) 100000))),
    (.cap (0, 2, 3) true .box, ((mkRat (21360644693) 100000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (75808658483) 100000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (87767) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61813507599) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (197276557187) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5918321541) 6250000000))),
    (.cap (0, 5, 8) true .box, ((mkRat (2640992049) 5000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (407499859) 500000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (192478371733) 250000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (185983027767) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (152756916837) 250000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (118909982793) 200000000000)))], #[⟨.relation (.fan (0, 2, 7) 9), [51, 35, 19], ⟨areaIndex (0, 2, 9), false, ((mkRat (572087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [55, 39, 17], ⟨areaIndex (0, 3, 6), false, ((mkRat (143733) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 41, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (143733) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [4, 14, 6, 8, 55], ⟨areaIndex (0, 2, 5), true, ((mkRat (2389) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 7⟩), [51, 63, 4, 16, 9], ⟨areaIndex (0, 2, 6), false, ((mkRat (615561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [5, 15, 65, 19, 62], ⟨areaIndex (0, 5, 7), true, ((mkRat (4011) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [7, 14, 8, 13, 55], ⟨areaIndex (0, 4, 5), true, ((mkRat (278809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 5, 8⟩), [24, 65, 21, 6, 48], ⟨areaIndex (2, 5, 8), true, ((mkRat (143563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [37, 10, 41, 7, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (17481) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 9⟩), [31, 19, 35, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (96547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [70, 3, 26, 10, 58], ⟨areaIndex (0, 4, 8), true, ((mkRat (113537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 6⟩), [69, 17, 6, 45, 56], ⟨areaIndex (2, 6, 8), true, ((mkRat (147469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 6⟩), [70, 17, 39, 72, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (94373) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [33, 10, 45, 4, 73, 8, 63], ⟨areaIndex (2, 5, 8), true, ((mkRat (21503) 125000))⟩⟩,
    ⟨.relation (.six 0 3 4 5 6 8), [42, 10, 45, 7, 74, 8, 63], ⟨areaIndex (4, 5, 8), true, ((mkRat (147481) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [29, 16, 33, 9, 30, 67, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (28073) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 6 9), [30, 19, 40, 5, 32, 16, 54], ⟨areaIndex (2, 6, 9), true, ((mkRat (3241) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [70, 19, 41, 12, 37, 18, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (27627) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [45, 0, 17, 21, 14, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (1522) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [25, 65, 7, 21, 2, 29, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (15803) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 42, 25, 80, 2, 77, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (94413) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 47, 70, 19, 72, 71, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (139611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [34, 65, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (7039) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [70, 7, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (119433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [77, 8, 80], ⟨areaIndex (0, 3, 6), true, ((mkRat (3027) 10000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [80, 17, 45], ⟨areaIndex (0, 5, 8), true, ((mkRat (17713) 62500))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [35, 78, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (18107) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [36, 77, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (74573) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 71, 83], ⟨areaIndex (3, 4, 7), true, ((mkRat (164579) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 41, 79], ⟨areaIndex (3, 4, 8), true, ((mkRat (74127) 250000))⟩⟩,
    ⟨.support (.relation (.supportQuad (7, 0, 2, 3) [5, 9] true 2)) ⟨areaIndex (0, 3, 7), areaIndex (0, 2, 7), areaIndex (2, 3, 7), (mkRat (897) 1000)⟩, [9, 51], ⟨areaIndex (2, 3, 7), true, ((mkRat (4299) 40000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [52], ⟨areaIndex (2, 3, 8), true, ((mkRat (36077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [66, 33, 80, 65, 11, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (121101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 9, 3, 7, false⟩, [51, 35, 19, 84, 9, 92], ⟨areaIndex (3, 7, 9), true, ((mkRat (49161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 6, 7, true⟩, [62, 34, 15, 65, 16, 88, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (62489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 89, 68, 8, 9, 90], ⟨areaIndex (3, 5, 7), true, ((mkRat (48053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, false⟩, [54, 97, 67, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (48459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 95, 19, 11, 85, 91, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (135159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [55, 38, 87, 8, 7, 85], ⟨areaIndex (0, 4, 5), true, ((mkRat (294647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [55, 39, 17, 86, 50, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (276929) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [59, 96, 27, 82, 26, 76, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (118247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [60, 99, 41, 37, 29, 81, 75], ⟨areaIndex (2, 5, 9), true, ((mkRat (55057) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 2, 3, false⟩, [61, 45, 102, 42, 28, 29, 93], ⟨areaIndex (2, 3, 6), true, ((mkRat (28419) 250000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [8], ⟨areaIndex (0, 3, 8), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [94, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (307101) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (321159) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [42, 102, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (304247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [5, 15, 98, 19, 62], ⟨areaIndex (0, 5, 7), true, ((mkRat (128573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [107, 3, 26, 105, 58], ⟨areaIndex (0, 4, 8), true, ((mkRat (4921) 20000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [29, 16, 33, 9, 104, 109, 51], ⟨areaIndex (3, 5, 6), true, ((mkRat (57913) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 6 9), [104, 19, 40, 5, 32, 16, 54], ⟨areaIndex (2, 6, 9), true, ((mkRat (106149) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [45, 0, 17, 21, 87, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (97911) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [1, 42, 25, 113, 2, 111, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (94841) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 47, 107, 19, 110, 95, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (146079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [113, 17, 45], ⟨areaIndex (0, 5, 8), true, ((mkRat (283911) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [35, 112, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (292149) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [36, 111, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (150913) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 95, 115], ⟨areaIndex (3, 4, 7), true, ((mkRat (337401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 33, 113, 98, 106, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (2579) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 6, 7, true⟩, [62, 103, 15, 98, 16, 117, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (62687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 118, 100, 8, 9, 119], ⟨areaIndex (3, 5, 7), true, ((mkRat (761) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, false⟩, [54, 122, 109, 8, 4, 5], ⟨areaIndex (0, 2, 5), true, ((mkRat (6059) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [59, 121, 27, 114, 26, 108, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (7463) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [61, 45, 124, 42, 7, 8, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (334439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [120, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (6299) 20000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [45, 0, 17, 21, 116, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (97969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [127, 17, 45], ⟨areaIndex (0, 5, 8), true, ((mkRat (283969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 33, 127, 123, 126, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (32567) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [129, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (79067) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [45, 0, 17, 21, 128, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (3919) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [131, 17, 45], ⟨areaIndex (0, 5, 8), true, ((mkRat (11359) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 33, 131, 123, 130, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (130489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [133, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (316489) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [45, 0, 17, 21, 132, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (12247) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [135, 17, 45], ⟨areaIndex (0, 5, 8), true, ((mkRat (35497) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 33, 135, 123, 134, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (65263) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [137, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (158263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 33, 135, 123, 138, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (32633) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [139, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (79133) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 33, 135, 123, 140, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (130533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [141, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (316533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 33, 135, 123, 142, 32, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (65267) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [143, 8, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (158267) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 5 (0, 2, 7) true, [((mkRat (-347) 500), []), (1, [1, 9])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 23 (1, 2, 7) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 44 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 101 (0, 2, 6) true, [((mkRat (276929) 500000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 62 (0, 2, 9) true, [((mkRat (572087) 1000000), []), (-1, [1, 13])]⟩,
    ⟨.endpoint 41 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 42 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 125 (0, 3, 6) true, [((mkRat (-334439) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 144 (0, 3, 9) true, [((mkRat (-158267) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 136 (0, 5, 8) true, [((mkRat (-35497) 125000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 43 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 10]), (-1, [6, 11]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [((mkRat (-365211) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [5]), (1, [11])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 22 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 17 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 46 (6, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩],
    [⟨0, 2, true, ((mkRat (52981) 500000))⟩,
    ⟨1, 1, true, ((mkRat (401737) 500000))⟩,
    ⟨1, 9, true, ((mkRat (79073) 100000))⟩,
    ⟨2, 2, false, ((mkRat (238341) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (52981) 500000))⟩,
    ⟨4, 8, true, ((mkRat (392663) 500000))⟩,
    ⟨5, 3, false, ((mkRat (171483) 500000))⟩,
    ⟨5, 9, false, ((mkRat (431759) 500000))⟩,
    ⟨5, 10, true, ((mkRat (550363) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (874153) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (68933) 100000))⟩,
    ⟨8, 13, false, ((mkRat (712017) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (842437) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (297731) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (129481) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (365987) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (369211) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (355237) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (20357) 40000))⟩,
    ⟨16, 0, true, ((mkRat (401737) 500000))⟩,
    ⟨16, 1, false, ((mkRat (874153) 1000000))⟩,
    ⟨17, 10, false, ((mkRat (781941) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (188961) 200000))⟩,
    ⟨18, 12, true, ((mkRat (517073) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (73281) 125000))⟩,
    ⟨20, 6, false, ((mkRat (137063) 250000))⟩,
    ⟨21, 5, false, ((mkRat (278131) 1000000))⟩,
    ⟨22, 3, false, ((mkRat (16877) 50000))⟩,
    ⟨22, 9, false, ((mkRat (431211) 500000))⟩,
    ⟨0, 2, true, ((mkRat (26597) 250000))⟩,
    ⟨1, 1, true, ((mkRat (80471) 100000))⟩,
    ⟨1, 9, true, ((mkRat (793911) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (107231) 500000))⟩,
    ⟨3, 3, true, ((mkRat (26597) 250000))⟩,
    ⟨4, 8, true, ((mkRat (159923) 200000))⟩,
    ⟨5, 3, false, ((mkRat (8267) 25000))⟩,
    ⟨5, 9, false, ((mkRat (13474) 15625))⟩,
    ⟨5, 10, true, ((mkRat (557649) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (217757) 250000))⟩,
    ⟨23, 7, true, ((mkRat (371633) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (688271) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (177731) 250000))⟩,
    ⟨9, 12, false, ((mkRat (838653) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (75583) 250000))⟩,
    ⟨11, 5, true, ((mkRat (16349) 125000))⟩,
    ⟨13, 13, true, ((mkRat (46443) 125000))⟩,
    ⟨14, 4, true, ((mkRat (22307) 62500))⟩,
    ⟨16, 0, true, ((mkRat (80471) 100000))⟩,
    ⟨16, 1, false, ((mkRat (217757) 250000))⟩,
    ⟨17, 10, false, ((mkRat (768549) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (95477) 100000))⟩,
    ⟨24, 13, true, ((mkRat (37309) 100000))⟩,
    ⟨18, 12, true, ((mkRat (16231) 31250))⟩,
    ⟨19, 4, false, ((mkRat (577221) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (545317) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (17111) 62500))⟩,
    ⟨22, 3, false, ((mkRat (39661) 125000))⟩,
    ⟨22, 9, false, ((mkRat (859551) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (10677) 100000))⟩,
    ⟨1, 1, true, ((mkRat (403699) 500000))⟩,
    ⟨1, 9, true, ((mkRat (796759) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (207039) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (10677) 100000))⟩,
    ⟨4, 8, true, ((mkRat (803061) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (62193) 200000))⟩,
    ⟨5, 9, false, ((mkRat (85947) 100000))⟩,
    ⟨5, 10, true, ((mkRat (282177) 500000))⟩,
    ⟨6, 0, false, ((mkRat (54173) 62500))⟩,
    ⟨23, 7, true, ((mkRat (376393) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (685979) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (708557) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (834251) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (304133) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (131107) 1000000))⟩,
    ⟨25, 6, true, ((mkRat (152709) 500000))⟩,
    ⟨14, 4, true, ((mkRat (178983) 500000))⟩,
    ⟨26, 13, false, ((mkRat (702867) 1000000))⟩,
    ⟨16, 0, true, ((mkRat (403699) 500000))⟩,
    ⟨16, 1, false, ((mkRat (54173) 62500))⟩,
    ⟨17, 10, false, ((mkRat (380307) 500000))⟩,
    ⟨17, 11, true, ((mkRat (479683) 500000))⟩,
    ⟨24, 13, true, ((mkRat (377079) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (522403) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (573963) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (543077) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (16973) 62500))⟩,
    ⟨22, 3, false, ((mkRat (30303) 100000))⟩,
    ⟨22, 9, false, ((mkRat (171553) 200000))⟩],
    [((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (30303) 100000)), ((mkRat (178983) 500000), (mkRat (573963) 1000000)), ((mkRat (131107) 1000000), (mkRat (16973) 62500)), ((mkRat (152709) 500000), (mkRat (543077) 1000000)), ((mkRat (376393) 1000000), (mkRat (685979) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (171553) 200000)), ((mkRat (282177) 500000), (mkRat (380307) 500000)), ((mkRat (479683) 500000), 1), ((mkRat (522403) 1000000), (mkRat (834251) 1000000)), ((mkRat (377079) 1000000), (mkRat (702867) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-263954880997) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-204356507211) 1000000000000)),
    .box (0, 4, 5) false ((mkRat (-1722954681) 6250000000)),
    .box (0, 4, 6) false ((mkRat (-9754578363) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-30941321299) 100000000000)),
    .box (0, 5, 8) true ((mkRat (-34215496701) 250000000000)),
    .box (0, 8, 9) false ((mkRat (52241881) 1562500000)),
    .box (1, 2, 9) true ((mkRat (-886107761) 31250000000)),
    .box (1, 3, 5) false ((mkRat (-33423862809) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-424197783273) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-89199295227) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-29870898093) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-22932266839) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-2298741219) 20000000000)),
    .box (1, 7, 9) false ((mkRat (-36608711351) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-69190513539) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-337241057) 7812500000)),
    .box (2, 5, 6) false ((mkRat (9691680937) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-184813646749) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-78973314609) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-2125582841) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-51906261179) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-8685750041) 100000000000)),
    .box (2, 7, 9) true ((mkRat (6520474431) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-23334651197) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-1138452549) 3906250000)),
    .box (3, 5, 9) false ((mkRat (-36454605027) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-135107214581) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-309173887539) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (8971542157) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-27058210581) 250000000000)),
    .box (5, 6, 7) false ((mkRat (15463607373) 250000000000)),
    .box (6, 8, 9) false ((mkRat (10489078207) 125000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (37161540367) 62500000000)),
    .capacity ⟨(0, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (249986120061) 500000000000)),
    .capacity ⟨(2, 3, 8), [], 9, ((2, 8, 9), true)⟩ true ((mkRat (60730396679) 250000000000)),
    .mesh (0, 3, 8, 9, 5, 6) false,
    .capacity ⟨(2, 4, 8), [9], 6, ((2, 4, 6), true)⟩ false ((mkRat (163461) 250000)),
    .mesh (0, 2, 8, 9, 5, 6) false],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (162972882601) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (403699) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (324194922639) 500000000000))),
    (.floor (0, 1, 8) false, ((mkRat (113914572723) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (403699) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (52927764793) 500000000000))),
    (.cost (0, 2, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (93726097183) 100000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (10862649441) 20000000000))),
    (.floor (0, 4, 8) false, ((mkRat (65331) 250000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (3126813589) 15625000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (20367126533) 100000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (9671115313) 50000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (34788078373) 250000000000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (20602371111) 31250000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (11215923747) 62500000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (54173) 62500))),
    (.cap (0, 2, 5) true .box, ((mkRat (919478329) 3906250000))),
    (.cap (0, 2, 7) true .box, ((mkRat (9293540669) 12500000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (54173) 62500))),
    (.cap (0, 3, 4) true .box, ((mkRat (9886001671) 10000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (77202217703) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46987196171) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (91493004157) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (32909124609) 50000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (102901766569) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (429749497903) 500000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (195264868177) 250000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (90688683199) 125000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (32567538567) 250000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (100347086173) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (84414830123) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (60730396679) 250000000000))),
    (.cap (2, 4, 5) true .box, ((mkRat (217446001017) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (163461) 250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (13416225277) 20000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (14600826903) 25000000000)))], #[⟨.relation (.fan (0, 2, 8) 5), [53, 7, 17], ⟨areaIndex (2, 5, 8), false, ((mkRat (481913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [53, 37, 20], ⟨areaIndex (0, 2, 6), false, ((mkRat (30923) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [53, 38, 22], ⟨areaIndex (0, 2, 9), false, ((mkRat (30923) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [5, 17, 9, 11, 56], ⟨areaIndex (0, 2, 5), true, ((mkRat (109057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 8, 9⟩), [73, 56, 5, 22, 9], ⟨areaIndex (0, 3, 9), false, ((mkRat (21337) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [8, 18, 74, 21, 73], ⟨areaIndex (0, 5, 7), true, ((mkRat (37737) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [8, 20, 9, 19, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (57029) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [10, 17, 11, 16, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (76031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [35, 0, 59, 51, 50], ⟨areaIndex (1, 2, 5), true, ((mkRat (19611) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [37, 0, 25, 9, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (165427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 1, 27, 14, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (133433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [34, 10, 39, 5, 65], ⟨areaIndex (0, 3, 9), true, ((mkRat (3547) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [36, 78, 41, 6, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (118847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 6⟩), [37, 4, 26, 20, 53], ⟨areaIndex (1, 6, 8), true, ((mkRat (55283) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [38, 4, 26, 22, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (136139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [42, 4, 28, 77, 64], ⟨areaIndex (0, 4, 8), true, ((mkRat (171641) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [33, 77, 40, 9, 56], ⟨areaIndex (2, 7, 8), true, ((mkRat (123669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [33, 22, 38, 13, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (26619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [87, 28, 42, 26, 64], ⟨areaIndex (2, 4, 8), true, ((mkRat (3789) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [42, 85, 28, 47, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (84633) 500000))⟩⟩,
    ⟨.relation (.six 0 2 3 4 8 9), [90, 5, 88, 6, 39, 9, 70], ⟨areaIndex (0, 2, 9), true, ((mkRat (342003) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 9), [23, 21, 34, 3, 81, 8, 55], ⟨areaIndex (1, 2, 9), true, ((mkRat (222161) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [29, 21, 39, 8, 34, 15, 55], ⟨areaIndex (2, 4, 9), true, ((mkRat (21541) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [33, 21, 38, 12, 34, 77, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (34971) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [35, 19, 41, 8, 36, 76, 57], ⟨areaIndex (2, 5, 6), true, ((mkRat (57123) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 8 9), [89, 21, 38, 15, 93, 77, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (90713) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [24, 20, 36, 4, 25, 86, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (115657) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [29, 20, 36, 13, 31, 86, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (145889) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [43, 0, 20, 79, 17, 25, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (24503) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [19, 92, 46, 0, 21, 25, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (104637) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 8 9), [73, 62, 38, 1, 22, 23, 9], ⟨areaIndex (1, 3, 9), false, ((mkRat (138541) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [10, 85, 39, 4, 82, 28, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (446529) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 9), [29, 85, 39, 26, 34, 28, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (5421) 31250))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [10, 38, 39, 9, 102, 33, 68], ⟨areaIndex (0, 3, 9), true, ((mkRat (345403) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 7 8), [12, 38, 40, 91, 77, 34, 56], ⟨areaIndex (2, 7, 9), true, ((mkRat (16343) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 9), [8, 39, 105, 10, 21, 29, 73], ⟨areaIndex (3, 4, 7), true, ((mkRat (5181) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [9, 39, 38, 10, 22, 29, 70], ⟨areaIndex (0, 2, 9), true, ((mkRat (372699) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [9, 39, 38, 10, 22, 29, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (439941) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [19, 108, 77, 98, 20, 106, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (15307) 125000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [109, 39, 47, 98, 46, 108, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (19639) 200000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 6), [36, 104, 83, 34, 80, 39, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (49031) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [24, 94, 28, 34, 26, 39, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (171629) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 4 6 8), [97, 94, 84, 39, 28, 111, 101], ⟨areaIndex (4, 6, 8), true, ((mkRat (165523) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 5 8), [74, 113, 17, 36, 9, 41, 71], ⟨areaIndex (0, 4, 6), true, ((mkRat (125061) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 2 4), [0, 41, 24, 99, 2, 95, 50], ⟨areaIndex (1, 5, 6), true, ((mkRat (60819) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 7), [5, 46, 32, 100, 8, 111, 55], ⟨areaIndex (2, 6, 9), true, ((mkRat (111959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 8)), [26, 53, 0], ⟨areaIndex (0, 1, 8), true, ((mkRat (479123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [95, 74, 99], ⟨areaIndex (0, 2, 6), true, ((mkRat (172909) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [108, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (218729) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 10, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (99367) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [99, 20, 43], ⟨areaIndex (0, 5, 8), true, ((mkRat (61703) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [19, 20, 109], ⟨areaIndex (0, 7, 8), true, ((mkRat (38557) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 100, 110], ⟨areaIndex (0, 8, 9), true, ((mkRat (36979) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 25, 97], ⟨areaIndex (1, 2, 4), true, ((mkRat (301657) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [124, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (609673) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 95, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (150123) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [103, 38, 96], ⟨areaIndex (2, 4, 8), true, ((mkRat (223949) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [38, 116, 110], ⟨areaIndex (2, 6, 8), true, ((mkRat (151577) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (7, 0, 2, 3) [5, 9] true 2)) ⟨areaIndex (0, 3, 7), areaIndex (0, 2, 7), areaIndex (2, 3, 7), (mkRat (897) 1000)⟩, [12, 52], ⟨areaIndex (2, 3, 7), true, ((mkRat (59387) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (0, 7, 3, 2) [5, 9] false 2)) ⟨areaIndex (0, 2, 7), areaIndex (0, 3, 7), areaIndex (0, 2, 3), (mkRat (897) 1000)⟩, [8, 55], ⟨areaIndex (0, 2, 3), true, ((mkRat (48347) 500000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [49], ⟨areaIndex (0, 3, 8), true, ((mkRat (842523) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [53], ⟨areaIndex (2, 3, 8), true, ((mkRat (15521) 100000))⟩⟩,
    ⟨.relation (.quad (0, 2, 7, 8) [5, 6, 9] true), [53], ⟨areaIndex (2, 7, 8), true, ((mkRat (15521) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 8, false⟩, [50, 126, 78, 74, 9, 127], ⟨areaIndex (2, 5, 8), true, ((mkRat (341439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [50, 126, 78, 74, 10, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (39253) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [50, 126, 78, 74, 131, 132, 108], ⟨areaIndex (3, 5, 8), true, ((mkRat (214559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [50, 36, 114, 118, 104, 34, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (120081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [50, 36, 114, 118, 122, 133, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (134069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 5, 0, 4, true⟩, [53, 134, 121, 74, 6, 119], ⟨areaIndex (0, 4, 5), true, ((mkRat (42803) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 5, 1, 4, true⟩, [53, 134, 121, 74, 2, 124, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (41817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 5, 4, 8, false⟩, [53, 134, 121, 74, 58, 125], ⟨areaIndex (4, 5, 8), false, ((mkRat (69763) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 8, true⟩, [53, 128, 20, 118, 117, 26], ⟨areaIndex (1, 6, 8), true, ((mkRat (242037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 2, true⟩, [53, 38, 123, 107, 53], ⟨areaIndex (0, 2, 9), false, ((mkRat (29871) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [53, 38, 123, 107, 130, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (485173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [53, 38, 123, 107, 2, 124, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (32843) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 8, true⟩, [53, 38, 123, 107, 117, 26], ⟨areaIndex (1, 8, 9), true, ((mkRat (288273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [53, 38, 123, 107, 12, 129, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (166281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [53, 38, 123, 107, 131, 132], ⟨areaIndex (3, 8, 9), true, ((mkRat (35843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [54, 135, 139, 11, 48, 62, 28], ⟨areaIndex (1, 5, 8), false, ((mkRat (155553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [55, 147, 21, 104, 119, 108, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (26123) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 2, false⟩, [56, 136, 121, 11, 130, 9], ⟨areaIndex (0, 2, 5), true, ((mkRat (11319) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [56, 136, 121, 11, 10, 119], ⟨areaIndex (0, 4, 5), true, ((mkRat (21937) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 9, true⟩, [56, 136, 121, 11, 143, 34, 38], ⟨areaIndex (2, 5, 9), false, ((mkRat (116999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [56, 136, 121, 11, 54, 108], ⟨areaIndex (3, 4, 5), false, ((mkRat (522673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 8, true⟩, [56, 136, 121, 11, 56], ⟨areaIndex (3, 5, 8), false, ((mkRat (538229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 5, true⟩, [62, 148, 146, 112, 140, 154, 141], ⟨areaIndex (4, 5, 9), false, ((mkRat (200341) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 2, 3, false⟩, [149, 43, 142, 115, 23, 30, 132], ⟨areaIndex (2, 3, 6), true, ((mkRat (121171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [70, 150, 148, 39, 130, 6, 9], ⟨areaIndex (0, 2, 9), true, ((mkRat (386817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [70, 150, 148, 39, 23, 124, 26], ⟨areaIndex (1, 2, 9), true, ((mkRat (303687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [70, 150, 148, 39, 30, 126, 134], ⟨areaIndex (2, 5, 9), true, ((mkRat (45859) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [70, 150, 148, 39, 157, 36, 128], ⟨areaIndex (2, 6, 9), true, ((mkRat (4267) 31250))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 2), [148], ⟨areaIndex (0, 3, 8), true, ((mkRat (436897) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 2, 8, 9, 5, 6) false 1), [151], ⟨areaIndex (0, 2, 8), true, ((mkRat (210903) 250000))⟩⟩,
    ⟨.relation (.mesh (0, 2, 8, 9, 5, 6) false 1), [53], ⟨areaIndex (0, 2, 5), false, ((mkRat (68173) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [53, 151, 121], ⟨areaIndex (2, 5, 8), false, ((mkRat (445063) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [53, 38, 158], ⟨areaIndex (0, 8, 9), false, ((mkRat (386951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [160, 151, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (194813) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [19, 20, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (320069) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [103, 38, 150], ⟨areaIndex (2, 4, 8), true, ((mkRat (7429) 15625))⟩⟩,
    ⟨.relation (.fan (2, 5, 8) 9), [38, 160, 45], ⟨areaIndex (2, 5, 8), true, ((mkRat (92359) 250000))⟩⟩,
    ⟨.relation (.fan (2, 6, 8) 9), [38, 161, 110], ⟨areaIndex (2, 6, 8), true, ((mkRat (327739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [164, 56, 130, 121, 163], ⟨areaIndex (0, 3, 5), false, ((mkRat (58261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 8⟩), [6, 168, 8, 119, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (648407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 7, 8, 9⟩), [52, 166, 163, 21, 167], ⟨areaIndex (0, 7, 8), false, ((mkRat (537017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [12, 121, 172, 174, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (161251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [126, 0, 59, 164, 50], ⟨areaIndex (1, 2, 5), true, ((mkRat (32213) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [171, 0, 25, 163, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (373987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 8, 9⟩), [38, 0, 159, 163, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (101407) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 5, 8⟩), [30, 163, 66, 164, 165], ⟨areaIndex (0, 2, 3), true, ((mkRat (5093) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [129, 163, 133, 179, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (78017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 8⟩), [180, 176, 30, 26, 165], ⟨areaIndex (1, 2, 3), true, ((mkRat (40297) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 8⟩), [180, 126, 30, 169, 165], ⟨areaIndex (2, 3, 4), true, ((mkRat (204613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [30, 152, 126, 11, 164], ⟨areaIndex (3, 4, 5), true, ((mkRat (444201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 6⟩), [30, 99, 95, 11, 164], ⟨areaIndex (3, 5, 6), true, ((mkRat (161491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [30, 121, 170, 11, 164], ⟨areaIndex (3, 5, 8), true, ((mkRat (231211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [30, 121, 170, 11, 155], ⟨areaIndex (0, 2, 5), true, ((mkRat (58571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [180, 123, 38, 162, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (2297) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 2 8 9), [26, 21, 38, 3, 159, 168, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (74663) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 9), [182, 21, 39, 8, 34, 173, 55], ⟨areaIndex (2, 4, 9), true, ((mkRat (93179) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [126, 19, 41, 8, 36, 175, 57], ⟨areaIndex (2, 5, 6), true, ((mkRat (29363) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 8 9), [169, 21, 38, 173, 189, 168, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (220807) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [124, 20, 36, 117, 25, 119, 53], ⟨areaIndex (1, 4, 6), true, ((mkRat (130711) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [182, 20, 36, 162, 157, 119, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (88431) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [182, 123, 39, 163, 34, 119, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (191191) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [36, 123, 161, 119, 194, 20, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (7573) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [43, 0, 20, 176, 121, 25, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (33383) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [19, 159, 46, 0, 21, 25, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (56729) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [10, 38, 39, 163, 120, 180, 125], ⟨areaIndex (0, 3, 9), true, ((mkRat (398811) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [163, 39, 38, 10, 123, 182, 143], ⟨areaIndex (3, 4, 8), true, ((mkRat (94637) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [20, 39, 123, 193, 197, 199, 54], ⟨areaIndex (6, 8, 9), true, ((mkRat (115979) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [124, 187, 28, 34, 26, 39, 125], ⟨areaIndex (1, 3, 9), true, ((mkRat (96393) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 8), [1, 191, 162, 145, 117, 39, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (126231) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 8), [179, 191, 180, 202, 163, 39, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (191257) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 2 4), [0, 41, 124, 196, 2, 190, 50], ⟨areaIndex (1, 5, 6), true, ((mkRat (129019) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 8), [179, 200, 180, 197, 163, 137, 56], ⟨areaIndex (2, 6, 9), true, ((mkRat (69603) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 9)), [201, 144, 1], ⟨areaIndex (0, 1, 9), true, ((mkRat (515011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 8)), [125, 50, 163], ⟨areaIndex (0, 4, 8), false, ((mkRat (632829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [199, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (235351) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [196, 20, 43], ⟨areaIndex (0, 5, 8), true, ((mkRat (79883) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 197, 200], ⟨areaIndex (0, 8, 9), true, ((mkRat (322437) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 25, 192], ⟨areaIndex (1, 2, 4), true, ((mkRat (316711) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [211, 61, 63], ⟨areaIndex (2, 4, 8), false, ((mkRat (594619) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [38, 159, 188], ⟨areaIndex (1, 2, 8), true, ((mkRat (695339) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 190, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (75863) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [203, 38, 191], ⟨areaIndex (2, 4, 8), true, ((mkRat (63133) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [38, 205, 200], ⟨areaIndex (2, 6, 8), true, ((mkRat (69637) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [41, 195, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (9599) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 2, 3, 9, 4) true)) ⟨areaIndex (2, 4, 5), areaIndex (4, 5, 9), areaIndex (2, 5, 9), (mkRat (1023) 1000)⟩, [153, 156], ⟨areaIndex (2, 4, 5), false, ((mkRat (384659) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 9, 3, 2, 5) false)) ⟨areaIndex (4, 5, 9), areaIndex (2, 4, 5), areaIndex (2, 4, 9), (mkRat (1023) 1000)⟩, [217, 218], ⟨areaIndex (2, 4, 9), true, ((mkRat (191669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 4, 8, false⟩, [50, 214, 152, 186, 207, 212], ⟨areaIndex (4, 5, 8), false, ((mkRat (531831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 5, 0, 4, true⟩, [53, 170, 209, 186, 6, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (361259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 5, 2, 4, true⟩, [53, 170, 209, 186, 50, 215], ⟨areaIndex (2, 4, 5), false, ((mkRat (90459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 0, 2, true⟩, [53, 216, 20, 177, 53], ⟨areaIndex (0, 2, 6), false, ((mkRat (425583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 8, true⟩, [53, 216, 20, 177, 117, 213], ⟨areaIndex (1, 6, 8), true, ((mkRat (4173) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 2, true⟩, [53, 38, 210, 178, 53], ⟨areaIndex (0, 2, 9), false, ((mkRat (451331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [53, 38, 210, 178, 179, 56], ⟨areaIndex (0, 3, 9), false, ((mkRat (451439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 2, true⟩, [53, 38, 210, 178, 0, 61], ⟨areaIndex (1, 2, 9), false, ((mkRat (168379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 3, true⟩, [53, 38, 210, 178, 1, 181, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (43239) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [53, 38, 210, 178, 2, 211, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (8811) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 8, true⟩, [53, 38, 210, 178, 117, 213], ⟨areaIndex (1, 8, 9), true, ((mkRat (310073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 4, false⟩, [53, 38, 210, 178, 6, 212], ⟨areaIndex (2, 4, 9), false, ((mkRat (13937) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [53, 38, 210, 178, 162, 180], ⟨areaIndex (3, 8, 9), true, ((mkRat (75899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 5, true⟩, [53, 38, 210, 178, 221, 222, 220], ⟨areaIndex (4, 5, 9), false, ((mkRat (372769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [54, 183, 221, 11, 48, 62, 28], ⟨areaIndex (1, 5, 8), false, ((mkRat (618751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [56, 185, 209, 11, 1, 117], ⟨areaIndex (0, 1, 5), true, ((mkRat (321947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 2, false⟩, [56, 185, 209, 11, 179, 163], ⟨areaIndex (0, 2, 5), true, ((mkRat (2953) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [56, 185, 209, 11, 54, 199], ⟨areaIndex (3, 4, 5), false, ((mkRat (253897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [56, 232, 210, 198, 208, 199], ⟨areaIndex (4, 8, 9), true, ((mkRat (59597) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 2, false⟩, [61, 216, 224, 25, 0, 163], ⟨areaIndex (0, 2, 6), true, ((mkRat (391051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 2, false⟩, [62, 232, 230, 201, 0, 179, 163], ⟨areaIndex (0, 2, 9), true, ((mkRat (103511) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, false⟩, [62, 232, 230, 201, 1, 162], ⟨areaIndex (0, 3, 9), true, ((mkRat (2507) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 2, 3, false⟩, [234, 43, 224, 204, 181, 30, 180], ⟨areaIndex (2, 3, 6), true, ((mkRat (122449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 4, 9, true⟩, [222, 41, 190, 36, 219, 217], ⟨areaIndex (4, 6, 9), true, ((mkRat (32053) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [237, 41, 184, 193, 1, 2, 235], ⟨areaIndex (0, 1, 6), true, ((mkRat (303579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [70, 238, 232, 39, 30, 214, 170], ⟨areaIndex (2, 5, 9), true, ((mkRat (95859) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [70, 238, 232, 39, 242, 36, 216], ⟨areaIndex (2, 6, 9), true, ((mkRat (29131) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 2, 5, true⟩, [233, 44, 243, 41, 214, 245], ⟨areaIndex (2, 5, 6), true, ((mkRat (123537) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 2), [232], ⟨areaIndex (0, 3, 8), true, ((mkRat (44111) 50000))⟩⟩,
    ⟨.relation (.mesh (0, 2, 8, 9, 5, 6) false 1), [236], ⟨areaIndex (0, 2, 8), true, ((mkRat (424271) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [53, 236, 209], ⟨areaIndex (2, 5, 8), false, ((mkRat (107279) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [53, 239, 20], ⟨areaIndex (2, 6, 8), false, ((mkRat (382717) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [232, 201, 230], ⟨areaIndex (1, 3, 8), true, ((mkRat (654657) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [36, 247, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (309537) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 6, 8) 9), [38, 246, 200], ⟨areaIndex (2, 6, 8), true, ((mkRat (177317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [181, 28, 211, 252, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (144723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [36, 0, 25, 6, 223], ⟨areaIndex (1, 2, 4), true, ((mkRat (318889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 5, 9⟩), [245, 0, 227, 164, 225], ⟨areaIndex (1, 2, 5), true, ((mkRat (175179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [254, 0, 25, 249, 223], ⟨areaIndex (1, 2, 8), true, ((mkRat (728641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [254, 0, 25, 249, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (397021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 9⟩), [246, 0, 25, 240, 223], ⟨areaIndex (1, 2, 9), true, ((mkRat (313587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 5, 8⟩), [30, 249, 66, 164, 250], ⟨areaIndex (0, 2, 3), true, ((mkRat (53357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [129, 249, 133, 261, 52], ⟨areaIndex (2, 3, 8), true, ((mkRat (31567) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [219, 249, 38, 6, 225], ⟨areaIndex (2, 4, 8), true, ((mkRat (131681) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [38, 259, 246, 249, 225], ⟨areaIndex (2, 6, 8), true, ((mkRat (355653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [38, 259, 246, 249, 251], ⟨areaIndex (0, 2, 9), true, ((mkRat (83883) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 8⟩), [262, 257, 30, 258, 250], ⟨areaIndex (1, 2, 3), true, ((mkRat (222347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 5, 6, 9⟩), [245, 25, 246, 257, 227], ⟨areaIndex (2, 5, 6), true, ((mkRat (64357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 8⟩), [262, 253, 30, 263, 250], ⟨areaIndex (2, 3, 4), true, ((mkRat (114003) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 6, 8⟩), [262, 267, 30, 264, 250], ⟨areaIndex (2, 3, 6), true, ((mkRat (124421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 1, 255, 241, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (38679) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 8, 9⟩), [232, 1, 270, 248, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (404099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [268, 229, 39, 256, 231], ⟨areaIndex (1, 3, 4), true, ((mkRat (39147) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [262, 210, 38, 248, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (38343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [38, 206, 260, 210, 225], ⟨areaIndex (1, 8, 9), true, ((mkRat (41269) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [39, 206, 229, 271, 228], ⟨areaIndex (0, 4, 9), true, ((mkRat (13773) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [34, 275, 39, 265, 231], ⟨areaIndex (0, 3, 9), true, ((mkRat (404683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 4⟩), [34, 229, 39, 260, 228], ⟨areaIndex (2, 4, 9), true, ((mkRat (105349) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 4⟩), [34, 229, 39, 260, 231], ⟨areaIndex (1, 3, 9), true, ((mkRat (51069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [39, 274, 273, 229, 228], ⟨areaIndex (4, 8, 9), true, ((mkRat (267033) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 9), [256, 276, 277, 1, 229, 261, 54], ⟨areaIndex (1, 2, 9), true, ((mkRat (321637) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 8 9), [258, 197, 38, 244, 280, 20, 223], ⟨areaIndex (1, 8, 9), true, ((mkRat (82719) 250000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 8 9), [279, 266, 273, 256, 39, 258, 227], ⟨areaIndex (3, 4, 8), true, ((mkRat (522767) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 8 9), [225, 62, 38, 1, 210, 266, 249], ⟨areaIndex (1, 3, 9), false, ((mkRat (13307) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 2 8 9), [249, 278, 38, 1, 210, 266, 225], ⟨areaIndex (1, 3, 8), true, ((mkRat (354637) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 8 9), [208, 278, 279, 1, 210, 272, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (568889) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [39, 259, 285, 269, 276, 36, 54], ⟨areaIndex (2, 6, 9), true, ((mkRat (18377) 125000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [282, 25, 28, 269, 284, 36, 251], ⟨areaIndex (1, 3, 4), true, ((mkRat (329619) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 4 8 9), [28, 286, 279, 25, 281, 36, 251], ⟨areaIndex (1, 4, 9), true, ((mkRat (22627) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 3 4), [54, 61, 287, 249, 2, 262, 1], ⟨areaIndex (2, 4, 8), false, ((mkRat (118351) 200000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 3 9), [1, 38, 278, 249, 206, 262, 226], ⟨areaIndex (1, 2, 8), true, ((mkRat (182589) 250000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 9), [283, 289, 39, 290, 288, 262, 38], ⟨areaIndex (1, 3, 4), false, ((mkRat (317183) 1000000))⟩⟩]⟩, .interval 287 291⟩

def bittt_node_rpmpmmpppmpmmStage0Input : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]

def bittt_node_rpmpmmpppmpmmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmpmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpmmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage0Facts0
theorem bittt_node_rpmpmmpppmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts0 bittt_node_rpmpmmpppmpmmStage0SignData1 = some bittt_node_rpmpmmpppmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpmmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage0Facts1
theorem bittt_node_rpmpmmpppmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts1 bittt_node_rpmpmmpppmpmmStage0SignData2 = some bittt_node_rpmpmmpppmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpmmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage0Facts2
theorem bittt_node_rpmpmmpppmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts2 bittt_node_rpmpmmpppmpmmStage0SignData3 = some bittt_node_rpmpmmpppmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmpmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpmmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage0Facts3
theorem bittt_node_rpmpmmpppmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts3 bittt_node_rpmpmmpppmpmmStage0SignData4 = some bittt_node_rpmpmmpppmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmpmmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpppmpmmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage0Facts4
theorem bittt_node_rpmpmmpppmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts4 bittt_node_rpmpmmpppmpmmStage0SignData5 = some bittt_node_rpmpmmpppmpmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts0 bittt_node_rpmpmmpppmpmmStage0.signs = some bittt_node_rpmpmmpppmpmmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmpmmStage0SignData1 ++ (bittt_node_rpmpmmpppmpmmStage0SignData2 ++ (bittt_node_rpmpmmpppmpmmStage0SignData3 ++ (bittt_node_rpmpmmpppmpmmStage0SignData4 ++ (bittt_node_rpmpmmpppmpmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts0 steps = some bittt_node_rpmpmmpppmpmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmStage0Signs4_checked (bittt_node_rpmpmmpppmpmmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Seeds_checked : bittt_node_rpmpmmpppmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmStage0Seeds0_checked, bittt_node_rpmpmmpppmpmmStage0Seeds1_checked, bittt_node_rpmpmmpppmpmmStage0Seeds2_checked, bittt_node_rpmpmmpppmpmmStage0Seeds3_checked, bittt_node_rpmpmmpppmpmmStage0Seeds4_checked, bittt_node_rpmpmmpppmpmmStage0Seeds5_checked, bittt_node_rpmpmmpppmpmmStage0Seeds6_checked]

def bittt_node_rpmpmmpppmpmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (77820649) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (843980681831) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (71346327657) 500000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (358276628567) 1000000000000))⟩,
    ⟨27, false, ((mkRat (99692126639) 125000000000))⟩,
    ⟨28, false, ((mkRat (910073) 1000000))⟩,
    ⟨34, false, ((mkRat (989559043239) 1000000000000))⟩,
    ⟨37, false, ((mkRat (50796965643) 62500000000))⟩,
    ⟨38, false, ((mkRat (477084173673) 500000000000))⟩,
    ⟨47, false, ((mkRat (478902995473) 500000000000))⟩,
    ⟨48, false, ((mkRat (3061700663) 4000000000))⟩,
    ⟨138, false, ((mkRat (405779506737) 500000000000))⟩,
    ⟨347, false, ((mkRat (695058250497) 1000000000000))⟩,
    ⟨357, false, ((mkRat (513958299907) 1000000000000))⟩,
    ⟨458, false, ((mkRat (16407501279) 25000000000))⟩,
    ⟨358, false, ((mkRat (582169) 1000000))⟩,
    ⟨36, false, ((mkRat (582169) 1000000))⟩,
    ⟨39, false, ((mkRat (582169) 1000000))⟩,
    ⟨25, true, ((mkRat (18967) 200000))⟩,
    ⟨26, false, ((mkRat (8207) 12500))⟩,
    ⟨57, true, ((mkRat (125721) 1000000))⟩,
    ⟨138, true, ((mkRat (39293) 125000))⟩,
    ⟨139, true, ((mkRat (52727) 500000))⟩,
    ⟨234, true, ((mkRat (1871) 12500))⟩,
    ⟨379, true, ((mkRat (18967) 200000))⟩,
    ⟨48, true, ((mkRat (50331) 250000))⟩,
    ⟨189, true, ((mkRat (61127) 500000))⟩,
    ⟨489, true, ((mkRat (50601) 500000))⟩,
    ⟨356, true, ((mkRat (53341) 500000))⟩,
    ⟨46, true, ((mkRat (95449) 500000))⟩,
    ⟨36, true, ((mkRat (146341) 500000))⟩,
    ⟨138, true, ((mkRat (80177) 250000))⟩,
    ⟨348, true, ((mkRat (143601) 500000))⟩,
    ⟨238, true, ((mkRat (22381) 200000))⟩,
    ⟨359, true, ((mkRat (59673) 500000))⟩,
    ⟨189, true, ((mkRat (5781) 40000))⟩,
    ⟨489, true, ((mkRat (127861) 1000000))⟩,
    ⟨26, false, ((mkRat (118037) 200000))⟩,
    ⟨49, false, ((mkRat (827573) 1000000))⟩,
    ⟨678, true, ((mkRat (56951) 500000))⟩,
    ⟨236, true, ((mkRat (10371) 100000))⟩,
    ⟨38, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨39, true, ((mkRat (152673) 500000))⟩,
    ⟨78, true, ((mkRat (149951) 500000))⟩,
    ⟨348, true, ((mkRat (313861) 1000000))⟩,
    ⟨358, true, ((mkRat (152673) 500000))⟩,
    ⟨139, true, ((mkRat (109253) 1000000))⟩,
    ⟨379, true, ((mkRat (97403) 1000000))⟩,
    ⟨468, true, ((mkRat (93) 800))⟩,
    ⟨356, true, ((mkRat (108119) 1000000))⟩,
    ⟨46, true, ((mkRat (194679) 1000000))⟩,
    ⟨138, true, ((mkRat (173389) 500000))⟩,
    ⟨345, true, ((mkRat (294119) 1000000))⟩,
    ⟨359, true, ((mkRat (6323) 50000))⟩,
    ⟨189, true, ((mkRat (74099) 500000))⟩,
    ⟨345, false, ((mkRat (573171) 1000000))⟩,
    ⟨49, false, ((mkRat (102673) 125000))⟩,
    ⟨678, true, ((mkRat (58213) 500000))⟩,
    ⟨367, false, ((mkRat (552897) 1000000))⟩,
    ⟨489, true, ((mkRat (26849) 200000))⟩,
    ⟨36, true, ((mkRat (302919) 1000000))⟩,
    ⟨39, true, ((mkRat (15623) 50000))⟩,
    ⟨78, true, ((mkRat (151213) 500000))⟩,
    ⟨348, true, ((mkRat (64049) 200000))⟩,
    ⟨358, true, ((mkRat (15623) 50000))⟩,
    ⟨139, true, ((mkRat (110279) 1000000))⟩,
    ⟨379, true, ((mkRat (6131) 62500))⟩,
    ⟨356, true, ((mkRat (2163) 20000))⟩,
    ⟨138, true, ((mkRat (351477) 1000000))⟩,
    ⟨345, true, ((mkRat (5883) 20000))⟩,
    ⟨359, true, ((mkRat (63791) 500000))⟩,
    ⟨189, true, ((mkRat (74461) 500000))⟩,
    ⟨345, false, ((mkRat (143137) 250000))⟩,
    ⟨49, false, ((mkRat (819713) 1000000))⟩,
    ⟨678, true, ((mkRat (2919) 25000))⟩,
    ⟨367, false, ((mkRat (552743) 1000000))⟩,
    ⟨489, true, ((mkRat (423) 3125))⟩,
    ⟨39, true, ((mkRat (156791) 500000))⟩,
    ⟨78, true, ((mkRat (7569) 25000))⟩,
    ⟨348, true, ((mkRat (4017) 12500))⟩,
    ⟨358, true, ((mkRat (156791) 500000))⟩,
    ⟨139, true, ((mkRat (2761) 25000))⟩,
    ⟨379, true, ((mkRat (49103) 500000))⟩,
    ⟨356, true, ((mkRat (108153) 1000000))⟩,
    ⟨138, true, ((mkRat (176181) 500000))⟩,
    ⟨359, true, ((mkRat (63879) 500000))⟩,
    ⟨189, true, ((mkRat (149053) 1000000))⟩,
    ⟨345, false, ((mkRat (14311) 25000))⟩,
    ⟨49, false, ((mkRat (16389) 20000))⟩,
    ⟨678, true, ((mkRat (23361) 200000))⟩,
    ⟨367, false, ((mkRat (138179) 250000))⟩,
    ⟨489, true, ((mkRat (67777) 500000))⟩,
    ⟨39, true, ((mkRat (156879) 500000))⟩,
    ⟨78, true, ((mkRat (60561) 200000))⟩,
    ⟨348, true, ((mkRat (160777) 500000))⟩,
    ⟨358, true, ((mkRat (156879) 500000))⟩,
    ⟨139, true, ((mkRat (55233) 500000))⟩,
    ⟨379, true, ((mkRat (98223) 1000000))⟩,
    ⟨138, true, ((mkRat (352519) 1000000))⟩,
    ⟨359, true, ((mkRat (63893) 500000))⟩,
    ⟨189, true, ((mkRat (5963) 40000))⟩,
    ⟨345, false, ((mkRat (572421) 1000000))⟩,
    ⟨49, false, ((mkRat (51213) 62500))⟩,
    ⟨678, true, ((mkRat (29203) 250000))⟩,
    ⟨367, false, ((mkRat (552711) 1000000))⟩,
    ⟨489, true, ((mkRat (33897) 250000))⟩,
    ⟨39, true, ((mkRat (156893) 500000))⟩,
    ⟨78, true, ((mkRat (75703) 250000))⟩,
    ⟨348, true, ((mkRat (80397) 250000))⟩,
    ⟨358, true, ((mkRat (156893) 500000))⟩,
    ⟨27, true, ((mkRat (133571) 250000))⟩,
    ⟨139, true, ((mkRat (11047) 100000))⟩,
    ⟨379, true, ((mkRat (3929) 40000))⟩,
    ⟨138, true, ((mkRat (70509) 200000))⟩,
    ⟨359, true, ((mkRat (12779) 100000))⟩,
    ⟨189, true, ((mkRat (149079) 1000000))⟩,
    ⟨345, false, ((mkRat (286209) 500000))⟩,
    ⟨49, false, ((mkRat (409701) 500000))⟩,
    ⟨678, true, ((mkRat (116813) 1000000))⟩,
    ⟨367, false, ((mkRat (55271) 100000))⟩,
    ⟨489, true, ((mkRat (67797) 500000))⟩,
    ⟨39, true, ((mkRat (31379) 100000))⟩,
    ⟨78, true, ((mkRat (302813) 1000000))⟩,
    ⟨138, true, ((mkRat (352549) 1000000))⟩,
    ⟨348, true, ((mkRat (160797) 500000))⟩,
    ⟨379, true, ((mkRat (49113) 500000))⟩,
    ⟨48, true, ((mkRat (21771) 100000))⟩,
    ⟨179, true, ((mkRat (4189) 31250))⟩,
    ⟨479, true, ((mkRat (136017) 1000000))⟩,
    ⟨367, true, ((mkRat (142113) 500000))⟩,
    ⟨359, true, ((mkRat (127791) 1000000))⟩,
    ⟨489, true, ((mkRat (27119) 200000))⟩,
    ⟨39, true, ((mkRat (313791) 1000000))⟩,
    ⟨348, true, ((mkRat (64319) 200000))⟩]
theorem bittt_node_rpmpmmpppmpmmStage0Records_eq : bittt_node_rpmpmmpppmpmmStage0Records = bittt_node_rpmpmmpppmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpmmStage0Area0_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area1_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area2_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area3_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area4_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area5_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area6_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area7_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area8_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area9_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Area_checked :
    bittt_node_rpmpmmpppmpmmStage0.area.check .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12)] bittt_node_rpmpmmpppmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmStage0Area0_checked, bittt_node_rpmpmmpppmpmmStage0Area1_checked, bittt_node_rpmpmmpppmpmmStage0Area2_checked, bittt_node_rpmpmmpppmpmmStage0Area3_checked, bittt_node_rpmpmmpppmpmmStage0Area4_checked, bittt_node_rpmpmmpppmpmmStage0Area5_checked, bittt_node_rpmpmmpppmpmmStage0Area6_checked, bittt_node_rpmpmmpppmpmmStage0Area7_checked, bittt_node_rpmpmmpppmpmmStage0Area8_checked, bittt_node_rpmpmmpppmpmmStage0Area9_checked]

theorem bittt_node_rpmpmmpppmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Factors_checked : bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmStage0Factors0_checked, bittt_node_rpmpmmpppmpmmStage0Factors1_checked, bittt_node_rpmpmmpppmpmmStage0Factors2_checked, bittt_node_rpmpmmpppmpmmStage0Factors3_checked]

def bittt_node_rpmpmmpppmpmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (4578) 15625)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (321309) 500000), 1), ((mkRat (94699) 125000), (mkRat (109543) 125000)), ((mkRat (57547) 125000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0CutData1 = some bittt_node_rpmpmmpppmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (4578) 15625)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (632861) 1000000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (321309) 500000), 1), ((mkRat (94699) 125000), (mkRat (109543) 125000)), ((mkRat (485831) 1000000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (5457) 6250)), ((mkRat (362101) 1000000), (mkRat (398721) 500000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox1 bittt_node_rpmpmmpppmpmmStage0CutData2 = some bittt_node_rpmpmmpppmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (4578) 15625)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (252609) 1000000), (mkRat (632861) 1000000)), ((mkRat (32873) 100000), (mkRat (767593) 1000000)), ((mkRat (321309) 500000), 1), ((mkRat (94699) 125000), (mkRat (109543) 125000)), ((mkRat (485831) 1000000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (42711) 50000)), ((mkRat (362101) 1000000), (mkRat (398721) 500000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox2 bittt_node_rpmpmmpppmpmmStage0CutData3 = some bittt_node_rpmpmmpppmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (4578) 15625)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (340863) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (252609) 1000000), (mkRat (632861) 1000000)), ((mkRat (32873) 100000), (mkRat (767593) 1000000)), ((mkRat (321309) 500000), 1), ((mkRat (94699) 125000), (mkRat (109543) 125000)), ((mkRat (485831) 1000000), (mkRat (835061) 1000000)), ((mkRat (3477) 4000), 1), ((mkRat (487513) 1000000), (mkRat (42711) 50000)), ((mkRat (181057) 500000), (mkRat (30403) 40000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox3 bittt_node_rpmpmmpppmpmmStage0CutData4 = some bittt_node_rpmpmmpppmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (4578) 15625)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (340863) 1000000), (mkRat (621279) 1000000)), ((mkRat (15917) 125000), (mkRat (19329) 62500)), ((mkRat (252609) 1000000), (mkRat (632861) 1000000)), ((mkRat (32873) 100000), (mkRat (767593) 1000000)), ((mkRat (7029) 10000), 1), ((mkRat (94699) 125000), (mkRat (54569) 62500)), ((mkRat (485831) 1000000), (mkRat (835061) 1000000)), ((mkRat (448839) 500000), 1), ((mkRat (487513) 1000000), (mkRat (42711) 50000)), ((mkRat (181057) 500000), (mkRat (30403) 40000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox4 bittt_node_rpmpmmpppmpmmStage0CutData5 = some bittt_node_rpmpmmpppmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (252291) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (340863) 1000000), (mkRat (621279) 1000000)), ((mkRat (15917) 125000), (mkRat (19329) 62500)), ((mkRat (252609) 1000000), (mkRat (632861) 1000000)), ((mkRat (32873) 100000), (mkRat (767593) 1000000)), ((mkRat (709911) 1000000), 1), ((mkRat (766539) 1000000), (mkRat (54569) 62500)), ((mkRat (250267) 500000), (mkRat (835061) 1000000)), ((mkRat (448839) 500000), 1), ((mkRat (487513) 1000000), (mkRat (42711) 50000)), ((mkRat (181057) 500000), (mkRat (30403) 40000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox5 bittt_node_rpmpmmpppmpmmStage0CutData6 = some bittt_node_rpmpmmpppmpmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (252291) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (340863) 1000000), (mkRat (621279) 1000000)), ((mkRat (127829) 1000000), (mkRat (19329) 62500)), ((mkRat (68079) 250000), (mkRat (315659) 500000)), ((mkRat (41343) 125000), (mkRat (767593) 1000000)), ((mkRat (709911) 1000000), 1), ((mkRat (766539) 1000000), (mkRat (54569) 62500)), ((mkRat (250267) 500000), (mkRat (835061) 1000000)), ((mkRat (448839) 500000), 1), ((mkRat (487513) 1000000), (mkRat (425697) 500000)), ((mkRat (181057) 500000), (mkRat (30403) 40000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox6 bittt_node_rpmpmmpppmpmmStage0CutData7 = some bittt_node_rpmpmmpppmpmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (252291) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (171491) 500000), (mkRat (621279) 1000000)), ((mkRat (127829) 1000000), (mkRat (19329) 62500)), ((mkRat (68079) 250000), (mkRat (315659) 500000)), ((mkRat (41343) 125000), (mkRat (148289) 200000)), ((mkRat (709911) 1000000), 1), ((mkRat (766539) 1000000), (mkRat (54569) 62500)), ((mkRat (250267) 500000), (mkRat (835061) 1000000)), ((mkRat (448839) 500000), 1), ((mkRat (246049) 500000), (mkRat (425697) 500000)), ((mkRat (72721) 200000), (mkRat (11662) 15625))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox7 bittt_node_rpmpmmpppmpmmStage0CutData8 = some bittt_node_rpmpmmpppmpmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (102181) 1000000), (mkRat (252291) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (171491) 500000), (mkRat (599147) 1000000)), ((mkRat (127829) 1000000), (mkRat (19329) 62500)), ((mkRat (68079) 250000), (mkRat (618927) 1000000)), ((mkRat (41343) 125000), (mkRat (148289) 200000)), ((mkRat (709911) 1000000), 1), ((mkRat (766539) 1000000), (mkRat (54569) 62500)), ((mkRat (250267) 500000), (mkRat (800257) 1000000)), ((mkRat (462191) 500000), 1), ((mkRat (246049) 500000), (mkRat (425697) 500000)), ((mkRat (72721) 200000), (mkRat (11662) 15625))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox8 bittt_node_rpmpmmpppmpmmStage0CutData9 = some bittt_node_rpmpmmpppmpmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (171491) 500000), (mkRat (599147) 1000000)), ((mkRat (127829) 1000000), (mkRat (147229) 500000)), ((mkRat (68079) 250000), (mkRat (618927) 1000000)), ((mkRat (41343) 125000), (mkRat (148289) 200000)), ((mkRat (709911) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (866777) 1000000)), ((mkRat (250267) 500000), (mkRat (800257) 1000000)), ((mkRat (462191) 500000), 1), ((mkRat (246049) 500000), (mkRat (425697) 500000)), ((mkRat (72721) 200000), (mkRat (11662) 15625))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox9 bittt_node_rpmpmmpppmpmmStage0CutData10 = some bittt_node_rpmpmmpppmpmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (26201) 250000), (mkRat (396311) 1000000)), ((mkRat (171491) 500000), (mkRat (599147) 1000000)), ((mkRat (127829) 1000000), (mkRat (147229) 500000)), ((mkRat (68079) 250000), (mkRat (618927) 1000000)), ((mkRat (41343) 125000), (mkRat (148289) 200000)), ((mkRat (709911) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (34651) 40000)), ((mkRat (12659) 25000), (mkRat (800257) 1000000)), ((mkRat (462191) 500000), 1), ((mkRat (246049) 500000), (mkRat (845347) 1000000)), ((mkRat (72721) 200000), (mkRat (11662) 15625))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox10 bittt_node_rpmpmmpppmpmmStage0CutData11 = some bittt_node_rpmpmmpppmpmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (347) 500), (mkRat (88737) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (26201) 250000), (mkRat (396311) 1000000)), ((mkRat (171491) 500000), (mkRat (599147) 1000000)), ((mkRat (25789) 200000), (mkRat (147229) 500000)), ((mkRat (141021) 500000), (mkRat (618927) 1000000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (709911) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (34651) 40000)), ((mkRat (12659) 25000), (mkRat (800257) 1000000)), ((mkRat (462191) 500000), 1), ((mkRat (246049) 500000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (11662) 15625))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox11 bittt_node_rpmpmmpppmpmmStage0CutData12 = some bittt_node_rpmpmmpppmpmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (26201) 250000), (mkRat (197271) 500000)), ((mkRat (86073) 250000), (mkRat (599147) 1000000)), ((mkRat (25789) 200000), (mkRat (147229) 500000)), ((mkRat (141021) 500000), (mkRat (618927) 1000000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (709911) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (34651) 40000)), ((mkRat (12659) 25000), (mkRat (800257) 1000000)), ((mkRat (462191) 500000), 1), ((mkRat (99427) 200000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (147603) 200000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox12 bittt_node_rpmpmmpppmpmmStage0CutData13 = some bittt_node_rpmpmmpppmpmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmpmmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (26201) 250000), (mkRat (197271) 500000)), ((mkRat (86073) 250000), (mkRat (593491) 1000000)), ((mkRat (25789) 200000), (mkRat (9087) 31250)), ((mkRat (141021) 500000), (mkRat (121927) 200000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (709911) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (34651) 40000)), ((mkRat (12659) 25000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (99427) 200000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (147603) 200000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox13 bittt_node_rpmpmmpppmpmmStage0CutData14 = some bittt_node_rpmpmmpppmpmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmpmmStage0.coordinate.updates.drop 70).take 3
def bittt_node_rpmpmmpppmpmmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (26201) 250000), (mkRat (385811) 1000000)), ((mkRat (86073) 250000), (mkRat (593491) 1000000)), ((mkRat (25789) 200000), (mkRat (9087) 31250)), ((mkRat (141021) 500000), (mkRat (121927) 200000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (712213) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (863749) 1000000)), ((mkRat (12659) 25000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (99427) 200000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (147603) 200000))]
theorem bittt_node_rpmpmmpppmpmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0CutBox14 bittt_node_rpmpmmpppmpmmStage0CutData15 = some bittt_node_rpmpmmpppmpmmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0.coordinate.updates = some bittt_node_rpmpmmpppmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmpmmStage0CutData1 ++ (bittt_node_rpmpmmpppmpmmStage0CutData2 ++ (bittt_node_rpmpmmpppmpmmStage0CutData3 ++ (bittt_node_rpmpmmpppmpmmStage0CutData4 ++ (bittt_node_rpmpmmpppmpmmStage0CutData5 ++ (bittt_node_rpmpmmpppmpmmStage0CutData6 ++ (bittt_node_rpmpmmpppmpmmStage0CutData7 ++ (bittt_node_rpmpmmpppmpmmStage0CutData8 ++ (bittt_node_rpmpmmpppmpmmStage0CutData9 ++ (bittt_node_rpmpmmpppmpmmStage0CutData10 ++ (bittt_node_rpmpmmpppmpmmStage0CutData11 ++ (bittt_node_rpmpmmpppmpmmStage0CutData12 ++ (bittt_node_rpmpmmpppmpmmStage0CutData13 ++ (bittt_node_rpmpmmpppmpmmStage0CutData14 ++ (bittt_node_rpmpmmpppmpmmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmpmmStage0CutBox15 = bittt_node_rpmpmmpppmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0Input updates = some bittt_node_rpmpmmpppmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage0Cut14_checked (bittt_node_rpmpmmpppmpmmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpppmpmmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmpmmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmpmmStage0Input bittt_node_rpmpmmpppmpmmStage0Facts5 bittt_node_rpmpmmpppmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmpmmStage0Factors_checked bittt_node_rpmpmmpppmpmmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmpmmStage0_checked : bittt_node_rpmpmmpppmpmmStage0.check .bittt bittt_node_rpmpmmpppmpmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmpmmStage0Signs_checked bittt_node_rpmpmmpppmpmmStage0Area_checked (bittt_node_rpmpmmpppmpmmStage0Records_eq ▸ bittt_node_rpmpmmpppmpmmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmpmmStage1Input : Box := [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (26201) 250000), (mkRat (243379) 1000000)), ((mkRat (26201) 250000), (mkRat (385811) 1000000)), ((mkRat (86073) 250000), (mkRat (593491) 1000000)), ((mkRat (25789) 200000), (mkRat (9087) 31250)), ((mkRat (141021) 500000), (mkRat (121927) 200000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (712213) 1000000), 1), ((mkRat (768401) 1000000), (mkRat (863749) 1000000)), ((mkRat (12659) 25000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (99427) 200000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (147603) 200000))]

def bittt_node_rpmpmmpppmpmmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmpmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmpmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpmmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage1Facts0
theorem bittt_node_rpmpmmpppmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts0 bittt_node_rpmpmmpppmpmmStage1SignData1 = some bittt_node_rpmpmmpppmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmpmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpmmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage1Facts1
theorem bittt_node_rpmpmmpppmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts1 bittt_node_rpmpmmpppmpmmStage1SignData2 = some bittt_node_rpmpmmpppmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmpmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpmmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage1Facts2
theorem bittt_node_rpmpmmpppmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts2 bittt_node_rpmpmmpppmpmmStage1SignData3 = some bittt_node_rpmpmmpppmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmpmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpmmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage1Facts3
theorem bittt_node_rpmpmmpppmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts3 bittt_node_rpmpmmpppmpmmStage1SignData4 = some bittt_node_rpmpmmpppmpmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmpmmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpppmpmmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmpmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage1Facts4
theorem bittt_node_rpmpmmpppmpmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts4 bittt_node_rpmpmmpppmpmmStage1SignData5 = some bittt_node_rpmpmmpppmpmmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpppmpmmStage1.signs.drop 40).take 2
def bittt_node_rpmpmmpppmpmmStage1Facts6 : List SFact := bittt_node_rpmpmmpppmpmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmStage1Facts5
theorem bittt_node_rpmpmmpppmpmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts5 bittt_node_rpmpmmpppmpmmStage1SignData6 = some bittt_node_rpmpmmpppmpmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts0 bittt_node_rpmpmmpppmpmmStage1.signs = some bittt_node_rpmpmmpppmpmmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpppmpmmStage1SignData1 ++ (bittt_node_rpmpmmpppmpmmStage1SignData2 ++ (bittt_node_rpmpmmpppmpmmStage1SignData3 ++ (bittt_node_rpmpmmpppmpmmStage1SignData4 ++ (bittt_node_rpmpmmpppmpmmStage1SignData5 ++ (bittt_node_rpmpmmpppmpmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts0 steps = some bittt_node_rpmpmmpppmpmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmStage1Signs5_checked (bittt_node_rpmpmmpppmpmmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpppmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.area.seeds (56,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Seeds_checked : bittt_node_rpmpmmpppmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmStage1Seeds0_checked, bittt_node_rpmpmmpppmpmmStage1Seeds1_checked, bittt_node_rpmpmmpppmpmmStage1Seeds2_checked, bittt_node_rpmpmmpppmpmmStage1Seeds3_checked, bittt_node_rpmpmmpppmpmmStage1Seeds4_checked, bittt_node_rpmpmmpppmpmmStage1Seeds5_checked, bittt_node_rpmpmmpppmpmmStage1Seeds6_checked, bittt_node_rpmpmmpppmpmmStage1Seeds7_checked]

def bittt_node_rpmpmmpppmpmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (4392673) 12500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (906101704631) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (378969134561) 1000000000000))⟩,
    ⟨48, true, ((mkRat (120549) 1000000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (1204624883) 2500000000))⟩,
    ⟨134, true, ((mkRat (47201558491) 250000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (43469697659) 250000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (7703046289) 10000000000))⟩,
    ⟨13, false, ((mkRat (87767) 100000))⟩,
    ⟨23, false, ((mkRat (21360644693) 100000000000))⟩,
    ⟨27, false, ((mkRat (75808658483) 100000000000))⟩,
    ⟨28, false, ((mkRat (87767) 100000))⟩,
    ⟨34, false, ((mkRat (61813507599) 62500000000))⟩,
    ⟨37, false, ((mkRat (197276557187) 250000000000))⟩,
    ⟨38, false, ((mkRat (5918321541) 6250000000))⟩,
    ⟨58, false, ((mkRat (2640992049) 5000000000))⟩,
    ⟨128, false, ((mkRat (407499859) 500000000))⟩,
    ⟨138, false, ((mkRat (192478371733) 250000000000))⟩,
    ⟨157, false, ((mkRat (185983027767) 250000000000))⟩,
    ⟨348, false, ((mkRat (152756916837) 250000000000))⟩,
    ⟨458, false, ((mkRat (118909982793) 200000000000))⟩,
    ⟨29, false, ((mkRat (572087) 1000000))⟩,
    ⟨36, false, ((mkRat (143733) 250000))⟩,
    ⟨39, false, ((mkRat (143733) 250000))⟩,
    ⟨25, true, ((mkRat (2389) 25000))⟩,
    ⟨26, false, ((mkRat (615561) 1000000))⟩,
    ⟨57, true, ((mkRat (4011) 31250))⟩,
    ⟨45, true, ((mkRat (278809) 1000000))⟩,
    ⟨258, true, ((mkRat (143563) 1000000))⟩,
    ⟨348, true, ((mkRat (17481) 62500))⟩,
    ⟨379, true, ((mkRat (96547) 1000000))⟩,
    ⟨48, true, ((mkRat (113537) 500000))⟩,
    ⟨268, true, ((mkRat (147469) 1000000))⟩,
    ⟨468, true, ((mkRat (94373) 1000000))⟩,
    ⟨258, true, ((mkRat (21503) 125000))⟩,
    ⟨458, true, ((mkRat (147481) 500000))⟩,
    ⟨356, true, ((mkRat (28073) 250000))⟩,
    ⟨269, true, ((mkRat (3241) 31250))⟩,
    ⟨489, true, ((mkRat (27627) 250000))⟩,
    ⟨56, true, ((mkRat (1522) 15625))⟩,
    ⟨245, true, ((mkRat (15803) 125000))⟩,
    ⟨156, true, ((mkRat (94413) 1000000))⟩,
    ⟨479, true, ((mkRat (139611) 1000000))⟩,
    ⟨29, true, ((mkRat (7039) 25000))⟩,
    ⟨48, true, ((mkRat (119433) 500000))⟩,
    ⟨36, true, ((mkRat (3027) 10000))⟩,
    ⟨58, true, ((mkRat (17713) 62500))⟩,
    ⟨267, true, ((mkRat (18107) 62500))⟩,
    ⟨345, true, ((mkRat (74573) 250000))⟩,
    ⟨347, true, ((mkRat (164579) 500000))⟩,
    ⟨348, true, ((mkRat (74127) 250000))⟩,
    ⟨237, true, ((mkRat (4299) 40000))⟩,
    ⟨238, true, ((mkRat (36077) 250000))⟩,
    ⟨359, true, ((mkRat (121101) 1000000))⟩,
    ⟨379, true, ((mkRat (49161) 500000))⟩,
    ⟨567, true, ((mkRat (62489) 500000))⟩,
    ⟨357, true, ((mkRat (48053) 200000))⟩,
    ⟨25, true, ((mkRat (48459) 500000))⟩,
    ⟨489, true, ((mkRat (135159) 1000000))⟩,
    ⟨45, true, ((mkRat (294647) 1000000))⟩,
    ⟨26, false, ((mkRat (276929) 500000))⟩,
    ⟨468, true, ((mkRat (118247) 1000000))⟩,
    ⟨259, true, ((mkRat (55057) 500000))⟩,
    ⟨236, true, ((mkRat (28419) 250000))⟩,
    ⟨38, true, ((mkRat (411711) 500000))⟩,
    ⟨39, true, ((mkRat (307101) 1000000))⟩,
    ⟨348, true, ((mkRat (321159) 1000000))⟩,
    ⟨458, true, ((mkRat (304247) 1000000))⟩,
    ⟨57, true, ((mkRat (128573) 1000000))⟩,
    ⟨48, true, ((mkRat (4921) 20000))⟩,
    ⟨356, true, ((mkRat (57913) 500000))⟩,
    ⟨269, true, ((mkRat (106149) 1000000))⟩,
    ⟨56, true, ((mkRat (97911) 1000000))⟩,
    ⟨156, true, ((mkRat (94841) 1000000))⟩,
    ⟨479, true, ((mkRat (146079) 1000000))⟩,
    ⟨58, true, ((mkRat (283911) 1000000))⟩,
    ⟨267, true, ((mkRat (292149) 1000000))⟩,
    ⟨345, true, ((mkRat (150913) 500000))⟩,
    ⟨347, true, ((mkRat (337401) 1000000))⟩,
    ⟨359, true, ((mkRat (2579) 20000))⟩,
    ⟨567, true, ((mkRat (62687) 500000))⟩,
    ⟨357, true, ((mkRat (761) 3125))⟩,
    ⟨25, true, ((mkRat (6059) 62500))⟩,
    ⟨468, true, ((mkRat (7463) 62500))⟩,
    ⟨36, true, ((mkRat (334439) 1000000))⟩,
    ⟨39, true, ((mkRat (6299) 20000))⟩,
    ⟨56, true, ((mkRat (97969) 1000000))⟩,
    ⟨58, true, ((mkRat (283969) 1000000))⟩,
    ⟨359, true, ((mkRat (32567) 250000))⟩,
    ⟨39, true, ((mkRat (79067) 250000))⟩,
    ⟨56, true, ((mkRat (3919) 40000))⟩,
    ⟨58, true, ((mkRat (11359) 40000))⟩,
    ⟨359, true, ((mkRat (130489) 1000000))⟩,
    ⟨39, true, ((mkRat (316489) 1000000))⟩,
    ⟨56, true, ((mkRat (12247) 125000))⟩,
    ⟨58, true, ((mkRat (35497) 125000))⟩,
    ⟨359, true, ((mkRat (65263) 500000))⟩,
    ⟨39, true, ((mkRat (158263) 500000))⟩,
    ⟨359, true, ((mkRat (32633) 250000))⟩,
    ⟨39, true, ((mkRat (79133) 250000))⟩,
    ⟨359, true, ((mkRat (130533) 1000000))⟩,
    ⟨39, true, ((mkRat (316533) 1000000))⟩,
    ⟨359, true, ((mkRat (65267) 500000))⟩,
    ⟨39, true, ((mkRat (158267) 500000))⟩]
theorem bittt_node_rpmpmmpppmpmmStage1Records_eq : bittt_node_rpmpmmpppmpmmStage1Records = bittt_node_rpmpmmpppmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpmmStage1Area0_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Area1_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Area2_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Area3_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Area4_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Area5_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Area6_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records (72,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Area_checked :
    bittt_node_rpmpmmpppmpmmStage1.area.check .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 11)] bittt_node_rpmpmmpppmpmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmStage1Area0_checked, bittt_node_rpmpmmpppmpmmStage1Area1_checked, bittt_node_rpmpmmpppmpmmStage1Area2_checked, bittt_node_rpmpmmpppmpmmStage1Area3_checked, bittt_node_rpmpmmpppmpmmStage1Area4_checked, bittt_node_rpmpmmpppmpmmStage1Area5_checked, bittt_node_rpmpmmpppmpmmStage1Area6_checked]

theorem bittt_node_rpmpmmpppmpmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmpmmStage1.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Factors_checked : bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmStage1Factors0_checked, bittt_node_rpmpmmpppmpmmStage1Factors1_checked, bittt_node_rpmpmmpppmpmmStage1Factors2_checked, bittt_node_rpmpmmpppmpmmStage1Factors3_checked]

def bittt_node_rpmpmmpppmpmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (87767) 100000)), ((mkRat (401737) 500000), (mkRat (87767) 100000)), ((mkRat (52981) 500000), (mkRat (238341) 1000000)), ((mkRat (52981) 500000), (mkRat (385811) 1000000)), ((mkRat (86073) 250000), (mkRat (593491) 1000000)), ((mkRat (25789) 200000), (mkRat (9087) 31250)), ((mkRat (141021) 500000), (mkRat (121927) 200000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (712213) 1000000), 1), ((mkRat (79073) 100000), (mkRat (863749) 1000000)), ((mkRat (12659) 25000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (99427) 200000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (147603) 200000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1CutData1 = some bittt_node_rpmpmmpppmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (874153) 1000000)), ((mkRat (401737) 500000), (mkRat (87767) 100000)), ((mkRat (52981) 500000), (mkRat (238341) 1000000)), ((mkRat (52981) 500000), (mkRat (171483) 500000)), ((mkRat (86073) 250000), (mkRat (593491) 1000000)), ((mkRat (25789) 200000), (mkRat (9087) 31250)), ((mkRat (141021) 500000), (mkRat (121927) 200000)), ((mkRat (166239) 500000), (mkRat (732803) 1000000)), ((mkRat (392663) 500000), 1), ((mkRat (79073) 100000), (mkRat (431759) 500000)), ((mkRat (550363) 1000000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (99427) 200000), (mkRat (845347) 1000000)), ((mkRat (91341) 250000), (mkRat (147603) 200000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox1 bittt_node_rpmpmmpppmpmmStage1CutData2 = some bittt_node_rpmpmmpppmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (874153) 1000000)), ((mkRat (401737) 500000), (mkRat (87767) 100000)), ((mkRat (52981) 500000), (mkRat (238341) 1000000)), ((mkRat (52981) 500000), (mkRat (171483) 500000)), ((mkRat (86073) 250000), (mkRat (593491) 1000000)), ((mkRat (129481) 1000000), (mkRat (9087) 31250)), ((mkRat (297731) 1000000), (mkRat (121927) 200000)), ((mkRat (166239) 500000), (mkRat (68933) 100000)), ((mkRat (392663) 500000), 1), ((mkRat (79073) 100000), (mkRat (431759) 500000)), ((mkRat (550363) 1000000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (99427) 200000), (mkRat (842437) 1000000)), ((mkRat (91341) 250000), (mkRat (712017) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox2 bittt_node_rpmpmmpppmpmmStage1CutData3 = some bittt_node_rpmpmmpppmpmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox4 : Box := [((mkRat (401737) 500000), (mkRat (874153) 1000000)), ((mkRat (401737) 500000), (mkRat (87767) 100000)), ((mkRat (52981) 500000), (mkRat (238341) 1000000)), ((mkRat (52981) 500000), (mkRat (171483) 500000)), ((mkRat (355237) 1000000), (mkRat (593491) 1000000)), ((mkRat (129481) 1000000), (mkRat (9087) 31250)), ((mkRat (297731) 1000000), (mkRat (121927) 200000)), ((mkRat (365987) 1000000), (mkRat (68933) 100000)), ((mkRat (392663) 500000), 1), ((mkRat (79073) 100000), (mkRat (431759) 500000)), ((mkRat (550363) 1000000), (mkRat (787367) 1000000)), ((mkRat (116451) 125000), 1), ((mkRat (20357) 40000), (mkRat (842437) 1000000)), ((mkRat (369211) 1000000), (mkRat (712017) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox3 bittt_node_rpmpmmpppmpmmStage1CutData4 = some bittt_node_rpmpmmpppmpmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox5 : Box := [((mkRat (401737) 500000), (mkRat (874153) 1000000)), ((mkRat (401737) 500000), (mkRat (874153) 1000000)), ((mkRat (52981) 500000), (mkRat (238341) 1000000)), ((mkRat (52981) 500000), (mkRat (171483) 500000)), ((mkRat (355237) 1000000), (mkRat (73281) 125000)), ((mkRat (129481) 1000000), (mkRat (9087) 31250)), ((mkRat (297731) 1000000), (mkRat (121927) 200000)), ((mkRat (365987) 1000000), (mkRat (68933) 100000)), ((mkRat (392663) 500000), 1), ((mkRat (79073) 100000), (mkRat (431759) 500000)), ((mkRat (550363) 1000000), (mkRat (781941) 1000000)), ((mkRat (188961) 200000), 1), ((mkRat (517073) 1000000), (mkRat (842437) 1000000)), ((mkRat (369211) 1000000), (mkRat (712017) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox4 bittt_node_rpmpmmpppmpmmStage1CutData5 = some bittt_node_rpmpmmpppmpmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox6 : Box := [((mkRat (401737) 500000), (mkRat (874153) 1000000)), ((mkRat (401737) 500000), (mkRat (874153) 1000000)), ((mkRat (26597) 250000), (mkRat (238341) 1000000)), ((mkRat (52981) 500000), (mkRat (16877) 50000)), ((mkRat (355237) 1000000), (mkRat (73281) 125000)), ((mkRat (129481) 1000000), (mkRat (278131) 1000000)), ((mkRat (297731) 1000000), (mkRat (137063) 250000)), ((mkRat (365987) 1000000), (mkRat (68933) 100000)), ((mkRat (392663) 500000), 1), ((mkRat (79073) 100000), (mkRat (431211) 500000)), ((mkRat (550363) 1000000), (mkRat (781941) 1000000)), ((mkRat (188961) 200000), 1), ((mkRat (517073) 1000000), (mkRat (842437) 1000000)), ((mkRat (369211) 1000000), (mkRat (712017) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox5 bittt_node_rpmpmmpppmpmmStage1CutData6 = some bittt_node_rpmpmmpppmpmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox7 : Box := [((mkRat (401737) 500000), (mkRat (874153) 1000000)), ((mkRat (80471) 100000), (mkRat (874153) 1000000)), ((mkRat (26597) 250000), (mkRat (107231) 500000)), ((mkRat (26597) 250000), (mkRat (16877) 50000)), ((mkRat (355237) 1000000), (mkRat (73281) 125000)), ((mkRat (129481) 1000000), (mkRat (278131) 1000000)), ((mkRat (297731) 1000000), (mkRat (137063) 250000)), ((mkRat (365987) 1000000), (mkRat (68933) 100000)), ((mkRat (159923) 200000), 1), ((mkRat (793911) 1000000), (mkRat (431211) 500000)), ((mkRat (550363) 1000000), (mkRat (781941) 1000000)), ((mkRat (188961) 200000), 1), ((mkRat (517073) 1000000), (mkRat (842437) 1000000)), ((mkRat (369211) 1000000), (mkRat (712017) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox6 bittt_node_rpmpmmpppmpmmStage1CutData7 = some bittt_node_rpmpmmpppmpmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox8 : Box := [((mkRat (401737) 500000), (mkRat (217757) 250000)), ((mkRat (80471) 100000), (mkRat (874153) 1000000)), ((mkRat (26597) 250000), (mkRat (107231) 500000)), ((mkRat (26597) 250000), (mkRat (8267) 25000)), ((mkRat (355237) 1000000), (mkRat (73281) 125000)), ((mkRat (129481) 1000000), (mkRat (278131) 1000000)), ((mkRat (297731) 1000000), (mkRat (137063) 250000)), ((mkRat (371633) 1000000), (mkRat (68933) 100000)), ((mkRat (159923) 200000), 1), ((mkRat (793911) 1000000), (mkRat (13474) 15625)), ((mkRat (557649) 1000000), (mkRat (781941) 1000000)), ((mkRat (188961) 200000), 1), ((mkRat (517073) 1000000), (mkRat (842437) 1000000)), ((mkRat (369211) 1000000), (mkRat (712017) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox7 bittt_node_rpmpmmpppmpmmStage1CutData8 = some bittt_node_rpmpmmpppmpmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox9 : Box := [((mkRat (401737) 500000), (mkRat (217757) 250000)), ((mkRat (80471) 100000), (mkRat (874153) 1000000)), ((mkRat (26597) 250000), (mkRat (107231) 500000)), ((mkRat (26597) 250000), (mkRat (8267) 25000)), ((mkRat (355237) 1000000), (mkRat (73281) 125000)), ((mkRat (16349) 125000), (mkRat (278131) 1000000)), ((mkRat (75583) 250000), (mkRat (137063) 250000)), ((mkRat (371633) 1000000), (mkRat (688271) 1000000)), ((mkRat (159923) 200000), 1), ((mkRat (793911) 1000000), (mkRat (13474) 15625)), ((mkRat (557649) 1000000), (mkRat (781941) 1000000)), ((mkRat (188961) 200000), 1), ((mkRat (517073) 1000000), (mkRat (838653) 1000000)), ((mkRat (369211) 1000000), (mkRat (177731) 250000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox8 bittt_node_rpmpmmpppmpmmStage1CutData9 = some bittt_node_rpmpmmpppmpmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox10 : Box := [((mkRat (80471) 100000), (mkRat (217757) 250000)), ((mkRat (80471) 100000), (mkRat (217757) 250000)), ((mkRat (26597) 250000), (mkRat (107231) 500000)), ((mkRat (26597) 250000), (mkRat (8267) 25000)), ((mkRat (22307) 62500), (mkRat (73281) 125000)), ((mkRat (16349) 125000), (mkRat (278131) 1000000)), ((mkRat (75583) 250000), (mkRat (137063) 250000)), ((mkRat (371633) 1000000), (mkRat (688271) 1000000)), ((mkRat (159923) 200000), 1), ((mkRat (793911) 1000000), (mkRat (13474) 15625)), ((mkRat (557649) 1000000), (mkRat (768549) 1000000)), ((mkRat (188961) 200000), 1), ((mkRat (517073) 1000000), (mkRat (838653) 1000000)), ((mkRat (46443) 125000), (mkRat (177731) 250000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox9 bittt_node_rpmpmmpppmpmmStage1CutData10 = some bittt_node_rpmpmmpppmpmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox11 : Box := [((mkRat (80471) 100000), (mkRat (217757) 250000)), ((mkRat (80471) 100000), (mkRat (217757) 250000)), ((mkRat (26597) 250000), (mkRat (107231) 500000)), ((mkRat (26597) 250000), (mkRat (8267) 25000)), ((mkRat (22307) 62500), (mkRat (577221) 1000000)), ((mkRat (16349) 125000), (mkRat (278131) 1000000)), ((mkRat (75583) 250000), (mkRat (545317) 1000000)), ((mkRat (371633) 1000000), (mkRat (688271) 1000000)), ((mkRat (159923) 200000), 1), ((mkRat (793911) 1000000), (mkRat (13474) 15625)), ((mkRat (557649) 1000000), (mkRat (768549) 1000000)), ((mkRat (95477) 100000), 1), ((mkRat (16231) 31250), (mkRat (838653) 1000000)), ((mkRat (37309) 100000), (mkRat (177731) 250000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox10 bittt_node_rpmpmmpppmpmmStage1CutData11 = some bittt_node_rpmpmmpppmpmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox12 : Box := [((mkRat (80471) 100000), (mkRat (217757) 250000)), ((mkRat (403699) 500000), (mkRat (217757) 250000)), ((mkRat (10677) 100000), (mkRat (107231) 500000)), ((mkRat (26597) 250000), (mkRat (39661) 125000)), ((mkRat (22307) 62500), (mkRat (577221) 1000000)), ((mkRat (16349) 125000), (mkRat (17111) 62500)), ((mkRat (75583) 250000), (mkRat (545317) 1000000)), ((mkRat (371633) 1000000), (mkRat (688271) 1000000)), ((mkRat (159923) 200000), 1), ((mkRat (793911) 1000000), (mkRat (859551) 1000000)), ((mkRat (557649) 1000000), (mkRat (768549) 1000000)), ((mkRat (95477) 100000), 1), ((mkRat (16231) 31250), (mkRat (838653) 1000000)), ((mkRat (37309) 100000), (mkRat (177731) 250000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox11 bittt_node_rpmpmmpppmpmmStage1CutData12 = some bittt_node_rpmpmmpppmpmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData13 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox13 : Box := [((mkRat (80471) 100000), (mkRat (217757) 250000)), ((mkRat (403699) 500000), (mkRat (217757) 250000)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (62193) 200000)), ((mkRat (22307) 62500), (mkRat (577221) 1000000)), ((mkRat (16349) 125000), (mkRat (17111) 62500)), ((mkRat (75583) 250000), (mkRat (545317) 1000000)), ((mkRat (371633) 1000000), (mkRat (688271) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (859551) 1000000)), ((mkRat (557649) 1000000), (mkRat (768549) 1000000)), ((mkRat (95477) 100000), 1), ((mkRat (16231) 31250), (mkRat (838653) 1000000)), ((mkRat (37309) 100000), (mkRat (177731) 250000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox12 bittt_node_rpmpmmpppmpmmStage1CutData13 = some bittt_node_rpmpmmpppmpmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData14 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox14 : Box := [((mkRat (80471) 100000), (mkRat (54173) 62500)), ((mkRat (403699) 500000), (mkRat (217757) 250000)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (62193) 200000)), ((mkRat (22307) 62500), (mkRat (577221) 1000000)), ((mkRat (16349) 125000), (mkRat (17111) 62500)), ((mkRat (75583) 250000), (mkRat (545317) 1000000)), ((mkRat (376393) 1000000), (mkRat (685979) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (85947) 100000)), ((mkRat (282177) 500000), (mkRat (768549) 1000000)), ((mkRat (95477) 100000), 1), ((mkRat (16231) 31250), (mkRat (838653) 1000000)), ((mkRat (37309) 100000), (mkRat (177731) 250000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox13 bittt_node_rpmpmmpppmpmmStage1CutData14 = some bittt_node_rpmpmmpppmpmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData15 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox15 : Box := [((mkRat (80471) 100000), (mkRat (54173) 62500)), ((mkRat (403699) 500000), (mkRat (217757) 250000)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (62193) 200000)), ((mkRat (22307) 62500), (mkRat (577221) 1000000)), ((mkRat (131107) 1000000), (mkRat (17111) 62500)), ((mkRat (152709) 500000), (mkRat (545317) 1000000)), ((mkRat (376393) 1000000), (mkRat (685979) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (85947) 100000)), ((mkRat (282177) 500000), (mkRat (768549) 1000000)), ((mkRat (95477) 100000), 1), ((mkRat (16231) 31250), (mkRat (834251) 1000000)), ((mkRat (37309) 100000), (mkRat (708557) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox14 bittt_node_rpmpmmpppmpmmStage1CutData15 = some bittt_node_rpmpmmpppmpmmStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData16 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox16 : Box := [((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (62193) 200000)), ((mkRat (178983) 500000), (mkRat (577221) 1000000)), ((mkRat (131107) 1000000), (mkRat (17111) 62500)), ((mkRat (152709) 500000), (mkRat (545317) 1000000)), ((mkRat (376393) 1000000), (mkRat (685979) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (85947) 100000)), ((mkRat (282177) 500000), (mkRat (380307) 500000)), ((mkRat (95477) 100000), 1), ((mkRat (16231) 31250), (mkRat (834251) 1000000)), ((mkRat (37309) 100000), (mkRat (702867) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox15 bittt_node_rpmpmmpppmpmmStage1CutData16 = some bittt_node_rpmpmmpppmpmmStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData17 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpppmpmmStage1CutBox17 : Box := [((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (62193) 200000)), ((mkRat (178983) 500000), (mkRat (573963) 1000000)), ((mkRat (131107) 1000000), (mkRat (17111) 62500)), ((mkRat (152709) 500000), (mkRat (543077) 1000000)), ((mkRat (376393) 1000000), (mkRat (685979) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (85947) 100000)), ((mkRat (282177) 500000), (mkRat (380307) 500000)), ((mkRat (479683) 500000), 1), ((mkRat (522403) 1000000), (mkRat (834251) 1000000)), ((mkRat (377079) 1000000), (mkRat (702867) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox16 bittt_node_rpmpmmpppmpmmStage1CutData17 = some bittt_node_rpmpmmpppmpmmStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmStage1CutData18 : List Cut := (bittt_node_rpmpmmpppmpmmStage1.coordinate.updates.drop 85).take 3
def bittt_node_rpmpmmpppmpmmStage1CutBox18 : Box := [((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (30303) 100000)), ((mkRat (178983) 500000), (mkRat (573963) 1000000)), ((mkRat (131107) 1000000), (mkRat (16973) 62500)), ((mkRat (152709) 500000), (mkRat (543077) 1000000)), ((mkRat (376393) 1000000), (mkRat (685979) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (171553) 200000)), ((mkRat (282177) 500000), (mkRat (380307) 500000)), ((mkRat (479683) 500000), 1), ((mkRat (522403) 1000000), (mkRat (834251) 1000000)), ((mkRat (377079) 1000000), (mkRat (702867) 1000000))]
theorem bittt_node_rpmpmmpppmpmmStage1Cut18_checked : fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1CutBox17 bittt_node_rpmpmmpppmpmmStage1CutData18 = some bittt_node_rpmpmmpppmpmmStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1.coordinate.updates = some bittt_node_rpmpmmpppmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmpmmStage1CutData1 ++ (bittt_node_rpmpmmpppmpmmStage1CutData2 ++ (bittt_node_rpmpmmpppmpmmStage1CutData3 ++ (bittt_node_rpmpmmpppmpmmStage1CutData4 ++ (bittt_node_rpmpmmpppmpmmStage1CutData5 ++ (bittt_node_rpmpmmpppmpmmStage1CutData6 ++ (bittt_node_rpmpmmpppmpmmStage1CutData7 ++ (bittt_node_rpmpmmpppmpmmStage1CutData8 ++ (bittt_node_rpmpmmpppmpmmStage1CutData9 ++ (bittt_node_rpmpmmpppmpmmStage1CutData10 ++ (bittt_node_rpmpmmpppmpmmStage1CutData11 ++ (bittt_node_rpmpmmpppmpmmStage1CutData12 ++ (bittt_node_rpmpmmpppmpmmStage1CutData13 ++ (bittt_node_rpmpmmpppmpmmStage1CutData14 ++ (bittt_node_rpmpmmpppmpmmStage1CutData15 ++ (bittt_node_rpmpmmpppmpmmStage1CutData16 ++ (bittt_node_rpmpmmpppmpmmStage1CutData17 ++ (bittt_node_rpmpmmpppmpmmStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmpmmStage1CutBox18 = bittt_node_rpmpmmpppmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1Input updates = some bittt_node_rpmpmmpppmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmmStage1Cut17_checked (bittt_node_rpmpmmpppmpmmStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rpmpmmpppmpmmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmpmmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmpmmStage1Input bittt_node_rpmpmmpppmpmmStage1Facts6 bittt_node_rpmpmmpppmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmpmmStage1Factors_checked bittt_node_rpmpmmpppmpmmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmpmmStage1_checked : bittt_node_rpmpmmpppmpmmStage1.check .bittt bittt_node_rpmpmmpppmpmmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmpmmStage1Signs_checked bittt_node_rpmpmmpppmpmmStage1Area_checked (bittt_node_rpmpmmpppmpmmStage1Records_eq ▸ bittt_node_rpmpmmpppmpmmStage1Coordinate_checked)

def bittt_node_rpmpmmpppmpmmEndInput : Box := [((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (403699) 500000), (mkRat (54173) 62500)), ((mkRat (10677) 100000), (mkRat (207039) 1000000)), ((mkRat (10677) 100000), (mkRat (30303) 100000)), ((mkRat (178983) 500000), (mkRat (573963) 1000000)), ((mkRat (131107) 1000000), (mkRat (16973) 62500)), ((mkRat (152709) 500000), (mkRat (543077) 1000000)), ((mkRat (376393) 1000000), (mkRat (685979) 1000000)), ((mkRat (803061) 1000000), 1), ((mkRat (796759) 1000000), (mkRat (171553) 200000)), ((mkRat (282177) 500000), (mkRat (380307) 500000)), ((mkRat (479683) 500000), 1), ((mkRat (522403) 1000000), (mkRat (834251) 1000000)), ((mkRat (377079) 1000000), (mkRat (702867) 1000000))]

def bittt_node_rpmpmmpppmpmmEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmpmmEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmpmmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpmmEndFacts1 : List SFact := bittt_node_rpmpmmpppmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmEndFacts0
theorem bittt_node_rpmpmmpppmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts0 bittt_node_rpmpmmpppmpmmEndSignData1 = some bittt_node_rpmpmmpppmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmpmmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpmmEndFacts2 : List SFact := bittt_node_rpmpmmpppmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmEndFacts1
theorem bittt_node_rpmpmmpppmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts1 bittt_node_rpmpmmpppmpmmEndSignData2 = some bittt_node_rpmpmmpppmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmpmmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpmmEndFacts3 : List SFact := bittt_node_rpmpmmpppmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmEndFacts2
theorem bittt_node_rpmpmmpppmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts2 bittt_node_rpmpmmpppmpmmEndSignData3 = some bittt_node_rpmpmmpppmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmpmmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpmmEndFacts4 : List SFact := bittt_node_rpmpmmpppmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmEndFacts3
theorem bittt_node_rpmpmmpppmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts3 bittt_node_rpmpmmpppmpmmEndSignData4 = some bittt_node_rpmpmmpppmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmpmmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmpmmEndFacts5 : List SFact := bittt_node_rpmpmmpppmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmEndFacts4
theorem bittt_node_rpmpmmpppmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts4 bittt_node_rpmpmmpppmpmmEndSignData5 = some bittt_node_rpmpmmpppmpmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmmEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmpmmEnd.signs.drop 40).take 5
def bittt_node_rpmpmmpppmpmmEndFacts6 : List SFact := bittt_node_rpmpmmpppmpmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmmEndFacts5
theorem bittt_node_rpmpmmpppmpmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts5 bittt_node_rpmpmmpppmpmmEndSignData6 = some bittt_node_rpmpmmpppmpmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts0 bittt_node_rpmpmmpppmpmmEnd.signs = some bittt_node_rpmpmmpppmpmmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmpmmEndSignData1 ++ (bittt_node_rpmpmmpppmpmmEndSignData2 ++ (bittt_node_rpmpmmpppmpmmEndSignData3 ++ (bittt_node_rpmpmmpppmpmmEndSignData4 ++ (bittt_node_rpmpmmpppmpmmEndSignData5 ++ (bittt_node_rpmpmmpppmpmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts0 steps = some bittt_node_rpmpmmpppmpmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpmmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmpmmEndSigns5_checked (bittt_node_rpmpmmpppmpmmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmpmmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpppmpmmEnd.area.seeds (64,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndSeeds_checked : bittt_node_rpmpmmpppmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmEndSeeds0_checked, bittt_node_rpmpmmpppmpmmEndSeeds1_checked, bittt_node_rpmpmmpppmpmmEndSeeds2_checked, bittt_node_rpmpmmpppmpmmEndSeeds3_checked, bittt_node_rpmpmmpppmpmmEndSeeds4_checked, bittt_node_rpmpmmpppmpmmEndSeeds5_checked, bittt_node_rpmpmmpppmpmmEndSeeds6_checked, bittt_node_rpmpmmpppmpmmEndSeeds7_checked, bittt_node_rpmpmmpppmpmmEndSeeds8_checked]

def bittt_node_rpmpmmpppmpmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (162972882601) 250000000000))⟩,
    ⟨13, true, ((mkRat (403699) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (324194922639) 500000000000))⟩,
    ⟨18, true, ((mkRat (113914572723) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (403699) 500000))⟩,
    ⟨25, true, ((mkRat (52927764793) 500000000000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (823) 1000))⟩,
    ⟨34, true, ((mkRat (93726097183) 100000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (10862649441) 20000000000))⟩,
    ⟨48, true, ((mkRat (65331) 250000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (3126813589) 15625000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (20367126533) 100000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (9671115313) 50000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (34788078373) 250000000000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (20602371111) 31250000000))⟩,
    ⟨23, false, ((mkRat (11215923747) 62500000000))⟩,
    ⟨24, false, ((mkRat (54173) 62500))⟩,
    ⟨25, false, ((mkRat (919478329) 3906250000))⟩,
    ⟨27, false, ((mkRat (9293540669) 12500000000))⟩,
    ⟨28, false, ((mkRat (54173) 62500))⟩,
    ⟨34, false, ((mkRat (9886001671) 10000000000))⟩,
    ⟨37, false, ((mkRat (77202217703) 100000000000))⟩,
    ⟨38, false, ((mkRat (46987196171) 50000000000))⟩,
    ⟨47, false, ((mkRat (91493004157) 100000000000))⟩,
    ⟨48, false, ((mkRat (32909124609) 50000000000))⟩,
    ⟨124, false, ((mkRat (102901766569) 250000000000))⟩,
    ⟨127, false, ((mkRat (429749497903) 500000000000))⟩,
    ⟨128, false, ((mkRat (195264868177) 250000000000))⟩,
    ⟨138, false, ((mkRat (90688683199) 125000000000))⟩,
    ⟨148, false, ((mkRat (32567538567) 250000000000))⟩,
    ⟨178, false, ((mkRat (100347086173) 500000000000))⟩,
    ⟨234, false, ((mkRat (84414830123) 250000000000))⟩,
    ⟨238, false, ((mkRat (60730396679) 250000000000))⟩,
    ⟨245, false, ((mkRat (217446001017) 500000000000))⟩,
    ⟨248, false, ((mkRat (163461) 250000))⟩,
    ⟨347, false, ((mkRat (13416225277) 20000000000))⟩,
    ⟨348, false, ((mkRat (14600826903) 25000000000))⟩,
    ⟨258, false, ((mkRat (481913) 1000000))⟩,
    ⟨26, false, ((mkRat (30923) 62500))⟩,
    ⟨29, false, ((mkRat (30923) 62500))⟩,
    ⟨25, true, ((mkRat (109057) 1000000))⟩,
    ⟨39, false, ((mkRat (21337) 40000))⟩,
    ⟨57, true, ((mkRat (37737) 250000))⟩,
    ⟨78, true, ((mkRat (57029) 200000))⟩,
    ⟨45, true, ((mkRat (76031) 250000))⟩,
    ⟨125, true, ((mkRat (19611) 200000))⟩,
    ⟨26, true, ((mkRat (165427) 500000))⟩,
    ⟨139, true, ((mkRat (133433) 1000000))⟩,
    ⟨39, true, ((mkRat (3547) 12500))⟩,
    ⟨46, true, ((mkRat (118847) 500000))⟩,
    ⟨168, true, ((mkRat (55283) 250000))⟩,
    ⟨189, true, ((mkRat (136139) 500000))⟩,
    ⟨48, true, ((mkRat (171641) 500000))⟩,
    ⟨278, true, ((mkRat (123669) 1000000))⟩,
    ⟨389, true, ((mkRat (26619) 200000))⟩,
    ⟨248, true, ((mkRat (3789) 10000))⟩,
    ⟨489, true, ((mkRat (84633) 500000))⟩,
    ⟨29, true, ((mkRat (342003) 1000000))⟩,
    ⟨129, true, ((mkRat (222161) 1000000))⟩,
    ⟨249, true, ((mkRat (21541) 125000))⟩,
    ⟨389, true, ((mkRat (34971) 250000))⟩,
    ⟨256, true, ((mkRat (57123) 500000))⟩,
    ⟨489, true, ((mkRat (90713) 500000))⟩,
    ⟨146, true, ((mkRat (115657) 1000000))⟩,
    ⟨346, true, ((mkRat (145889) 1000000))⟩,
    ⟨56, true, ((mkRat (24503) 200000))⟩,
    ⟨69, true, ((mkRat (104637) 1000000))⟩,
    ⟨139, false, ((mkRat (138541) 500000))⟩,
    ⟨49, true, ((mkRat (446529) 1000000))⟩,
    ⟨249, true, ((mkRat (5421) 31250))⟩,
    ⟨39, true, ((mkRat (345403) 1000000))⟩,
    ⟨279, true, ((mkRat (16343) 125000))⟩,
    ⟨347, true, ((mkRat (5181) 12500))⟩,
    ⟨29, true, ((mkRat (372699) 1000000))⟩,
    ⟨348, true, ((mkRat (439941) 1000000))⟩,
    ⟨678, true, ((mkRat (15307) 125000))⟩,
    ⟨689, true, ((mkRat (19639) 200000))⟩,
    ⟨369, true, ((mkRat (49031) 500000))⟩,
    ⟨139, true, ((mkRat (171629) 1000000))⟩,
    ⟨468, true, ((mkRat (165523) 1000000))⟩,
    ⟨46, true, ((mkRat (125061) 500000))⟩,
    ⟨156, true, ((mkRat (60819) 500000))⟩,
    ⟨269, true, ((mkRat (111959) 1000000))⟩,
    ⟨18, true, ((mkRat (479123) 1000000))⟩,
    ⟨26, true, ((mkRat (172909) 500000))⟩,
    ⟨48, true, ((mkRat (218729) 500000))⟩,
    ⟨49, true, ((mkRat (99367) 200000))⟩,
    ⟨58, true, ((mkRat (61703) 200000))⟩,
    ⟨78, true, ((mkRat (38557) 125000))⟩,
    ⟨89, true, ((mkRat (36979) 125000))⟩,
    ⟨124, true, ((mkRat (301657) 1000000))⟩,
    ⟨248, false, ((mkRat (609673) 1000000))⟩,
    ⟨245, true, ((mkRat (150123) 500000))⟩,
    ⟨248, true, ((mkRat (223949) 500000))⟩,
    ⟨268, true, ((mkRat (151577) 500000))⟩,
    ⟨237, true, ((mkRat (59387) 500000))⟩,
    ⟨23, true, ((mkRat (48347) 500000))⟩,
    ⟨38, true, ((mkRat (842523) 1000000))⟩,
    ⟨238, true, ((mkRat (15521) 100000))⟩,
    ⟨278, true, ((mkRat (15521) 100000))⟩,
    ⟨258, true, ((mkRat (341439) 1000000))⟩,
    ⟨345, true, ((mkRat (39253) 100000))⟩,
    ⟨358, true, ((mkRat (214559) 500000))⟩,
    ⟨369, true, ((mkRat (120081) 1000000))⟩,
    ⟨678, true, ((mkRat (134069) 1000000))⟩,
    ⟨45, true, ((mkRat (42803) 125000))⟩,
    ⟨145, true, ((mkRat (41817) 250000))⟩,
    ⟨458, false, ((mkRat (69763) 125000))⟩,
    ⟨168, true, ((mkRat (242037) 1000000))⟩,
    ⟨29, false, ((mkRat (29871) 62500))⟩,
    ⟨39, false, ((mkRat (485173) 1000000))⟩,
    ⟨149, true, ((mkRat (32843) 200000))⟩,
    ⟨189, true, ((mkRat (288273) 1000000))⟩,
    ⟨379, true, ((mkRat (166281) 1000000))⟩,
    ⟨389, true, ((mkRat (35843) 250000))⟩,
    ⟨158, false, ((mkRat (155553) 250000))⟩,
    ⟨489, true, ((mkRat (26123) 125000))⟩,
    ⟨25, true, ((mkRat (11319) 100000))⟩,
    ⟨45, true, ((mkRat (21937) 62500))⟩,
    ⟨259, false, ((mkRat (116999) 500000))⟩,
    ⟨345, false, ((mkRat (522673) 1000000))⟩,
    ⟨358, false, ((mkRat (538229) 1000000))⟩,
    ⟨459, false, ((mkRat (200341) 500000))⟩,
    ⟨236, true, ((mkRat (121171) 1000000))⟩,
    ⟨29, true, ((mkRat (386817) 1000000))⟩,
    ⟨129, true, ((mkRat (303687) 1000000))⟩,
    ⟨259, true, ((mkRat (45859) 250000))⟩,
    ⟨269, true, ((mkRat (4267) 31250))⟩,
    ⟨38, true, ((mkRat (436897) 500000))⟩,
    ⟨28, true, ((mkRat (210903) 250000))⟩,
    ⟨25, false, ((mkRat (68173) 500000))⟩,
    ⟨258, false, ((mkRat (445063) 1000000))⟩,
    ⟨89, false, ((mkRat (386951) 1000000))⟩,
    ⟨29, true, ((mkRat (194813) 500000))⟩,
    ⟨78, true, ((mkRat (320069) 1000000))⟩,
    ⟨248, true, ((mkRat (7429) 15625))⟩,
    ⟨258, true, ((mkRat (92359) 250000))⟩,
    ⟨268, true, ((mkRat (327739) 1000000))⟩,
    ⟨35, false, ((mkRat (58261) 500000))⟩,
    ⟨47, true, ((mkRat (648407) 1000000))⟩,
    ⟨78, false, ((mkRat (537017) 1000000))⟩,
    ⟨57, true, ((mkRat (161251) 1000000))⟩,
    ⟨125, true, ((mkRat (32213) 200000))⟩,
    ⟨26, true, ((mkRat (373987) 1000000))⟩,
    ⟨29, true, ((mkRat (101407) 250000))⟩,
    ⟨23, true, ((mkRat (5093) 50000))⟩,
    ⟨238, true, ((mkRat (78017) 500000))⟩,
    ⟨123, true, ((mkRat (40297) 200000))⟩,
    ⟨234, true, ((mkRat (204613) 1000000))⟩,
    ⟨345, true, ((mkRat (444201) 1000000))⟩,
    ⟨356, true, ((mkRat (161491) 1000000))⟩,
    ⟨358, true, ((mkRat (231211) 500000))⟩,
    ⟨25, true, ((mkRat (58571) 500000))⟩,
    ⟨389, true, ((mkRat (2297) 15625))⟩,
    ⟨189, true, ((mkRat (74663) 250000))⟩,
    ⟨249, true, ((mkRat (93179) 500000))⟩,
    ⟨256, true, ((mkRat (29363) 250000))⟩,
    ⟨489, true, ((mkRat (220807) 1000000))⟩,
    ⟨146, true, ((mkRat (130711) 1000000))⟩,
    ⟨346, true, ((mkRat (88431) 500000))⟩,
    ⟨249, true, ((mkRat (191191) 1000000))⟩,
    ⟨469, true, ((mkRat (7573) 62500))⟩,
    ⟨56, true, ((mkRat (33383) 250000))⟩,
    ⟨69, true, ((mkRat (56729) 500000))⟩,
    ⟨39, true, ((mkRat (398811) 1000000))⟩,
    ⟨348, true, ((mkRat (94637) 200000))⟩,
    ⟨689, true, ((mkRat (115979) 1000000))⟩,
    ⟨139, true, ((mkRat (96393) 500000))⟩,
    ⟨49, true, ((mkRat (126231) 250000))⟩,
    ⟨249, true, ((mkRat (191257) 1000000))⟩,
    ⟨156, true, ((mkRat (129019) 1000000))⟩,
    ⟨269, true, ((mkRat (69603) 500000))⟩,
    ⟨19, true, ((mkRat (515011) 1000000))⟩,
    ⟨48, false, ((mkRat (632829) 1000000))⟩,
    ⟨48, true, ((mkRat (235351) 500000))⟩,
    ⟨58, true, ((mkRat (79883) 250000))⟩,
    ⟨89, true, ((mkRat (322437) 1000000))⟩,
    ⟨124, true, ((mkRat (316711) 1000000))⟩,
    ⟨248, false, ((mkRat (594619) 1000000))⟩,
    ⟨128, true, ((mkRat (695339) 1000000))⟩,
    ⟨245, true, ((mkRat (75863) 250000))⟩,
    ⟨248, true, ((mkRat (63133) 125000))⟩,
    ⟨268, true, ((mkRat (69637) 200000))⟩,
    ⟨459, true, ((mkRat (9599) 31250))⟩,
    ⟨245, false, ((mkRat (384659) 1000000))⟩,
    ⟨249, true, ((mkRat (191669) 1000000))⟩,
    ⟨458, false, ((mkRat (531831) 1000000))⟩,
    ⟨45, true, ((mkRat (361259) 1000000))⟩,
    ⟨245, false, ((mkRat (90459) 250000))⟩,
    ⟨26, false, ((mkRat (425583) 1000000))⟩,
    ⟨168, true, ((mkRat (4173) 15625))⟩,
    ⟨29, false, ((mkRat (451331) 1000000))⟩,
    ⟨39, false, ((mkRat (451439) 1000000))⟩,
    ⟨129, false, ((mkRat (168379) 500000))⟩,
    ⟨139, false, ((mkRat (43239) 200000))⟩,
    ⟨149, true, ((mkRat (8811) 50000))⟩,
    ⟨189, true, ((mkRat (310073) 1000000))⟩,
    ⟨249, false, ((mkRat (13937) 62500))⟩,
    ⟨389, true, ((mkRat (75899) 500000))⟩,
    ⟨459, false, ((mkRat (372769) 1000000))⟩,
    ⟨158, false, ((mkRat (618751) 1000000))⟩,
    ⟨15, true, ((mkRat (321947) 1000000))⟩,
    ⟨25, true, ((mkRat (2953) 25000))⟩,
    ⟨345, false, ((mkRat (253897) 500000))⟩,
    ⟨489, true, ((mkRat (59597) 250000))⟩,
    ⟨26, true, ((mkRat (391051) 1000000))⟩,
    ⟨29, true, ((mkRat (103511) 250000))⟩,
    ⟨39, true, ((mkRat (2507) 6250))⟩,
    ⟨236, true, ((mkRat (122449) 1000000))⟩,
    ⟨469, true, ((mkRat (32053) 250000))⟩,
    ⟨16, true, ((mkRat (303579) 1000000))⟩,
    ⟨259, true, ((mkRat (95859) 500000))⟩,
    ⟨269, true, ((mkRat (29131) 200000))⟩,
    ⟨256, true, ((mkRat (123537) 1000000))⟩,
    ⟨38, true, ((mkRat (44111) 50000))⟩,
    ⟨28, true, ((mkRat (424271) 500000))⟩,
    ⟨258, false, ((mkRat (107279) 250000))⟩,
    ⟨268, false, ((mkRat (382717) 1000000))⟩,
    ⟨138, true, ((mkRat (654657) 1000000))⟩,
    ⟨245, true, ((mkRat (309537) 1000000))⟩,
    ⟨268, true, ((mkRat (177317) 500000))⟩,
    ⟨134, true, ((mkRat (144723) 500000))⟩,
    ⟨124, true, ((mkRat (318889) 1000000))⟩,
    ⟨125, true, ((mkRat (175179) 1000000))⟩,
    ⟨128, true, ((mkRat (728641) 1000000))⟩,
    ⟨26, true, ((mkRat (397021) 1000000))⟩,
    ⟨129, true, ((mkRat (313587) 1000000))⟩,
    ⟨23, true, ((mkRat (53357) 500000))⟩,
    ⟨238, true, ((mkRat (31567) 200000))⟩,
    ⟨248, true, ((mkRat (131681) 250000))⟩,
    ⟨268, true, ((mkRat (355653) 1000000))⟩,
    ⟨29, true, ((mkRat (83883) 200000))⟩,
    ⟨123, true, ((mkRat (222347) 1000000))⟩,
    ⟨256, true, ((mkRat (64357) 500000))⟩,
    ⟨234, true, ((mkRat (114003) 500000))⟩,
    ⟨236, true, ((mkRat (124421) 1000000))⟩,
    ⟨139, true, ((mkRat (38679) 200000))⟩,
    ⟨39, true, ((mkRat (404099) 1000000))⟩,
    ⟨134, true, ((mkRat (39147) 125000))⟩,
    ⟨389, true, ((mkRat (38343) 250000))⟩,
    ⟨189, true, ((mkRat (41269) 125000))⟩,
    ⟨49, true, ((mkRat (13773) 25000))⟩,
    ⟨39, true, ((mkRat (404683) 1000000))⟩,
    ⟨249, true, ((mkRat (105349) 500000))⟩,
    ⟨139, true, ((mkRat (51069) 250000))⟩,
    ⟨489, true, ((mkRat (267033) 1000000))⟩,
    ⟨129, true, ((mkRat (321637) 1000000))⟩,
    ⟨189, true, ((mkRat (82719) 250000))⟩,
    ⟨348, true, ((mkRat (522767) 1000000))⟩,
    ⟨139, false, ((mkRat (13307) 62500))⟩,
    ⟨138, true, ((mkRat (354637) 500000))⟩,
    ⟨49, true, ((mkRat (568889) 1000000))⟩,
    ⟨269, true, ((mkRat (18377) 125000))⟩,
    ⟨134, true, ((mkRat (329619) 1000000))⟩,
    ⟨149, true, ((mkRat (22627) 125000))⟩,
    ⟨248, false, ((mkRat (118351) 200000))⟩,
    ⟨128, true, ((mkRat (182589) 250000))⟩,
    ⟨134, false, ((mkRat (317183) 1000000))⟩]
theorem bittt_node_rpmpmmpppmpmmEndRecords_eq : bittt_node_rpmpmmpppmpmmEndRecords = bittt_node_rpmpmmpppmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpmmEndArea0_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea1_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea2_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea3_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea4_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea5_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea6_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea7_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea8_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea9_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea10_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea11_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea12_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea13_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea14_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea15_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea16_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea17_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea18_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 bittt_node_rpmpmmpppmpmmEndRecords (216,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmmEndArea_checked :
    bittt_node_rpmpmmpppmpmmEnd.area.check .bittt bittt_node_rpmpmmpppmpmmEndInput bittt_node_rpmpmmpppmpmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 5)] bittt_node_rpmpmmpppmpmmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmmEndArea0_checked, bittt_node_rpmpmmpppmpmmEndArea1_checked, bittt_node_rpmpmmpppmpmmEndArea2_checked, bittt_node_rpmpmmpppmpmmEndArea3_checked, bittt_node_rpmpmmpppmpmmEndArea4_checked, bittt_node_rpmpmmpppmpmmEndArea5_checked, bittt_node_rpmpmmpppmpmmEndArea6_checked, bittt_node_rpmpmmpppmpmmEndArea7_checked, bittt_node_rpmpmmpppmpmmEndArea8_checked, bittt_node_rpmpmmpppmpmmEndArea9_checked, bittt_node_rpmpmmpppmpmmEndArea10_checked, bittt_node_rpmpmmpppmpmmEndArea11_checked, bittt_node_rpmpmmpppmpmmEndArea12_checked, bittt_node_rpmpmmpppmpmmEndArea13_checked, bittt_node_rpmpmmpppmpmmEndArea14_checked, bittt_node_rpmpmmpppmpmmEndArea15_checked, bittt_node_rpmpmmpppmpmmEndArea16_checked, bittt_node_rpmpmmpppmpmmEndArea17_checked, bittt_node_rpmpmmpppmpmmEndArea18_checked]

theorem bittt_node_rpmpmmpppmpmmEnd_checked : bittt_node_rpmpmmpppmpmmEnd.check .bittt bittt_node_rpmpmmpppmpmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpppmpmmEndSigns_checked bittt_node_rpmpmmpppmpmmEndArea_checked
  rw [← bittt_node_rpmpmmpppmpmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmpmm : Branch :=
  .refine bittt_node_rpmpmmpppmpmmStage0 (.refine bittt_node_rpmpmmpppmpmmStage1 (.area bittt_node_rpmpmmpppmpmmEnd))

theorem bittt_node_rpmpmmpppmpmm_checked : bittt_node_rpmpmmpppmpmm.check .bittt [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rpmpmmpppmpmmStage0.check .bittt bittt_node_rpmpmmpppmpmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) && (bittt_node_rpmpmmpppmpmmStage1.check .bittt bittt_node_rpmpmmpppmpmmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) && (bittt_node_rpmpmmpppmpmmEnd.check .bittt bittt_node_rpmpmmpppmpmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmpmmStage0_checked, bittt_node_rpmpmmpppmpmmStage1_checked, bittt_node_rpmpmmpppmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
