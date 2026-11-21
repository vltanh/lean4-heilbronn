module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmpmpStage0 : Stage :=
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
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 2, false⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (16407501279) 25000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), false),
    .mesh (0, 3, 8, 9, 5, 6) false],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (77820649) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (843980681831) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (155401507213) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (371046772903) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (828232865329) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (910073) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (358276628567) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (910073) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989559043239) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (50796965643) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (477084173673) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (478902995473) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (405779506737) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (103079628717) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (135043649247) 200000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (213462286479) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (94320933967) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (44151179129) 100000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [54, 29, 7], ⟨areaIndex (0, 4, 5), false, ((mkRat (15439) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [56, 7, 12], ⟨areaIndex (3, 5, 8), false, ((mkRat (582169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [56, 34, 7], ⟨areaIndex (0, 5, 8), false, ((mkRat (582169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [56, 35, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (582169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [56, 39, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (582169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [57, 45, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (385903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [7, 2, 0, 12, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (116633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 8⟩), [3, 12, 5, 7, 56], ⟨areaIndex (0, 2, 5), true, ((mkRat (18967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 5, 8⟩), [21, 71, 20, 5, 50], ⟨areaIndex (2, 5, 8), true, ((mkRat (120413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 6, 33, 3, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (1871) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [26, 9, 37, 3, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (52407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [32, 2, 23, 9, 58], ⟨areaIndex (0, 4, 8), true, ((mkRat (50331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 5, 6⟩), [72, 14, 5, 46, 66], ⟨areaIndex (2, 6, 8), true, ((mkRat (1301) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [32, 18, 39, 75, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (50601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 7⟩), [37, 14, 35, 16, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (21199) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 18, 39, 16, 56], ⟨areaIndex (7, 8, 9), true, ((mkRat (18967) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 7, 22, 3, 20, 6, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (11163) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 5 6 8), [28, 9, 46, 3, 76, 7, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (167111) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 7 8), [8, 81, 37, 71, 16, 25, 56], ⟨areaIndex (2, 5, 7), true, ((mkRat (31437) 250000))⟩⟩,
    ⟨.relation (.six 3 9 2 4 5 7), [80, 38, 41, 27, 82, 33, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (105037) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 8), [7, 43, 12, 30, 9, 40, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (95449) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [3, 46, 74, 10, 9, 28, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (26079) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 5), [4, 46, 80, 14, 71, 43, 64], ⟨areaIndex (2, 6, 8), true, ((mkRat (135603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [86, 53, 14], ⟨areaIndex (0, 2, 6), false, ((mkRat (68147) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [85, 7, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (72579) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [83, 7, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (291037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [61, 56, 16], ⟨areaIndex (0, 3, 7), false, ((mkRat (687093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [63, 57, 16], ⟨areaIndex (0, 4, 8), false, ((mkRat (352659) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 39, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (143601) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [39, 83, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (291037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [87, 28, 10, 71, 89, 27, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (60013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [56, 93, 12, 7, 54, 92], ⟨areaIndex (3, 4, 5), false, ((mkRat (575769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 4, 8, false⟩, [56, 93, 12, 7, 91, 60], ⟨areaIndex (4, 5, 8), false, ((mkRat (156943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 2, true⟩, [56, 35, 14, 88, 52, 53], ⟨areaIndex (0, 2, 6), false, ((mkRat (118037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 5, 7, false⟩, [69, 44, 15, 84, 11, 41, 47], ⟨areaIndex (5, 6, 7), true, ((mkRat (82709) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [95, 40, 85, 30, 31, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (157161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 4, 7, false⟩, [62, 98, 99, 40, 62], ⟨areaIndex (4, 6, 7), false, ((mkRat (9923) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [62, 47, 45, 42, 73, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (19997) 200000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 1), [7], ⟨areaIndex (0, 3, 8), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 3, 8, 9, 5, 6) false 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [94, 7, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (153013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [101, 6, 33, 3, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (79903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [26, 102, 37, 3, 90], ⟨areaIndex (2, 3, 8), true, ((mkRat (3101) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 8, 9⟩), [40, 49, 44, 46, 103], ⟨areaIndex (4, 6, 8), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 8), [7, 107, 12, 30, 102, 40, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (194679) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [3, 46, 106, 10, 102, 28, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (26581) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [44, 108, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (380679) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 109, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (73081) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [40, 107, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (1209) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [97, 28, 10, 71, 104, 101, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (31917) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [62, 47, 45, 42, 105, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (101233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [96, 46, 107, 40, 6, 7, 102], ⟨areaIndex (0, 3, 6), true, ((mkRat (312459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [113, 7, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (78417) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [39, 113, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (78417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [114, 6, 33, 3, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (32323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [33, 18, 39, 110, 68], ⟨areaIndex (4, 8, 9), true, ((mkRat (52691) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 39, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (145691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [97, 28, 10, 71, 116, 114, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (129069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [56, 117, 12, 7, 54, 120], ⟨areaIndex (3, 4, 5), false, ((mkRat (287681) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [122, 40, 109, 30, 0, 1, 70], ⟨areaIndex (0, 1, 6), true, ((mkRat (13301) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [122, 40, 109, 30, 31, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (157273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [62, 47, 45, 42, 118, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (6341) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [121, 7, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (315069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [125, 6, 33, 3, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (161939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [120, 1, 23, 6, 91], ⟨areaIndex (1, 3, 4), true, ((mkRat (149703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [97, 28, 10, 71, 126, 125, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (5173) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [62, 47, 45, 42, 127, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (12687) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [129, 7, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (12613) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [130, 6, 33, 3, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (161997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [97, 28, 10, 71, 131, 130, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (32343) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [62, 47, 45, 42, 132, 25, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (101503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [133, 7, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (78843) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [39, 133, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (78843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [97, 28, 10, 71, 135, 134, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (6469) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 7, false⟩, [56, 136, 12, 7, 90, 16], ⟨areaIndex (0, 5, 7), false, ((mkRat (40673) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [39, 137, 48], ⟨areaIndex (3, 5, 8), true, ((mkRat (15769) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [41, 57, 138], ⟨areaIndex (0, 4, 5), false, ((mkRat (58919) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 7, false⟩, [56, 139, 12, 7, 90, 16], ⟨areaIndex (0, 5, 7), false, ((mkRat (162689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [111, 11, 41, 7, 140], ⟨areaIndex (3, 5, 7), true, ((mkRat (31137) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 1 3 4), [0, 41, 128, 11, 1, 142, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (257709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [41, 57, 141], ⟨areaIndex (0, 4, 5), false, ((mkRat (9206) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [111, 11, 41, 7, 144], ⟨areaIndex (3, 5, 7), true, ((mkRat (77843) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [145, 7, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (170843) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 16 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 26 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 31 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 107 (4, 6, 8) true, [((mkRat (-93) 800), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 119 (4, 8, 9) false, [((mkRat (-52691) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 45 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 40 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 46 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 115 (0, 3, 6) true, [((mkRat (-312459) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 67 (0, 3, 6) true, [((mkRat (582169) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 143 (1, 5, 7) true, [((mkRat (-257709) 500000), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 41 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 42 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 124 (4, 6, 7) true, [((mkRat (-157273) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (0, 3, 7, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (0, 5, 7, 8) [6, 9] false), [((mkRat (-93) 125), []), (1, [4, 9]), (-1, [5, 8]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (0, 5, 9, 8) [6] false), [((mkRat (-449) 1000), []), (1, [4, 13]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.relation (.quad (2, 3, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 10]), (-1, [6, 11]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (5, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 11]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 146 (0, 3, 7) true, [((mkRat (-170843) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 120 (3, 4, 8) false, [((mkRat (-645691) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 25 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 112 (4, 5, 8) true, [((mkRat (-1209) 4000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 78 (6, 7, 8) true, [((mkRat (-21199) 100000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 123 (0, 1, 6) false, [((mkRat (-13301) 62500), []), (1, [0, 6])]⟩,
    ⟨.endpoint 79 (7, 8, 9) true, [((mkRat (-18967) 200000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 39 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 13 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.endpoint 14 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 68 (0, 3, 9) true, [((mkRat (582169) 1000000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-279) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 100 (4, 6, 7) true, [((mkRat (9923) 20000), []), (-1, [3, 7]), (1, [3, 9]), (1, [6]), (-1, [6, 9]), (1, [7, 8]), (-1, [8])]⟩,
    ⟨.endpoint 24 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩],
    [⟨0, 8, true, ((mkRat (439607) 500000))⟩,
    ⟨0, 9, false, ((mkRat (682223) 1000000))⟩,
    ⟨0, 10, false, ((mkRat (741039) 1000000))⟩,
    ⟨0, 11, true, ((mkRat (439607) 500000))⟩,
    ⟨1, 1, false, ((mkRat (172189) 200000))⟩,
    ⟨2, 2, false, ((mkRat (37147) 100000))⟩,
    ⟨3, 0, false, ((mkRat (873747) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (629037) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (163607) 200000))⟩,
    ⟨6, 12, false, ((mkRat (839667) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (835047) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (183049) 500000))⟩,
    ⟨9, 13, false, ((mkRat (805623) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (257529) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (122223) 200000))⟩,
    ⟨12, 7, true, ((mkRat (338773) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (40459) 50000))⟩,
    ⟨14, 5, false, ((mkRat (73489) 250000))⟩,
    ⟨15, 3, false, ((mkRat (129497) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (5997) 15625))⟩,
    ⟨15, 5, false, ((mkRat (72109) 500000))⟩,
    ⟨15, 8, true, ((mkRat (982631) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (617431) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (473997) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (772593) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (70849) 200000))⟩,
    ⟨19, 10, false, ((mkRat (118439) 200000))⟩,
    ⟨19, 11, true, ((mkRat (911299) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (54167) 100000))⟩,
    ⟨21, 6, false, ((mkRat (557381) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (66377) 125000))⟩,
    ⟨23, 2, true, ((mkRat (5401) 50000))⟩,
    ⟨24, 2, false, ((mkRat (346557) 1000000))⟩,
    ⟨0, 10, false, ((mkRat (247801) 500000))⟩,
    ⟨0, 11, true, ((mkRat (485469) 500000))⟩,
    ⟨25, 0, true, ((mkRat (718163) 1000000))⟩,
    ⟨25, 3, true, ((mkRat (53219) 500000))⟩,
    ⟨1, 1, false, ((mkRat (105163) 125000))⟩,
    ⟨26, 2, false, ((mkRat (125631) 500000))⟩,
    ⟨3, 0, false, ((mkRat (30759) 40000))⟩,
    ⟨27, 2, true, ((mkRat (34137) 250000))⟩,
    ⟨28, 10, true, ((mkRat (452791) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (23759) 31250))⟩,
    ⟨5, 7, false, ((mkRat (701283) 1000000))⟩,
    ⟨30, 6, true, ((mkRat (17297) 62500))⟩,
    ⟨6, 12, false, ((mkRat (829569) 1000000))⟩,
    ⟨31, 13, false, ((mkRat (782961) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (72921) 100000))⟩,
    ⟨8, 13, true, ((mkRat (405313) 1000000))⟩,
    ⟨32, 12, false, ((mkRat (772013) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (145813) 500000))⟩,
    ⟨11, 6, false, ((mkRat (70153) 200000))⟩,
    ⟨33, 2, false, ((mkRat (30477) 200000))⟩,
    ⟨33, 4, false, ((mkRat (93773) 250000))⟩,
    ⟨33, 5, true, ((mkRat (27779) 200000))⟩,
    ⟨34, 4, true, ((mkRat (168187) 500000))⟩,
    ⟨35, 13, true, ((mkRat (448517) 1000000))⟩,
    ⟨36, 7, false, ((mkRat (569281) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (352279) 1000000))⟩,
    ⟨37, 13, false, ((mkRat (699813) 1000000))⟩,
    ⟨38, 4, true, ((mkRat (34189) 100000))⟩,
    ⟨15, 3, false, ((mkRat (107597) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (343871) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (349) 2500))⟩,
    ⟨15, 8, true, ((mkRat (249817) 250000))⟩,
    ⟨15, 9, true, ((mkRat (679549) 1000000))⟩,
    ⟨39, 7, true, ((mkRat (178091) 500000))⟩,
    ⟨40, 7, true, ((mkRat (98639) 250000))⟩,
    ⟨41, 1, false, ((mkRat (30759) 40000))⟩,
    ⟨42, 11, true, ((mkRat (243449) 250000))⟩,
    ⟨20, 12, true, ((mkRat (115631) 200000))⟩],
    [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (30759) 40000)), ((mkRat (34137) 250000), (mkRat (30477) 200000)), ((mkRat (53219) 500000), (mkRat (107597) 1000000)), ((mkRat (34189) 100000), (mkRat (343871) 1000000)), ((mkRat (27779) 200000), (mkRat (349) 2500)), ((mkRat (145813) 500000), (mkRat (70153) 200000)), ((mkRat (98639) 250000), (mkRat (569281) 1000000)), ((mkRat (249817) 250000), 1), ((mkRat (679549) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (243449) 250000), 1), ((mkRat (115631) 200000), (mkRat (772013) 1000000)), ((mkRat (448517) 1000000), (mkRat (699813) 1000000))]⟩⟩

def bittt_node_rpmpmmpppmpmpEnd : CoordinateLeaf := ⟨bittt_node_rpmpmmpppmpmpStage0, 0⟩

def bittt_node_rpmpmmpppmpmpStage0Input : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]

def bittt_node_rpmpmmpppmpmpStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpppmpmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmpmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmpmpStage0Facts1 : List SFact := bittt_node_rpmpmmpppmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmpStage0Facts0
theorem bittt_node_rpmpmmpppmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts0 bittt_node_rpmpmmpppmpmpStage0SignData1 = some bittt_node_rpmpmmpppmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmpmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmpmpStage0Facts2 : List SFact := bittt_node_rpmpmmpppmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmpStage0Facts1
theorem bittt_node_rpmpmmpppmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts1 bittt_node_rpmpmmpppmpmpStage0SignData2 = some bittt_node_rpmpmmpppmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmpmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmpmpStage0Facts3 : List SFact := bittt_node_rpmpmmpppmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmpStage0Facts2
theorem bittt_node_rpmpmmpppmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts2 bittt_node_rpmpmmpppmpmpStage0SignData3 = some bittt_node_rpmpmmpppmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmpmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmpmpStage0Facts4 : List SFact := bittt_node_rpmpmmpppmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmpStage0Facts3
theorem bittt_node_rpmpmmpppmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts3 bittt_node_rpmpmmpppmpmpStage0SignData4 = some bittt_node_rpmpmmpppmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmpmpStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpppmpmpStage0Facts5 : List SFact := bittt_node_rpmpmmpppmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmpmpStage0Facts4
theorem bittt_node_rpmpmmpppmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts4 bittt_node_rpmpmmpppmpmpStage0SignData5 = some bittt_node_rpmpmmpppmpmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts0 bittt_node_rpmpmmpppmpmpStage0.signs = some bittt_node_rpmpmmpppmpmpStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmpmpStage0SignData1 ++ (bittt_node_rpmpmmpppmpmpStage0SignData2 ++ (bittt_node_rpmpmmpppmpmpStage0SignData3 ++ (bittt_node_rpmpmmpppmpmpStage0SignData4 ++ (bittt_node_rpmpmmpppmpmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts0 steps = some bittt_node_rpmpmmpppmpmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmpmpStage0Signs4_checked (bittt_node_rpmpmmpppmpmpStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Seeds_checked : bittt_node_rpmpmmpppmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmpStage0Seeds0_checked, bittt_node_rpmpmmpppmpmpStage0Seeds1_checked, bittt_node_rpmpmmpppmpmpStage0Seeds2_checked, bittt_node_rpmpmmpppmpmpStage0Seeds3_checked, bittt_node_rpmpmmpppmpmpStage0Seeds4_checked, bittt_node_rpmpmmpppmpmpStage0Seeds5_checked, bittt_node_rpmpmmpppmpmpStage0Seeds6_checked, bittt_node_rpmpmmpppmpmpStage0Seeds7_checked]

def bittt_node_rpmpmmpppmpmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (77820649) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (843980681831) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (155401507213) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (371046772903) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (828232865329) 1000000000000))⟩,
    ⟨13, false, ((mkRat (910073) 1000000))⟩,
    ⟨23, false, ((mkRat (358276628567) 1000000000000))⟩,
    ⟨28, false, ((mkRat (910073) 1000000))⟩,
    ⟨34, false, ((mkRat (989559043239) 1000000000000))⟩,
    ⟨37, false, ((mkRat (50796965643) 62500000000))⟩,
    ⟨38, false, ((mkRat (477084173673) 500000000000))⟩,
    ⟨47, false, ((mkRat (478902995473) 500000000000))⟩,
    ⟨138, false, ((mkRat (405779506737) 500000000000))⟩,
    ⟨247, false, ((mkRat (103079628717) 125000000000))⟩,
    ⟨348, false, ((mkRat (135043649247) 200000000000))⟩,
    ⟨378, false, ((mkRat (213462286479) 500000000000))⟩,
    ⟨457, false, ((mkRat (94320933967) 125000000000))⟩,
    ⟨478, false, ((mkRat (44151179129) 100000000000))⟩,
    ⟨45, false, ((mkRat (15439) 25000))⟩,
    ⟨358, false, ((mkRat (582169) 1000000))⟩,
    ⟨58, false, ((mkRat (582169) 1000000))⟩,
    ⟨36, false, ((mkRat (582169) 1000000))⟩,
    ⟨39, false, ((mkRat (582169) 1000000))⟩,
    ⟨49, false, ((mkRat (385903) 500000))⟩,
    ⟨15, true, ((mkRat (116633) 500000))⟩,
    ⟨25, true, ((mkRat (18967) 200000))⟩,
    ⟨258, true, ((mkRat (120413) 1000000))⟩,
    ⟨234, true, ((mkRat (1871) 12500))⟩,
    ⟨238, true, ((mkRat (52407) 500000))⟩,
    ⟨48, true, ((mkRat (50331) 250000))⟩,
    ⟨268, true, ((mkRat (1301) 10000))⟩,
    ⟨489, true, ((mkRat (50601) 500000))⟩,
    ⟨678, true, ((mkRat (21199) 100000))⟩,
    ⟨789, true, ((mkRat (18967) 200000))⟩,
    ⟨245, true, ((mkRat (11163) 100000))⟩,
    ⟨258, true, ((mkRat (167111) 1000000))⟩,
    ⟨257, true, ((mkRat (31437) 250000))⟩,
    ⟨359, true, ((mkRat (105037) 1000000))⟩,
    ⟨46, true, ((mkRat (95449) 500000))⟩,
    ⟨356, true, ((mkRat (26079) 250000))⟩,
    ⟨268, true, ((mkRat (135603) 1000000))⟩,
    ⟨26, false, ((mkRat (68147) 100000))⟩,
    ⟨36, true, ((mkRat (72579) 250000))⟩,
    ⟨39, true, ((mkRat (291037) 1000000))⟩,
    ⟨37, false, ((mkRat (687093) 1000000))⟩,
    ⟨48, false, ((mkRat (352659) 500000))⟩,
    ⟨348, true, ((mkRat (143601) 500000))⟩,
    ⟨358, true, ((mkRat (291037) 1000000))⟩,
    ⟨359, true, ((mkRat (60013) 500000))⟩,
    ⟨345, false, ((mkRat (575769) 1000000))⟩,
    ⟨458, false, ((mkRat (156943) 250000))⟩,
    ⟨26, false, ((mkRat (118037) 200000))⟩,
    ⟨567, true, ((mkRat (82709) 500000))⟩,
    ⟨467, true, ((mkRat (157161) 1000000))⟩,
    ⟨467, false, ((mkRat (9923) 20000))⟩,
    ⟨239, true, ((mkRat (19997) 200000))⟩,
    ⟨38, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨39, true, ((mkRat (153013) 500000))⟩,
    ⟨234, true, ((mkRat (79903) 500000))⟩,
    ⟨238, true, ((mkRat (3101) 25000))⟩,
    ⟨468, true, ((mkRat (93) 800))⟩,
    ⟨46, true, ((mkRat (194679) 1000000))⟩,
    ⟨356, true, ((mkRat (26581) 250000))⟩,
    ⟨49, true, ((mkRat (380679) 1000000))⟩,
    ⟨345, true, ((mkRat (73081) 250000))⟩,
    ⟨458, true, ((mkRat (1209) 4000))⟩,
    ⟨359, true, ((mkRat (31917) 250000))⟩,
    ⟨239, true, ((mkRat (101233) 1000000))⟩,
    ⟨36, true, ((mkRat (312459) 1000000))⟩,
    ⟨39, true, ((mkRat (78417) 250000))⟩,
    ⟨358, true, ((mkRat (78417) 250000))⟩,
    ⟨234, true, ((mkRat (32323) 200000))⟩,
    ⟨489, true, ((mkRat (52691) 500000))⟩,
    ⟨348, true, ((mkRat (145691) 500000))⟩,
    ⟨359, true, ((mkRat (129069) 1000000))⟩,
    ⟨345, false, ((mkRat (287681) 500000))⟩,
    ⟨16, true, ((mkRat (13301) 62500))⟩,
    ⟨467, true, ((mkRat (157273) 1000000))⟩,
    ⟨239, true, ((mkRat (6341) 62500))⟩,
    ⟨39, true, ((mkRat (315069) 1000000))⟩,
    ⟨234, true, ((mkRat (161939) 1000000))⟩,
    ⟨134, true, ((mkRat (149703) 1000000))⟩,
    ⟨359, true, ((mkRat (5173) 40000))⟩,
    ⟨239, true, ((mkRat (12687) 125000))⟩,
    ⟨39, true, ((mkRat (12613) 40000))⟩,
    ⟨234, true, ((mkRat (161997) 1000000))⟩,
    ⟨359, true, ((mkRat (32343) 250000))⟩,
    ⟨239, true, ((mkRat (101503) 1000000))⟩,
    ⟨39, true, ((mkRat (78843) 250000))⟩,
    ⟨358, true, ((mkRat (78843) 250000))⟩,
    ⟨359, true, ((mkRat (6469) 50000))⟩,
    ⟨57, false, ((mkRat (40673) 125000))⟩,
    ⟨358, true, ((mkRat (15769) 50000))⟩,
    ⟨45, false, ((mkRat (58919) 100000))⟩,
    ⟨57, false, ((mkRat (162689) 500000))⟩,
    ⟨357, true, ((mkRat (31137) 200000))⟩,
    ⟨157, true, ((mkRat (257709) 500000))⟩,
    ⟨45, false, ((mkRat (9206) 15625))⟩,
    ⟨357, true, ((mkRat (77843) 500000))⟩,
    ⟨37, true, ((mkRat (170843) 500000))⟩]
theorem bittt_node_rpmpmmpppmpmpStage0Records_eq : bittt_node_rpmpmmpppmpmpStage0Records = bittt_node_rpmpmmpppmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmpmpStage0Area0_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Area1_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Area2_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Area3_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Area4_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Area5_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Area6_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records (72,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Area_checked :
    bittt_node_rpmpmmpppmpmpStage0.area.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 11)] bittt_node_rpmpmmpppmpmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmpStage0Area0_checked, bittt_node_rpmpmmpppmpmpStage0Area1_checked, bittt_node_rpmpmmpppmpmpStage0Area2_checked, bittt_node_rpmpmmpppmpmpStage0Area3_checked, bittt_node_rpmpmmpppmpmpStage0Area4_checked, bittt_node_rpmpmmpppmpmpStage0Area5_checked, bittt_node_rpmpmmpppmpmpStage0Area6_checked]

theorem bittt_node_rpmpmmpppmpmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Factors5_checked :
    (listSlice bittt_node_rpmpmmpppmpmpStage0.coordinate.factors (40,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Factors_checked : bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmpmpStage0Factors0_checked, bittt_node_rpmpmmpppmpmpStage0Factors1_checked, bittt_node_rpmpmmpppmpmpStage0Factors2_checked, bittt_node_rpmpmmpppmpmpStage0Factors3_checked, bittt_node_rpmpmmpppmpmpStage0Factors4_checked, bittt_node_rpmpmmpppmpmpStage0Factors5_checked]

def bittt_node_rpmpmmpppmpmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (172189) 200000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (439607) 500000), 1), ((mkRat (206467) 500000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (741039) 1000000)), ((mkRat (439607) 500000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0CutData1 = some bittt_node_rpmpmmpppmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (873747) 1000000)), ((mkRat (347) 500), (mkRat (172189) 200000)), ((mkRat (102181) 1000000), (mkRat (37147) 100000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (629037) 1000000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (163607) 200000)), ((mkRat (439607) 500000), 1), ((mkRat (206467) 500000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (741039) 1000000)), ((mkRat (439607) 500000), 1), ((mkRat (118229) 250000), (mkRat (839667) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox1 bittt_node_rpmpmmpppmpmpStage0CutData2 = some bittt_node_rpmpmmpppmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (873747) 1000000)), ((mkRat (347) 500), (mkRat (172189) 200000)), ((mkRat (102181) 1000000), (mkRat (37147) 100000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (629037) 1000000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (257529) 1000000), (mkRat (122223) 200000)), ((mkRat (20533) 62500), (mkRat (163607) 200000)), ((mkRat (439607) 500000), 1), ((mkRat (206467) 500000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (741039) 1000000)), ((mkRat (439607) 500000), 1), ((mkRat (118229) 250000), (mkRat (839667) 1000000)), ((mkRat (183049) 500000), (mkRat (805623) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox2 bittt_node_rpmpmmpppmpmpStage0CutData3 = some bittt_node_rpmpmmpppmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (873747) 1000000)), ((mkRat (347) 500), (mkRat (172189) 200000)), ((mkRat (102181) 1000000), (mkRat (37147) 100000)), ((mkRat (102181) 1000000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (5997) 15625)), ((mkRat (15917) 125000), (mkRat (73489) 250000)), ((mkRat (257529) 1000000), (mkRat (122223) 200000)), ((mkRat (338773) 1000000), (mkRat (40459) 50000)), ((mkRat (439607) 500000), 1), ((mkRat (206467) 500000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (741039) 1000000)), ((mkRat (439607) 500000), 1), ((mkRat (118229) 250000), (mkRat (839667) 1000000)), ((mkRat (183049) 500000), (mkRat (805623) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox3 bittt_node_rpmpmmpppmpmpStage0CutData4 = some bittt_node_rpmpmmpppmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (873747) 1000000)), ((mkRat (347) 500), (mkRat (172189) 200000)), ((mkRat (102181) 1000000), (mkRat (37147) 100000)), ((mkRat (102181) 1000000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (5997) 15625)), ((mkRat (15917) 125000), (mkRat (72109) 500000)), ((mkRat (257529) 1000000), (mkRat (122223) 200000)), ((mkRat (338773) 1000000), (mkRat (772593) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (741039) 1000000)), ((mkRat (439607) 500000), 1), ((mkRat (473997) 1000000), (mkRat (839667) 1000000)), ((mkRat (183049) 500000), (mkRat (805623) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox4 bittt_node_rpmpmmpppmpmpStage0CutData5 = some bittt_node_rpmpmmpppmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (873747) 1000000)), ((mkRat (347) 500), (mkRat (172189) 200000)), ((mkRat (102181) 1000000), (mkRat (70849) 200000)), ((mkRat (102181) 1000000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (5997) 15625)), ((mkRat (15917) 125000), (mkRat (72109) 500000)), ((mkRat (257529) 1000000), (mkRat (557381) 1000000)), ((mkRat (338773) 1000000), (mkRat (772593) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (118439) 200000)), ((mkRat (911299) 1000000), 1), ((mkRat (54167) 100000), (mkRat (839667) 1000000)), ((mkRat (183049) 500000), (mkRat (805623) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox5 bittt_node_rpmpmmpppmpmpStage0CutData6 = some bittt_node_rpmpmmpppmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (873747) 1000000)), ((mkRat (347) 500), (mkRat (172189) 200000)), ((mkRat (5401) 50000), (mkRat (346557) 1000000)), ((mkRat (102181) 1000000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (5997) 15625)), ((mkRat (15917) 125000), (mkRat (72109) 500000)), ((mkRat (257529) 1000000), (mkRat (66377) 125000)), ((mkRat (338773) 1000000), (mkRat (772593) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (247801) 500000)), ((mkRat (485469) 500000), 1), ((mkRat (54167) 100000), (mkRat (839667) 1000000)), ((mkRat (183049) 500000), (mkRat (805623) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox6 bittt_node_rpmpmmpppmpmpStage0CutData7 = some bittt_node_rpmpmmpppmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox8 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (105163) 125000)), ((mkRat (5401) 50000), (mkRat (125631) 500000)), ((mkRat (53219) 500000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (5997) 15625)), ((mkRat (15917) 125000), (mkRat (72109) 500000)), ((mkRat (257529) 1000000), (mkRat (66377) 125000)), ((mkRat (338773) 1000000), (mkRat (772593) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (224267) 500000), (mkRat (247801) 500000)), ((mkRat (485469) 500000), 1), ((mkRat (54167) 100000), (mkRat (839667) 1000000)), ((mkRat (183049) 500000), (mkRat (805623) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox7 bittt_node_rpmpmmpppmpmpStage0CutData8 = some bittt_node_rpmpmmpppmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox9 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (105163) 125000)), ((mkRat (34137) 250000), (mkRat (125631) 500000)), ((mkRat (53219) 500000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (5997) 15625)), ((mkRat (15917) 125000), (mkRat (72109) 500000)), ((mkRat (17297) 62500), (mkRat (66377) 125000)), ((mkRat (338773) 1000000), (mkRat (701283) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (485469) 500000), 1), ((mkRat (54167) 100000), (mkRat (839667) 1000000)), ((mkRat (183049) 500000), (mkRat (805623) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox8 bittt_node_rpmpmmpppmpmpStage0CutData9 = some bittt_node_rpmpmmpppmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox10 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (105163) 125000)), ((mkRat (34137) 250000), (mkRat (125631) 500000)), ((mkRat (53219) 500000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (5997) 15625)), ((mkRat (15917) 125000), (mkRat (72109) 500000)), ((mkRat (17297) 62500), (mkRat (66377) 125000)), ((mkRat (338773) 1000000), (mkRat (701283) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (485469) 500000), 1), ((mkRat (54167) 100000), (mkRat (772013) 1000000)), ((mkRat (405313) 1000000), (mkRat (72921) 100000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox9 bittt_node_rpmpmmpppmpmpStage0CutData10 = some bittt_node_rpmpmmpppmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox11 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (105163) 125000)), ((mkRat (34137) 250000), (mkRat (30477) 200000)), ((mkRat (53219) 500000), (mkRat (129497) 1000000)), ((mkRat (336111) 1000000), (mkRat (93773) 250000)), ((mkRat (27779) 200000), (mkRat (72109) 500000)), ((mkRat (145813) 500000), (mkRat (70153) 200000)), ((mkRat (338773) 1000000), (mkRat (701283) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (485469) 500000), 1), ((mkRat (54167) 100000), (mkRat (772013) 1000000)), ((mkRat (405313) 1000000), (mkRat (72921) 100000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox10 bittt_node_rpmpmmpppmpmpStage0CutData11 = some bittt_node_rpmpmmpppmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox12 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (105163) 125000)), ((mkRat (34137) 250000), (mkRat (30477) 200000)), ((mkRat (53219) 500000), (mkRat (129497) 1000000)), ((mkRat (168187) 500000), (mkRat (93773) 250000)), ((mkRat (27779) 200000), (mkRat (72109) 500000)), ((mkRat (145813) 500000), (mkRat (70153) 200000)), ((mkRat (352279) 1000000), (mkRat (569281) 1000000)), ((mkRat (982631) 1000000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (485469) 500000), 1), ((mkRat (54167) 100000), (mkRat (772013) 1000000)), ((mkRat (448517) 1000000), (mkRat (699813) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox11 bittt_node_rpmpmmpppmpmpStage0CutData12 = some bittt_node_rpmpmmpppmpmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox13 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (105163) 125000)), ((mkRat (34137) 250000), (mkRat (30477) 200000)), ((mkRat (53219) 500000), (mkRat (107597) 1000000)), ((mkRat (34189) 100000), (mkRat (343871) 1000000)), ((mkRat (27779) 200000), (mkRat (349) 2500)), ((mkRat (145813) 500000), (mkRat (70153) 200000)), ((mkRat (352279) 1000000), (mkRat (569281) 1000000)), ((mkRat (249817) 250000), 1), ((mkRat (617431) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (485469) 500000), 1), ((mkRat (54167) 100000), (mkRat (772013) 1000000)), ((mkRat (448517) 1000000), (mkRat (699813) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox12 bittt_node_rpmpmmpppmpmpStage0CutData13 = some bittt_node_rpmpmmpppmpmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmpmpStage0CutBox14 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (30759) 40000)), ((mkRat (34137) 250000), (mkRat (30477) 200000)), ((mkRat (53219) 500000), (mkRat (107597) 1000000)), ((mkRat (34189) 100000), (mkRat (343871) 1000000)), ((mkRat (27779) 200000), (mkRat (349) 2500)), ((mkRat (145813) 500000), (mkRat (70153) 200000)), ((mkRat (98639) 250000), (mkRat (569281) 1000000)), ((mkRat (249817) 250000), 1), ((mkRat (679549) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (243449) 250000), 1), ((mkRat (54167) 100000), (mkRat (772013) 1000000)), ((mkRat (448517) 1000000), (mkRat (699813) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox13 bittt_node_rpmpmmpppmpmpStage0CutData14 = some bittt_node_rpmpmmpppmpmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmpmpStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmpmpStage0.coordinate.updates.drop 70).take 1
def bittt_node_rpmpmmpppmpmpStage0CutBox15 : Box := [((mkRat (718163) 1000000), (mkRat (30759) 40000)), ((mkRat (347) 500), (mkRat (30759) 40000)), ((mkRat (34137) 250000), (mkRat (30477) 200000)), ((mkRat (53219) 500000), (mkRat (107597) 1000000)), ((mkRat (34189) 100000), (mkRat (343871) 1000000)), ((mkRat (27779) 200000), (mkRat (349) 2500)), ((mkRat (145813) 500000), (mkRat (70153) 200000)), ((mkRat (98639) 250000), (mkRat (569281) 1000000)), ((mkRat (249817) 250000), 1), ((mkRat (679549) 1000000), (mkRat (682223) 1000000)), ((mkRat (452791) 1000000), (mkRat (247801) 500000)), ((mkRat (243449) 250000), 1), ((mkRat (115631) 200000), (mkRat (772013) 1000000)), ((mkRat (448517) 1000000), (mkRat (699813) 1000000))]
theorem bittt_node_rpmpmmpppmpmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0CutBox14 bittt_node_rpmpmmpppmpmpStage0CutData15 = some bittt_node_rpmpmmpppmpmpStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0.coordinate.updates = some bittt_node_rpmpmmpppmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmpmpStage0CutData1 ++ (bittt_node_rpmpmmpppmpmpStage0CutData2 ++ (bittt_node_rpmpmmpppmpmpStage0CutData3 ++ (bittt_node_rpmpmmpppmpmpStage0CutData4 ++ (bittt_node_rpmpmmpppmpmpStage0CutData5 ++ (bittt_node_rpmpmmpppmpmpStage0CutData6 ++ (bittt_node_rpmpmmpppmpmpStage0CutData7 ++ (bittt_node_rpmpmmpppmpmpStage0CutData8 ++ (bittt_node_rpmpmmpppmpmpStage0CutData9 ++ (bittt_node_rpmpmmpppmpmpStage0CutData10 ++ (bittt_node_rpmpmmpppmpmpStage0CutData11 ++ (bittt_node_rpmpmmpppmpmpStage0CutData12 ++ (bittt_node_rpmpmmpppmpmpStage0CutData13 ++ (bittt_node_rpmpmmpppmpmpStage0CutData14 ++ (bittt_node_rpmpmmpppmpmpStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmpmpStage0CutBox15 = bittt_node_rpmpmmpppmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0Input updates = some bittt_node_rpmpmmpppmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmpmpStage0Cut14_checked (bittt_node_rpmpmmpppmpmpStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpppmpmpStage0Coordinate_checked :
    bittt_node_rpmpmmpppmpmpStage0.coordinate.check .bittt bittt_node_rpmpmmpppmpmpStage0Input bittt_node_rpmpmmpppmpmpStage0Facts5 bittt_node_rpmpmmpppmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmpmpStage0Factors_checked bittt_node_rpmpmmpppmpmpStage0Cuts_checked

theorem bittt_node_rpmpmmpppmpmpStage0_checked : bittt_node_rpmpmmpppmpmpStage0.check .bittt bittt_node_rpmpmmpppmpmpStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmpmpStage0Signs_checked bittt_node_rpmpmmpppmpmpStage0Area_checked (bittt_node_rpmpmmpppmpmpStage0Records_eq ▸ bittt_node_rpmpmmpppmpmpStage0Coordinate_checked)

theorem bittt_node_rpmpmmpppmpmpEnd_checked : bittt_node_rpmpmmpppmpmpEnd.check .bittt [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmpmmpppmpmpStage0_checked
  decide +kernel

def bittt_node_rpmpmmpppmpmp : Branch :=
  .coordinateEnd bittt_node_rpmpmmpppmpmpEnd

theorem bittt_node_rpmpmmpppmpmp_checked : bittt_node_rpmpmmpppmpmp.check .bittt [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rpmpmmpppmpmpEnd.check .bittt [((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (347) 500), (mkRat (910073) 1000000)), ((mkRat (102181) 1000000), (mkRat (393679) 1000000)), ((mkRat (102181) 1000000), (mkRat (396311) 1000000)), ((mkRat (336111) 1000000), (mkRat (84241) 125000)), ((mkRat (15917) 125000), (mkRat (358311) 1000000)), ((mkRat (251873) 1000000), (mkRat (326253) 500000)), ((mkRat (20533) 62500), (mkRat (104887) 125000)), ((mkRat (38897) 62500), 1), ((mkRat (206467) 500000), (mkRat (109543) 125000)), ((mkRat (224267) 500000), (mkRat (427123) 500000)), ((mkRat (3477) 4000), 1), ((mkRat (118229) 250000), (mkRat (875337) 1000000)), ((mkRat (362101) 1000000), (mkRat (845359) 1000000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rpmpmmpppmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
