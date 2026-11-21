module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpppmmmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (7441424289) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-40198823) 312500000)),
    .box (0, 4, 9) false ((mkRat (-5142071593) 25000000000)),
    .box (1, 5, 8) true ((mkRat (46942892433) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (17619869543) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (2762440783) 100000000000)),
    .box (3, 5, 8) false ((mkRat (5255823887) 200000000000)),
    .box (4, 5, 7) true ((mkRat (39751204983) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 8, 9), [], 2, ((1, 2, 9), true)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(5, 8, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 6, 8), [9], 5, ((5, 6, 8), true)⟩ false ((mkRat (38588524031) 62500000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (172411461) 500000000))),
    (.floor (0, 1, 9) false, ((mkRat (79554261) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (339207) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (27473425251) 31250000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (23319688601) 25000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (97367) 100000))),
    (.cap (0, 1, 7) false .box, ((mkRat (97367) 100000))),
    (.cap (0, 1, 8) false .box, ((mkRat (85826381591) 100000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (23996524079) 62500000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (239503) 250000))),
    (.cap (0, 2, 7) true .box, ((mkRat (105582742023) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (239503) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247682331241) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (742140286147) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (951770999179) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (240317327329) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (202646095921) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (798510625651) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (235616756621) 250000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (167960405277) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (189615183907) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (292847287211) 500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (80686225631) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (437829010859) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (157193) 200000))),
    (.cap (2, 5, 7) false .box, ((mkRat (384922028601) 500000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (74607483239) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (319275218971) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (93447623061) 200000000000)))], #[⟨.relation (.fan (0, 3, 8) 6), [75, 54, 14], ⟨areaIndex (0, 6, 8), false, ((mkRat (579771) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [84, 40, 45], ⟨areaIndex (4, 6, 7), false, ((mkRat (689659) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [85, 40, 46], ⟨areaIndex (4, 6, 8), false, ((mkRat (119993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [7, 17, 8, 13, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (52127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [25, 2, 26, 0, 65], ⟨areaIndex (1, 3, 5), true, ((mkRat (97009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [29, 1, 33, 0, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (13179) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [28, 30, 26, 32, 80], ⟨areaIndex (1, 2, 4), true, ((mkRat (5447) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [41, 26, 44, 96, 79], ⟨areaIndex (2, 4, 5), true, ((mkRat (100731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [41, 46, 40, 48, 85], ⟨areaIndex (2, 6, 7), true, ((mkRat (115131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [95, 13, 94, 12, 66], ⟨areaIndex (3, 4, 5), true, ((mkRat (58901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [99, 14, 53, 12, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (124931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [51, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (33219) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 97, 32, 88], ⟨areaIndex (1, 2, 4), true, ((mkRat (57873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 102, 85], ⟨areaIndex (1, 4, 7), true, ((mkRat (95813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [59, 22, 18, 61, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (293297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [48, 103, 59, 28, 84], ⟨areaIndex (1, 7, 8), true, ((mkRat (52117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [41, 62, 98, 60, 91], ⟨areaIndex (2, 7, 9), true, ((mkRat (10911) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [102, 13, 30, 7, 26, 12, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (126021) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [25, 17, 36, 1, 26, 12, 70], ⟨areaIndex (1, 3, 5), true, ((mkRat (17439) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 18, 44, 1, 28, 17, 70], ⟨areaIndex (1, 5, 7), true, ((mkRat (6473) 40000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [39, 24, 58, 10, 49, 15, 78], ⟨areaIndex (2, 3, 9), true, ((mkRat (48741) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [40, 104, 46, 18, 42, 22, 71], ⟨areaIndex (4, 6, 8), true, ((mkRat (139423) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [22, 42, 61, 8, 104, 40, 84], ⟨areaIndex (0, 6, 8), true, ((mkRat (84429) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [108, 98, 53, 28, 34, 38, 86], ⟨areaIndex (1, 3, 6), true, ((mkRat (3623) 31250))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [108, 19, 13, 33, 2, 51, 66], ⟨areaIndex (4, 5, 8), true, ((mkRat (93273) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [101, 20, 12, 34, 1, 53, 66], ⟨areaIndex (4, 5, 6), true, ((mkRat (52773) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [4, 63, 105, 23, 5, 62, 78], ⟨areaIndex (1, 6, 9), true, ((mkRat (16641) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [12, 63, 51, 23, 19, 55, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (140427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [115, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (145773) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [114, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (279273) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [37, 27, 113], ⟨areaIndex (1, 2, 3), true, ((mkRat (18871) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [98, 79, 27], ⟨areaIndex (1, 6, 7), false, ((mkRat (734337) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [47, 27, 116], ⟨areaIndex (1, 2, 9), true, ((mkRat (39891) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [37, 40, 100], ⟨areaIndex (2, 3, 4), true, ((mkRat (310931) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [110, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (141741) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [40, 46, 111], ⟨areaIndex (2, 4, 8), true, ((mkRat (325423) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [40, 47, 117], ⟨areaIndex (2, 4, 9), true, ((mkRat (326427) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [106, 49, 64], ⟨areaIndex (2, 7, 8), true, ((mkRat (29511) 100000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 117, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (326427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [65, 26, 93, 2, 12, 101, 123], ⟨areaIndex (3, 4, 5), true, ((mkRat (28129) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [65, 26, 93, 2, 118, 31, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (22559) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 108, 13, 2, 119, 33, 51], ⟨areaIndex (4, 5, 8), true, ((mkRat (27491) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 4, false⟩, [67, 35, 24, 6, 8, 102, 84], ⟨areaIndex (2, 4, 9), false, ((mkRat (664927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 129, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (336349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [133, 53, 20, 14, 12, 129], ⟨areaIndex (3, 4, 6), true, ((mkRat (38163) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 1, false⟩, [75, 54, 112, 14, 66, 68], ⟨areaIndex (0, 1, 6), false, ((mkRat (338487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, false⟩, [75, 54, 112, 14, 73, 77], ⟨areaIndex (0, 4, 6), false, ((mkRat (682707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 131, 21, 17, 22, 128, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (141121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 106, 35, 122, 33, 125, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (57967) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [121, 62, 35, 116, 120, 37, 38], ⟨areaIndex (2, 3, 9), true, ((mkRat (5973) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [82, 53, 43, 37, 102, 101, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (102943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 125, 51, 131], ⟨areaIndex (4, 6, 8), true, ((mkRat (11861) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 2, true⟩, [83, 58, 49, 139, 69, 72], ⟨areaIndex (0, 2, 9), false, ((mkRat (184319) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [83, 58, 49, 139, 102, 101, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (51011) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [84, 128, 98, 40, 26, 30, 109], ⟨areaIndex (1, 5, 6), true, ((mkRat (100309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [84, 60, 106, 126, 26, 30, 109], ⟨areaIndex (1, 5, 9), true, ((mkRat (1854) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [85, 141, 46, 40, 41, 127], ⟨areaIndex (2, 6, 7), true, ((mkRat (117037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [85, 141, 46, 40, 84, 59], ⟨areaIndex (4, 6, 7), false, ((mkRat (164357) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 7, 8, true⟩, [85, 141, 46, 40, 87, 89], ⟨areaIndex (6, 7, 8), false, ((mkRat (510899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [132, 117, 47, 40, 38, 50, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (59507) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [147, 62, 60, 117, 41, 146], ⟨areaIndex (2, 7, 9), true, ((mkRat (114729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 1, true⟩, [148, 64, 63, 62, 3, 4, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (14661) 40000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [148, 64, 63, 62, 37, 38, 124], ⟨areaIndex (2, 3, 9), true, ((mkRat (127673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [144, 2, 20], ⟨areaIndex (0, 1, 6), true, ((mkRat (286309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [149, 14, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (152507) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [130, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (59759) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [131, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (64691) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [152, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (313673) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 141], ⟨areaIndex (2, 4, 8), true, ((mkRat (11743) 31250))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 146, 137], ⟨areaIndex (2, 5, 7), true, ((mkRat (175579) 500000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 9), [150, 49, 64], ⟨areaIndex (2, 7, 8), true, ((mkRat (300729) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (150967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [41, 46, 40, 160, 85], ⟨areaIndex (2, 6, 7), true, ((mkRat (58851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [161, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (33877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 107, 103, 88], ⟨areaIndex (1, 2, 4), true, ((mkRat (7499) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 164, 85], ⟨areaIndex (1, 4, 7), true, ((mkRat (19263) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [160, 165, 59, 28, 84], ⟨areaIndex (1, 7, 8), true, ((mkRat (3337) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [41, 62, 162, 60, 147], ⟨areaIndex (2, 7, 9), true, ((mkRat (114823) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [164, 13, 30, 7, 26, 12, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (25447) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 18, 159, 1, 28, 17, 70], ⟨areaIndex (1, 5, 7), true, ((mkRat (16883) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 144, 12, 113, 17, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (157633) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [163, 24, 52, 4, 143, 154, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (7039) 62500))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [4, 63, 166, 23, 5, 62, 78], ⟨areaIndex (1, 6, 9), true, ((mkRat (5337) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [12, 63, 161, 23, 156, 55, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (36753) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [47, 27, 172], ⟨areaIndex (1, 2, 9), true, ((mkRat (12777) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [40, 47, 173], ⟨areaIndex (2, 4, 9), true, ((mkRat (83253) 250000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [167, 49, 64], ⟨areaIndex (2, 7, 8), true, ((mkRat (300823) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 173, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (83253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [65, 26, 93, 2, 155, 140, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (114629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 170, 13, 2, 156, 33, 161], ⟨areaIndex (4, 5, 8), true, ((mkRat (30053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 144, 20, 2, 12, 163, 134], ⟨areaIndex (3, 4, 5), true, ((mkRat (4961) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [142, 47, 23, 9, 154, 38, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (119743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 180, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (8121) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [182, 53, 20, 14, 0, 170], ⟨areaIndex (1, 3, 6), true, ((mkRat (121909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [182, 53, 20, 14, 151, 171, 145], ⟨areaIndex (1, 6, 9), true, ((mkRat (18729) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [182, 53, 20, 14, 12, 180], ⟨areaIndex (3, 4, 6), true, ((mkRat (32271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 179, 21, 17, 22, 177, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (141877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 167, 35, 174, 33, 158, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (120903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [82, 53, 43, 37, 164, 163, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (52017) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 158, 161, 179], ⟨areaIndex (4, 6, 8), true, ((mkRat (42031) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [83, 58, 49, 152, 164, 163, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (25753) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [84, 177, 162, 40, 26, 30, 169], ⟨areaIndex (1, 5, 6), true, ((mkRat (101053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [84, 60, 167, 175, 26, 30, 169], ⟨areaIndex (1, 5, 9), true, ((mkRat (60919) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [85, 189, 46, 40, 41, 176], ⟨areaIndex (2, 6, 7), true, ((mkRat (117713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [147, 62, 60, 173, 41, 193], ⟨areaIndex (2, 7, 9), true, ((mkRat (4593) 40000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 1, true⟩, [148, 64, 63, 62, 153, 4, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (371173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [148, 64, 63, 62, 37, 38, 157], ⟨areaIndex (2, 3, 9), true, ((mkRat (133169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [191, 2, 20], ⟨areaIndex (0, 1, 6), true, ((mkRat (287053) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [193, 9, 22], ⟨areaIndex (0, 2, 7), true, ((mkRat (303713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [181, 14, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (305743) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [178, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (300629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [179, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (67253) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [47, 27, 184], ⟨areaIndex (1, 2, 9), true, ((mkRat (41979) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [196, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (319169) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 189], ⟨areaIndex (2, 4, 8), true, ((mkRat (79231) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 193, 186], ⟨areaIndex (2, 5, 7), true, ((mkRat (35259) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 187], ⟨areaIndex (3, 4, 8), true, ((mkRat (306903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [206, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (68039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 168, 165, 88], ⟨areaIndex (1, 2, 4), true, ((mkRat (120267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 208, 85], ⟨areaIndex (1, 4, 7), true, ((mkRat (24087) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [208, 13, 30, 7, 26, 12, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (31829) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 18, 205, 1, 28, 17, 70], ⟨areaIndex (1, 5, 7), true, ((mkRat (168969) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 191, 12, 183, 17, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (31881) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [207, 24, 52, 4, 190, 199, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (113071) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [12, 63, 206, 23, 201, 55, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (148749) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [40, 47, 214], ⟨areaIndex (2, 4, 9), true, ((mkRat (334749) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 214, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (334749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [65, 26, 93, 2, 200, 188, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (57467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 212, 13, 2, 201, 33, 206], ⟨areaIndex (4, 5, 8), true, ((mkRat (153257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 191, 20, 2, 12, 207, 185], ⟨areaIndex (3, 4, 5), true, ((mkRat (250469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [142, 47, 23, 9, 199, 38, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (23967) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 219, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (647261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [221, 53, 20, 14, 0, 212], ⟨areaIndex (1, 3, 6), true, ((mkRat (122619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [221, 53, 20, 14, 195, 213, 192], ⟨areaIndex (1, 6, 9), true, ((mkRat (30283) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [221, 53, 20, 14, 12, 219], ⟨areaIndex (3, 4, 6), true, ((mkRat (81153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 218, 21, 17, 22, 216, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (35519) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 194, 35, 202, 33, 204, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (61457) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [81, 224, 40, 37, 26, 212, 30], ⟨areaIndex (1, 5, 6), true, ((mkRat (50571) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [82, 53, 43, 37, 208, 207, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (104169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 204, 206, 218], ⟨areaIndex (4, 6, 8), true, ((mkRat (108111) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [83, 58, 49, 196, 208, 207, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (20627) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [84, 60, 194, 215, 26, 30, 211], ⟨areaIndex (1, 5, 9), true, ((mkRat (122041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 1, true⟩, [148, 64, 63, 62, 197, 4, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (185823) 500000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [148, 64, 63, 62, 37, 38, 203], ⟨areaIndex (2, 3, 9), true, ((mkRat (13417) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [227, 2, 20], ⟨areaIndex (0, 1, 6), true, ((mkRat (143571) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [220, 14, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (61167) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [217, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (150467) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [218, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (339257) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [47, 27, 223], ⟨areaIndex (1, 2, 9), true, ((mkRat (67483) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [233, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (32017) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 229], ⟨areaIndex (2, 4, 8), true, ((mkRat (201111) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 193, 225], ⟨areaIndex (2, 5, 7), true, ((mkRat (352789) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (154457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [242, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (34077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 210, 209, 88], ⟨areaIndex (1, 2, 4), true, ((mkRat (24057) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [41, 33, 59, 244, 85], ⟨areaIndex (1, 4, 7), true, ((mkRat (1927) 20000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [244, 13, 30, 7, 26, 12, 66], ⟨areaIndex (2, 4, 5), true, ((mkRat (127321) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 18, 241, 1, 28, 17, 70], ⟨areaIndex (1, 5, 7), true, ((mkRat (42247) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 227, 12, 222, 17, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (2494) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [243, 24, 52, 4, 230, 235, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (113143) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [242, 2, 237, 248, 16, 30, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (148801) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [12, 63, 242, 23, 237, 55, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (74619) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 251, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (167619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [65, 26, 93, 2, 236, 228, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (114979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 248, 13, 2, 237, 33, 242], ⟨areaIndex (4, 5, 8), true, ((mkRat (19249) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 227, 20, 2, 12, 243, 224], ⟨areaIndex (3, 4, 5), true, ((mkRat (125431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [142, 47, 23, 9, 235, 38, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (119847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 255, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (161717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [257, 53, 20, 14, 0, 248], ⟨areaIndex (1, 3, 6), true, ((mkRat (30681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [257, 53, 20, 14, 232, 249, 231], ⟨areaIndex (1, 6, 9), true, ((mkRat (151587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [257, 53, 20, 14, 12, 255], ⟨areaIndex (3, 4, 6), true, ((mkRat (162461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 254, 21, 17, 22, 252, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (35533) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 194, 35, 238, 33, 240, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [81, 260, 40, 37, 26, 248, 30], ⟨areaIndex (1, 5, 6), true, ((mkRat (6323) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [82, 53, 43, 37, 244, 243, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (104209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 240, 242, 254], ⟨areaIndex (4, 6, 8), true, ((mkRat (109003) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [83, 58, 49, 233, 244, 243, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (10317) 100000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 1, true⟩, [148, 64, 63, 62, 234, 4, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (185851) 500000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 1, 5, false⟩, [148, 64, 63, 62, 263, 247, 250], ⟨areaIndex (1, 5, 9), true, ((mkRat (15273) 125000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [148, 64, 63, 62, 37, 38, 239], ⟨areaIndex (2, 3, 9), true, ((mkRat (8397) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [263, 2, 20], ⟨areaIndex (0, 1, 6), true, ((mkRat (4487) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [256, 14, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (305847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [253, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (300979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [254, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (42499) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [47, 27, 259], ⟨areaIndex (1, 2, 9), true, ((mkRat (337587) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [269, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (10011) 31250))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 265], ⟨areaIndex (2, 4, 8), true, ((mkRat (202003) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 193, 261], ⟨areaIndex (2, 5, 7), true, ((mkRat (70569) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 262], ⟨areaIndex (3, 4, 8), true, ((mkRat (309513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [278, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (136377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [41, 30, 246, 245, 88], ⟨areaIndex (1, 2, 4), true, ((mkRat (120287) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 18, 277, 1, 28, 17, 70], ⟨areaIndex (1, 5, 7), true, ((mkRat (84497) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 263, 12, 258, 17, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (9979) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [279, 24, 52, 4, 266, 271, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (56581) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [278, 2, 273, 282, 16, 30, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (2328) 15625))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [12, 63, 278, 23, 273, 55, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (18671) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 285, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (41921) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [65, 26, 93, 2, 272, 264, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (28747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 282, 13, 2, 273, 33, 278], ⟨areaIndex (4, 5, 8), true, ((mkRat (77091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 263, 20, 2, 12, 279, 260], ⟨areaIndex (3, 4, 5), true, ((mkRat (250961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [142, 47, 23, 9, 271, 38, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (14981) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 289, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (646769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [291, 53, 20, 14, 0, 282], ⟨areaIndex (1, 3, 6), true, ((mkRat (122749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [291, 53, 20, 14, 267, 283, 268], ⟨areaIndex (1, 6, 9), true, ((mkRat (30327) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [291, 53, 20, 14, 12, 289], ⟨areaIndex (3, 4, 6), true, ((mkRat (13) 80))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 288, 21, 17, 22, 286, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (142147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 194, 35, 274, 33, 276, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [81, 294, 40, 37, 26, 282, 30], ⟨areaIndex (1, 5, 6), true, ((mkRat (50587) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [82, 53, 43, 37, 280, 279, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (5211) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 276, 278, 288], ⟨areaIndex (4, 6, 8), true, ((mkRat (109257) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [83, 58, 49, 269, 280, 279, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (103181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 1, true⟩, [148, 64, 63, 62, 270, 4, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (371719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 1, 5, false⟩, [148, 64, 63, 62, 297, 281, 284], ⟨areaIndex (1, 5, 9), true, ((mkRat (122223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [148, 64, 63, 62, 37, 38, 275], ⟨areaIndex (2, 3, 9), true, ((mkRat (26877) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [297, 2, 20], ⟨areaIndex (0, 1, 6), true, ((mkRat (143587) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [290, 14, 22], ⟨areaIndex (0, 3, 7), true, ((mkRat (38231) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [287, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (75247) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [288, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (170091) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [47, 27, 293], ⟨areaIndex (1, 2, 9), true, ((mkRat (67527) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [303, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (64077) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 299], ⟨areaIndex (2, 4, 8), true, ((mkRat (202257) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 193, 295], ⟨areaIndex (2, 5, 7), true, ((mkRat (17643) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 296], ⟨areaIndex (3, 4, 8), true, ((mkRat (309689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [312, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (136397) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 18, 311, 1, 28, 17, 70], ⟨areaIndex (1, 5, 7), true, ((mkRat (33799) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 297, 12, 292, 17, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (6387) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [313, 24, 52, 4, 300, 305, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (113167) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [312, 2, 307, 315, 16, 30, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (149043) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [12, 63, 312, 23, 307, 55, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (37351) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 318, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (83851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [65, 26, 93, 2, 306, 298, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (11499) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 315, 13, 2, 307, 33, 312], ⟨areaIndex (4, 5, 8), true, ((mkRat (154233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 297, 20, 2, 12, 313, 294], ⟨areaIndex (3, 4, 5), true, ((mkRat (250987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 322, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (646743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [323, 53, 20, 14, 0, 315], ⟨areaIndex (1, 3, 6), true, ((mkRat (30689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [323, 53, 20, 14, 301, 316, 302], ⟨areaIndex (1, 6, 9), true, ((mkRat (4739) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [323, 53, 20, 14, 12, 322], ⟨areaIndex (3, 4, 6), true, ((mkRat (16251) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 321, 21, 17, 22, 319, 61], ⟨areaIndex (5, 6, 7), true, ((mkRat (142151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 194, 35, 308, 33, 310, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [81, 326, 40, 37, 26, 315, 30], ⟨areaIndex (1, 5, 6), true, ((mkRat (4047) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [82, 53, 43, 37, 280, 313, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (104223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 310, 312, 321], ⟨areaIndex (4, 6, 8), true, ((mkRat (109329) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [83, 58, 49, 303, 280, 313, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (103183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 1, true⟩, [148, 64, 63, 62, 304, 4, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (371723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 1, 5, false⟩, [148, 64, 63, 62, 329, 314, 317], ⟨areaIndex (1, 5, 9), true, ((mkRat (122233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [148, 64, 63, 62, 37, 38, 309], ⟨areaIndex (2, 3, 9), true, ((mkRat (134391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [320, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (30099) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [321, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (340233) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [47, 27, 325], ⟨areaIndex (1, 2, 9), true, ((mkRat (21103) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [335, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (320391) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 331], ⟨areaIndex (2, 4, 8), true, ((mkRat (202329) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 193, 327], ⟨areaIndex (2, 5, 7), true, ((mkRat (11027) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 328], ⟨areaIndex (3, 4, 8), true, ((mkRat (309739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [342, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (136403) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [26, 18, 341, 1, 28, 17, 70], ⟨areaIndex (1, 5, 7), true, ((mkRat (42249) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 329, 12, 324, 17, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (159677) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [343, 24, 52, 4, 332, 305, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (7073) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [342, 2, 337, 345, 16, 30, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (2329) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [65, 26, 93, 2, 336, 330, 40], ⟨areaIndex (4, 5, 6), true, ((mkRat (114991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 345, 13, 2, 337, 33, 342], ⟨areaIndex (4, 5, 8), true, ((mkRat (77123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 329, 20, 2, 12, 343, 326], ⟨areaIndex (3, 4, 5), true, ((mkRat (125497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 350, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (40421) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [351, 53, 20, 14, 0, 345], ⟨areaIndex (1, 3, 6), true, ((mkRat (122757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [351, 53, 20, 14, 333, 346, 334], ⟨areaIndex (1, 6, 9), true, ((mkRat (151651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [351, 53, 20, 14, 12, 350], ⟨areaIndex (3, 4, 6), true, ((mkRat (162513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 194, 35, 338, 33, 340, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 340, 342, 349], ⟨areaIndex (4, 6, 8), true, ((mkRat (218697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [83, 58, 49, 335, 280, 343, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (6449) 62500))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 1, 5, false⟩, [148, 64, 63, 62, 329, 344, 347], ⟨areaIndex (1, 5, 9), true, ((mkRat (30559) 250000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [148, 64, 63, 62, 37, 38, 339], ⟨areaIndex (2, 3, 9), true, ((mkRat (16799) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [348, 17, 20], ⟨areaIndex (0, 4, 6), true, ((mkRat (300991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [349, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (170123) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [47, 27, 353], ⟨areaIndex (1, 2, 9), true, ((mkRat (337651) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [359, 49, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (40049) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 356], ⟨areaIndex (2, 4, 8), true, ((mkRat (404697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 355], ⟨areaIndex (3, 4, 8), true, ((mkRat (309753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [365, 1, 33, 12, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (27281) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [53, 1, 329, 12, 352, 17, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (79839) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [366, 24, 52, 4, 357, 305, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (113169) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [7, 355, 12, 49, 8, 58, 81], ⟨areaIndex (0, 8, 9), true, ((mkRat (32913) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [24, 369, 64], ⟨areaIndex (0, 7, 8), true, ((mkRat (70113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 367, 13, 2, 361, 33, 365], ⟨areaIndex (4, 5, 8), true, ((mkRat (617) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 329, 20, 2, 12, 366, 354], ⟨areaIndex (3, 4, 5), true, ((mkRat (62749) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 372, 17, 13, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (323367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [373, 53, 20, 14, 333, 368, 358], ⟨areaIndex (1, 6, 9), true, ((mkRat (37913) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 194, 35, 362, 33, 364, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (123757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 364, 365, 371], ⟨areaIndex (4, 6, 8), true, ((mkRat (218709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [371, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (1361) 4000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [47, 27, 374], ⟨areaIndex (1, 2, 9), true, ((mkRat (84413) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [35, 374, 62], ⟨areaIndex (1, 6, 7), true, ((mkRat (84413) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 376], ⟨areaIndex (2, 4, 8), true, ((mkRat (404709) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 375], ⟨areaIndex (3, 4, 8), true, ((mkRat (309757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [66, 367, 13, 2, 377, 33, 381], ⟨areaIndex (4, 5, 8), true, ((mkRat (154251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [79, 194, 35, 378, 33, 380, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (61879) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [82, 53, 43, 37, 380, 381, 382], ⟨areaIndex (4, 6, 8), true, ((mkRat (27339) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [382, 17, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (340251) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [40, 46, 384], ⟨areaIndex (2, 4, 8), true, ((mkRat (50589) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 58, 383], ⟨areaIndex (3, 4, 8), true, ((mkRat (154879) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [22, 386, 61, 8, 370, 40, 84], ⟨areaIndex (0, 6, 8), true, ((mkRat (47073) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [12, 63, 387, 23, 385, 55, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (74709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [46, 9, 388], ⟨areaIndex (0, 2, 8), true, ((mkRat (93573) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 389, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (167709) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 198 (0, 2, 7) true, [((mkRat (-303713) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 390 (0, 2, 8) true, [((mkRat (-93573) 250000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 363 (2, 3, 8) true, [((mkRat (-40049) 125000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 41 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 386 (2, 4, 8) false, [((mkRat (-50589) 125000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 33 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 290 (3, 6, 7) false, [((mkRat (-14981) 125000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 11 (0, 2, 9) true, [((mkRat (-279) 1000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 35 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 46 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 49 (2, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 11]), (1, [1, 13]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 360 (0, 4, 6) false, [((mkRat (-300991) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 379 (1, 6, 7) true, [((mkRat (-84413) 250000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 391 (4, 6, 7) true, [((mkRat (-167709) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.top .baryQX, [((mkRat (-593) 500), []), (1, [2, 3]), (-1, [2, 3, 12]), (-1, [2, 10]), (1, [2, 10, 12]), ((mkRat (93) 1000), [3]), (-1, [3, 11]), (1, [3, 11, 12]), ((mkRat (1093) 1000), [10]), (-1, [10, 12]), (1, [11]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (3049) 10000)), ⟨.record 22, (mkRat (93) 1000)⟩, ⟨.record 61, (mkRat (279) 1000)⟩, ⟨.record 59, (mkRat (93) 1000)⟩, ⟨.record 360, (mkRat (300991) 1000000)⟩, ⟨.record 90, (mkRat (579771) 1000000)⟩, ⟨.record 385, (mkRat (340251) 1000000)⟩, ⟨.record 92, (mkRat (119993) 200000)⟩⟩, true, ⟨.record 136, (mkRat (682707) 1000000)⟩⟩, [((mkRat (323761) 250000), [3, 7]), ((mkRat (-682707) 1000000), [3, 11]), ((mkRat (-323761) 250000), [6]), ((mkRat (323761) 250000), [6, 11]), ((mkRat (-323761) 250000), [7, 10]), ((mkRat (682707) 1000000), [10])]⟩,
    ⟨.endpoint 7 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 16 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 56 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 59 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 52 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 13 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 14 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 17 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 40 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 1, true, ((mkRat (34447) 100000))⟩,
    ⟨1, 1, true, ((mkRat (93573) 250000))⟩,
    ⟨2, 1, false, ((mkRat (801831) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (74209) 250000))⟩,
    ⟨3, 8, true, ((mkRat (822493) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (25011) 50000))⟩,
    ⟨5, 0, false, ((mkRat (485903) 500000))⟩,
    ⟨6, 4, false, ((mkRat (233131) 500000))⟩,
    ⟨6, 5, false, ((mkRat (88683) 125000))⟩,
    ⟨7, 6, false, ((mkRat (170637) 200000))⟩,
    ⟨8, 13, true, ((mkRat (347953) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (418741) 500000))⟩,
    ⟨10, 6, false, ((mkRat (757461) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (511109) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (78193) 250000))⟩,
    ⟨13, 7, false, ((mkRat (302983) 500000))⟩,
    ⟨14, 7, false, ((mkRat (75093) 125000))⟩,
    ⟨15, 9, true, ((mkRat (90201) 200000))⟩,
    ⟨16, 4, false, ((mkRat (434241) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (432969) 500000))⟩,
    ⟨18, 7, false, ((mkRat (527169) 1000000))⟩,
    ⟨19, 2, true, ((mkRat (7249) 62500))⟩,
    ⟨20, 11, true, ((mkRat (752017) 1000000))⟩,
    ⟨21, 3, true, ((mkRat (47849) 500000))⟩,
    ⟨2, 1, false, ((mkRat (399793) 500000))⟩,
    ⟨3, 8, true, ((mkRat (41133) 50000))⟩,
    ⟨4, 10, true, ((mkRat (50041) 100000))⟩,
    ⟨22, 10, false, ((mkRat (878543) 1000000))⟩,
    ⟨23, 9, false, ((mkRat (881203) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (241667) 250000))⟩,
    ⟨6, 5, false, ((mkRat (140873) 200000))⟩,
    ⟨24, 13, true, ((mkRat (8747) 25000))⟩,
    ⟨25, 5, true, ((mkRat (146503) 500000))⟩,
    ⟨26, 7, true, ((mkRat (32319) 250000))⟩,
    ⟨27, 4, true, ((mkRat (1513) 12500))⟩,
    ⟨9, 13, false, ((mkRat (829987) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (12817) 40000))⟩,
    ⟨10, 6, false, ((mkRat (74821) 100000))⟩,
    ⟨11, 12, true, ((mkRat (255709) 500000))⟩,
    ⟨29, 2, false, ((mkRat (400639) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (112919) 250000))⟩,
    ⟨16, 4, false, ((mkRat (17279) 40000))⟩,
    ⟨30, 10, false, ((mkRat (878467) 1000000))⟩,
    ⟨31, 9, false, ((mkRat (110149) 125000))⟩,
    ⟨17, 12, false, ((mkRat (862131) 1000000))⟩,
    ⟨19, 2, true, ((mkRat (11631) 100000))⟩,
    ⟨20, 11, true, ((mkRat (376101) 500000))⟩,
    ⟨21, 3, true, ((mkRat (48103) 500000))⟩,
    ⟨2, 1, false, ((mkRat (24981) 31250))⟩,
    ⟨3, 3, false, ((mkRat (296793) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (205811) 250000))⟩,
    ⟨4, 10, true, ((mkRat (250459) 500000))⟩,
    ⟨22, 10, false, ((mkRat (878413) 1000000))⟩,
    ⟨23, 9, false, ((mkRat (440553) 500000))⟩,
    ⟨5, 0, false, ((mkRat (19331) 20000))⟩,
    ⟨6, 5, false, ((mkRat (351931) 500000))⟩,
    ⟨24, 13, true, ((mkRat (354011) 1000000))⟩,
    ⟨25, 5, true, ((mkRat (146539) 500000))⟩,
    ⟨26, 7, true, ((mkRat (32567) 250000))⟩,
    ⟨27, 4, true, ((mkRat (24239) 200000))⟩,
    ⟨9, 13, false, ((mkRat (829853) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (320693) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (14961) 20000))⟩,
    ⟨11, 12, true, ((mkRat (256059) 500000))⟩,
    ⟨29, 2, false, ((mkRat (200151) 500000))⟩,
    ⟨15, 9, true, ((mkRat (225887) 500000))⟩,
    ⟨16, 4, false, ((mkRat (53939) 125000))⟩,
    ⟨30, 10, false, ((mkRat (878399) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (431019) 500000))⟩],
    [((mkRat (347) 500), (mkRat (19331) 20000)), ((mkRat (93573) 250000), (mkRat (24981) 31250)), ((mkRat (11631) 100000), (mkRat (200151) 500000)), ((mkRat (48103) 500000), (mkRat (296793) 1000000)), ((mkRat (24239) 200000), (mkRat (53939) 125000)), ((mkRat (146539) 500000), (mkRat (351931) 500000)), ((mkRat (320693) 1000000), (mkRat (14961) 20000)), ((mkRat (32567) 250000), (mkRat (527169) 1000000)), ((mkRat (205811) 250000), 1), ((mkRat (225887) 500000), (mkRat (440553) 500000)), ((mkRat (250459) 500000), (mkRat (878399) 1000000)), ((mkRat (376101) 500000), 1), ((mkRat (256059) 500000), (mkRat (431019) 500000)), ((mkRat (354011) 1000000), (mkRat (829853) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-2233866131) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-164232930983) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-265823438571) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-1332219153) 250000000000)),
    .box (1, 5, 8) true ((mkRat (402244887) 250000000000)),
    .box (1, 6, 7) true ((mkRat (2740908721) 62500000000)),
    .box (1, 6, 8) true ((mkRat (-29875415179) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-10145133617) 125000000000)),
    .box (2, 5, 8) false ((mkRat (5027176293) 250000000000)),
    .box (2, 5, 9) false ((mkRat (17991921377) 250000000000)),
    .box (3, 4, 5) true ((mkRat (1791175723) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-606869941) 12500000000)),
    .box (3, 6, 8) false ((mkRat (22419671019) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-3935014011) 125000000000)),
    .box (4, 6, 7) true ((mkRat (6795862083) 500000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(2, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 6, 8), [9], 5, ((5, 6, 8), true)⟩ false ((mkRat (74824937009) 125000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (86909273) 250000000))),
    (.floor (0, 1, 9) false, ((mkRat (88852473) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (93573) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (440596584257) 500000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (482907711) 625000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (19331) 20000))),
    (.cap (0, 1, 7) false .box, ((mkRat (19331) 20000))),
    (.cap (0, 1, 8) false .box, ((mkRat (16980331069) 20000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4999972131) 15625000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (24981) 31250))),
    (.cap (0, 2, 7) true .box, ((mkRat (11005454493) 15625000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (24981) 31250))),
    (.cap (0, 2, 9) true .box, ((mkRat (20730557793) 31250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49440514007) 50000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (13795316191) 20000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47086911371) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239134157639) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (201508163597) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (193424567867) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (58410562147) 62500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (17515124317) 20000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (33155830721) 50000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (184256595493) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (54172731959) 100000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (30549006497) 50000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (217682810779) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (782193) 1000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (369381896989) 500000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (142125416369) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (317970409951) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (214409269809) 500000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [70, 36, 23], ⟨areaIndex (0, 1, 9), false, ((mkRat (15611) 20000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [89, 41, 48], ⟨areaIndex (4, 6, 7), false, ((mkRat (171183) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [90, 41, 49], ⟨areaIndex (4, 6, 8), false, ((mkRat (596193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [6, 16, 7, 12, 77], ⟨areaIndex (0, 2, 5), true, ((mkRat (28589) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [24, 2, 25, 0, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (58557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [29, 1, 33, 0, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (5329) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [27, 30, 25, 32, 85], ⟨areaIndex (1, 2, 4), true, ((mkRat (55187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [42, 25, 46, 101, 83], ⟨areaIndex (2, 4, 5), true, ((mkRat (102011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [42, 49, 41, 51, 90], ⟨areaIndex (2, 6, 7), true, ((mkRat (57843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [100, 12, 99, 11, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (2149) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [104, 13, 55, 11, 78], ⟨areaIndex (3, 4, 6), true, ((mkRat (137353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [53, 1, 33, 11, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (133863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [42, 30, 102, 32, 93], ⟨areaIndex (1, 2, 4), true, ((mkRat (14551) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [42, 33, 61, 107, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (48177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [61, 21, 17, 64, 96], ⟨areaIndex (0, 7, 8), true, ((mkRat (295407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [51, 108, 61, 27, 89], ⟨areaIndex (1, 7, 8), true, ((mkRat (104997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [42, 65, 103, 62, 96], ⟨areaIndex (2, 7, 9), true, ((mkRat (109971) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [107, 12, 30, 6, 25, 11, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (127337) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 16, 37, 1, 25, 11, 73], ⟨areaIndex (1, 3, 5), true, ((mkRat (167433) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 17, 46, 1, 27, 16, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (12121) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [26, 23, 50, 3, 28, 21, 74], ⟨areaIndex (1, 6, 9), true, ((mkRat (140751) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [106, 23, 54, 3, 34, 14, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (21523) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [40, 23, 60, 9, 52, 14, 82], ⟨areaIndex (2, 3, 9), true, ((mkRat (1572) 15625))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [41, 109, 49, 17, 43, 21, 74], ⟨areaIndex (4, 6, 8), true, ((mkRat (41869) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [53, 2, 18, 113, 15, 30, 77], ⟨areaIndex (1, 5, 8), true, ((mkRat (27751) 200000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 5 9), [112, 36, 47, 108, 44, 114, 83], ⟨areaIndex (4, 5, 9), true, ((mkRat (24833) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [12, 41, 55, 7, 13, 112, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (98501) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [21, 43, 64, 7, 109, 41, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (181281) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [106, 98, 11, 25, 1, 37, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (127469) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [113, 103, 55, 27, 35, 39, 91], ⟨areaIndex (1, 3, 6), true, ((mkRat (125291) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [13, 51, 21, 40, 14, 49, 75], ⟨areaIndex (3, 6, 7), true, ((mkRat (779) 8000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [113, 18, 12, 33, 2, 53, 69], ⟨areaIndex (4, 5, 8), true, ((mkRat (5101) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [106, 121, 11, 35, 1, 55, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (107377) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [11, 66, 53, 22, 18, 57, 79], ⟨areaIndex (4, 6, 9), true, ((mkRat (1137) 8000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [107, 67, 108, 52, 27, 63, 89], ⟨areaIndex (1, 8, 9), true, ((mkRat (6053) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 13, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (284501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [125, 13, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (2267) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [127, 16, 121], ⟨areaIndex (0, 4, 6), true, ((mkRat (149439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [126, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (14401) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [120, 16, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (71333) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [38, 26, 124], ⟨areaIndex (1, 2, 3), true, ((mkRat (311291) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [50, 26, 115], ⟨areaIndex (1, 2, 9), true, ((mkRat (326751) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [60, 116, 129], ⟨areaIndex (1, 3, 8), true, ((mkRat (297463) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [38, 41, 105], ⟨areaIndex (2, 3, 4), true, ((mkRat (323353) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [117, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (17913) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [41, 49, 118], ⟨areaIndex (2, 4, 8), true, ((mkRat (88369) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [41, 50, 128], ⟨areaIndex (2, 4, 9), true, ((mkRat (21) 64))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [111, 52, 67], ⟨areaIndex (2, 7, 8), true, ((mkRat (295971) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [62, 128, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (21) 64))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [68, 25, 98, 2, 11, 106, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (123311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 98, 2, 132, 31, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (5889) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 98, 2, 133, 33, 140], ⟨areaIndex (4, 5, 8), true, ((mkRat (5913) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [68, 25, 98, 2, 134, 34, 141], ⟨areaIndex (4, 5, 9), true, ((mkRat (2889) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [70, 36, 23, 5, 1, 80], ⟨areaIndex (0, 4, 9), false, ((mkRat (190879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [76, 50, 22, 8, 131, 39, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (14961) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [77, 144, 16, 130, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (58219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [77, 144, 16, 130, 77], ⟨areaIndex (0, 3, 5), false, ((mkRat (649189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [151, 55, 121, 13, 4, 137, 119], ⟨areaIndex (1, 6, 8), true, ((mkRat (192759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [151, 55, 121, 13, 11, 144], ⟨areaIndex (3, 4, 6), true, ((mkRat (32313) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 1, false⟩, [79, 56, 122, 13, 69, 71], ⟨areaIndex (0, 1, 6), false, ((mkRat (668593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [81, 146, 19, 16, 21, 143, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (141589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 111, 36, 136, 33, 140, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (2973) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 7, false⟩, [84, 49, 152, 26, 83, 110], ⟨areaIndex (1, 6, 7), false, ((mkRat (11327) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [157, 65, 36, 115, 135, 38, 39], ⟨areaIndex (2, 3, 9), true, ((mkRat (30251) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [87, 55, 45, 38, 107, 106, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (104033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 140, 53, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (12853) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [87, 55, 45, 38, 141, 54, 147], ⟨areaIndex (4, 6, 9), true, ((mkRat (142197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 2, true⟩, [88, 60, 52, 158, 72, 75], ⟨areaIndex (0, 2, 9), false, ((mkRat (604743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [88, 60, 52, 158, 107, 106, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (51391) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [89, 143, 103, 41, 25, 30, 114], ⟨areaIndex (1, 5, 6), true, ((mkRat (5189) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [89, 62, 111, 141, 25, 30, 114], ⟨areaIndex (1, 5, 9), true, ((mkRat (32759) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [90, 160, 49, 41, 42, 142], ⟨areaIndex (2, 6, 7), true, ((mkRat (14713) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [90, 160, 49, 41, 89, 61], ⟨areaIndex (4, 6, 7), false, ((mkRat (652621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 7, 8, true⟩, [90, 160, 49, 41, 92, 94], ⟨areaIndex (6, 7, 8), false, ((mkRat (484301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [167, 65, 62, 161, 42, 166], ⟨areaIndex (2, 7, 9), true, ((mkRat (115669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 139], ⟨areaIndex (2, 3, 9), true, ((mkRat (65089) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [149, 13, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (38211) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [146, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (13353) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [170, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (158089) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 160], ⟨areaIndex (2, 4, 8), true, ((mkRat (12239) 31250))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [45, 166, 155], ⟨areaIndex (2, 5, 7), true, ((mkRat (352293) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 9), [169, 52, 67], ⟨areaIndex (2, 7, 8), true, ((mkRat (301669) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [42, 49, 41, 176, 90], ⟨areaIndex (2, 6, 7), true, ((mkRat (118381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [177, 1, 33, 11, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (136853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [42, 30, 123, 108, 93], ⟨areaIndex (1, 2, 4), true, ((mkRat (120803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [42, 33, 61, 180, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (96877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [42, 65, 178, 62, 167], ⟨areaIndex (2, 7, 9), true, ((mkRat (57883) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [180, 130, 30, 6, 25, 11, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (129293) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 17, 175, 1, 27, 16, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (101231) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [26, 23, 50, 3, 136, 21, 74], ⟨areaIndex (1, 6, 9), true, ((mkRat (9191) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [179, 23, 54, 3, 163, 171, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (113627) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [130, 41, 55, 7, 13, 183, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (49721) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [11, 66, 177, 22, 172, 57, 79], ⟨areaIndex (4, 6, 9), true, ((mkRat (150099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 13, 187], ⟨areaIndex (0, 3, 5), true, ((mkRat (142721) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [145, 16, 187], ⟨areaIndex (0, 4, 6), true, ((mkRat (155111) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [50, 26, 185], ⟨areaIndex (1, 2, 9), true, ((mkRat (5204) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [41, 50, 188], ⟨areaIndex (2, 4, 9), true, ((mkRat (336099) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [182, 52, 67], ⟨areaIndex (2, 7, 8), true, ((mkRat (150883) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [62, 188, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (336099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 150, 2, 190, 159, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (15101) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 150, 2, 172, 33, 174], ⟨areaIndex (4, 5, 8), true, ((mkRat (157933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [154, 164, 187, 2, 11, 179, 153], ⟨areaIndex (3, 4, 5), true, ((mkRat (255827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 1, false⟩, [162, 50, 22, 8, 68, 95], ⟨areaIndex (0, 1, 6), false, ((mkRat (6593) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 4, false⟩, [162, 50, 22, 8, 73, 148], ⟨areaIndex (0, 4, 6), false, ((mkRat (670941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [162, 50, 22, 8, 171, 39, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (31427) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [77, 197, 16, 189, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (58397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [77, 197, 16, 189, 77], ⟨areaIndex (0, 3, 5), false, ((mkRat (39999) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [202, 55, 187, 13, 11, 197], ⟨areaIndex (3, 4, 6), true, ((mkRat (165227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [81, 196, 19, 16, 21, 194, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (142509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 182, 36, 191, 33, 174, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (61359) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [87, 55, 45, 38, 180, 179, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (105301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [87, 55, 45, 38, 191, 186, 165], ⟨areaIndex (1, 6, 9), true, ((mkRat (30857) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 174, 177, 196], ⟨areaIndex (4, 6, 8), true, ((mkRat (223289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [88, 60, 52, 170, 7, 11, 172], ⟨areaIndex (0, 4, 9), true, ((mkRat (211651) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [88, 60, 52, 170, 180, 179, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (103907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [89, 194, 178, 41, 25, 30, 184], ⟨areaIndex (1, 5, 6), true, ((mkRat (104691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [89, 62, 182, 192, 25, 30, 184], ⟨areaIndex (1, 5, 9), true, ((mkRat (135251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [90, 208, 49, 41, 42, 193], ⟨areaIndex (2, 6, 7), true, ((mkRat (118393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [167, 65, 62, 188, 42, 213], ⟨areaIndex (2, 7, 9), true, ((mkRat (115767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 173], ⟨areaIndex (2, 3, 9), true, ((mkRat (8491) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [200, 13, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (77927) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [196, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (343933) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [50, 26, 207], ⟨areaIndex (1, 2, 9), true, ((mkRat (68057) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [215, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (5029) 15625))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 208], ⟨areaIndex (2, 4, 8), true, ((mkRat (409289) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [45, 213, 204], ⟨areaIndex (2, 5, 7), true, ((mkRat (176951) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 205], ⟨areaIndex (3, 4, 8), true, ((mkRat (154359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [222, 1, 33, 11, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (137291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [42, 30, 183, 181, 93], ⟨areaIndex (1, 2, 4), true, ((mkRat (60593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [42, 33, 61, 224, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (48461) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [224, 189, 30, 6, 25, 11, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (32381) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 17, 221, 1, 27, 16, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (4053) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [223, 23, 54, 3, 210, 216, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (114683) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [189, 41, 55, 7, 13, 226, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (9959) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [11, 66, 222, 22, 217, 57, 79], ⟨areaIndex (4, 6, 9), true, ((mkRat (9467) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 13, 229], ⟨areaIndex (0, 3, 5), true, ((mkRat (28559) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [195, 16, 229], ⟨areaIndex (0, 4, 6), true, ((mkRat (156699) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [41, 50, 230], ⟨areaIndex (2, 4, 9), true, ((mkRat (5273) 15625))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [62, 230, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (5273) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 201, 2, 232, 206, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (121387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 201, 2, 217, 33, 220], ⟨areaIndex (4, 5, 8), true, ((mkRat (161273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [68, 25, 201, 2, 209, 210, 233], ⟨areaIndex (4, 5, 9), true, ((mkRat (170463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [198, 211, 229, 2, 11, 223, 203], ⟨areaIndex (3, 4, 5), true, ((mkRat (64839) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [162, 50, 22, 8, 216, 39, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (126633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [77, 238, 16, 231, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (2337) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [77, 238, 16, 231, 77], ⟨areaIndex (0, 3, 5), false, ((mkRat (127291) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [241, 55, 229, 13, 11, 238], ⟨areaIndex (3, 4, 6), true, ((mkRat (166659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [241, 55, 229, 13, 209, 54, 237], ⟨areaIndex (4, 6, 9), true, ((mkRat (152583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [81, 236, 19, 16, 21, 234, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (142667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 214, 36, 218, 33, 220, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (62237) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [87, 55, 45, 38, 224, 223, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (52721) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [87, 55, 45, 38, 218, 228, 212], ⟨areaIndex (1, 6, 9), true, ((mkRat (156943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 220, 222, 236], ⟨areaIndex (4, 6, 8), true, ((mkRat (229163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [88, 60, 52, 215, 7, 11, 217], ⟨areaIndex (0, 4, 9), true, ((mkRat (107583) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [88, 60, 52, 215, 224, 223, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (3251) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [89, 234, 213, 41, 25, 30, 227], ⟨areaIndex (1, 5, 6), true, ((mkRat (104711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [89, 62, 214, 233, 25, 30, 227], ⟨areaIndex (1, 5, 9), true, ((mkRat (135497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 219], ⟨areaIndex (2, 3, 9), true, ((mkRat (136947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [239, 13, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (312633) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [236, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (347273) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [50, 26, 247], ⟨areaIndex (1, 2, 9), true, ((mkRat (342943) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [253, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (322947) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 248], ⟨areaIndex (2, 4, 8), true, ((mkRat (415163) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [41, 50, 243], ⟨areaIndex (2, 4, 9), true, ((mkRat (338583) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [45, 213, 244], ⟨areaIndex (2, 5, 7), true, ((mkRat (17703) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (155237) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [62, 243, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (338583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [261, 1, 33, 11, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (68747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [42, 30, 226, 225, 93], ⟨areaIndex (1, 2, 4), true, ((mkRat (12123) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [42, 33, 61, 264, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (96927) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [264, 231, 30, 6, 25, 11, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (25911) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 17, 260, 1, 27, 16, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (50667) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [263, 23, 54, 3, 250, 254, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (28711) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [231, 41, 55, 7, 13, 266, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (99613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 13, 269], ⟨areaIndex (0, 3, 5), true, ((mkRat (285613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [235, 16, 269], ⟨areaIndex (0, 4, 6), true, ((mkRat (157) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 240, 2, 271, 246, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (60741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 240, 2, 255, 33, 258], ⟨areaIndex (4, 5, 8), true, ((mkRat (81191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [68, 25, 240, 2, 249, 250, 259], ⟨areaIndex (4, 5, 9), true, ((mkRat (85769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [198, 251, 269, 2, 11, 263, 242], ⟨areaIndex (3, 4, 5), true, ((mkRat (259723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [162, 50, 22, 8, 254, 39, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (15847) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [77, 275, 16, 270, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (116859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [77, 275, 16, 270, 77], ⟨areaIndex (0, 3, 5), false, ((mkRat (79511) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [278, 55, 269, 13, 11, 275], ⟨areaIndex (3, 4, 6), true, ((mkRat (166809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [278, 55, 269, 13, 249, 54, 274], ⟨areaIndex (4, 6, 9), true, ((mkRat (76901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [81, 273, 19, 16, 21, 262, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (35699) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 214, 36, 256, 33, 258, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (62529) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [87, 55, 45, 38, 264, 263, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (26371) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [87, 55, 45, 38, 256, 268, 252], ⟨areaIndex (1, 6, 9), true, ((mkRat (39387) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 258, 261, 273], ⟨areaIndex (4, 6, 8), true, ((mkRat (231201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [88, 60, 52, 253, 7, 11, 255], ⟨areaIndex (0, 4, 9), true, ((mkRat (27041) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [88, 60, 52, 253, 264, 263, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (104069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [89, 262, 213, 41, 25, 30, 267], ⟨areaIndex (1, 5, 6), true, ((mkRat (104713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [89, 62, 214, 259, 25, 30, 267], ⟨areaIndex (1, 5, 9), true, ((mkRat (33911) 250000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 257], ⟨areaIndex (2, 3, 9), true, ((mkRat (34289) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [276, 13, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (39097) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [273, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (174191) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [50, 26, 284], ⟨areaIndex (1, 2, 9), true, ((mkRat (85887) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [290, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (80789) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 285], ⟨areaIndex (2, 4, 8), true, ((mkRat (417201) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [41, 50, 280], ⟨areaIndex (2, 4, 9), true, ((mkRat (169901) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [45, 213, 281], ⟨areaIndex (2, 5, 7), true, ((mkRat (354189) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 282], ⟨areaIndex (3, 4, 8), true, ((mkRat (155529) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [62, 280, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (169901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [298, 1, 33, 11, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (137561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [42, 30, 266, 265, 93], ⟨areaIndex (1, 2, 4), true, ((mkRat (30309) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [42, 33, 61, 301, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (3029) 31250))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [301, 270, 30, 6, 25, 11, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (3239) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 17, 297, 1, 27, 16, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (202683) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [300, 23, 54, 3, 287, 291, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (57439) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [270, 41, 55, 7, 13, 303, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (3113) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 13, 306], ⟨areaIndex (0, 3, 5), true, ((mkRat (17851) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [272, 16, 306], ⟨areaIndex (0, 4, 6), true, ((mkRat (157049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 277, 2, 308, 283, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (243) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 277, 2, 292, 33, 295], ⟨areaIndex (4, 5, 8), true, ((mkRat (162761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [68, 25, 277, 2, 286, 287, 296], ⟨areaIndex (4, 5, 9), true, ((mkRat (171993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [198, 288, 306, 2, 11, 300, 279], ⟨areaIndex (3, 4, 5), true, ((mkRat (259793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [162, 50, 22, 8, 291, 39, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (63399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [77, 312, 16, 307, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (5843) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [77, 312, 16, 307, 77], ⟨areaIndex (0, 3, 5), false, ((mkRat (318009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [315, 55, 306, 13, 11, 312], ⟨areaIndex (3, 4, 6), true, ((mkRat (166837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [315, 55, 306, 13, 286, 54, 311], ⟨areaIndex (4, 6, 9), true, ((mkRat (30843) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [81, 310, 19, 16, 21, 299, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (17867) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 214, 36, 293, 33, 295, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (125261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [87, 55, 45, 38, 301, 300, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (105497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [87, 55, 45, 38, 293, 305, 289], ⟨areaIndex (1, 6, 9), true, ((mkRat (157699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 295, 298, 310], ⟨areaIndex (4, 6, 8), true, ((mkRat (2319) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [88, 60, 52, 290, 7, 11, 292], ⟨areaIndex (0, 4, 9), true, ((mkRat (433427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [88, 60, 52, 290, 301, 300, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (1301) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [89, 299, 213, 41, 25, 30, 304], ⟨areaIndex (1, 5, 6), true, ((mkRat (52357) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [89, 62, 214, 296, 25, 30, 304], ⟨areaIndex (1, 5, 9), true, ((mkRat (135803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 294], ⟨areaIndex (2, 3, 9), true, ((mkRat (34299) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [313, 13, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (156399) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [310, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (348761) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [50, 26, 321], ⟨areaIndex (1, 2, 9), true, ((mkRat (343699) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [327, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (80799) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 322], ⟨areaIndex (2, 4, 8), true, ((mkRat (4179) 10000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [41, 50, 317], ⟨areaIndex (2, 4, 9), true, ((mkRat (68043) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [45, 213, 318], ⟨areaIndex (2, 5, 7), true, ((mkRat (354329) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 319], ⟨areaIndex (3, 4, 8), true, ((mkRat (311261) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [62, 317, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (68043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [335, 1, 33, 11, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (27517) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [42, 30, 303, 302, 93], ⟨areaIndex (1, 2, 4), true, ((mkRat (121237) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [338, 307, 30, 6, 25, 11, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (129561) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 17, 334, 1, 27, 16, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (202699) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [337, 23, 54, 3, 324, 328, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (57443) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [307, 41, 55, 7, 13, 339, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (99617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [55, 13, 342], ⟨areaIndex (0, 3, 5), true, ((mkRat (285617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [309, 16, 342], ⟨areaIndex (0, 4, 6), true, ((mkRat (314117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 314, 2, 344, 320, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (3797) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 314, 2, 329, 33, 332], ⟨areaIndex (4, 5, 8), true, ((mkRat (162891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [68, 25, 314, 2, 323, 324, 333], ⟨areaIndex (4, 5, 9), true, ((mkRat (10759) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [198, 325, 342, 2, 11, 337, 316], ⟨areaIndex (3, 4, 5), true, ((mkRat (51963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [162, 50, 22, 8, 328, 39, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (126801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [77, 348, 16, 343, 77], ⟨areaIndex (0, 3, 5), false, ((mkRat (158999) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [350, 55, 342, 13, 323, 54, 347], ⟨areaIndex (4, 6, 9), true, ((mkRat (9647) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [81, 346, 19, 16, 21, 336, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (17873) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 214, 36, 330, 33, 332, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (125331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [87, 55, 45, 38, 338, 337, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (105501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [87, 55, 45, 38, 330, 341, 326], ⟨areaIndex (1, 6, 9), true, ((mkRat (157757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 332, 335, 346], ⟨areaIndex (4, 6, 8), true, ((mkRat (11607) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [88, 60, 52, 327, 338, 337, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (26021) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [89, 62, 214, 333, 25, 30, 340], ⟨areaIndex (1, 5, 9), true, ((mkRat (135861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 331], ⟨areaIndex (2, 3, 9), true, ((mkRat (34301) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [349, 13, 21], ⟨areaIndex (0, 3, 7), true, ((mkRat (312801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [345, 16, 342], ⟨areaIndex (0, 4, 6), true, ((mkRat (314121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [346, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (348891) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [50, 26, 355], ⟨areaIndex (1, 2, 9), true, ((mkRat (343757) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [359, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (80801) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 356], ⟨areaIndex (2, 4, 8), true, ((mkRat (20907) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [41, 50, 351], ⟨areaIndex (2, 4, 9), true, ((mkRat (5318) 15625))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [45, 213, 352], ⟨areaIndex (2, 5, 7), true, ((mkRat (354377) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 353], ⟨areaIndex (3, 4, 8), true, ((mkRat (311331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [368, 1, 33, 11, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (137593) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [25, 17, 367, 1, 27, 16, 73], ⟨areaIndex (1, 5, 7), true, ((mkRat (40541) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [369, 23, 54, 3, 357, 360, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (114889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 314, 2, 361, 354, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (24301) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 314, 2, 362, 33, 365], ⟨areaIndex (4, 5, 8), true, ((mkRat (32587) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 214, 36, 363, 33, 365, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (25071) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [87, 55, 45, 38, 338, 369, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (52751) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [87, 55, 45, 38, 363, 371, 358], ⟨areaIndex (1, 6, 9), true, ((mkRat (157779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 365, 368, 373], ⟨areaIndex (4, 6, 8), true, ((mkRat (116111) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [89, 62, 214, 366, 25, 30, 370], ⟨areaIndex (1, 5, 9), true, ((mkRat (135881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 364], ⟨areaIndex (2, 3, 9), true, ((mkRat (27441) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [372, 16, 342], ⟨areaIndex (0, 4, 6), true, ((mkRat (157061) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [373, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (69787) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [50, 26, 376], ⟨areaIndex (1, 2, 9), true, ((mkRat (343779) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [379, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (64641) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 377], ⟨areaIndex (2, 4, 8), true, ((mkRat (209111) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 374], ⟨areaIndex (3, 4, 8), true, ((mkRat (62271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [68, 25, 314, 2, 380, 375, 41], ⟨areaIndex (4, 5, 6), true, ((mkRat (60753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 314, 2, 381, 33, 384], ⟨areaIndex (4, 5, 8), true, ((mkRat (3259) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 214, 36, 382, 33, 384, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (125363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [87, 55, 45, 38, 382, 371, 378], ⟨areaIndex (1, 6, 9), true, ((mkRat (157787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 384, 385, 387], ⟨areaIndex (4, 6, 8), true, ((mkRat (929) 4000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [168, 67, 66, 65, 38, 39, 383], ⟨areaIndex (2, 3, 9), true, ((mkRat (68603) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [386, 16, 342], ⟨areaIndex (0, 4, 6), true, ((mkRat (314123) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [387, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (6979) 20000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [50, 26, 389], ⟨areaIndex (1, 2, 9), true, ((mkRat (343787) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [391, 52, 60], ⟨areaIndex (2, 3, 8), true, ((mkRat (161603) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 390], ⟨areaIndex (2, 4, 8), true, ((mkRat (1673) 4000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 388], ⟨areaIndex (3, 4, 8), true, ((mkRat (311363) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [6, 388, 11, 52, 7, 60, 86], ⟨areaIndex (0, 8, 9), true, ((mkRat (174239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [23, 398, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (360239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 314, 2, 393, 33, 396], ⟨areaIndex (4, 5, 8), true, ((mkRat (32591) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [83, 214, 36, 394, 33, 396, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (25073) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 396, 397, 400], ⟨areaIndex (4, 6, 8), true, ((mkRat (232259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [400, 16, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (69791) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [41, 49, 402], ⟨areaIndex (2, 4, 8), true, ((mkRat (418259) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [54, 60, 401], ⟨areaIndex (3, 4, 8), true, ((mkRat (62273) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [21, 404, 64, 7, 399, 41, 89], ⟨areaIndex (0, 6, 8), true, ((mkRat (203079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [49, 8, 406], ⟨areaIndex (0, 2, 8), true, ((mkRat (389079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [68, 25, 314, 2, 403, 33, 404], ⟨areaIndex (4, 5, 8), true, ((mkRat (162957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [87, 55, 45, 38, 404, 405, 408], ⟨areaIndex (4, 6, 8), true, ((mkRat (232263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 8, false⟩, [90, 409, 49, 41, 75, 403], ⟨areaIndex (0, 6, 8), false, ((mkRat (567813) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 407 (0, 2, 8) true, [((mkRat (-389079) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 15 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 395 (2, 3, 8) true, [((mkRat (-161603) 500000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 42 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 404 (2, 4, 8) false, [((mkRat (-418259) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 33 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 54 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 343 (0, 3, 5) true, [((mkRat (-285617) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 13 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 16 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 36 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 41 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 49 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 52 (2, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 11]), (1, [1, 13]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (3049) 10000)), ⟨.record 21, (mkRat (93) 1000)⟩, ⟨.record 64, (mkRat (279) 1000)⟩, ⟨.record 61, (mkRat (93) 1000)⟩, ⟨.record 392, (mkRat (314123) 1000000)⟩, ⟨.record 410, (mkRat (567813) 1000000)⟩, ⟨.record 403, (mkRat (69791) 200000)⟩, ⟨.record 97, (mkRat (596193) 1000000)⟩⟩, true, ⟨.record 199, (mkRat (670941) 1000000)⟩⟩, [((mkRat (323761) 250000), [3, 7]), ((mkRat (-670941) 1000000), [3, 11]), ((mkRat (-323761) 250000), [6]), ((mkRat (323761) 250000), [6, 11]), ((mkRat (-323761) 250000), [7, 10]), ((mkRat (670941) 1000000), [10])]⟩,
    ⟨.endpoint 58 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 61 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 10 (0, 2, 9) true, [((mkRat (-279) 1000), []), (1, [1, 13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .baryQX, [((mkRat (-593) 500), []), (1, [2, 3]), (-1, [2, 3, 12]), (-1, [2, 10]), (1, [2, 10, 12]), ((mkRat (93) 1000), [3]), (-1, [3, 11]), (1, [3, 11, 12]), ((mkRat (1093) 1000), [10]), (-1, [10, 12]), (1, [11]), (-1, [11, 12]), (1, [12])]⟩],
    [⟨0, 2, true, ((mkRat (58169) 500000))⟩,
    ⟨1, 1, true, ((mkRat (389079) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (30091) 40000))⟩,
    ⟨3, 3, true, ((mkRat (48109) 500000))⟩,
    ⟨4, 1, false, ((mkRat (794193) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (29479) 100000))⟩,
    ⟨5, 8, true, ((mkRat (825037) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (514477) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (965777) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (701299) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (354129) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (74929) 250000))⟩,
    ⟨11, 7, true, ((mkRat (32577) 250000))⟩,
    ⟨12, 4, true, ((mkRat (60919) 500000))⟩,
    ⟨13, 13, false, ((mkRat (103677) 125000))⟩,
    ⟨14, 6, true, ((mkRat (327691) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (46599) 62500))⟩,
    ⟨16, 12, true, ((mkRat (263243) 500000))⟩,
    ⟨17, 9, true, ((mkRat (113147) 250000))⟩,
    ⟨18, 4, false, ((mkRat (3349) 8000))⟩,
    ⟨19, 7, false, ((mkRat (129521) 250000))⟩,
    ⟨0, 2, true, ((mkRat (117099) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (188561) 250000))⟩,
    ⟨3, 3, true, ((mkRat (19259) 200000))⟩,
    ⟨4, 1, false, ((mkRat (392571) 500000))⟩,
    ⟨5, 8, true, ((mkRat (165021) 200000))⟩,
    ⟨6, 10, true, ((mkRat (257277) 500000))⟩,
    ⟨20, 10, false, ((mkRat (439137) 500000))⟩,
    ⟨21, 9, false, ((mkRat (881071) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (38591) 40000))⟩,
    ⟨8, 5, false, ((mkRat (174153) 250000))⟩,
    ⟨9, 13, true, ((mkRat (177397) 500000))⟩,
    ⟨22, 13, true, ((mkRat (355349) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (74971) 250000))⟩,
    ⟨11, 7, true, ((mkRat (32843) 250000))⟩,
    ⟨12, 4, true, ((mkRat (121877) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (827707) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (41299) 125000))⟩,
    ⟨15, 6, false, ((mkRat (740393) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (263333) 500000))⟩,
    ⟨23, 2, false, ((mkRat (400243) 1000000))⟩,
    ⟨17, 9, true, ((mkRat (453679) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (413263) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (53867) 62500))⟩,
    ⟨0, 2, true, ((mkRat (118449) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (188737) 250000))⟩,
    ⟨3, 3, true, ((mkRat (19279) 200000))⟩,
    ⟨4, 1, false, ((mkRat (98133) 125000))⟩,
    ⟨5, 8, true, ((mkRat (825203) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (257327) 500000))⟩,
    ⟨20, 10, false, ((mkRat (878053) 1000000))⟩,
    ⟨21, 9, false, ((mkRat (881023) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (482203) 500000))⟩,
    ⟨8, 5, false, ((mkRat (348113) 500000))⟩,
    ⟨9, 13, true, ((mkRat (178063) 500000))⟩,
    ⟨10, 5, true, ((mkRat (300053) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (66067) 500000))⟩,
    ⟨12, 4, true, ((mkRat (121923) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (206873) 250000))⟩,
    ⟨14, 6, true, ((mkRat (82611) 250000))⟩,
    ⟨15, 6, false, ((mkRat (740241) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (526799) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (25011) 62500))⟩,
    ⟨17, 9, true, ((mkRat (226877) 500000))⟩,
    ⟨18, 4, false, ((mkRat (413101) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (215397) 250000))⟩],
    [((mkRat (347) 500), (mkRat (482203) 500000)), ((mkRat (389079) 1000000), (mkRat (98133) 125000)), ((mkRat (118449) 1000000), (mkRat (25011) 62500)), ((mkRat (19279) 200000), (mkRat (29479) 100000)), ((mkRat (121923) 1000000), (mkRat (413101) 1000000)), ((mkRat (300053) 1000000), (mkRat (348113) 500000)), ((mkRat (82611) 250000), (mkRat (740241) 1000000)), ((mkRat (66067) 500000), (mkRat (129521) 250000)), ((mkRat (825203) 1000000), 1), ((mkRat (226877) 500000), (mkRat (881023) 1000000)), ((mkRat (257327) 500000), (mkRat (878053) 1000000)), ((mkRat (188737) 250000), 1), ((mkRat (526799) 1000000), (mkRat (215397) 250000)), ((mkRat (178063) 500000), (mkRat (206873) 250000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmmmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-177174383) 15625000000)),
    .box (0, 4, 6) false ((mkRat (-4442950441) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-7071565833) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-15254693237) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-2738208513) 500000000000)),
    .box (1, 6, 7) true ((mkRat (16336764169) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-7465200321) 100000000000)),
    .box (2, 4, 9) false ((mkRat (20916420369) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-54848190033) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-546286219) 40000000000)),
    .box (2, 5, 9) false ((mkRat (5918139069) 125000000000)),
    .box (3, 4, 5) true ((mkRat (587598217) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-8066081091) 125000000000)),
    .box (3, 6, 8) false ((mkRat (28624904969) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-12098383929) 250000000000)),
    .box (4, 5, 9) true ((mkRat (18293303587) 250000000000)),
    .box (4, 6, 7) true ((mkRat (118516497) 250000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(2, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 6, 8), [9], 5, ((5, 6, 8), true)⟩ false ((mkRat (588578916661) 1000000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)], ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (89292469) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (389079) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (5512700731) 6250000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (47320026999) 62500000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (482203) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (482203) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (423399790759) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (2454404463) 7812500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (98133) 125000))),
    (.cap (0, 2, 7) true .box, ((mkRat (86457430059) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (98133) 125000))),
    (.cap (0, 2, 9) true .box, ((mkRat (20301068109) 31250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197716421729) 200000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (681784342573) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (469519874177) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (95626038317) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (40263989377) 50000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (191618422221) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (74487595583) 100000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (111203461) 250000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (931963425743) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (437371574767) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (18841105917) 50000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (654186694491) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (5687860253) 7812500000))),
    (.cap (2, 3, 5) true .box, ((mkRat (266124251801) 500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (23841870673) 40000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (217195583933) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (390829) 500000))),
    (.cap (2, 5, 7) false .box, ((mkRat (733886504779) 1000000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (11078816829) 20000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (629438364079) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (106744388967) 250000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [66, 34, 22], ⟨areaIndex (0, 1, 9), false, ((mkRat (389203) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [88, 39, 46], ⟨areaIndex (4, 6, 7), false, ((mkRat (682783) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [89, 39, 47], ⟨areaIndex (4, 6, 8), false, ((mkRat (297829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 15, 6, 11, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (23711) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [23, 2, 24, 0, 64], ⟨areaIndex (1, 3, 5), true, ((mkRat (119517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [28, 1, 31, 0, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (106859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [26, 29, 24, 30, 84], ⟨areaIndex (1, 2, 4), true, ((mkRat (2797) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [40, 24, 44, 100, 81], ⟨areaIndex (2, 4, 5), true, ((mkRat (102747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [37, 101, 35, 40, 85], ⟨areaIndex (2, 5, 7), true, ((mkRat (279077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [40, 47, 39, 49, 89], ⟨areaIndex (2, 6, 7), true, ((mkRat (23153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [99, 11, 98, 10, 65], ⟨areaIndex (3, 4, 5), true, ((mkRat (70111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [104, 12, 53, 10, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (69721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [51, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (26817) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [40, 29, 101, 30, 92], ⟨areaIndex (1, 2, 4), true, ((mkRat (117719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [40, 31, 57, 107, 89], ⟨areaIndex (1, 4, 7), true, ((mkRat (1509) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [57, 20, 16, 60, 95], ⟨areaIndex (0, 7, 8), true, ((mkRat (237) 800))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [49, 108, 57, 26, 88], ⟨areaIndex (1, 7, 8), true, ((mkRat (13163) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [40, 61, 103, 58, 95], ⟨areaIndex (2, 7, 9), true, ((mkRat (22059) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [107, 11, 29, 5, 24, 10, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (1601) 12500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [23, 15, 35, 1, 24, 10, 69], ⟨areaIndex (1, 3, 5), true, ((mkRat (42647) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [24, 16, 102, 1, 26, 15, 69], ⟨areaIndex (1, 5, 7), true, ((mkRat (49371) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [25, 22, 48, 3, 27, 20, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (143333) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [106, 22, 52, 3, 32, 13, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (26917) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [38, 22, 56, 8, 50, 13, 78], ⟨areaIndex (2, 3, 9), true, ((mkRat (101557) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [39, 109, 47, 16, 41, 20, 70], ⟨areaIndex (4, 6, 8), true, ((mkRat (85331) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [39, 22, 48, 16, 42, 20, 70], ⟨areaIndex (4, 6, 9), true, ((mkRat (143333) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [51, 2, 17, 113, 14, 29, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (139677) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 5 9), [112, 34, 45, 108, 42, 114, 81], ⟨areaIndex (4, 5, 9), true, ((mkRat (100813) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [11, 39, 53, 6, 12, 112, 85], ⟨areaIndex (0, 5, 6), true, ((mkRat (1017) 10000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [106, 97, 10, 24, 1, 35, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (32111) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [113, 103, 53, 26, 33, 37, 90], ⟨areaIndex (1, 3, 6), true, ((mkRat (126639) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [12, 49, 20, 38, 13, 47, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (6197) 62500))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [113, 17, 11, 31, 2, 51, 65], ⟨areaIndex (4, 5, 8), true, ((mkRat (103159) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [107, 63, 108, 50, 26, 59, 88], ⟨areaIndex (1, 8, 9), true, ((mkRat (97229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [53, 12, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (2877) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [125, 12, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (8911) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [126, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (289159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [121, 15, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (286813) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 124], ⟨areaIndex (1, 2, 3), true, ((mkRat (312639) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [48, 25, 115], ⟨areaIndex (1, 2, 9), true, ((mkRat (329333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [56, 116, 127], ⟨areaIndex (1, 3, 8), true, ((mkRat (297897) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 39, 105], ⟨areaIndex (2, 3, 4), true, ((mkRat (162721) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [117, 50, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (287557) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [39, 47, 118], ⟨areaIndex (2, 4, 8), true, ((mkRat (178331) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [39, 48, 119], ⟨areaIndex (2, 4, 9), true, ((mkRat (329333) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [111, 50, 63], ⟨areaIndex (2, 7, 8), true, ((mkRat (59259) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [58, 119, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (329333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [64, 24, 97, 2, 10, 106, 135], ⟨areaIndex (3, 4, 5), true, ((mkRat (249463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 97, 2, 130, 31, 137], ⟨areaIndex (4, 5, 8), true, ((mkRat (149481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 97, 2, 131, 32, 138], ⟨areaIndex (4, 5, 9), true, ((mkRat (36459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 1, false⟩, [72, 48, 21, 7, 64, 94], ⟨areaIndex (0, 1, 6), false, ((mkRat (26557) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [72, 48, 21, 7, 129, 37, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (120507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 141, 15, 128, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (121979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 141, 15, 128, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (16153) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [147, 53, 122, 12, 4, 134, 120], ⟨areaIndex (1, 6, 8), true, ((mkRat (97943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [147, 53, 122, 12, 10, 141], ⟨areaIndex (3, 4, 6), true, ((mkRat (162863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 142, 18, 15, 20, 140, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (70887) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 111, 34, 133, 31, 137, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (11931) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 7, false⟩, [82, 47, 148, 25, 81, 110], ⟨areaIndex (1, 6, 7), false, ((mkRat (722601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [152, 61, 34, 115, 132, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (121267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [86, 53, 43, 36, 107, 106, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (104497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 137, 51, 142], ⟨areaIndex (4, 6, 8), true, ((mkRat (26039) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 9, true⟩, [86, 53, 43, 36, 138, 52, 143], ⟨areaIndex (4, 6, 9), true, ((mkRat (71763) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 2, true⟩, [87, 56, 50, 153, 68, 71], ⟨areaIndex (0, 2, 9), false, ((mkRat (589099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 153, 107, 106, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (103267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 2, 4, false⟩, [87, 56, 50, 153, 85, 89], ⟨areaIndex (2, 4, 9), false, ((mkRat (651333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [88, 140, 103, 39, 24, 29, 114], ⟨areaIndex (1, 5, 6), true, ((mkRat (13023) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [88, 58, 111, 138, 24, 29, 114], ⟨areaIndex (1, 5, 9), true, ((mkRat (132607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [89, 155, 47, 39, 40, 139], ⟨areaIndex (2, 6, 7), true, ((mkRat (117823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [89, 155, 47, 39, 88, 57], ⟨areaIndex (4, 6, 7), false, ((mkRat (325493) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 7, 8, true⟩, [89, 155, 47, 39, 91, 93], ⟨areaIndex (6, 7, 8), false, ((mkRat (472929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [159, 156, 48, 39, 6, 9], ⟨areaIndex (0, 2, 6), true, ((mkRat (95391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [163, 61, 58, 156, 40, 162], ⟨areaIndex (2, 7, 9), true, ((mkRat (115977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [164, 63, 62, 61, 36, 37, 136], ⟨areaIndex (2, 3, 9), true, ((mkRat (131259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 4, 8, false⟩, [164, 63, 62, 61, 96, 93], ⟨areaIndex (4, 8, 9), false, ((mkRat (222677) 500000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 6, 8, false⟩, [164, 63, 62, 61, 164], ⟨areaIndex (6, 8, 9), false, ((mkRat (286929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [48, 165, 21], ⟨areaIndex (0, 2, 9), true, ((mkRat (281391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [145, 12, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (306507) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [142, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (335481) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [167, 50, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (317259) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 155], ⟨areaIndex (2, 4, 8), true, ((mkRat (49289) 125000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 162, 150], ⟨areaIndex (2, 5, 7), true, ((mkRat (352597) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 9), [166, 50, 63], ⟨areaIndex (2, 7, 8), true, ((mkRat (301977) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 151], ⟨areaIndex (3, 4, 8), true, ((mkRat (30531) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [39, 170, 48, 6, 159], ⟨areaIndex (0, 2, 6), true, ((mkRat (23933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [40, 47, 39, 176, 89], ⟨areaIndex (2, 6, 7), true, ((mkRat (118499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [177, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (137123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [40, 29, 123, 108, 92], ⟨areaIndex (1, 2, 4), true, ((mkRat (61123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [40, 31, 57, 181, 89], ⟨areaIndex (1, 4, 7), true, ((mkRat (19423) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [40, 61, 179, 58, 163], ⟨areaIndex (2, 7, 9), true, ((mkRat (116073) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [181, 128, 29, 5, 24, 10, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (32623) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [24, 16, 175, 1, 26, 15, 69], ⟨areaIndex (1, 5, 7), true, ((mkRat (103097) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [25, 22, 48, 3, 133, 20, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (150101) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [180, 22, 52, 3, 158, 171, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (113929) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [128, 39, 53, 6, 12, 184, 85], ⟨areaIndex (0, 5, 6), true, ((mkRat (1289) 12500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [180, 188, 10, 160, 1, 53, 65], ⟨areaIndex (4, 5, 6), true, ((mkRat (23783) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [10, 62, 177, 21, 172, 54, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (4713) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [48, 178, 21], ⟨areaIndex (0, 2, 9), true, ((mkRat (70433) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [53, 12, 188], ⟨areaIndex (0, 3, 5), true, ((mkRat (1807) 6250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [189, 15, 188], ⟨areaIndex (0, 4, 6), true, ((mkRat (63007) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [48, 25, 186], ⟨areaIndex (1, 2, 9), true, ((mkRat (336101) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [39, 48, 190], ⟨areaIndex (2, 4, 9), true, ((mkRat (21051) 62500))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [183, 50, 63], ⟨areaIndex (2, 7, 8), true, ((mkRat (302073) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [58, 190, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (21051) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [64, 24, 146, 2, 193, 154, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (977) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 146, 2, 172, 31, 174], ⟨areaIndex (4, 5, 8), true, ((mkRat (39949) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [144, 160, 188, 2, 10, 180, 149], ⟨areaIndex (3, 4, 5), true, ((mkRat (12881) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 0, 1, false⟩, [157, 48, 21, 178, 64, 94], ⟨areaIndex (0, 1, 6), false, ((mkRat (652161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [157, 48, 21, 178, 171, 37, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (25341) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 200, 15, 192, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (61269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 200, 15, 192, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (637963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [204, 53, 188, 12, 10, 200], ⟨areaIndex (3, 4, 6), true, ((mkRat (83067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 199, 18, 15, 20, 197, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (71319) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 183, 34, 194, 31, 174, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (123067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [86, 53, 43, 36, 181, 180, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (105819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [86, 53, 43, 36, 194, 187, 161], ⟨areaIndex (1, 6, 9), true, ((mkRat (39003) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 174, 177, 199], ⟨areaIndex (4, 6, 8), true, ((mkRat (113099) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [87, 56, 50, 167, 6, 10, 172], ⟨areaIndex (0, 4, 9), true, ((mkRat (429121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 167, 181, 180, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (104447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [88, 197, 179, 39, 24, 29, 185], ⟨areaIndex (1, 5, 6), true, ((mkRat (105117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [88, 58, 183, 195, 24, 29, 185], ⟨areaIndex (1, 5, 9), true, ((mkRat (136883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [89, 210, 47, 39, 40, 196], ⟨areaIndex (2, 6, 7), true, ((mkRat (11851) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [159, 190, 48, 39, 6, 191], ⟨areaIndex (0, 2, 6), true, ((mkRat (95781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [163, 61, 58, 190, 40, 215], ⟨areaIndex (2, 7, 9), true, ((mkRat (4643) 40000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [164, 63, 62, 61, 36, 37, 173], ⟨areaIndex (2, 3, 9), true, ((mkRat (137099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [48, 216, 21], ⟨areaIndex (0, 2, 9), true, ((mkRat (281781) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [202, 12, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (62541) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [199, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (86449) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 25, 209], ⟨areaIndex (1, 2, 9), true, ((mkRat (85503) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [218, 50, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (323099) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 210], ⟨areaIndex (2, 4, 8), true, ((mkRat (206099) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 215, 206], ⟨areaIndex (2, 5, 7), true, ((mkRat (88537) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (309067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [39, 219, 48, 6, 159], ⟨areaIndex (0, 2, 6), true, ((mkRat (23947) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [226, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (137557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [40, 29, 184, 182, 92], ⟨areaIndex (1, 2, 4), true, ((mkRat (7667) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [40, 31, 57, 229, 89], ⟨areaIndex (1, 4, 7), true, ((mkRat (19433) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [229, 192, 29, 5, 24, 10, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (327) 2500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [24, 16, 225, 1, 26, 15, 69], ⟨areaIndex (1, 5, 7), true, ((mkRat (206377) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [228, 22, 52, 3, 212, 220, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (115027) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [192, 39, 53, 6, 12, 231, 85], ⟨areaIndex (0, 5, 6), true, ((mkRat (5167) 50000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [10, 60, 226, 20, 221, 202, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (339329) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [10, 62, 226, 21, 221, 54, 75], ⟨areaIndex (4, 6, 9), true, ((mkRat (15221) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [48, 227, 21], ⟨areaIndex (0, 2, 9), true, ((mkRat (70447) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [53, 12, 234], ⟨areaIndex (0, 3, 5), true, ((mkRat (14467) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [198, 15, 234], ⟨areaIndex (0, 4, 6), true, ((mkRat (63693) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [39, 48, 236], ⟨areaIndex (2, 4, 9), true, ((mkRat (33821) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [64, 24, 203, 2, 239, 208, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (122769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 203, 2, 221, 31, 224], ⟨areaIndex (4, 5, 8), true, ((mkRat (8163) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 203, 2, 211, 212, 240], ⟨areaIndex (4, 5, 9), true, ((mkRat (173041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 213, 234, 2, 10, 228, 205], ⟨areaIndex (3, 4, 5), true, ((mkRat (65407) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [157, 48, 21, 227, 220, 37, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (31921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 244, 15, 238, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (981) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 244, 15, 238, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (126791) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [247, 53, 234, 12, 10, 244], ⟨areaIndex (3, 4, 6), true, ((mkRat (41943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [247, 53, 234, 12, 211, 52, 243], ⟨areaIndex (4, 6, 9), true, ((mkRat (3081) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 242, 18, 15, 20, 235, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (8933) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 217, 34, 222, 31, 224, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (31213) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [86, 53, 43, 36, 229, 228, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (10597) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [86, 53, 43, 36, 222, 233, 214], ⟨areaIndex (1, 6, 9), true, ((mkRat (158507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 224, 226, 242], ⟨areaIndex (4, 6, 8), true, ((mkRat (232233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [87, 56, 50, 218, 6, 10, 221], ⟨areaIndex (0, 4, 9), true, ((mkRat (436217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 218, 229, 228, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (104581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [88, 235, 215, 39, 24, 29, 232], ⟨areaIndex (1, 5, 6), true, ((mkRat (6571) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [88, 58, 217, 240, 24, 29, 232], ⟨areaIndex (1, 5, 9), true, ((mkRat (8571) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [159, 249, 48, 39, 6, 237], ⟨areaIndex (0, 2, 6), true, ((mkRat (95789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [164, 63, 62, 61, 36, 37, 223], ⟨areaIndex (2, 3, 9), true, ((mkRat (17281) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [215, 259, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (307299) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [48, 259, 21], ⟨areaIndex (0, 2, 9), true, ((mkRat (281789) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [245, 12, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (78421) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [242, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (17463) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 25, 253], ⟨areaIndex (1, 2, 9), true, ((mkRat (344507) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [260, 50, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (40531) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 254], ⟨areaIndex (2, 4, 8), true, ((mkRat (418233) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 48, 249], ⟨areaIndex (2, 4, 9), true, ((mkRat (6801) 20000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 215, 250], ⟨areaIndex (2, 5, 7), true, ((mkRat (177219) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (77713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [270, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (137763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [40, 29, 231, 230, 92], ⟨areaIndex (1, 2, 4), true, ((mkRat (12273) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [40, 31, 57, 272, 89], ⟨areaIndex (1, 4, 7), true, ((mkRat (24293) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [272, 238, 29, 5, 24, 10, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (65423) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [24, 16, 269, 1, 26, 15, 69], ⟨areaIndex (1, 5, 7), true, ((mkRat (51603) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [271, 22, 52, 3, 256, 263, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (57599) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [238, 39, 53, 6, 12, 274, 85], ⟨areaIndex (0, 5, 6), true, ((mkRat (51687) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [10, 60, 270, 20, 264, 245, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (170169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [53, 12, 277], ⟨areaIndex (0, 3, 5), true, ((mkRat (144687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [241, 15, 277], ⟨areaIndex (0, 4, 6), true, ((mkRat (319143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [64, 24, 246, 2, 280, 252, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (61439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 246, 2, 264, 31, 267], ⟨areaIndex (4, 5, 8), true, ((mkRat (164427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 246, 2, 255, 256, 268], ⟨areaIndex (4, 5, 9), true, ((mkRat (1089) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 257, 277, 2, 10, 271, 248], ⟨areaIndex (3, 4, 5), true, ((mkRat (262027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [157, 48, 21, 259, 263, 37, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (63919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 284, 15, 279, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (61319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 284, 15, 279, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (158389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [287, 53, 277, 12, 10, 284], ⟨areaIndex (3, 4, 6), true, ((mkRat (167937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [287, 53, 277, 12, 255, 52, 283], ⟨areaIndex (4, 6, 9), true, ((mkRat (77653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 282, 18, 15, 20, 278, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (28609) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 217, 34, 265, 31, 267, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (62727) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [86, 53, 43, 36, 272, 271, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (3313) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [86, 53, 43, 36, 265, 276, 258], ⟨areaIndex (1, 6, 9), true, ((mkRat (79549) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 267, 270, 282], ⟨areaIndex (4, 6, 8), true, ((mkRat (234359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [87, 56, 50, 260, 6, 10, 264], ⟨areaIndex (0, 4, 9), true, ((mkRat (2193) 5000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 260, 272, 271, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (52311) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [88, 278, 215, 39, 24, 29, 275], ⟨areaIndex (1, 5, 6), true, ((mkRat (5257) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [88, 58, 217, 268, 24, 29, 275], ⟨areaIndex (1, 5, 9), true, ((mkRat (13739) 100000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [164, 63, 62, 61, 36, 37, 266], ⟨areaIndex (2, 3, 9), true, ((mkRat (69237) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [285, 12, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (156919) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [282, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (350427) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 25, 293], ⟨areaIndex (1, 2, 9), true, ((mkRat (172549) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [299, 50, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (162237) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 294], ⟨areaIndex (2, 4, 8), true, ((mkRat (420359) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 48, 289], ⟨areaIndex (2, 4, 9), true, ((mkRat (170653) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 215, 290], ⟨areaIndex (2, 5, 7), true, ((mkRat (70911) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 291], ⟨areaIndex (3, 4, 8), true, ((mkRat (155727) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [58, 289, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (170653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [307, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (137833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [40, 29, 274, 273, 92], ⟨areaIndex (1, 2, 4), true, ((mkRat (61369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [40, 31, 57, 310, 89], ⟨areaIndex (1, 4, 7), true, ((mkRat (97173) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [310, 279, 29, 5, 24, 10, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (32713) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [24, 16, 306, 1, 26, 15, 69], ⟨areaIndex (1, 5, 7), true, ((mkRat (8257) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [309, 22, 52, 3, 296, 300, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (23047) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [279, 39, 53, 6, 12, 312, 85], ⟨areaIndex (0, 5, 6), true, ((mkRat (103379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [53, 12, 315], ⟨areaIndex (0, 3, 5), true, ((mkRat (289379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [281, 15, 315], ⟨areaIndex (0, 4, 6), true, ((mkRat (319257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [64, 24, 286, 2, 317, 292, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (1229) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 286, 2, 301, 31, 304], ⟨areaIndex (4, 5, 8), true, ((mkRat (164831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 286, 2, 295, 296, 305], ⟨areaIndex (4, 5, 9), true, ((mkRat (87359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 297, 315, 2, 10, 309, 288], ⟨areaIndex (3, 4, 5), true, ((mkRat (32763) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [157, 48, 21, 259, 300, 37, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (127863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [73, 321, 15, 316, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (1533) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 321, 15, 316, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (633479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [324, 53, 315, 12, 10, 321], ⟨areaIndex (3, 4, 6), true, ((mkRat (5249) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [324, 53, 315, 12, 295, 52, 320], ⟨areaIndex (4, 6, 9), true, ((mkRat (155733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 319, 18, 15, 20, 308, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (143157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 217, 34, 302, 31, 304, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (62833) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [86, 53, 43, 36, 310, 309, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (106029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [86, 53, 43, 36, 302, 314, 298], ⟨areaIndex (1, 6, 9), true, ((mkRat (15927) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 304, 307, 319], ⟨areaIndex (4, 6, 8), true, ((mkRat (235099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [87, 56, 50, 299, 6, 10, 301], ⟨areaIndex (0, 4, 9), true, ((mkRat (439403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 299, 310, 309, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (20927) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [88, 308, 215, 39, 24, 29, 313], ⟨areaIndex (1, 5, 6), true, ((mkRat (105141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [88, 58, 217, 305, 24, 29, 313], ⟨areaIndex (1, 5, 9), true, ((mkRat (137559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [164, 63, 62, 61, 36, 37, 303], ⟨areaIndex (2, 3, 9), true, ((mkRat (69259) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [322, 12, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (313863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [319, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (350831) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 25, 330], ⟨areaIndex (1, 2, 9), true, ((mkRat (34527) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [336, 50, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (162259) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 331], ⟨areaIndex (2, 4, 8), true, ((mkRat (421099) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 48, 326], ⟨areaIndex (2, 4, 9), true, ((mkRat (341733) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 215, 327], ⟨areaIndex (2, 5, 7), true, ((mkRat (354667) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 328], ⟨areaIndex (3, 4, 8), true, ((mkRat (155833) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [58, 326, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (341733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [344, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (137857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [40, 29, 312, 311, 92], ⟨areaIndex (1, 2, 4), true, ((mkRat (6137) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [347, 316, 29, 5, 24, 10, 65], ⟨areaIndex (2, 4, 5), true, ((mkRat (130853) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [24, 16, 343, 1, 26, 15, 69], ⟨areaIndex (1, 5, 7), true, ((mkRat (206439) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [346, 22, 52, 3, 333, 337, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (28811) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [316, 39, 53, 6, 12, 348, 85], ⟨areaIndex (0, 5, 6), true, ((mkRat (5169) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [53, 12, 351], ⟨areaIndex (0, 3, 5), true, ((mkRat (14469) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [318, 15, 351], ⟨areaIndex (0, 4, 6), true, ((mkRat (3991) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [64, 24, 323, 2, 353, 329, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (24581) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 323, 2, 338, 31, 341], ⟨areaIndex (4, 5, 8), true, ((mkRat (41243) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 323, 2, 332, 333, 342], ⟨areaIndex (4, 5, 9), true, ((mkRat (174879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 334, 351, 2, 10, 346, 325], ⟨areaIndex (3, 4, 5), true, ((mkRat (131063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [157, 48, 21, 259, 337, 37, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (127867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 357, 15, 352, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (633457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [359, 53, 351, 12, 10, 357], ⟨areaIndex (3, 4, 6), true, ((mkRat (167977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [359, 53, 351, 12, 332, 52, 356], ⟨areaIndex (4, 6, 9), true, ((mkRat (155877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 217, 34, 339, 31, 341, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (6287) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [86, 53, 43, 36, 347, 346, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (53017) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [86, 53, 43, 36, 339, 350, 335], ⟨areaIndex (1, 6, 9), true, ((mkRat (31867) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 341, 344, 355], ⟨areaIndex (4, 6, 8), true, ((mkRat (235357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [87, 56, 50, 336, 6, 10, 338], ⟨areaIndex (0, 4, 9), true, ((mkRat (439681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 336, 347, 346, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (104639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [88, 345, 215, 39, 24, 29, 349], ⟨areaIndex (1, 5, 6), true, ((mkRat (105143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 5, false⟩, [88, 58, 217, 342, 24, 29, 349], ⟨areaIndex (1, 5, 9), true, ((mkRat (6881) 50000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [164, 63, 62, 61, 36, 37, 340], ⟨areaIndex (2, 3, 9), true, ((mkRat (138527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [358, 12, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (313867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [354, 15, 351], ⟨areaIndex (0, 4, 6), true, ((mkRat (63857) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [355, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (87743) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 25, 364], ⟨areaIndex (1, 2, 9), true, ((mkRat (69067) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [370, 50, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (324527) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 365], ⟨areaIndex (2, 4, 8), true, ((mkRat (421357) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 48, 361], ⟨areaIndex (2, 4, 9), true, ((mkRat (341877) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 362], ⟨areaIndex (3, 4, 8), true, ((mkRat (15587) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [378, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (68933) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [379, 22, 52, 3, 367, 371, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (115247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [64, 24, 323, 2, 372, 363, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (61453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 323, 2, 373, 31, 376], ⟨areaIndex (4, 5, 8), true, ((mkRat (165021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 323, 2, 366, 367, 377], ⟨areaIndex (4, 5, 9), true, ((mkRat (87467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 368, 351, 2, 10, 379, 360], ⟨areaIndex (3, 4, 5), true, ((mkRat (32767) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 384, 15, 352, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (633447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [385, 53, 351, 12, 10, 384], ⟨areaIndex (3, 4, 6), true, ((mkRat (167981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [385, 53, 351, 12, 366, 52, 383], ⟨areaIndex (4, 6, 9), true, ((mkRat (155927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 217, 34, 374, 31, 376, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (62883) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [86, 53, 43, 36, 347, 379, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (21207) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 9, true⟩, [86, 53, 43, 36, 374, 380, 369], ⟨areaIndex (1, 6, 9), true, ((mkRat (159359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 376, 378, 382], ⟨areaIndex (4, 6, 8), true, ((mkRat (117723) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [87, 56, 50, 370, 6, 10, 373], ⟨areaIndex (0, 4, 9), true, ((mkRat (219889) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 370, 347, 379, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (327) 3125))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [164, 63, 62, 61, 36, 37, 375], ⟨areaIndex (2, 3, 9), true, ((mkRat (138529) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [381, 15, 351], ⟨areaIndex (0, 4, 6), true, ((mkRat (159643) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [382, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (351021) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [48, 25, 390], ⟨areaIndex (1, 2, 9), true, ((mkRat (345359) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 391], ⟨areaIndex (2, 4, 8), true, ((mkRat (210723) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 48, 387], ⟨areaIndex (2, 4, 9), true, ((mkRat (341927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 388], ⟨areaIndex (3, 4, 8), true, ((mkRat (155883) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [58, 387, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (341927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [400, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (137869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [64, 24, 323, 2, 395, 389, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (122907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 323, 2, 396, 31, 398], ⟨areaIndex (4, 5, 8), true, ((mkRat (165037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 323, 2, 392, 393, 399], ⟨areaIndex (4, 5, 9), true, ((mkRat (174953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 368, 351, 2, 10, 402, 386], ⟨areaIndex (3, 4, 5), true, ((mkRat (131069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 406, 15, 352, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (126689) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [407, 53, 351, 12, 10, 406], ⟨areaIndex (3, 4, 6), true, ((mkRat (83991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [407, 53, 351, 12, 392, 52, 405], ⟨areaIndex (4, 6, 9), true, ((mkRat (19493) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 404, 18, 15, 20, 401, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (35807) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [81, 217, 34, 397, 31, 398, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (5031) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 398, 400, 404], ⟨areaIndex (4, 6, 8), true, ((mkRat (235477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [87, 56, 50, 394, 6, 10, 396], ⟨areaIndex (0, 4, 9), true, ((mkRat (439811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [87, 56, 50, 394, 347, 402, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (104641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [404, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (351037) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 412], ⟨areaIndex (2, 4, 8), true, ((mkRat (421477) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [39, 48, 409], ⟨areaIndex (2, 4, 9), true, ((mkRat (42743) 125000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [43, 215, 410], ⟨areaIndex (2, 5, 7), true, ((mkRat (177369) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 56, 411], ⟨areaIndex (3, 4, 8), true, ((mkRat (12471) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [58, 409, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (42743) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [419, 1, 31, 10, 77], ⟨areaIndex (1, 3, 4), true, ((mkRat (13787) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [24, 16, 418, 1, 26, 15, 69], ⟨areaIndex (1, 5, 7), true, ((mkRat (206447) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [421, 22, 52, 3, 414, 371, 76], ⟨areaIndex (1, 3, 9), true, ((mkRat (7203) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 411, 10, 50, 6, 56, 85], ⟨areaIndex (0, 8, 9), true, ((mkRat (178437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [22, 424, 63], ⟨areaIndex (0, 7, 8), true, ((mkRat (364437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 323, 2, 415, 31, 416], ⟨areaIndex (4, 5, 8), true, ((mkRat (165043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [64, 24, 323, 2, 413, 414, 417], ⟨areaIndex (4, 5, 9), true, ((mkRat (2187) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 368, 351, 2, 10, 421, 408], ⟨areaIndex (3, 4, 5), true, ((mkRat (262139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [73, 428, 15, 352, 73], ⟨areaIndex (0, 3, 5), false, ((mkRat (158361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [429, 53, 351, 12, 413, 52, 427], ⟨areaIndex (4, 6, 9), true, ((mkRat (3119) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [86, 53, 43, 36, 416, 419, 426], ⟨areaIndex (4, 6, 8), true, ((mkRat (7359) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [88, 420, 215, 39, 24, 29, 422], ⟨areaIndex (1, 5, 6), true, ((mkRat (13143) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 1, 3, false⟩, [159, 430, 48, 39, 79, 421, 423], ⟨areaIndex (1, 3, 6), false, ((mkRat (248011) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [426, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (351043) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [39, 47, 431], ⟨areaIndex (2, 4, 8), true, ((mkRat (26343) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [58, 430, 61], ⟨areaIndex (4, 6, 7), true, ((mkRat (6839) 20000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [20, 435, 60, 6, 425, 39, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (104539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 8, true⟩, [64, 24, 323, 2, 434, 31, 435], ⟨areaIndex (4, 5, 8), true, ((mkRat (33009) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [77, 438, 18, 15, 20, 436, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (143231) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    .endpoint 11 false,
    .physical ⟨.top .innerX, [((mkRat (907) 1000), []), (-1, [2]), (1, [2, 12]), (-1, [12])]⟩,
    .physical ⟨.top .baryQX, [((mkRat (-593) 500), []), (1, [2, 3]), (-1, [2, 3, 12]), (-1, [2, 10]), (1, [2, 10, 12]), ((mkRat (93) 1000), [3]), (-1, [3, 11]), (1, [3, 11, 12]), ((mkRat (1093) 1000), [10]), (-1, [10, 12]), (1, [11]), (-1, [11, 12]), (1, [12])]⟩,
    .physical ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    .endpoint 5 true,
    .endpoint 7 true,
    .physical ⟨.endpoint 259 (0, 2, 6) true, [((mkRat (-95789) 1000000), []), (1, [1, 7])]⟩,
    .physical ⟨.endpoint 261 (0, 2, 7) true, [((mkRat (-307299) 1000000), []), (1, [1, 9])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 262 (0, 2, 9) true, [((mkRat (-281789) 1000000), []), (1, [1, 13])]⟩,
    .physical ⟨.endpoint 10 (0, 3, 4) true, [((mkRat (737299269) 6250000000), []), (-1, [2, 3])]⟩,
    .physical ⟨.endpoint 12 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    .endpoint 3 true,
    .physical ⟨.endpoint 15 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 0 true,
    .endpoint 9 false,
    .endpoint 10 true,
    .physical ⟨.endpoint 434 (0, 4, 8) false, [((mkRat (-351043) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    .physical ⟨.endpoint 77 (0, 4, 8) false, [((mkRat (40263989377) 50000000000), []), (1, [3, 11]), (-1, [10])]⟩,
    .physical ⟨.endpoint 351 (0, 5, 6) false, [((mkRat (-5169) 50000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 18 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    .endpoint 0 false,
    .endpoint 1 true,
    .endpoint 6 true,
    .physical ⟨.endpoint 20 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    .endpoint 1 false,
    .endpoint 2 false,
    .endpoint 3 false,
    .endpoint 4 true,
    .endpoint 11 true,
    .physical ⟨.endpoint 437 (0, 6, 8) true, [((mkRat (-104539) 500000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    .physical ⟨.endpoint 21 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    .physical ⟨.endpoint 80 (1, 2, 4) true, [((mkRat (111203461) 250000000), []), (1, [0, 1]), (-1, [0, 3]), (-1, [1])]⟩,
    .physical ⟨.endpoint 24 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .endpoint 5 false,
    .physical ⟨.endpoint 433 (1, 3, 6) false, [((mkRat (248011) 500000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 29 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 2 true,
    .endpoint 10 false,
    .physical ⟨.endpoint 83 (1, 4, 7) false, [((mkRat (18841105917) 50000000000), []), (-1, [0, 3]), (1, [0, 8]), (1, [3, 9]), (-1, [8])]⟩,
    .physical ⟨.endpoint 31 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 4 false,
    .endpoint 9 true,
    .physical ⟨.endpoint 432 (1, 5, 6) true, [((mkRat (-13143) 125000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    .physical ⟨.endpoint 39 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    .physical ⟨.endpoint 43 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 47 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    .endpoint 6 false,
    .endpoint 8 true,
    .endpoint 13 false,
    .physical ⟨.endpoint 48 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩,
    .endpoint 7 false,
    .physical ⟨.endpoint 50 (2, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 11]), (1, [1, 13]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 52 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 53 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    .physical ⟨.endpoint 56 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 403 (4, 5, 6) true, [((mkRat (-122907) 1000000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    .physical ⟨.endpoint 57 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.endpoint 168 (4, 8, 9) false, [((mkRat (222677) 500000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    .physical ⟨.endpoint 439 (5, 6, 7) true, [((mkRat (-143231) 1000000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    .physical ⟨.endpoint 60 (6, 7, 8) true, [((mkRat (-279) 1000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.endpoint 61 (6, 7, 9) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [6, 13]), (-1, [7, 8]), (1, [7, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.endpoint 62 (6, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [6, 13]), (1, [7, 10]), (-1, [7, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 169 (6, 8, 9) false, [((mkRat (286929) 1000000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.endpoint 63 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 2, 6, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 6]), (1, [1, 7])]⟩,
    .physical ⟨.relation (.quad (0, 2, 3, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (0, 2, 7, 9) [6] false), [((mkRat (-449) 1000), []), (1, [1, 9]), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.relation (.quad (0, 3, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (2, 3, 7, 4) [6, 9] true), [((mkRat (-93) 125), []), (-1, [1]), (1, [1, 2]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (2, 3, 8, 4) [6, 9] true), [((mkRat (-93) 125), []), (-1, [1]), (1, [1, 2]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (2, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 11]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (3, 7, 4, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (-1, [7]), (1, [8]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (3, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    .endpoint 12 true,
    .endpoint 12 false,
    .endpoint 13 true], [(14, [0, 1]), (6, [2, 1]), (51, [3]), (237, [4, 5]), (10, [4, 6]), (76, [7, 1]), (21, [8, 9]), (15, [10, 9]), (2, [11, 1]), (138, [12, 13]), (142, [14, 15]), (7, [14, 16]), (10, [14, 17]), (3, [18, 1]), (5, [19, 9]), (15, [20, 9]), (24, [21, 22]), (40, [21, 23]), (49, [21, 24]), (24, [25]), (7, [25, 15]), (6, [25, 26]), (13, [25, 27]), (78, [25, 28]), (38, [25, 29]), (3, [25, 5]), (47, [25, 16]), (662, [25, 17]), (61, [25, 30]), (185, [31, 9]), (55, [32, 27]), (46, [32, 16]), (7, [33, 1]), (35, [34, 26]), (39, [34, 27]), (4, [34, 28]), (3, [34, 29]), (59, [34, 35]), (53, [34, 6]), (51, [34, 17]), (6, [36, 9]), (500, [37]), (39, [37, 23]), (38, [37, 38]), (13, [37, 28]), (6, [37, 29]), (6, [37, 5]), (9, [37, 6]), (10, [37, 39]), (22, [37, 30]), (2, [40, 1]), (11, [41, 23]), (14, [41, 27]), (114, [41, 13]), (32, [41, 42]), (36, [41, 35]), (12, [41, 43]), (58, [44, 5]), (15, [44, 9]), (1000, [45]), (13, [45, 15]), (122, [45, 23]), (77, [45, 27]), (51, [45, 13]), (3, [45, 42]), (103, [45, 16]), (18, [45, 39]), (201, [45, 30]), (42, [46, 22]), (14, [46, 13]), (58, [46, 5]), (3, [46, 16]), (14, [46, 39]), (8, [47, 15]), (728, [47, 48]), (77, [47, 49]), (524, [47, 50]), (588, [51]), (35, [51, 23]), (72, [51, 27]), (96, [51, 52]), (15, [51, 49]), (272, [51, 30]), (74, [53, 23]), (188, [53, 27]), (24, [53, 28]), (332, [53, 52]), (28, [53, 17]), (102, [54, 26]), (6, [54, 13]), (14, [54, 43]), (215, [55]), (1, [55, 15]), (4, [55, 23]), (5, [55, 49]), (3, [55, 16]), (30, [55, 17]), (683, [56]), (78, [56, 23]), (24, [56, 28]), (24, [56, 49]), (10, [56, 16]), (28, [56, 17]), (3, [57, 9]), (35, [58, 29]), (43, [58, 16]), (10, [59, 9]), (2, [60, 13]), (7, [61, 22]), (4, [61, 23]), (35, [61, 42]), (3, [61, 35]), (36, [61, 43]), (205, [61, 50]), (406, [62]), (6, [62, 38]), (12, [62, 43]), (106, [62, 30]), (35, [63, 23]), (11, [63, 27]), (96, [63, 52]), (243, [63, 43]), (15, [64, 9]), (8, [65, 38]), (168, [65, 6]), (2, [66, 9]), (10, [67, 13]), (2, [68, 9]), (15, [69, 27]), (5, [70, 9]), (38, [71, 1]), (1, [72, 1]), (23, [73, 27]), (5, [74, 27]), (4, [74, 13]), (3, [74, 5]), (728, [74, 24]), (96, [74, 6]), (13, [75, 1]), (1, [76, 22]), (4, [76, 26]), (13, [76, 43]), (4, [15, 26, 26]), (4, [22, 23, 27]), (2, [22, 23, 13]), (4, [15, 26, 17]), (1, [22, 38, 13]), (1, [22, 27, 39]), (5, [22, 13, 13]), (1, [22, 13, 43]), (12, [22, 13, 39]), (2, [22, 28, 1]), (1, [22, 42, 9]), (3, [22, 24, 9]), (1, [23, 23, 27]), (1, [26, 26, 38]), (11, [26, 26, 35]), (13, [26, 26, 52]), (17, [23, 23, 16]), (17, [26, 26, 43]), (7, [23, 26, 1]), (20, [23, 23, 50]), (10, [23, 27, 5]), (7, [23, 27, 16]), (8, [23, 27, 39]), (14, [26, 27, 1]), (17, [23, 27, 77]), (49, [23, 27, 50]), (1, [23, 13, 16]), (2, [26, 28, 1]), (5, [23, 13, 50]), (3, [26, 29, 1]), (1, [23, 5, 16]), (123, [23, 24, 16]), (74, [23, 48, 1]), (14, [23, 52, 9]), (10, [26, 52, 1]), (4, [26, 9, 43]), (7, [23, 9, 30]), (3, [26, 17, 1]), (2, [26, 1, 78]), (6, [27, 13, 6]), (1, [27, 13, 43]), (2, [38, 13, 39]), (4, [27, 13, 78]), (2, [27, 42, 1]), (3, [27, 5, 39]), (1, [38, 24, 9]), (3, [38, 48, 17]), (2, [27, 6, 39]), (1, [27, 9, 43]), (2, [27, 9, 17]), (2, [27, 9, 1]), (2, [27, 9, 78]), (1, [27, 9, 79]), (4, [27, 16, 39]), (1, [27, 39, 39]), (4, [27, 39, 78]), (30, [38, 17, 50]), (5, [27, 39, 50]), (17, [38, 1, 78]), (1, [13, 13, 35]), (3, [13, 28, 1]), (3, [13, 29, 16]), (2, [13, 5, 48]), (1, [13, 5, 16]), (5, [13, 6, 9]), (8, [13, 6, 16]), (2, [13, 6, 39]), (16, [28, 6, 1]), (1, [28, 49, 1]), (1, [13, 9, 79]), (1, [13, 16, 39]), (6, [28, 16, 1]), (1, [28, 1, 78]), (1, [29, 24, 16]), (1, [5, 9, 39]), (3, [24, 9, 30]), (3, [24, 16, 17]), (6, [6, 9, 39]), (1, [9, 43, 79]), (1, [16, 16, 17]), (2, [16, 16, 77]), (12, [16, 17, 50]), (6, [16, 1, 78])]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]

def bittt_node_rmpppmmmmpppmmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmmmmStage0SignData1 = some bittt_node_rmpppmmmmpppmmmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts1 bittt_node_rmpppmmmmpppmmmmmmmStage0SignData2 = some bittt_node_rmpppmmmmpppmmmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts2 bittt_node_rmpppmmmmpppmmmmmmmStage0SignData3 = some bittt_node_rmpppmmmmpppmmmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts3 bittt_node_rmpppmmmmpppmmmmmmmStage0SignData4 = some bittt_node_rmpppmmmmpppmmmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts4 bittt_node_rmpppmmmmpppmmmmmmmStage0SignData5 = some bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmmmmStage0.signs = some bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmmStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Signs4_checked (bittt_node_rmpppmmmmpppmmmmmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds11_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds (88,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds8_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds9_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds10_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds11_checked]

def bittt_node_rmpppmmmmpppmmmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (172411461) 500000000))⟩,
    ⟨19, true, ((mkRat (79554261) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (339207) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (27473425251) 31250000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (23319688601) 25000000000))⟩,
    ⟨13, false, ((mkRat (97367) 100000))⟩,
    ⟨17, false, ((mkRat (97367) 100000))⟩,
    ⟨18, false, ((mkRat (85826381591) 100000000000))⟩,
    ⟨23, false, ((mkRat (23996524079) 62500000000))⟩,
    ⟨24, false, ((mkRat (239503) 250000))⟩,
    ⟨27, false, ((mkRat (105582742023) 125000000000))⟩,
    ⟨28, false, ((mkRat (239503) 250000))⟩,
    ⟨34, false, ((mkRat (247682331241) 250000000000))⟩,
    ⟨35, false, ((mkRat (742140286147) 1000000000000))⟩,
    ⟨38, false, ((mkRat (951770999179) 1000000000000))⟩,
    ⟨47, false, ((mkRat (240317327329) 250000000000))⟩,
    ⟨48, false, ((mkRat (202646095921) 250000000000))⟩,
    ⟨78, false, ((mkRat (798510625651) 1000000000000))⟩,
    ⟨127, false, ((mkRat (235616756621) 250000000000))⟩,
    ⟨157, false, ((mkRat (167960405277) 250000000000))⟩,
    ⟨234, false, ((mkRat (189615183907) 250000000000))⟩,
    ⟨235, false, ((mkRat (292847287211) 500000000000))⟩,
    ⟨238, false, ((mkRat (80686225631) 125000000000))⟩,
    ⟨247, false, ((mkRat (437829010859) 500000000000))⟩,
    ⟨248, false, ((mkRat (157193) 200000))⟩,
    ⟨257, false, ((mkRat (384922028601) 500000000000))⟩,
    ⟨278, false, ((mkRat (74607483239) 125000000000))⟩,
    ⟨457, false, ((mkRat (319275218971) 500000000000))⟩,
    ⟨478, false, ((mkRat (93447623061) 200000000000))⟩,
    ⟨68, false, ((mkRat (579771) 1000000))⟩,
    ⟨467, false, ((mkRat (689659) 1000000))⟩,
    ⟨468, false, ((mkRat (119993) 200000))⟩,
    ⟨25, true, ((mkRat (52127) 500000))⟩,
    ⟨135, true, ((mkRat (97009) 1000000))⟩,
    ⟨134, true, ((mkRat (13179) 125000))⟩,
    ⟨124, true, ((mkRat (5447) 50000))⟩,
    ⟨245, true, ((mkRat (100731) 1000000))⟩,
    ⟨267, true, ((mkRat (115131) 1000000))⟩,
    ⟨345, true, ((mkRat (58901) 500000))⟩,
    ⟨346, true, ((mkRat (124931) 1000000))⟩,
    ⟨134, true, ((mkRat (33219) 250000))⟩,
    ⟨124, true, ((mkRat (57873) 500000))⟩,
    ⟨147, true, ((mkRat (95813) 1000000))⟩,
    ⟨78, true, ((mkRat (293297) 1000000))⟩,
    ⟨178, true, ((mkRat (52117) 500000))⟩,
    ⟨279, true, ((mkRat (10911) 100000))⟩,
    ⟨245, true, ((mkRat (126021) 1000000))⟩,
    ⟨135, true, ((mkRat (17439) 125000))⟩,
    ⟨157, true, ((mkRat (6473) 40000))⟩,
    ⟨239, true, ((mkRat (48741) 500000))⟩,
    ⟨468, true, ((mkRat (139423) 1000000))⟩,
    ⟨68, true, ((mkRat (84429) 500000))⟩,
    ⟨136, true, ((mkRat (3623) 31250))⟩,
    ⟨458, true, ((mkRat (93273) 1000000))⟩,
    ⟨456, true, ((mkRat (52773) 500000))⟩,
    ⟨169, true, ((mkRat (16641) 125000))⟩,
    ⟨469, true, ((mkRat (140427) 1000000))⟩,
    ⟨46, true, ((mkRat (145773) 500000))⟩,
    ⟨48, true, ((mkRat (279273) 1000000))⟩,
    ⟨123, true, ((mkRat (18871) 62500))⟩,
    ⟨167, false, ((mkRat (734337) 1000000))⟩,
    ⟨129, true, ((mkRat (39891) 125000))⟩,
    ⟨234, true, ((mkRat (310931) 1000000))⟩,
    ⟨238, true, ((mkRat (141741) 500000))⟩,
    ⟨248, true, ((mkRat (325423) 1000000))⟩,
    ⟨249, true, ((mkRat (326427) 1000000))⟩,
    ⟨278, true, ((mkRat (29511) 100000))⟩,
    ⟨467, true, ((mkRat (326427) 1000000))⟩,
    ⟨345, true, ((mkRat (28129) 125000))⟩,
    ⟨456, true, ((mkRat (22559) 200000))⟩,
    ⟨458, true, ((mkRat (27491) 200000))⟩,
    ⟨249, false, ((mkRat (664927) 1000000))⟩,
    ⟨35, false, ((mkRat (336349) 500000))⟩,
    ⟨346, true, ((mkRat (38163) 250000))⟩,
    ⟨16, false, ((mkRat (338487) 500000))⟩,
    ⟨46, false, ((mkRat (682707) 1000000))⟩,
    ⟨567, true, ((mkRat (141121) 1000000))⟩,
    ⟨489, true, ((mkRat (57967) 500000))⟩,
    ⟨239, true, ((mkRat (5973) 50000))⟩,
    ⟨146, true, ((mkRat (102943) 1000000))⟩,
    ⟨468, true, ((mkRat (11861) 62500))⟩,
    ⟨29, false, ((mkRat (184319) 250000))⟩,
    ⟨149, true, ((mkRat (51011) 500000))⟩,
    ⟨156, true, ((mkRat (100309) 1000000))⟩,
    ⟨159, true, ((mkRat (1854) 15625))⟩,
    ⟨267, true, ((mkRat (117037) 1000000))⟩,
    ⟨467, false, ((mkRat (164357) 250000))⟩,
    ⟨678, false, ((mkRat (510899) 1000000))⟩,
    ⟨367, true, ((mkRat (59507) 500000))⟩,
    ⟨279, true, ((mkRat (114729) 1000000))⟩,
    ⟨19, true, ((mkRat (14661) 40000))⟩,
    ⟨239, true, ((mkRat (127673) 1000000))⟩,
    ⟨16, true, ((mkRat (286309) 1000000))⟩,
    ⟨37, true, ((mkRat (152507) 500000))⟩,
    ⟨46, true, ((mkRat (59759) 200000))⟩,
    ⟨48, true, ((mkRat (64691) 200000))⟩,
    ⟨238, true, ((mkRat (313673) 1000000))⟩,
    ⟨248, true, ((mkRat (11743) 31250))⟩,
    ⟨257, true, ((mkRat (175579) 500000))⟩,
    ⟨278, true, ((mkRat (300729) 1000000))⟩,
    ⟨348, true, ((mkRat (150967) 500000))⟩,
    ⟨267, true, ((mkRat (58851) 500000))⟩,
    ⟨134, true, ((mkRat (33877) 250000))⟩,
    ⟨124, true, ((mkRat (7499) 62500))⟩,
    ⟨147, true, ((mkRat (19263) 200000))⟩,
    ⟨178, true, ((mkRat (3337) 31250))⟩,
    ⟨279, true, ((mkRat (114823) 1000000))⟩,
    ⟨245, true, ((mkRat (25447) 200000))⟩,
    ⟨157, true, ((mkRat (16883) 100000))⟩,
    ⟨135, true, ((mkRat (157633) 1000000))⟩,
    ⟨139, true, ((mkRat (7039) 62500))⟩,
    ⟨169, true, ((mkRat (5337) 40000))⟩,
    ⟨469, true, ((mkRat (36753) 250000))⟩,
    ⟨129, true, ((mkRat (12777) 40000))⟩,
    ⟨249, true, ((mkRat (83253) 250000))⟩,
    ⟨278, true, ((mkRat (300823) 1000000))⟩,
    ⟨467, true, ((mkRat (83253) 250000))⟩,
    ⟨456, true, ((mkRat (114629) 1000000))⟩,
    ⟨458, true, ((mkRat (30053) 200000))⟩,
    ⟨345, true, ((mkRat (4961) 20000))⟩,
    ⟨367, true, ((mkRat (119743) 1000000))⟩,
    ⟨35, false, ((mkRat (8121) 12500))⟩,
    ⟨136, true, ((mkRat (121909) 1000000))⟩,
    ⟨169, true, ((mkRat (18729) 125000))⟩,
    ⟨346, true, ((mkRat (32271) 200000))⟩,
    ⟨567, true, ((mkRat (141877) 1000000))⟩,
    ⟨489, true, ((mkRat (120903) 1000000))⟩,
    ⟨146, true, ((mkRat (52017) 500000))⟩,
    ⟨468, true, ((mkRat (42031) 200000))⟩,
    ⟨149, true, ((mkRat (25753) 250000))⟩,
    ⟨156, true, ((mkRat (101053) 1000000))⟩,
    ⟨159, true, ((mkRat (60919) 500000))⟩,
    ⟨267, true, ((mkRat (117713) 1000000))⟩,
    ⟨279, true, ((mkRat (4593) 40000))⟩,
    ⟨19, true, ((mkRat (371173) 1000000))⟩,
    ⟨239, true, ((mkRat (133169) 1000000))⟩,
    ⟨16, true, ((mkRat (287053) 1000000))⟩,
    ⟨27, true, ((mkRat (303713) 1000000))⟩,
    ⟨37, true, ((mkRat (305743) 1000000))⟩,
    ⟨46, true, ((mkRat (300629) 1000000))⟩,
    ⟨48, true, ((mkRat (67253) 200000))⟩,
    ⟨129, true, ((mkRat (41979) 125000))⟩,
    ⟨238, true, ((mkRat (319169) 1000000))⟩,
    ⟨248, true, ((mkRat (79231) 200000))⟩,
    ⟨257, true, ((mkRat (35259) 100000))⟩,
    ⟨348, true, ((mkRat (306903) 1000000))⟩,
    ⟨134, true, ((mkRat (68039) 500000))⟩,
    ⟨124, true, ((mkRat (120267) 1000000))⟩,
    ⟨147, true, ((mkRat (24087) 250000))⟩,
    ⟨245, true, ((mkRat (31829) 250000))⟩,
    ⟨157, true, ((mkRat (168969) 1000000))⟩,
    ⟨135, true, ((mkRat (31881) 200000))⟩,
    ⟨139, true, ((mkRat (113071) 1000000))⟩,
    ⟨469, true, ((mkRat (148749) 1000000))⟩,
    ⟨249, true, ((mkRat (334749) 1000000))⟩,
    ⟨467, true, ((mkRat (334749) 1000000))⟩,
    ⟨456, true, ((mkRat (57467) 500000))⟩,
    ⟨458, true, ((mkRat (153257) 1000000))⟩,
    ⟨345, true, ((mkRat (250469) 1000000))⟩,
    ⟨367, true, ((mkRat (23967) 200000))⟩,
    ⟨35, false, ((mkRat (647261) 1000000))⟩,
    ⟨136, true, ((mkRat (122619) 1000000))⟩,
    ⟨169, true, ((mkRat (30283) 200000))⟩,
    ⟨346, true, ((mkRat (81153) 500000))⟩,
    ⟨567, true, ((mkRat (35519) 250000))⟩,
    ⟨489, true, ((mkRat (61457) 500000))⟩,
    ⟨156, true, ((mkRat (50571) 500000))⟩,
    ⟨146, true, ((mkRat (104169) 1000000))⟩,
    ⟨468, true, ((mkRat (108111) 500000))⟩,
    ⟨149, true, ((mkRat (20627) 200000))⟩,
    ⟨159, true, ((mkRat (122041) 1000000))⟩,
    ⟨19, true, ((mkRat (185823) 500000))⟩,
    ⟨239, true, ((mkRat (13417) 100000))⟩,
    ⟨16, true, ((mkRat (143571) 500000))⟩,
    ⟨37, true, ((mkRat (61167) 200000))⟩,
    ⟨46, true, ((mkRat (150467) 500000))⟩,
    ⟨48, true, ((mkRat (339257) 1000000))⟩,
    ⟨129, true, ((mkRat (67483) 200000))⟩,
    ⟨238, true, ((mkRat (32017) 100000))⟩,
    ⟨248, true, ((mkRat (201111) 500000))⟩,
    ⟨257, true, ((mkRat (352789) 1000000))⟩,
    ⟨348, true, ((mkRat (154457) 500000))⟩,
    ⟨134, true, ((mkRat (34077) 250000))⟩,
    ⟨124, true, ((mkRat (24057) 200000))⟩,
    ⟨147, true, ((mkRat (1927) 20000))⟩,
    ⟨245, true, ((mkRat (127321) 1000000))⟩,
    ⟨157, true, ((mkRat (42247) 250000))⟩,
    ⟨135, true, ((mkRat (2494) 15625))⟩,
    ⟨139, true, ((mkRat (113143) 1000000))⟩,
    ⟨158, true, ((mkRat (148801) 1000000))⟩,
    ⟨469, true, ((mkRat (74619) 500000))⟩,
    ⟨467, true, ((mkRat (167619) 500000))⟩,
    ⟨456, true, ((mkRat (114979) 1000000))⟩,
    ⟨458, true, ((mkRat (19249) 125000))⟩,
    ⟨345, true, ((mkRat (125431) 500000))⟩,
    ⟨367, true, ((mkRat (119847) 1000000))⟩,
    ⟨35, false, ((mkRat (161717) 250000))⟩,
    ⟨136, true, ((mkRat (30681) 250000))⟩,
    ⟨169, true, ((mkRat (151587) 1000000))⟩,
    ⟨346, true, ((mkRat (162461) 1000000))⟩,
    ⟨567, true, ((mkRat (35533) 250000))⟩,
    ⟨489, true, ((mkRat (123513) 1000000))⟩,
    ⟨156, true, ((mkRat (6323) 62500))⟩,
    ⟨146, true, ((mkRat (104209) 1000000))⟩,
    ⟨468, true, ((mkRat (109003) 500000))⟩,
    ⟨149, true, ((mkRat (10317) 100000))⟩,
    ⟨19, true, ((mkRat (185851) 500000))⟩,
    ⟨159, true, ((mkRat (15273) 125000))⟩,
    ⟨239, true, ((mkRat (8397) 62500))⟩,
    ⟨16, true, ((mkRat (4487) 15625))⟩,
    ⟨37, true, ((mkRat (305847) 1000000))⟩,
    ⟨46, true, ((mkRat (300979) 1000000))⟩,
    ⟨48, true, ((mkRat (42499) 125000))⟩,
    ⟨129, true, ((mkRat (337587) 1000000))⟩,
    ⟨238, true, ((mkRat (10011) 31250))⟩,
    ⟨248, true, ((mkRat (202003) 500000))⟩,
    ⟨257, true, ((mkRat (70569) 200000))⟩,
    ⟨348, true, ((mkRat (309513) 1000000))⟩,
    ⟨134, true, ((mkRat (136377) 1000000))⟩,
    ⟨124, true, ((mkRat (120287) 1000000))⟩,
    ⟨157, true, ((mkRat (84497) 500000))⟩,
    ⟨135, true, ((mkRat (9979) 62500))⟩,
    ⟨139, true, ((mkRat (56581) 500000))⟩,
    ⟨158, true, ((mkRat (2328) 15625))⟩,
    ⟨469, true, ((mkRat (18671) 125000))⟩,
    ⟨467, true, ((mkRat (41921) 125000))⟩,
    ⟨456, true, ((mkRat (28747) 250000))⟩,
    ⟨458, true, ((mkRat (77091) 500000))⟩,
    ⟨345, true, ((mkRat (250961) 1000000))⟩,
    ⟨367, true, ((mkRat (14981) 125000))⟩,
    ⟨35, false, ((mkRat (646769) 1000000))⟩,
    ⟨136, true, ((mkRat (122749) 1000000))⟩,
    ⟨169, true, ((mkRat (30327) 200000))⟩,
    ⟨346, true, ((mkRat (13) 80))⟩,
    ⟨567, true, ((mkRat (142147) 1000000))⟩,
    ⟨489, true, ((mkRat (123689) 1000000))⟩,
    ⟨156, true, ((mkRat (50587) 500000))⟩,
    ⟨146, true, ((mkRat (5211) 50000))⟩,
    ⟨468, true, ((mkRat (109257) 500000))⟩,
    ⟨149, true, ((mkRat (103181) 1000000))⟩,
    ⟨19, true, ((mkRat (371719) 1000000))⟩,
    ⟨159, true, ((mkRat (122223) 1000000))⟩,
    ⟨239, true, ((mkRat (26877) 200000))⟩,
    ⟨16, true, ((mkRat (143587) 500000))⟩,
    ⟨37, true, ((mkRat (38231) 125000))⟩,
    ⟨46, true, ((mkRat (75247) 250000))⟩,
    ⟨48, true, ((mkRat (170091) 500000))⟩,
    ⟨129, true, ((mkRat (67527) 200000))⟩,
    ⟨238, true, ((mkRat (64077) 200000))⟩,
    ⟨248, true, ((mkRat (202257) 500000))⟩,
    ⟨257, true, ((mkRat (17643) 50000))⟩,
    ⟨348, true, ((mkRat (309689) 1000000))⟩,
    ⟨134, true, ((mkRat (136397) 1000000))⟩,
    ⟨157, true, ((mkRat (33799) 200000))⟩,
    ⟨135, true, ((mkRat (6387) 40000))⟩,
    ⟨139, true, ((mkRat (113167) 1000000))⟩,
    ⟨158, true, ((mkRat (149043) 1000000))⟩,
    ⟨469, true, ((mkRat (37351) 250000))⟩,
    ⟨467, true, ((mkRat (83851) 250000))⟩,
    ⟨456, true, ((mkRat (11499) 100000))⟩,
    ⟨458, true, ((mkRat (154233) 1000000))⟩,
    ⟨345, true, ((mkRat (250987) 1000000))⟩,
    ⟨35, false, ((mkRat (646743) 1000000))⟩,
    ⟨136, true, ((mkRat (30689) 250000))⟩,
    ⟨169, true, ((mkRat (4739) 31250))⟩,
    ⟨346, true, ((mkRat (16251) 100000))⟩,
    ⟨567, true, ((mkRat (142151) 1000000))⟩,
    ⟨489, true, ((mkRat (123739) 1000000))⟩,
    ⟨156, true, ((mkRat (4047) 40000))⟩,
    ⟨146, true, ((mkRat (104223) 1000000))⟩,
    ⟨468, true, ((mkRat (109329) 500000))⟩,
    ⟨149, true, ((mkRat (103183) 1000000))⟩,
    ⟨19, true, ((mkRat (371723) 1000000))⟩,
    ⟨159, true, ((mkRat (122233) 1000000))⟩,
    ⟨239, true, ((mkRat (134391) 1000000))⟩,
    ⟨46, true, ((mkRat (30099) 100000))⟩,
    ⟨48, true, ((mkRat (340233) 1000000))⟩,
    ⟨129, true, ((mkRat (21103) 62500))⟩,
    ⟨238, true, ((mkRat (320391) 1000000))⟩,
    ⟨248, true, ((mkRat (202329) 500000))⟩,
    ⟨257, true, ((mkRat (11027) 31250))⟩,
    ⟨348, true, ((mkRat (309739) 1000000))⟩,
    ⟨134, true, ((mkRat (136403) 1000000))⟩,
    ⟨157, true, ((mkRat (42249) 250000))⟩,
    ⟨135, true, ((mkRat (159677) 1000000))⟩,
    ⟨139, true, ((mkRat (7073) 62500))⟩,
    ⟨158, true, ((mkRat (2329) 15625))⟩,
    ⟨456, true, ((mkRat (114991) 1000000))⟩,
    ⟨458, true, ((mkRat (77123) 500000))⟩,
    ⟨345, true, ((mkRat (125497) 500000))⟩,
    ⟨35, false, ((mkRat (40421) 62500))⟩,
    ⟨136, true, ((mkRat (122757) 1000000))⟩,
    ⟨169, true, ((mkRat (151651) 1000000))⟩,
    ⟨346, true, ((mkRat (162513) 1000000))⟩,
    ⟨489, true, ((mkRat (123753) 1000000))⟩,
    ⟨468, true, ((mkRat (218697) 1000000))⟩,
    ⟨149, true, ((mkRat (6449) 62500))⟩,
    ⟨159, true, ((mkRat (30559) 250000))⟩,
    ⟨239, true, ((mkRat (16799) 125000))⟩,
    ⟨46, true, ((mkRat (300991) 1000000))⟩,
    ⟨48, true, ((mkRat (170123) 500000))⟩,
    ⟨129, true, ((mkRat (337651) 1000000))⟩,
    ⟨238, true, ((mkRat (40049) 125000))⟩,
    ⟨248, true, ((mkRat (404697) 1000000))⟩,
    ⟨348, true, ((mkRat (309753) 1000000))⟩,
    ⟨134, true, ((mkRat (27281) 200000))⟩,
    ⟨135, true, ((mkRat (79839) 500000))⟩,
    ⟨139, true, ((mkRat (113169) 1000000))⟩,
    ⟨89, true, ((mkRat (32913) 200000))⟩,
    ⟨78, true, ((mkRat (70113) 200000))⟩,
    ⟨458, true, ((mkRat (617) 4000))⟩,
    ⟨345, true, ((mkRat (62749) 250000))⟩,
    ⟨35, false, ((mkRat (323367) 500000))⟩,
    ⟨169, true, ((mkRat (37913) 250000))⟩,
    ⟨489, true, ((mkRat (123757) 1000000))⟩,
    ⟨468, true, ((mkRat (218709) 1000000))⟩,
    ⟨48, true, ((mkRat (1361) 4000))⟩,
    ⟨129, true, ((mkRat (84413) 250000))⟩,
    ⟨167, true, ((mkRat (84413) 250000))⟩,
    ⟨248, true, ((mkRat (404709) 1000000))⟩,
    ⟨348, true, ((mkRat (309757) 1000000))⟩,
    ⟨458, true, ((mkRat (154251) 1000000))⟩,
    ⟨489, true, ((mkRat (61879) 500000))⟩,
    ⟨468, true, ((mkRat (27339) 125000))⟩,
    ⟨48, true, ((mkRat (340251) 1000000))⟩,
    ⟨248, true, ((mkRat (50589) 125000))⟩,
    ⟨348, true, ((mkRat (154879) 500000))⟩,
    ⟨68, true, ((mkRat (47073) 250000))⟩,
    ⟨469, true, ((mkRat (74709) 500000))⟩,
    ⟨28, true, ((mkRat (93573) 250000))⟩,
    ⟨467, true, ((mkRat (167709) 500000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Records_eq : bittt_node_rmpppmmmmpppmmmmmmmStage0Records = bittt_node_rmpppmmmmpppmmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area14_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area15_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area16_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area17_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area18_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area19_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area20_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area21_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area22_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area23_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area24_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area25_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records (300,2) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 2)] bittt_node_rmpppmmmmpppmmmmmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmStage0Area0_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area1_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area2_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area3_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area4_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area5_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area6_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area7_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area8_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area9_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area10_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area11_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area12_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area13_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area14_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area15_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area16_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area17_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area18_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area19_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area20_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area21_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area22_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area23_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area24_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Area25_checked]

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Factors_checked : bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmStage0Factors0_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Factors1_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Factors2_checked, bittt_node_rmpppmmmmpppmmmmmmmStage0Factors3_checked]

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (93573) 250000), (mkRat (801831) 1000000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (74209) 250000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (822493) 1000000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0CutData1 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (485903) 500000)), ((mkRat (93573) 250000), (mkRat (801831) 1000000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (74209) 250000)), ((mkRat (120759) 1000000), (mkRat (233131) 500000)), ((mkRat (1817) 6250), (mkRat (88683) 125000)), ((mkRat (312759) 1000000), (mkRat (170637) 200000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (822493) 1000000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (25011) 50000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox1 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData2 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (485903) 500000)), ((mkRat (93573) 250000), (mkRat (801831) 1000000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (74209) 250000)), ((mkRat (120759) 1000000), (mkRat (233131) 500000)), ((mkRat (1817) 6250), (mkRat (88683) 125000)), ((mkRat (78193) 250000), (mkRat (757461) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (822493) 1000000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (25011) 50000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (511109) 1000000), (mkRat (881473) 1000000)), ((mkRat (347953) 1000000), (mkRat (418741) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox2 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData3 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (485903) 500000)), ((mkRat (93573) 250000), (mkRat (801831) 1000000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (74209) 250000)), ((mkRat (120759) 1000000), (mkRat (434241) 1000000)), ((mkRat (1817) 6250), (mkRat (88683) 125000)), ((mkRat (78193) 250000), (mkRat (757461) 1000000)), ((mkRat (61679) 500000), (mkRat (75093) 125000)), ((mkRat (822493) 1000000), 1), ((mkRat (90201) 200000), (mkRat (440841) 500000)), ((mkRat (25011) 50000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (511109) 1000000), (mkRat (432969) 500000)), ((mkRat (347953) 1000000), (mkRat (418741) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox3 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData4 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (485903) 500000)), ((mkRat (93573) 250000), (mkRat (399793) 500000)), ((mkRat (7249) 62500), (mkRat (100193) 250000)), ((mkRat (47849) 500000), (mkRat (74209) 250000)), ((mkRat (120759) 1000000), (mkRat (434241) 1000000)), ((mkRat (1817) 6250), (mkRat (88683) 125000)), ((mkRat (78193) 250000), (mkRat (757461) 1000000)), ((mkRat (61679) 500000), (mkRat (527169) 1000000)), ((mkRat (822493) 1000000), 1), ((mkRat (90201) 200000), (mkRat (440841) 500000)), ((mkRat (25011) 50000), (mkRat (881473) 1000000)), ((mkRat (752017) 1000000), 1), ((mkRat (511109) 1000000), (mkRat (432969) 500000)), ((mkRat (347953) 1000000), (mkRat (418741) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox4 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData5 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (241667) 250000)), ((mkRat (93573) 250000), (mkRat (399793) 500000)), ((mkRat (7249) 62500), (mkRat (100193) 250000)), ((mkRat (47849) 500000), (mkRat (74209) 250000)), ((mkRat (120759) 1000000), (mkRat (434241) 1000000)), ((mkRat (1817) 6250), (mkRat (88683) 125000)), ((mkRat (78193) 250000), (mkRat (757461) 1000000)), ((mkRat (61679) 500000), (mkRat (527169) 1000000)), ((mkRat (41133) 50000), 1), ((mkRat (90201) 200000), (mkRat (881203) 1000000)), ((mkRat (50041) 100000), (mkRat (878543) 1000000)), ((mkRat (752017) 1000000), 1), ((mkRat (511109) 1000000), (mkRat (432969) 500000)), ((mkRat (347953) 1000000), (mkRat (418741) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox5 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData6 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (241667) 250000)), ((mkRat (93573) 250000), (mkRat (399793) 500000)), ((mkRat (7249) 62500), (mkRat (100193) 250000)), ((mkRat (47849) 500000), (mkRat (74209) 250000)), ((mkRat (1513) 12500), (mkRat (434241) 1000000)), ((mkRat (146503) 500000), (mkRat (140873) 200000)), ((mkRat (78193) 250000), (mkRat (757461) 1000000)), ((mkRat (32319) 250000), (mkRat (527169) 1000000)), ((mkRat (41133) 50000), 1), ((mkRat (90201) 200000), (mkRat (881203) 1000000)), ((mkRat (50041) 100000), (mkRat (878543) 1000000)), ((mkRat (752017) 1000000), 1), ((mkRat (511109) 1000000), (mkRat (432969) 500000)), ((mkRat (8747) 25000), (mkRat (418741) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox6 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData7 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (241667) 250000)), ((mkRat (93573) 250000), (mkRat (399793) 500000)), ((mkRat (7249) 62500), (mkRat (400639) 1000000)), ((mkRat (47849) 500000), (mkRat (74209) 250000)), ((mkRat (1513) 12500), (mkRat (434241) 1000000)), ((mkRat (146503) 500000), (mkRat (140873) 200000)), ((mkRat (12817) 40000), (mkRat (74821) 100000)), ((mkRat (32319) 250000), (mkRat (527169) 1000000)), ((mkRat (41133) 50000), 1), ((mkRat (90201) 200000), (mkRat (881203) 1000000)), ((mkRat (50041) 100000), (mkRat (878543) 1000000)), ((mkRat (752017) 1000000), 1), ((mkRat (255709) 500000), (mkRat (432969) 500000)), ((mkRat (8747) 25000), (mkRat (829987) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox7 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData8 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (241667) 250000)), ((mkRat (93573) 250000), (mkRat (399793) 500000)), ((mkRat (7249) 62500), (mkRat (400639) 1000000)), ((mkRat (47849) 500000), (mkRat (74209) 250000)), ((mkRat (1513) 12500), (mkRat (17279) 40000)), ((mkRat (146503) 500000), (mkRat (140873) 200000)), ((mkRat (12817) 40000), (mkRat (74821) 100000)), ((mkRat (32319) 250000), (mkRat (527169) 1000000)), ((mkRat (41133) 50000), 1), ((mkRat (112919) 250000), (mkRat (110149) 125000)), ((mkRat (50041) 100000), (mkRat (878467) 1000000)), ((mkRat (752017) 1000000), 1), ((mkRat (255709) 500000), (mkRat (862131) 1000000)), ((mkRat (8747) 25000), (mkRat (829987) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox8 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData9 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (241667) 250000)), ((mkRat (93573) 250000), (mkRat (24981) 31250)), ((mkRat (11631) 100000), (mkRat (400639) 1000000)), ((mkRat (48103) 500000), (mkRat (296793) 1000000)), ((mkRat (1513) 12500), (mkRat (17279) 40000)), ((mkRat (146503) 500000), (mkRat (140873) 200000)), ((mkRat (12817) 40000), (mkRat (74821) 100000)), ((mkRat (32319) 250000), (mkRat (527169) 1000000)), ((mkRat (41133) 50000), 1), ((mkRat (112919) 250000), (mkRat (110149) 125000)), ((mkRat (50041) 100000), (mkRat (878467) 1000000)), ((mkRat (376101) 500000), 1), ((mkRat (255709) 500000), (mkRat (862131) 1000000)), ((mkRat (8747) 25000), (mkRat (829987) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox9 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData10 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (19331) 20000)), ((mkRat (93573) 250000), (mkRat (24981) 31250)), ((mkRat (11631) 100000), (mkRat (400639) 1000000)), ((mkRat (48103) 500000), (mkRat (296793) 1000000)), ((mkRat (1513) 12500), (mkRat (17279) 40000)), ((mkRat (146503) 500000), (mkRat (140873) 200000)), ((mkRat (12817) 40000), (mkRat (74821) 100000)), ((mkRat (32319) 250000), (mkRat (527169) 1000000)), ((mkRat (205811) 250000), 1), ((mkRat (112919) 250000), (mkRat (440553) 500000)), ((mkRat (250459) 500000), (mkRat (878413) 1000000)), ((mkRat (376101) 500000), 1), ((mkRat (255709) 500000), (mkRat (862131) 1000000)), ((mkRat (8747) 25000), (mkRat (829987) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox10 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData11 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (19331) 20000)), ((mkRat (93573) 250000), (mkRat (24981) 31250)), ((mkRat (11631) 100000), (mkRat (400639) 1000000)), ((mkRat (48103) 500000), (mkRat (296793) 1000000)), ((mkRat (24239) 200000), (mkRat (17279) 40000)), ((mkRat (146539) 500000), (mkRat (351931) 500000)), ((mkRat (12817) 40000), (mkRat (74821) 100000)), ((mkRat (32567) 250000), (mkRat (527169) 1000000)), ((mkRat (205811) 250000), 1), ((mkRat (112919) 250000), (mkRat (440553) 500000)), ((mkRat (250459) 500000), (mkRat (878413) 1000000)), ((mkRat (376101) 500000), 1), ((mkRat (255709) 500000), (mkRat (862131) 1000000)), ((mkRat (354011) 1000000), (mkRat (829987) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox11 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData12 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData13 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (19331) 20000)), ((mkRat (93573) 250000), (mkRat (24981) 31250)), ((mkRat (11631) 100000), (mkRat (200151) 500000)), ((mkRat (48103) 500000), (mkRat (296793) 1000000)), ((mkRat (24239) 200000), (mkRat (17279) 40000)), ((mkRat (146539) 500000), (mkRat (351931) 500000)), ((mkRat (320693) 1000000), (mkRat (14961) 20000)), ((mkRat (32567) 250000), (mkRat (527169) 1000000)), ((mkRat (205811) 250000), 1), ((mkRat (112919) 250000), (mkRat (440553) 500000)), ((mkRat (250459) 500000), (mkRat (878413) 1000000)), ((mkRat (376101) 500000), 1), ((mkRat (256059) 500000), (mkRat (862131) 1000000)), ((mkRat (354011) 1000000), (mkRat (829853) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox12 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData13 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage0CutData14 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates.drop 65).take 4
def bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (19331) 20000)), ((mkRat (93573) 250000), (mkRat (24981) 31250)), ((mkRat (11631) 100000), (mkRat (200151) 500000)), ((mkRat (48103) 500000), (mkRat (296793) 1000000)), ((mkRat (24239) 200000), (mkRat (53939) 125000)), ((mkRat (146539) 500000), (mkRat (351931) 500000)), ((mkRat (320693) 1000000), (mkRat (14961) 20000)), ((mkRat (32567) 250000), (mkRat (527169) 1000000)), ((mkRat (205811) 250000), 1), ((mkRat (225887) 500000), (mkRat (440553) 500000)), ((mkRat (250459) 500000), (mkRat (878399) 1000000)), ((mkRat (376101) 500000), 1), ((mkRat (256059) 500000), (mkRat (431019) 500000)), ((mkRat (354011) 1000000), (mkRat (829853) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox13 bittt_node_rmpppmmmmpppmmmmmmmStage0CutData14 = some bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmmStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData6 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData7 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData8 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData9 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData10 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData11 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData12 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData13 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmmmmStage0CutBox14 = bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0Input updates = some bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage0Cut13_checked (bittt_node_rmpppmmmmpppmmmmmmmStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmmStage0Factors_checked bittt_node_rmpppmmmmpppmmmmmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmmmmStage0_checked : bittt_node_rmpppmmmmpppmmmmmmmStage0.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmmStage0Signs_checked bittt_node_rmpppmmmmpppmmmmmmmStage0Area_checked (bittt_node_rmpppmmmmpppmmmmmmmStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmmmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (19331) 20000)), ((mkRat (93573) 250000), (mkRat (24981) 31250)), ((mkRat (11631) 100000), (mkRat (200151) 500000)), ((mkRat (48103) 500000), (mkRat (296793) 1000000)), ((mkRat (24239) 200000), (mkRat (53939) 125000)), ((mkRat (146539) 500000), (mkRat (351931) 500000)), ((mkRat (320693) 1000000), (mkRat (14961) 20000)), ((mkRat (32567) 250000), (mkRat (527169) 1000000)), ((mkRat (205811) 250000), 1), ((mkRat (225887) 500000), (mkRat (440553) 500000)), ((mkRat (250459) 500000), (mkRat (878399) 1000000)), ((mkRat (376101) 500000), 1), ((mkRat (256059) 500000), (mkRat (431019) 500000)), ((mkRat (354011) 1000000), (mkRat (829853) 1000000))]

def bittt_node_rmpppmmmmpppmmmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage1Facts0
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmmmmStage1SignData1 = some bittt_node_rmpppmmmmpppmmmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage1Facts1
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts1 bittt_node_rmpppmmmmpppmmmmmmmStage1SignData2 = some bittt_node_rmpppmmmmpppmmmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage1Facts2
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts2 bittt_node_rmpppmmmmpppmmmmmmmStage1SignData3 = some bittt_node_rmpppmmmmpppmmmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage1Facts3
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts3 bittt_node_rmpppmmmmpppmmmmmmmStage1SignData4 = some bittt_node_rmpppmmmmpppmmmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmStage1Facts4
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts4 bittt_node_rmpppmmmmpppmmmmmmmStage1SignData5 = some bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmmmmStage1.signs = some bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmmStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Signs4_checked (bittt_node_rmpppmmmmpppmmmmmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds11_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds (88,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds_checked : bittt_node_rmpppmmmmpppmmmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds0_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds1_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds2_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds3_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds4_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds5_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds6_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds7_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds8_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds9_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds10_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds11_checked]

def bittt_node_rmpppmmmmpppmmmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (86909273) 250000000))⟩,
    ⟨19, true, ((mkRat (88852473) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (93573) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (440596584257) 500000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨259, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (482907711) 625000000))⟩,
    ⟨13, false, ((mkRat (19331) 20000))⟩,
    ⟨17, false, ((mkRat (19331) 20000))⟩,
    ⟨18, false, ((mkRat (16980331069) 20000000000))⟩,
    ⟨23, false, ((mkRat (4999972131) 15625000000))⟩,
    ⟨24, false, ((mkRat (24981) 31250))⟩,
    ⟨27, false, ((mkRat (11005454493) 15625000000))⟩,
    ⟨28, false, ((mkRat (24981) 31250))⟩,
    ⟨29, false, ((mkRat (20730557793) 31250000000))⟩,
    ⟨34, false, ((mkRat (49440514007) 50000000000))⟩,
    ⟨35, false, ((mkRat (13795316191) 20000000000))⟩,
    ⟨38, false, ((mkRat (47086911371) 50000000000))⟩,
    ⟨47, false, ((mkRat (239134157639) 250000000000))⟩,
    ⟨48, false, ((mkRat (201508163597) 250000000000))⟩,
    ⟨78, false, ((mkRat (193424567867) 250000000000))⟩,
    ⟨127, false, ((mkRat (58410562147) 62500000000))⟩,
    ⟨128, false, ((mkRat (17515124317) 20000000000))⟩,
    ⟨157, false, ((mkRat (33155830721) 50000000000))⟩,
    ⟨234, false, ((mkRat (184256595493) 250000000000))⟩,
    ⟨235, false, ((mkRat (54172731959) 100000000000))⟩,
    ⟨238, false, ((mkRat (30549006497) 50000000000))⟩,
    ⟨247, false, ((mkRat (217682810779) 250000000000))⟩,
    ⟨248, false, ((mkRat (782193) 1000000))⟩,
    ⟨257, false, ((mkRat (369381896989) 500000000000))⟩,
    ⟨278, false, ((mkRat (142125416369) 250000000000))⟩,
    ⟨457, false, ((mkRat (317970409951) 500000000000))⟩,
    ⟨478, false, ((mkRat (214409269809) 500000000000))⟩,
    ⟨19, false, ((mkRat (15611) 20000))⟩,
    ⟨467, false, ((mkRat (171183) 250000))⟩,
    ⟨468, false, ((mkRat (596193) 1000000))⟩,
    ⟨25, true, ((mkRat (28589) 250000))⟩,
    ⟨135, true, ((mkRat (58557) 500000))⟩,
    ⟨134, true, ((mkRat (5329) 50000))⟩,
    ⟨124, true, ((mkRat (55187) 500000))⟩,
    ⟨245, true, ((mkRat (102011) 1000000))⟩,
    ⟨267, true, ((mkRat (57843) 500000))⟩,
    ⟨345, true, ((mkRat (2149) 15625))⟩,
    ⟨346, true, ((mkRat (137353) 1000000))⟩,
    ⟨134, true, ((mkRat (133863) 1000000))⟩,
    ⟨124, true, ((mkRat (14551) 125000))⟩,
    ⟨147, true, ((mkRat (48177) 500000))⟩,
    ⟨78, true, ((mkRat (295407) 1000000))⟩,
    ⟨178, true, ((mkRat (104997) 1000000))⟩,
    ⟨279, true, ((mkRat (109971) 1000000))⟩,
    ⟨245, true, ((mkRat (127337) 1000000))⟩,
    ⟨135, true, ((mkRat (167433) 1000000))⟩,
    ⟨157, true, ((mkRat (12121) 62500))⟩,
    ⟨169, true, ((mkRat (140751) 1000000))⟩,
    ⟨139, true, ((mkRat (21523) 200000))⟩,
    ⟨239, true, ((mkRat (1572) 15625))⟩,
    ⟨468, true, ((mkRat (41869) 250000))⟩,
    ⟨158, true, ((mkRat (27751) 200000))⟩,
    ⟨459, true, ((mkRat (24833) 250000))⟩,
    ⟨56, true, ((mkRat (98501) 1000000))⟩,
    ⟨68, true, ((mkRat (181281) 1000000))⟩,
    ⟨245, true, ((mkRat (127469) 1000000))⟩,
    ⟨136, true, ((mkRat (125291) 1000000))⟩,
    ⟨367, true, ((mkRat (779) 8000))⟩,
    ⟨458, true, ((mkRat (5101) 50000))⟩,
    ⟨456, true, ((mkRat (107377) 1000000))⟩,
    ⟨469, true, ((mkRat (1137) 8000))⟩,
    ⟨189, true, ((mkRat (6053) 62500))⟩,
    ⟨35, true, ((mkRat (284501) 1000000))⟩,
    ⟨37, true, ((mkRat (2267) 8000))⟩,
    ⟨46, true, ((mkRat (149439) 500000))⟩,
    ⟨48, true, ((mkRat (14401) 50000))⟩,
    ⟨49, true, ((mkRat (71333) 250000))⟩,
    ⟨123, true, ((mkRat (311291) 1000000))⟩,
    ⟨129, true, ((mkRat (326751) 1000000))⟩,
    ⟨138, true, ((mkRat (297463) 1000000))⟩,
    ⟨234, true, ((mkRat (323353) 1000000))⟩,
    ⟨238, true, ((mkRat (17913) 62500))⟩,
    ⟨248, true, ((mkRat (88369) 250000))⟩,
    ⟨249, true, ((mkRat (21) 64))⟩,
    ⟨278, true, ((mkRat (295971) 1000000))⟩,
    ⟨467, true, ((mkRat (21) 64))⟩,
    ⟨345, true, ((mkRat (123311) 500000))⟩,
    ⟨456, true, ((mkRat (5889) 50000))⟩,
    ⟨458, true, ((mkRat (5913) 40000))⟩,
    ⟨459, true, ((mkRat (2889) 20000))⟩,
    ⟨49, false, ((mkRat (190879) 250000))⟩,
    ⟨367, true, ((mkRat (14961) 125000))⟩,
    ⟨25, true, ((mkRat (58219) 500000))⟩,
    ⟨35, false, ((mkRat (649189) 1000000))⟩,
    ⟨168, true, ((mkRat (192759) 1000000))⟩,
    ⟨346, true, ((mkRat (32313) 200000))⟩,
    ⟨16, false, ((mkRat (668593) 1000000))⟩,
    ⟨567, true, ((mkRat (141589) 1000000))⟩,
    ⟨489, true, ((mkRat (2973) 25000))⟩,
    ⟨167, false, ((mkRat (11327) 15625))⟩,
    ⟨239, true, ((mkRat (30251) 250000))⟩,
    ⟨146, true, ((mkRat (104033) 1000000))⟩,
    ⟨468, true, ((mkRat (12853) 62500))⟩,
    ⟨469, true, ((mkRat (142197) 1000000))⟩,
    ⟨29, false, ((mkRat (604743) 1000000))⟩,
    ⟨149, true, ((mkRat (51391) 500000))⟩,
    ⟨156, true, ((mkRat (5189) 50000))⟩,
    ⟨159, true, ((mkRat (32759) 250000))⟩,
    ⟨267, true, ((mkRat (14713) 125000))⟩,
    ⟨467, false, ((mkRat (652621) 1000000))⟩,
    ⟨678, false, ((mkRat (484301) 1000000))⟩,
    ⟨279, true, ((mkRat (115669) 1000000))⟩,
    ⟨239, true, ((mkRat (65089) 500000))⟩,
    ⟨37, true, ((mkRat (38211) 125000))⟩,
    ⟨48, true, ((mkRat (13353) 40000))⟩,
    ⟨238, true, ((mkRat (158089) 500000))⟩,
    ⟨248, true, ((mkRat (12239) 31250))⟩,
    ⟨257, true, ((mkRat (352293) 1000000))⟩,
    ⟨278, true, ((mkRat (301669) 1000000))⟩,
    ⟨348, true, ((mkRat (7623) 25000))⟩,
    ⟨267, true, ((mkRat (118381) 1000000))⟩,
    ⟨134, true, ((mkRat (136853) 1000000))⟩,
    ⟨124, true, ((mkRat (120803) 1000000))⟩,
    ⟨147, true, ((mkRat (96877) 1000000))⟩,
    ⟨279, true, ((mkRat (57883) 500000))⟩,
    ⟨245, true, ((mkRat (129293) 1000000))⟩,
    ⟨157, true, ((mkRat (101231) 500000))⟩,
    ⟨169, true, ((mkRat (9191) 62500))⟩,
    ⟨139, true, ((mkRat (113627) 1000000))⟩,
    ⟨56, true, ((mkRat (49721) 500000))⟩,
    ⟨469, true, ((mkRat (150099) 1000000))⟩,
    ⟨35, true, ((mkRat (142721) 500000))⟩,
    ⟨46, true, ((mkRat (155111) 500000))⟩,
    ⟨129, true, ((mkRat (5204) 15625))⟩,
    ⟨249, true, ((mkRat (336099) 1000000))⟩,
    ⟨278, true, ((mkRat (150883) 500000))⟩,
    ⟨467, true, ((mkRat (336099) 1000000))⟩,
    ⟨456, true, ((mkRat (15101) 125000))⟩,
    ⟨458, true, ((mkRat (157933) 1000000))⟩,
    ⟨345, true, ((mkRat (255827) 1000000))⟩,
    ⟨16, false, ((mkRat (6593) 10000))⟩,
    ⟨46, false, ((mkRat (670941) 1000000))⟩,
    ⟨367, true, ((mkRat (31427) 250000))⟩,
    ⟨25, true, ((mkRat (58397) 500000))⟩,
    ⟨35, false, ((mkRat (39999) 62500))⟩,
    ⟨346, true, ((mkRat (165227) 1000000))⟩,
    ⟨567, true, ((mkRat (142509) 1000000))⟩,
    ⟨489, true, ((mkRat (61359) 500000))⟩,
    ⟨146, true, ((mkRat (105301) 1000000))⟩,
    ⟨169, true, ((mkRat (30857) 200000))⟩,
    ⟨468, true, ((mkRat (223289) 1000000))⟩,
    ⟨49, true, ((mkRat (211651) 500000))⟩,
    ⟨149, true, ((mkRat (103907) 1000000))⟩,
    ⟨156, true, ((mkRat (104691) 1000000))⟩,
    ⟨159, true, ((mkRat (135251) 1000000))⟩,
    ⟨267, true, ((mkRat (118393) 1000000))⟩,
    ⟨279, true, ((mkRat (115767) 1000000))⟩,
    ⟨239, true, ((mkRat (8491) 62500))⟩,
    ⟨37, true, ((mkRat (77927) 250000))⟩,
    ⟨48, true, ((mkRat (343933) 1000000))⟩,
    ⟨129, true, ((mkRat (68057) 200000))⟩,
    ⟨238, true, ((mkRat (5029) 15625))⟩,
    ⟨248, true, ((mkRat (409289) 1000000))⟩,
    ⟨257, true, ((mkRat (176951) 500000))⟩,
    ⟨348, true, ((mkRat (154359) 500000))⟩,
    ⟨134, true, ((mkRat (137291) 1000000))⟩,
    ⟨124, true, ((mkRat (60593) 500000))⟩,
    ⟨147, true, ((mkRat (48461) 500000))⟩,
    ⟨245, true, ((mkRat (32381) 250000))⟩,
    ⟨157, true, ((mkRat (4053) 20000))⟩,
    ⟨139, true, ((mkRat (114683) 1000000))⟩,
    ⟨56, true, ((mkRat (9959) 100000))⟩,
    ⟨469, true, ((mkRat (9467) 62500))⟩,
    ⟨35, true, ((mkRat (28559) 100000))⟩,
    ⟨46, true, ((mkRat (156699) 500000))⟩,
    ⟨249, true, ((mkRat (5273) 15625))⟩,
    ⟨467, true, ((mkRat (5273) 15625))⟩,
    ⟨456, true, ((mkRat (121387) 1000000))⟩,
    ⟨458, true, ((mkRat (161273) 1000000))⟩,
    ⟨459, true, ((mkRat (170463) 1000000))⟩,
    ⟨345, true, ((mkRat (64839) 250000))⟩,
    ⟨367, true, ((mkRat (126633) 1000000))⟩,
    ⟨25, true, ((mkRat (2337) 20000))⟩,
    ⟨35, false, ((mkRat (127291) 200000))⟩,
    ⟨346, true, ((mkRat (166659) 1000000))⟩,
    ⟨469, true, ((mkRat (152583) 1000000))⟩,
    ⟨567, true, ((mkRat (142667) 1000000))⟩,
    ⟨489, true, ((mkRat (62237) 500000))⟩,
    ⟨146, true, ((mkRat (52721) 500000))⟩,
    ⟨169, true, ((mkRat (156943) 1000000))⟩,
    ⟨468, true, ((mkRat (229163) 1000000))⟩,
    ⟨49, true, ((mkRat (107583) 250000))⟩,
    ⟨149, true, ((mkRat (3251) 31250))⟩,
    ⟨156, true, ((mkRat (104711) 1000000))⟩,
    ⟨159, true, ((mkRat (135497) 1000000))⟩,
    ⟨239, true, ((mkRat (136947) 1000000))⟩,
    ⟨37, true, ((mkRat (312633) 1000000))⟩,
    ⟨48, true, ((mkRat (347273) 1000000))⟩,
    ⟨129, true, ((mkRat (342943) 1000000))⟩,
    ⟨238, true, ((mkRat (322947) 1000000))⟩,
    ⟨248, true, ((mkRat (415163) 1000000))⟩,
    ⟨249, true, ((mkRat (338583) 1000000))⟩,
    ⟨257, true, ((mkRat (17703) 50000))⟩,
    ⟨348, true, ((mkRat (155237) 500000))⟩,
    ⟨467, true, ((mkRat (338583) 1000000))⟩,
    ⟨134, true, ((mkRat (68747) 500000))⟩,
    ⟨124, true, ((mkRat (12123) 100000))⟩,
    ⟨147, true, ((mkRat (96927) 1000000))⟩,
    ⟨245, true, ((mkRat (25911) 200000))⟩,
    ⟨157, true, ((mkRat (50667) 250000))⟩,
    ⟨139, true, ((mkRat (28711) 250000))⟩,
    ⟨56, true, ((mkRat (99613) 1000000))⟩,
    ⟨35, true, ((mkRat (285613) 1000000))⟩,
    ⟨46, true, ((mkRat (157) 500))⟩,
    ⟨456, true, ((mkRat (60741) 500000))⟩,
    ⟨458, true, ((mkRat (81191) 500000))⟩,
    ⟨459, true, ((mkRat (85769) 500000))⟩,
    ⟨345, true, ((mkRat (259723) 1000000))⟩,
    ⟨367, true, ((mkRat (15847) 125000))⟩,
    ⟨25, true, ((mkRat (116859) 1000000))⟩,
    ⟨35, false, ((mkRat (79511) 125000))⟩,
    ⟨346, true, ((mkRat (166809) 1000000))⟩,
    ⟨469, true, ((mkRat (76901) 500000))⟩,
    ⟨567, true, ((mkRat (35699) 250000))⟩,
    ⟨489, true, ((mkRat (62529) 500000))⟩,
    ⟨146, true, ((mkRat (26371) 250000))⟩,
    ⟨169, true, ((mkRat (39387) 250000))⟩,
    ⟨468, true, ((mkRat (231201) 1000000))⟩,
    ⟨49, true, ((mkRat (27041) 62500))⟩,
    ⟨149, true, ((mkRat (104069) 1000000))⟩,
    ⟨156, true, ((mkRat (104713) 1000000))⟩,
    ⟨159, true, ((mkRat (33911) 250000))⟩,
    ⟨239, true, ((mkRat (34289) 250000))⟩,
    ⟨37, true, ((mkRat (39097) 125000))⟩,
    ⟨48, true, ((mkRat (174191) 500000))⟩,
    ⟨129, true, ((mkRat (85887) 250000))⟩,
    ⟨238, true, ((mkRat (80789) 250000))⟩,
    ⟨248, true, ((mkRat (417201) 1000000))⟩,
    ⟨249, true, ((mkRat (169901) 500000))⟩,
    ⟨257, true, ((mkRat (354189) 1000000))⟩,
    ⟨348, true, ((mkRat (155529) 500000))⟩,
    ⟨467, true, ((mkRat (169901) 500000))⟩,
    ⟨134, true, ((mkRat (137561) 1000000))⟩,
    ⟨124, true, ((mkRat (30309) 250000))⟩,
    ⟨147, true, ((mkRat (3029) 31250))⟩,
    ⟨245, true, ((mkRat (3239) 25000))⟩,
    ⟨157, true, ((mkRat (202683) 1000000))⟩,
    ⟨139, true, ((mkRat (57439) 500000))⟩,
    ⟨56, true, ((mkRat (3113) 31250))⟩,
    ⟨35, true, ((mkRat (17851) 62500))⟩,
    ⟨46, true, ((mkRat (157049) 500000))⟩,
    ⟨456, true, ((mkRat (243) 2000))⟩,
    ⟨458, true, ((mkRat (162761) 1000000))⟩,
    ⟨459, true, ((mkRat (171993) 1000000))⟩,
    ⟨345, true, ((mkRat (259793) 1000000))⟩,
    ⟨367, true, ((mkRat (63399) 500000))⟩,
    ⟨25, true, ((mkRat (5843) 50000))⟩,
    ⟨35, false, ((mkRat (318009) 500000))⟩,
    ⟨346, true, ((mkRat (166837) 1000000))⟩,
    ⟨469, true, ((mkRat (30843) 200000))⟩,
    ⟨567, true, ((mkRat (17867) 125000))⟩,
    ⟨489, true, ((mkRat (125261) 1000000))⟩,
    ⟨146, true, ((mkRat (105497) 1000000))⟩,
    ⟨169, true, ((mkRat (157699) 1000000))⟩,
    ⟨468, true, ((mkRat (2319) 10000))⟩,
    ⟨49, true, ((mkRat (433427) 1000000))⟩,
    ⟨149, true, ((mkRat (1301) 12500))⟩,
    ⟨156, true, ((mkRat (52357) 500000))⟩,
    ⟨159, true, ((mkRat (135803) 1000000))⟩,
    ⟨239, true, ((mkRat (34299) 250000))⟩,
    ⟨37, true, ((mkRat (156399) 500000))⟩,
    ⟨48, true, ((mkRat (348761) 1000000))⟩,
    ⟨129, true, ((mkRat (343699) 1000000))⟩,
    ⟨238, true, ((mkRat (80799) 250000))⟩,
    ⟨248, true, ((mkRat (4179) 10000))⟩,
    ⟨249, true, ((mkRat (68043) 200000))⟩,
    ⟨257, true, ((mkRat (354329) 1000000))⟩,
    ⟨348, true, ((mkRat (311261) 1000000))⟩,
    ⟨467, true, ((mkRat (68043) 200000))⟩,
    ⟨134, true, ((mkRat (27517) 200000))⟩,
    ⟨124, true, ((mkRat (121237) 1000000))⟩,
    ⟨245, true, ((mkRat (129561) 1000000))⟩,
    ⟨157, true, ((mkRat (202699) 1000000))⟩,
    ⟨139, true, ((mkRat (57443) 500000))⟩,
    ⟨56, true, ((mkRat (99617) 1000000))⟩,
    ⟨35, true, ((mkRat (285617) 1000000))⟩,
    ⟨46, true, ((mkRat (314117) 1000000))⟩,
    ⟨456, true, ((mkRat (3797) 31250))⟩,
    ⟨458, true, ((mkRat (162891) 1000000))⟩,
    ⟨459, true, ((mkRat (10759) 62500))⟩,
    ⟨345, true, ((mkRat (51963) 200000))⟩,
    ⟨367, true, ((mkRat (126801) 1000000))⟩,
    ⟨35, false, ((mkRat (158999) 250000))⟩,
    ⟨469, true, ((mkRat (9647) 62500))⟩,
    ⟨567, true, ((mkRat (17873) 125000))⟩,
    ⟨489, true, ((mkRat (125331) 1000000))⟩,
    ⟨146, true, ((mkRat (105501) 1000000))⟩,
    ⟨169, true, ((mkRat (157757) 1000000))⟩,
    ⟨468, true, ((mkRat (11607) 50000))⟩,
    ⟨149, true, ((mkRat (26021) 250000))⟩,
    ⟨159, true, ((mkRat (135861) 1000000))⟩,
    ⟨239, true, ((mkRat (34301) 250000))⟩,
    ⟨37, true, ((mkRat (312801) 1000000))⟩,
    ⟨46, true, ((mkRat (314121) 1000000))⟩,
    ⟨48, true, ((mkRat (348891) 1000000))⟩,
    ⟨129, true, ((mkRat (343757) 1000000))⟩,
    ⟨238, true, ((mkRat (80801) 250000))⟩,
    ⟨248, true, ((mkRat (20907) 50000))⟩,
    ⟨249, true, ((mkRat (5318) 15625))⟩,
    ⟨257, true, ((mkRat (354377) 1000000))⟩,
    ⟨348, true, ((mkRat (311331) 1000000))⟩,
    ⟨134, true, ((mkRat (137593) 1000000))⟩,
    ⟨157, true, ((mkRat (40541) 200000))⟩,
    ⟨139, true, ((mkRat (114889) 1000000))⟩,
    ⟨456, true, ((mkRat (24301) 200000))⟩,
    ⟨458, true, ((mkRat (32587) 200000))⟩,
    ⟨489, true, ((mkRat (25071) 200000))⟩,
    ⟨146, true, ((mkRat (52751) 500000))⟩,
    ⟨169, true, ((mkRat (157779) 1000000))⟩,
    ⟨468, true, ((mkRat (116111) 500000))⟩,
    ⟨159, true, ((mkRat (135881) 1000000))⟩,
    ⟨239, true, ((mkRat (27441) 200000))⟩,
    ⟨46, true, ((mkRat (157061) 500000))⟩,
    ⟨48, true, ((mkRat (69787) 200000))⟩,
    ⟨129, true, ((mkRat (343779) 1000000))⟩,
    ⟨238, true, ((mkRat (64641) 200000))⟩,
    ⟨248, true, ((mkRat (209111) 500000))⟩,
    ⟨348, true, ((mkRat (62271) 200000))⟩,
    ⟨456, true, ((mkRat (60753) 500000))⟩,
    ⟨458, true, ((mkRat (3259) 20000))⟩,
    ⟨489, true, ((mkRat (125363) 1000000))⟩,
    ⟨169, true, ((mkRat (157787) 1000000))⟩,
    ⟨468, true, ((mkRat (929) 4000))⟩,
    ⟨239, true, ((mkRat (68603) 500000))⟩,
    ⟨46, true, ((mkRat (314123) 1000000))⟩,
    ⟨48, true, ((mkRat (6979) 20000))⟩,
    ⟨129, true, ((mkRat (343787) 1000000))⟩,
    ⟨238, true, ((mkRat (161603) 500000))⟩,
    ⟨248, true, ((mkRat (1673) 4000))⟩,
    ⟨348, true, ((mkRat (311363) 1000000))⟩,
    ⟨89, true, ((mkRat (174239) 1000000))⟩,
    ⟨78, true, ((mkRat (360239) 1000000))⟩,
    ⟨458, true, ((mkRat (32591) 200000))⟩,
    ⟨489, true, ((mkRat (25073) 200000))⟩,
    ⟨468, true, ((mkRat (232259) 1000000))⟩,
    ⟨48, true, ((mkRat (69791) 200000))⟩,
    ⟨248, true, ((mkRat (418259) 1000000))⟩,
    ⟨348, true, ((mkRat (62273) 200000))⟩,
    ⟨68, true, ((mkRat (203079) 1000000))⟩,
    ⟨28, true, ((mkRat (389079) 1000000))⟩,
    ⟨458, true, ((mkRat (162957) 1000000))⟩,
    ⟨468, true, ((mkRat (232263) 1000000))⟩,
    ⟨68, false, ((mkRat (567813) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Records_eq : bittt_node_rmpppmmmmpppmmmmmmmStage1Records = bittt_node_rmpppmmmmpppmmmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area0_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area1_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area2_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area3_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area4_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area5_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area6_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area7_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area8_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area9_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area10_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area11_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area12_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area13_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area14_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area15_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area16_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area17_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area18_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area19_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area20_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area21_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area22_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area23_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area24_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area25_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area26_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records (312,4) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Area_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.area.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 4)] bittt_node_rmpppmmmmpppmmmmmmmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmStage1Area0_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area1_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area2_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area3_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area4_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area5_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area6_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area7_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area8_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area9_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area10_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area11_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area12_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area13_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area14_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area15_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area16_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area17_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area18_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area19_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area20_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area21_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area22_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area23_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area24_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area25_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Area26_checked]

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Factors_checked : bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmStage1Factors0_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Factors1_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Factors2_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1Factors3_checked]

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (19331) 20000)), ((mkRat (389079) 1000000), (mkRat (794193) 1000000)), ((mkRat (58169) 500000), (mkRat (200151) 500000)), ((mkRat (48109) 500000), (mkRat (296793) 1000000)), ((mkRat (24239) 200000), (mkRat (53939) 125000)), ((mkRat (146539) 500000), (mkRat (351931) 500000)), ((mkRat (320693) 1000000), (mkRat (14961) 20000)), ((mkRat (32567) 250000), (mkRat (527169) 1000000)), ((mkRat (205811) 250000), 1), ((mkRat (225887) 500000), (mkRat (440553) 500000)), ((mkRat (250459) 500000), (mkRat (878399) 1000000)), ((mkRat (30091) 40000), 1), ((mkRat (256059) 500000), (mkRat (431019) 500000)), ((mkRat (354011) 1000000), (mkRat (829853) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1CutData1 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (965777) 1000000)), ((mkRat (389079) 1000000), (mkRat (794193) 1000000)), ((mkRat (58169) 500000), (mkRat (200151) 500000)), ((mkRat (48109) 500000), (mkRat (29479) 100000)), ((mkRat (24239) 200000), (mkRat (53939) 125000)), ((mkRat (146539) 500000), (mkRat (701299) 1000000)), ((mkRat (320693) 1000000), (mkRat (14961) 20000)), ((mkRat (32567) 250000), (mkRat (527169) 1000000)), ((mkRat (825037) 1000000), 1), ((mkRat (225887) 500000), (mkRat (440553) 500000)), ((mkRat (514477) 1000000), (mkRat (878399) 1000000)), ((mkRat (30091) 40000), 1), ((mkRat (256059) 500000), (mkRat (431019) 500000)), ((mkRat (354011) 1000000), (mkRat (829853) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox1 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData2 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (965777) 1000000)), ((mkRat (389079) 1000000), (mkRat (794193) 1000000)), ((mkRat (58169) 500000), (mkRat (200151) 500000)), ((mkRat (48109) 500000), (mkRat (29479) 100000)), ((mkRat (60919) 500000), (mkRat (53939) 125000)), ((mkRat (74929) 250000), (mkRat (701299) 1000000)), ((mkRat (320693) 1000000), (mkRat (14961) 20000)), ((mkRat (32577) 250000), (mkRat (527169) 1000000)), ((mkRat (825037) 1000000), 1), ((mkRat (225887) 500000), (mkRat (440553) 500000)), ((mkRat (514477) 1000000), (mkRat (878399) 1000000)), ((mkRat (30091) 40000), 1), ((mkRat (256059) 500000), (mkRat (431019) 500000)), ((mkRat (354129) 1000000), (mkRat (103677) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox2 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData3 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (965777) 1000000)), ((mkRat (389079) 1000000), (mkRat (794193) 1000000)), ((mkRat (58169) 500000), (mkRat (200151) 500000)), ((mkRat (48109) 500000), (mkRat (29479) 100000)), ((mkRat (60919) 500000), (mkRat (3349) 8000)), ((mkRat (74929) 250000), (mkRat (701299) 1000000)), ((mkRat (327691) 1000000), (mkRat (46599) 62500)), ((mkRat (32577) 250000), (mkRat (527169) 1000000)), ((mkRat (825037) 1000000), 1), ((mkRat (113147) 250000), (mkRat (440553) 500000)), ((mkRat (514477) 1000000), (mkRat (878399) 1000000)), ((mkRat (30091) 40000), 1), ((mkRat (263243) 500000), (mkRat (431019) 500000)), ((mkRat (354129) 1000000), (mkRat (103677) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox3 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData4 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (965777) 1000000)), ((mkRat (389079) 1000000), (mkRat (392571) 500000)), ((mkRat (117099) 1000000), (mkRat (200151) 500000)), ((mkRat (19259) 200000), (mkRat (29479) 100000)), ((mkRat (60919) 500000), (mkRat (3349) 8000)), ((mkRat (74929) 250000), (mkRat (701299) 1000000)), ((mkRat (327691) 1000000), (mkRat (46599) 62500)), ((mkRat (32577) 250000), (mkRat (129521) 250000)), ((mkRat (825037) 1000000), 1), ((mkRat (113147) 250000), (mkRat (440553) 500000)), ((mkRat (514477) 1000000), (mkRat (878399) 1000000)), ((mkRat (188561) 250000), 1), ((mkRat (263243) 500000), (mkRat (431019) 500000)), ((mkRat (354129) 1000000), (mkRat (103677) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox4 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData5 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (38591) 40000)), ((mkRat (389079) 1000000), (mkRat (392571) 500000)), ((mkRat (117099) 1000000), (mkRat (200151) 500000)), ((mkRat (19259) 200000), (mkRat (29479) 100000)), ((mkRat (60919) 500000), (mkRat (3349) 8000)), ((mkRat (74929) 250000), (mkRat (701299) 1000000)), ((mkRat (327691) 1000000), (mkRat (46599) 62500)), ((mkRat (32577) 250000), (mkRat (129521) 250000)), ((mkRat (165021) 200000), 1), ((mkRat (113147) 250000), (mkRat (881071) 1000000)), ((mkRat (257277) 500000), (mkRat (439137) 500000)), ((mkRat (188561) 250000), 1), ((mkRat (263243) 500000), (mkRat (431019) 500000)), ((mkRat (354129) 1000000), (mkRat (103677) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox5 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData6 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (38591) 40000)), ((mkRat (389079) 1000000), (mkRat (392571) 500000)), ((mkRat (117099) 1000000), (mkRat (200151) 500000)), ((mkRat (19259) 200000), (mkRat (29479) 100000)), ((mkRat (60919) 500000), (mkRat (3349) 8000)), ((mkRat (74971) 250000), (mkRat (174153) 250000)), ((mkRat (327691) 1000000), (mkRat (46599) 62500)), ((mkRat (32843) 250000), (mkRat (129521) 250000)), ((mkRat (165021) 200000), 1), ((mkRat (113147) 250000), (mkRat (881071) 1000000)), ((mkRat (257277) 500000), (mkRat (439137) 500000)), ((mkRat (188561) 250000), 1), ((mkRat (263243) 500000), (mkRat (431019) 500000)), ((mkRat (355349) 1000000), (mkRat (103677) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox6 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData7 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (38591) 40000)), ((mkRat (389079) 1000000), (mkRat (392571) 500000)), ((mkRat (117099) 1000000), (mkRat (200151) 500000)), ((mkRat (19259) 200000), (mkRat (29479) 100000)), ((mkRat (121877) 1000000), (mkRat (3349) 8000)), ((mkRat (74971) 250000), (mkRat (174153) 250000)), ((mkRat (41299) 125000), (mkRat (740393) 1000000)), ((mkRat (32843) 250000), (mkRat (129521) 250000)), ((mkRat (165021) 200000), 1), ((mkRat (113147) 250000), (mkRat (881071) 1000000)), ((mkRat (257277) 500000), (mkRat (439137) 500000)), ((mkRat (188561) 250000), 1), ((mkRat (263333) 500000), (mkRat (431019) 500000)), ((mkRat (355349) 1000000), (mkRat (827707) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox7 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData8 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (38591) 40000)), ((mkRat (389079) 1000000), (mkRat (392571) 500000)), ((mkRat (118449) 1000000), (mkRat (400243) 1000000)), ((mkRat (19259) 200000), (mkRat (29479) 100000)), ((mkRat (121877) 1000000), (mkRat (413263) 1000000)), ((mkRat (74971) 250000), (mkRat (174153) 250000)), ((mkRat (41299) 125000), (mkRat (740393) 1000000)), ((mkRat (32843) 250000), (mkRat (129521) 250000)), ((mkRat (165021) 200000), 1), ((mkRat (453679) 1000000), (mkRat (881071) 1000000)), ((mkRat (257277) 500000), (mkRat (439137) 500000)), ((mkRat (188561) 250000), 1), ((mkRat (263333) 500000), (mkRat (53867) 62500)), ((mkRat (355349) 1000000), (mkRat (827707) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox8 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData9 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData10 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (38591) 40000)), ((mkRat (389079) 1000000), (mkRat (98133) 125000)), ((mkRat (118449) 1000000), (mkRat (400243) 1000000)), ((mkRat (19279) 200000), (mkRat (29479) 100000)), ((mkRat (121877) 1000000), (mkRat (413263) 1000000)), ((mkRat (74971) 250000), (mkRat (174153) 250000)), ((mkRat (41299) 125000), (mkRat (740393) 1000000)), ((mkRat (32843) 250000), (mkRat (129521) 250000)), ((mkRat (825203) 1000000), 1), ((mkRat (453679) 1000000), (mkRat (881071) 1000000)), ((mkRat (257327) 500000), (mkRat (439137) 500000)), ((mkRat (188737) 250000), 1), ((mkRat (263333) 500000), (mkRat (53867) 62500)), ((mkRat (355349) 1000000), (mkRat (827707) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox9 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData10 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData11 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (482203) 500000)), ((mkRat (389079) 1000000), (mkRat (98133) 125000)), ((mkRat (118449) 1000000), (mkRat (400243) 1000000)), ((mkRat (19279) 200000), (mkRat (29479) 100000)), ((mkRat (121877) 1000000), (mkRat (413263) 1000000)), ((mkRat (74971) 250000), (mkRat (348113) 500000)), ((mkRat (41299) 125000), (mkRat (740393) 1000000)), ((mkRat (32843) 250000), (mkRat (129521) 250000)), ((mkRat (825203) 1000000), 1), ((mkRat (453679) 1000000), (mkRat (881023) 1000000)), ((mkRat (257327) 500000), (mkRat (878053) 1000000)), ((mkRat (188737) 250000), 1), ((mkRat (263333) 500000), (mkRat (53867) 62500)), ((mkRat (178063) 500000), (mkRat (827707) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox10 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData11 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData12 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (482203) 500000)), ((mkRat (389079) 1000000), (mkRat (98133) 125000)), ((mkRat (118449) 1000000), (mkRat (400243) 1000000)), ((mkRat (19279) 200000), (mkRat (29479) 100000)), ((mkRat (121923) 1000000), (mkRat (413263) 1000000)), ((mkRat (300053) 1000000), (mkRat (348113) 500000)), ((mkRat (82611) 250000), (mkRat (740393) 1000000)), ((mkRat (66067) 500000), (mkRat (129521) 250000)), ((mkRat (825203) 1000000), 1), ((mkRat (453679) 1000000), (mkRat (881023) 1000000)), ((mkRat (257327) 500000), (mkRat (878053) 1000000)), ((mkRat (188737) 250000), 1), ((mkRat (263333) 500000), (mkRat (53867) 62500)), ((mkRat (178063) 500000), (mkRat (206873) 250000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox11 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData12 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData13 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (482203) 500000)), ((mkRat (389079) 1000000), (mkRat (98133) 125000)), ((mkRat (118449) 1000000), (mkRat (25011) 62500)), ((mkRat (19279) 200000), (mkRat (29479) 100000)), ((mkRat (121923) 1000000), (mkRat (413101) 1000000)), ((mkRat (300053) 1000000), (mkRat (348113) 500000)), ((mkRat (82611) 250000), (mkRat (740241) 1000000)), ((mkRat (66067) 500000), (mkRat (129521) 250000)), ((mkRat (825203) 1000000), 1), ((mkRat (226877) 500000), (mkRat (881023) 1000000)), ((mkRat (257327) 500000), (mkRat (878053) 1000000)), ((mkRat (188737) 250000), 1), ((mkRat (526799) 1000000), (mkRat (53867) 62500)), ((mkRat (178063) 500000), (mkRat (206873) 250000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox12 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData13 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmStage1CutData14 : List Cut := (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates.drop 65).take 1
def bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (482203) 500000)), ((mkRat (389079) 1000000), (mkRat (98133) 125000)), ((mkRat (118449) 1000000), (mkRat (25011) 62500)), ((mkRat (19279) 200000), (mkRat (29479) 100000)), ((mkRat (121923) 1000000), (mkRat (413101) 1000000)), ((mkRat (300053) 1000000), (mkRat (348113) 500000)), ((mkRat (82611) 250000), (mkRat (740241) 1000000)), ((mkRat (66067) 500000), (mkRat (129521) 250000)), ((mkRat (825203) 1000000), 1), ((mkRat (226877) 500000), (mkRat (881023) 1000000)), ((mkRat (257327) 500000), (mkRat (878053) 1000000)), ((mkRat (188737) 250000), 1), ((mkRat (526799) 1000000), (mkRat (215397) 250000)), ((mkRat (178063) 500000), (mkRat (206873) 250000))]
theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox13 bittt_node_rmpppmmmmpppmmmmmmmStage1CutData14 = some bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox14 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmmStage1CutData1 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData2 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData3 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData4 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData5 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData6 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData7 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData8 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData9 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData10 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData11 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData12 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData13 ++ (bittt_node_rmpppmmmmpppmmmmmmmStage1CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmmmmStage1CutBox14 = bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1Input updates = some bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmmmStage1Cut13_checked (bittt_node_rmpppmmmmpppmmmmmmmStage1Cut14_checked)))))))))))))))

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmmStage1Factors_checked bittt_node_rmpppmmmmpppmmmmmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmmmmStage1_checked : bittt_node_rmpppmmmmpppmmmmmmmStage1.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmmmmStage1Signs_checked bittt_node_rmpppmmmmpppmmmmmmmStage1Area_checked (bittt_node_rmpppmmmmpppmmmmmmmStage1Records_eq ▸ bittt_node_rmpppmmmmpppmmmmmmmStage1Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmmmmEndInput : Box := [((mkRat (347) 500), (mkRat (482203) 500000)), ((mkRat (389079) 1000000), (mkRat (98133) 125000)), ((mkRat (118449) 1000000), (mkRat (25011) 62500)), ((mkRat (19279) 200000), (mkRat (29479) 100000)), ((mkRat (121923) 1000000), (mkRat (413101) 1000000)), ((mkRat (300053) 1000000), (mkRat (348113) 500000)), ((mkRat (82611) 250000), (mkRat (740241) 1000000)), ((mkRat (66067) 500000), (mkRat (129521) 250000)), ((mkRat (825203) 1000000), 1), ((mkRat (226877) 500000), (mkRat (881023) 1000000)), ((mkRat (257327) 500000), (mkRat (878053) 1000000)), ((mkRat (188737) 250000), 1), ((mkRat (526799) 1000000), (mkRat (215397) 250000)), ((mkRat (178063) 500000), (mkRat (206873) 250000))]

def bittt_node_rmpppmmmmpppmmmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmmmEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmmmEndFacts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmEndFacts0
theorem bittt_node_rmpppmmmmpppmmmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts0 bittt_node_rmpppmmmmpppmmmmmmmEndSignData1 = some bittt_node_rmpppmmmmpppmmmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmmmEndFacts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmEndFacts1
theorem bittt_node_rmpppmmmmpppmmmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts1 bittt_node_rmpppmmmmpppmmmmmmmEndSignData2 = some bittt_node_rmpppmmmmpppmmmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmmmEndFacts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmEndFacts2
theorem bittt_node_rmpppmmmmpppmmmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts2 bittt_node_rmpppmmmmpppmmmmmmmEndSignData3 = some bittt_node_rmpppmmmmpppmmmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmmmEndFacts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmEndFacts3
theorem bittt_node_rmpppmmmmpppmmmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts3 bittt_node_rmpppmmmmpppmmmmmmmEndSignData4 = some bittt_node_rmpppmmmmpppmmmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmmEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmmmEnd.signs.drop 32).take 7
def bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmmmEndFacts4
theorem bittt_node_rmpppmmmmpppmmmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts4 bittt_node_rmpppmmmmpppmmmmmmmEndSignData5 = some bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts0 bittt_node_rmpppmmmmpppmmmmmmmEnd.signs = some bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmmmEndSignData1 ++ (bittt_node_rmpppmmmmpppmmmmmmmEndSignData2 ++ (bittt_node_rmpppmmmmpppmmmmmmmEndSignData3 ++ (bittt_node_rmpppmmmmpppmmmmmmmEndSignData4 ++ (bittt_node_rmpppmmmmpppmmmmmmmEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts0 steps = some bittt_node_rmpppmmmmpppmmmmmmmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmmmEndSigns4_checked (bittt_node_rmpppmmmmpppmmmmmmmEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds10_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds11_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds (88,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndSeeds_checked : bittt_node_rmpppmmmmpppmmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds0_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds1_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds2_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds3_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds4_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds5_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds6_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds7_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds8_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds9_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds10_checked, bittt_node_rmpppmmmmpppmmmmmmmEndSeeds11_checked]

def bittt_node_rmpppmmmmpppmmmmmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (89292469) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (389079) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (5512700731) 6250000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨259, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (47320026999) 62500000000))⟩,
    ⟨13, false, ((mkRat (482203) 500000))⟩,
    ⟨17, false, ((mkRat (482203) 500000))⟩,
    ⟨18, false, ((mkRat (423399790759) 500000000000))⟩,
    ⟨23, false, ((mkRat (2454404463) 7812500000))⟩,
    ⟨24, false, ((mkRat (98133) 125000))⟩,
    ⟨27, false, ((mkRat (86457430059) 125000000000))⟩,
    ⟨28, false, ((mkRat (98133) 125000))⟩,
    ⟨29, false, ((mkRat (20301068109) 31250000000))⟩,
    ⟨34, false, ((mkRat (197716421729) 200000000000))⟩,
    ⟨35, false, ((mkRat (681784342573) 1000000000000))⟩,
    ⟨38, false, ((mkRat (469519874177) 500000000000))⟩,
    ⟨47, false, ((mkRat (95626038317) 100000000000))⟩,
    ⟨48, false, ((mkRat (40263989377) 50000000000))⟩,
    ⟨78, false, ((mkRat (191618422221) 250000000000))⟩,
    ⟨123, false, ((mkRat (74487595583) 100000000000))⟩,
    ⟨124, false, ((mkRat (111203461) 250000000))⟩,
    ⟨127, false, ((mkRat (931963425743) 1000000000000))⟩,
    ⟨128, false, ((mkRat (437371574767) 500000000000))⟩,
    ⟨147, false, ((mkRat (18841105917) 50000000000))⟩,
    ⟨157, false, ((mkRat (654186694491) 1000000000000))⟩,
    ⟨234, false, ((mkRat (5687860253) 7812500000))⟩,
    ⟨235, false, ((mkRat (266124251801) 500000000000))⟩,
    ⟨238, false, ((mkRat (23841870673) 40000000000))⟩,
    ⟨247, false, ((mkRat (217195583933) 250000000000))⟩,
    ⟨248, false, ((mkRat (390829) 500000))⟩,
    ⟨257, false, ((mkRat (733886504779) 1000000000000))⟩,
    ⟨278, false, ((mkRat (11078816829) 20000000000))⟩,
    ⟨457, false, ((mkRat (629438364079) 1000000000000))⟩,
    ⟨478, false, ((mkRat (106744388967) 250000000000))⟩,
    ⟨19, false, ((mkRat (389203) 500000))⟩,
    ⟨467, false, ((mkRat (682783) 1000000))⟩,
    ⟨468, false, ((mkRat (297829) 500000))⟩,
    ⟨25, true, ((mkRat (23711) 200000))⟩,
    ⟨135, true, ((mkRat (119517) 1000000))⟩,
    ⟨134, true, ((mkRat (106859) 1000000))⟩,
    ⟨124, true, ((mkRat (2797) 25000))⟩,
    ⟨245, true, ((mkRat (102747) 1000000))⟩,
    ⟨257, true, ((mkRat (279077) 1000000))⟩,
    ⟨267, true, ((mkRat (23153) 200000))⟩,
    ⟨345, true, ((mkRat (70111) 500000))⟩,
    ⟨346, true, ((mkRat (69721) 500000))⟩,
    ⟨134, true, ((mkRat (26817) 200000))⟩,
    ⟨124, true, ((mkRat (117719) 1000000))⟩,
    ⟨147, true, ((mkRat (1509) 15625))⟩,
    ⟨78, true, ((mkRat (237) 800))⟩,
    ⟨178, true, ((mkRat (13163) 125000))⟩,
    ⟨279, true, ((mkRat (22059) 200000))⟩,
    ⟨245, true, ((mkRat (1601) 12500))⟩,
    ⟨135, true, ((mkRat (42647) 250000))⟩,
    ⟨157, true, ((mkRat (49371) 250000))⟩,
    ⟨169, true, ((mkRat (143333) 1000000))⟩,
    ⟨139, true, ((mkRat (26917) 250000))⟩,
    ⟨239, true, ((mkRat (101557) 1000000))⟩,
    ⟨468, true, ((mkRat (85331) 500000))⟩,
    ⟨469, true, ((mkRat (143333) 1000000))⟩,
    ⟨158, true, ((mkRat (139677) 1000000))⟩,
    ⟨459, true, ((mkRat (100813) 1000000))⟩,
    ⟨56, true, ((mkRat (1017) 10000))⟩,
    ⟨245, true, ((mkRat (32111) 250000))⟩,
    ⟨136, true, ((mkRat (126639) 1000000))⟩,
    ⟨367, true, ((mkRat (6197) 62500))⟩,
    ⟨458, true, ((mkRat (103159) 1000000))⟩,
    ⟨189, true, ((mkRat (97229) 1000000))⟩,
    ⟨35, true, ((mkRat (2877) 10000))⟩,
    ⟨37, true, ((mkRat (8911) 31250))⟩,
    ⟨48, true, ((mkRat (289159) 1000000))⟩,
    ⟨49, true, ((mkRat (286813) 1000000))⟩,
    ⟨123, true, ((mkRat (312639) 1000000))⟩,
    ⟨129, true, ((mkRat (329333) 1000000))⟩,
    ⟨138, true, ((mkRat (297897) 1000000))⟩,
    ⟨234, true, ((mkRat (162721) 500000))⟩,
    ⟨238, true, ((mkRat (287557) 1000000))⟩,
    ⟨248, true, ((mkRat (178331) 500000))⟩,
    ⟨249, true, ((mkRat (329333) 1000000))⟩,
    ⟨278, true, ((mkRat (59259) 200000))⟩,
    ⟨467, true, ((mkRat (329333) 1000000))⟩,
    ⟨345, true, ((mkRat (249463) 1000000))⟩,
    ⟨458, true, ((mkRat (149481) 1000000))⟩,
    ⟨459, true, ((mkRat (36459) 250000))⟩,
    ⟨16, false, ((mkRat (26557) 40000))⟩,
    ⟨367, true, ((mkRat (120507) 1000000))⟩,
    ⟨25, true, ((mkRat (121979) 1000000))⟩,
    ⟨35, false, ((mkRat (16153) 25000))⟩,
    ⟨168, true, ((mkRat (97943) 500000))⟩,
    ⟨346, true, ((mkRat (162863) 1000000))⟩,
    ⟨567, true, ((mkRat (70887) 500000))⟩,
    ⟨489, true, ((mkRat (11931) 100000))⟩,
    ⟨167, false, ((mkRat (722601) 1000000))⟩,
    ⟨239, true, ((mkRat (121267) 1000000))⟩,
    ⟨146, true, ((mkRat (104497) 1000000))⟩,
    ⟨468, true, ((mkRat (26039) 125000))⟩,
    ⟨469, true, ((mkRat (71763) 500000))⟩,
    ⟨29, false, ((mkRat (589099) 1000000))⟩,
    ⟨149, true, ((mkRat (103267) 1000000))⟩,
    ⟨249, false, ((mkRat (651333) 1000000))⟩,
    ⟨156, true, ((mkRat (13023) 125000))⟩,
    ⟨159, true, ((mkRat (132607) 1000000))⟩,
    ⟨267, true, ((mkRat (117823) 1000000))⟩,
    ⟨467, false, ((mkRat (325493) 500000))⟩,
    ⟨678, false, ((mkRat (472929) 1000000))⟩,
    ⟨26, true, ((mkRat (95391) 1000000))⟩,
    ⟨279, true, ((mkRat (115977) 1000000))⟩,
    ⟨239, true, ((mkRat (131259) 1000000))⟩,
    ⟨489, false, ((mkRat (222677) 500000))⟩,
    ⟨689, false, ((mkRat (286929) 1000000))⟩,
    ⟨29, true, ((mkRat (281391) 1000000))⟩,
    ⟨37, true, ((mkRat (306507) 1000000))⟩,
    ⟨48, true, ((mkRat (335481) 1000000))⟩,
    ⟨238, true, ((mkRat (317259) 1000000))⟩,
    ⟨248, true, ((mkRat (49289) 125000))⟩,
    ⟨257, true, ((mkRat (352597) 1000000))⟩,
    ⟨278, true, ((mkRat (301977) 1000000))⟩,
    ⟨348, true, ((mkRat (30531) 100000))⟩,
    ⟨26, true, ((mkRat (23933) 250000))⟩,
    ⟨267, true, ((mkRat (118499) 1000000))⟩,
    ⟨134, true, ((mkRat (137123) 1000000))⟩,
    ⟨124, true, ((mkRat (61123) 500000))⟩,
    ⟨147, true, ((mkRat (19423) 200000))⟩,
    ⟨279, true, ((mkRat (116073) 1000000))⟩,
    ⟨245, true, ((mkRat (32623) 250000))⟩,
    ⟨157, true, ((mkRat (103097) 500000))⟩,
    ⟨169, true, ((mkRat (150101) 1000000))⟩,
    ⟨139, true, ((mkRat (113929) 1000000))⟩,
    ⟨56, true, ((mkRat (1289) 12500))⟩,
    ⟨456, true, ((mkRat (23783) 200000))⟩,
    ⟨469, true, ((mkRat (4713) 31250))⟩,
    ⟨29, true, ((mkRat (70433) 250000))⟩,
    ⟨35, true, ((mkRat (1807) 6250))⟩,
    ⟨46, true, ((mkRat (63007) 200000))⟩,
    ⟨129, true, ((mkRat (336101) 1000000))⟩,
    ⟨249, true, ((mkRat (21051) 62500))⟩,
    ⟨278, true, ((mkRat (302073) 1000000))⟩,
    ⟨467, true, ((mkRat (21051) 62500))⟩,
    ⟨456, true, ((mkRat (977) 8000))⟩,
    ⟨458, true, ((mkRat (39949) 250000))⟩,
    ⟨345, true, ((mkRat (12881) 50000))⟩,
    ⟨16, false, ((mkRat (652161) 1000000))⟩,
    ⟨367, true, ((mkRat (25341) 200000))⟩,
    ⟨25, true, ((mkRat (61269) 500000))⟩,
    ⟨35, false, ((mkRat (637963) 1000000))⟩,
    ⟨346, true, ((mkRat (83067) 500000))⟩,
    ⟨567, true, ((mkRat (71319) 500000))⟩,
    ⟨489, true, ((mkRat (123067) 1000000))⟩,
    ⟨146, true, ((mkRat (105819) 1000000))⟩,
    ⟨169, true, ((mkRat (39003) 250000))⟩,
    ⟨468, true, ((mkRat (113099) 500000))⟩,
    ⟨49, true, ((mkRat (429121) 1000000))⟩,
    ⟨149, true, ((mkRat (104447) 1000000))⟩,
    ⟨156, true, ((mkRat (105117) 1000000))⟩,
    ⟨159, true, ((mkRat (136883) 1000000))⟩,
    ⟨267, true, ((mkRat (11851) 100000))⟩,
    ⟨26, true, ((mkRat (95781) 1000000))⟩,
    ⟨279, true, ((mkRat (4643) 40000))⟩,
    ⟨239, true, ((mkRat (137099) 1000000))⟩,
    ⟨29, true, ((mkRat (281781) 1000000))⟩,
    ⟨37, true, ((mkRat (62541) 200000))⟩,
    ⟨48, true, ((mkRat (86449) 250000))⟩,
    ⟨129, true, ((mkRat (85503) 250000))⟩,
    ⟨238, true, ((mkRat (323099) 1000000))⟩,
    ⟨248, true, ((mkRat (206099) 500000))⟩,
    ⟨257, true, ((mkRat (88537) 250000))⟩,
    ⟨348, true, ((mkRat (309067) 1000000))⟩,
    ⟨26, true, ((mkRat (23947) 250000))⟩,
    ⟨134, true, ((mkRat (137557) 1000000))⟩,
    ⟨124, true, ((mkRat (7667) 62500))⟩,
    ⟨147, true, ((mkRat (19433) 200000))⟩,
    ⟨245, true, ((mkRat (327) 2500))⟩,
    ⟨157, true, ((mkRat (206377) 1000000))⟩,
    ⟨139, true, ((mkRat (115027) 1000000))⟩,
    ⟨56, true, ((mkRat (5167) 50000))⟩,
    ⟨467, true, ((mkRat (339329) 1000000))⟩,
    ⟨469, true, ((mkRat (15221) 100000))⟩,
    ⟨29, true, ((mkRat (70447) 250000))⟩,
    ⟨35, true, ((mkRat (14467) 50000))⟩,
    ⟨46, true, ((mkRat (63693) 200000))⟩,
    ⟨249, true, ((mkRat (33821) 100000))⟩,
    ⟨456, true, ((mkRat (122769) 1000000))⟩,
    ⟨458, true, ((mkRat (8163) 50000))⟩,
    ⟨459, true, ((mkRat (173041) 1000000))⟩,
    ⟨345, true, ((mkRat (65407) 250000))⟩,
    ⟨367, true, ((mkRat (31921) 250000))⟩,
    ⟨25, true, ((mkRat (981) 8000))⟩,
    ⟨35, false, ((mkRat (126791) 200000))⟩,
    ⟨346, true, ((mkRat (41943) 250000))⟩,
    ⟨469, true, ((mkRat (3081) 20000))⟩,
    ⟨567, true, ((mkRat (8933) 62500))⟩,
    ⟨489, true, ((mkRat (31213) 250000))⟩,
    ⟨146, true, ((mkRat (10597) 100000))⟩,
    ⟨169, true, ((mkRat (158507) 1000000))⟩,
    ⟨468, true, ((mkRat (232233) 1000000))⟩,
    ⟨49, true, ((mkRat (436217) 1000000))⟩,
    ⟨149, true, ((mkRat (104581) 1000000))⟩,
    ⟨156, true, ((mkRat (6571) 62500))⟩,
    ⟨159, true, ((mkRat (8571) 62500))⟩,
    ⟨26, true, ((mkRat (95789) 1000000))⟩,
    ⟨239, true, ((mkRat (17281) 125000))⟩,
    ⟨27, true, ((mkRat (307299) 1000000))⟩,
    ⟨29, true, ((mkRat (281789) 1000000))⟩,
    ⟨37, true, ((mkRat (78421) 250000))⟩,
    ⟨48, true, ((mkRat (17463) 50000))⟩,
    ⟨129, true, ((mkRat (344507) 1000000))⟩,
    ⟨238, true, ((mkRat (40531) 125000))⟩,
    ⟨248, true, ((mkRat (418233) 1000000))⟩,
    ⟨249, true, ((mkRat (6801) 20000))⟩,
    ⟨257, true, ((mkRat (177219) 500000))⟩,
    ⟨348, true, ((mkRat (77713) 250000))⟩,
    ⟨134, true, ((mkRat (137763) 1000000))⟩,
    ⟨124, true, ((mkRat (12273) 100000))⟩,
    ⟨147, true, ((mkRat (24293) 250000))⟩,
    ⟨245, true, ((mkRat (65423) 500000))⟩,
    ⟨157, true, ((mkRat (51603) 250000))⟩,
    ⟨139, true, ((mkRat (57599) 500000))⟩,
    ⟨56, true, ((mkRat (51687) 500000))⟩,
    ⟨467, true, ((mkRat (170169) 500000))⟩,
    ⟨35, true, ((mkRat (144687) 500000))⟩,
    ⟨46, true, ((mkRat (319143) 1000000))⟩,
    ⟨456, true, ((mkRat (61439) 500000))⟩,
    ⟨458, true, ((mkRat (164427) 1000000))⟩,
    ⟨459, true, ((mkRat (1089) 6250))⟩,
    ⟨345, true, ((mkRat (262027) 1000000))⟩,
    ⟨367, true, ((mkRat (63919) 500000))⟩,
    ⟨25, true, ((mkRat (61319) 500000))⟩,
    ⟨35, false, ((mkRat (158389) 250000))⟩,
    ⟨346, true, ((mkRat (167937) 1000000))⟩,
    ⟨469, true, ((mkRat (77653) 500000))⟩,
    ⟨567, true, ((mkRat (28609) 200000))⟩,
    ⟨489, true, ((mkRat (62727) 500000))⟩,
    ⟨146, true, ((mkRat (3313) 31250))⟩,
    ⟨169, true, ((mkRat (79549) 500000))⟩,
    ⟨468, true, ((mkRat (234359) 1000000))⟩,
    ⟨49, true, ((mkRat (2193) 5000))⟩,
    ⟨149, true, ((mkRat (52311) 500000))⟩,
    ⟨156, true, ((mkRat (5257) 50000))⟩,
    ⟨159, true, ((mkRat (13739) 100000))⟩,
    ⟨239, true, ((mkRat (69237) 500000))⟩,
    ⟨37, true, ((mkRat (156919) 500000))⟩,
    ⟨48, true, ((mkRat (350427) 1000000))⟩,
    ⟨129, true, ((mkRat (172549) 500000))⟩,
    ⟨238, true, ((mkRat (162237) 500000))⟩,
    ⟨248, true, ((mkRat (420359) 1000000))⟩,
    ⟨249, true, ((mkRat (170653) 500000))⟩,
    ⟨257, true, ((mkRat (70911) 200000))⟩,
    ⟨348, true, ((mkRat (155727) 500000))⟩,
    ⟨467, true, ((mkRat (170653) 500000))⟩,
    ⟨134, true, ((mkRat (137833) 1000000))⟩,
    ⟨124, true, ((mkRat (61369) 500000))⟩,
    ⟨147, true, ((mkRat (97173) 1000000))⟩,
    ⟨245, true, ((mkRat (32713) 250000))⟩,
    ⟨157, true, ((mkRat (8257) 40000))⟩,
    ⟨139, true, ((mkRat (23047) 200000))⟩,
    ⟨56, true, ((mkRat (103379) 1000000))⟩,
    ⟨35, true, ((mkRat (289379) 1000000))⟩,
    ⟨46, true, ((mkRat (319257) 1000000))⟩,
    ⟨456, true, ((mkRat (1229) 10000))⟩,
    ⟨458, true, ((mkRat (164831) 1000000))⟩,
    ⟨459, true, ((mkRat (87359) 500000))⟩,
    ⟨345, true, ((mkRat (32763) 125000))⟩,
    ⟨367, true, ((mkRat (127863) 1000000))⟩,
    ⟨25, true, ((mkRat (1533) 12500))⟩,
    ⟨35, false, ((mkRat (633479) 1000000))⟩,
    ⟨346, true, ((mkRat (5249) 31250))⟩,
    ⟨469, true, ((mkRat (155733) 1000000))⟩,
    ⟨567, true, ((mkRat (143157) 1000000))⟩,
    ⟨489, true, ((mkRat (62833) 500000))⟩,
    ⟨146, true, ((mkRat (106029) 1000000))⟩,
    ⟨169, true, ((mkRat (15927) 100000))⟩,
    ⟨468, true, ((mkRat (235099) 1000000))⟩,
    ⟨49, true, ((mkRat (439403) 1000000))⟩,
    ⟨149, true, ((mkRat (20927) 200000))⟩,
    ⟨156, true, ((mkRat (105141) 1000000))⟩,
    ⟨159, true, ((mkRat (137559) 1000000))⟩,
    ⟨239, true, ((mkRat (69259) 500000))⟩,
    ⟨37, true, ((mkRat (313863) 1000000))⟩,
    ⟨48, true, ((mkRat (350831) 1000000))⟩,
    ⟨129, true, ((mkRat (34527) 100000))⟩,
    ⟨238, true, ((mkRat (162259) 500000))⟩,
    ⟨248, true, ((mkRat (421099) 1000000))⟩,
    ⟨249, true, ((mkRat (341733) 1000000))⟩,
    ⟨257, true, ((mkRat (354667) 1000000))⟩,
    ⟨348, true, ((mkRat (155833) 500000))⟩,
    ⟨467, true, ((mkRat (341733) 1000000))⟩,
    ⟨134, true, ((mkRat (137857) 1000000))⟩,
    ⟨124, true, ((mkRat (6137) 50000))⟩,
    ⟨245, true, ((mkRat (130853) 1000000))⟩,
    ⟨157, true, ((mkRat (206439) 1000000))⟩,
    ⟨139, true, ((mkRat (28811) 250000))⟩,
    ⟨56, true, ((mkRat (5169) 50000))⟩,
    ⟨35, true, ((mkRat (14469) 50000))⟩,
    ⟨46, true, ((mkRat (3991) 12500))⟩,
    ⟨456, true, ((mkRat (24581) 200000))⟩,
    ⟨458, true, ((mkRat (41243) 250000))⟩,
    ⟨459, true, ((mkRat (174879) 1000000))⟩,
    ⟨345, true, ((mkRat (131063) 500000))⟩,
    ⟨367, true, ((mkRat (127867) 1000000))⟩,
    ⟨35, false, ((mkRat (633457) 1000000))⟩,
    ⟨346, true, ((mkRat (167977) 1000000))⟩,
    ⟨469, true, ((mkRat (155877) 1000000))⟩,
    ⟨489, true, ((mkRat (6287) 50000))⟩,
    ⟨146, true, ((mkRat (53017) 500000))⟩,
    ⟨169, true, ((mkRat (31867) 200000))⟩,
    ⟨468, true, ((mkRat (235357) 1000000))⟩,
    ⟨49, true, ((mkRat (439681) 1000000))⟩,
    ⟨149, true, ((mkRat (104639) 1000000))⟩,
    ⟨156, true, ((mkRat (105143) 1000000))⟩,
    ⟨159, true, ((mkRat (6881) 50000))⟩,
    ⟨239, true, ((mkRat (138527) 1000000))⟩,
    ⟨37, true, ((mkRat (313867) 1000000))⟩,
    ⟨46, true, ((mkRat (63857) 200000))⟩,
    ⟨48, true, ((mkRat (87743) 250000))⟩,
    ⟨129, true, ((mkRat (69067) 200000))⟩,
    ⟨238, true, ((mkRat (324527) 1000000))⟩,
    ⟨248, true, ((mkRat (421357) 1000000))⟩,
    ⟨249, true, ((mkRat (341877) 1000000))⟩,
    ⟨348, true, ((mkRat (15587) 50000))⟩,
    ⟨134, true, ((mkRat (68933) 500000))⟩,
    ⟨139, true, ((mkRat (115247) 1000000))⟩,
    ⟨456, true, ((mkRat (61453) 500000))⟩,
    ⟨458, true, ((mkRat (165021) 1000000))⟩,
    ⟨459, true, ((mkRat (87467) 500000))⟩,
    ⟨345, true, ((mkRat (32767) 125000))⟩,
    ⟨35, false, ((mkRat (633447) 1000000))⟩,
    ⟨346, true, ((mkRat (167981) 1000000))⟩,
    ⟨469, true, ((mkRat (155927) 1000000))⟩,
    ⟨489, true, ((mkRat (62883) 500000))⟩,
    ⟨146, true, ((mkRat (21207) 200000))⟩,
    ⟨169, true, ((mkRat (159359) 1000000))⟩,
    ⟨468, true, ((mkRat (117723) 500000))⟩,
    ⟨49, true, ((mkRat (219889) 500000))⟩,
    ⟨149, true, ((mkRat (327) 3125))⟩,
    ⟨239, true, ((mkRat (138529) 1000000))⟩,
    ⟨46, true, ((mkRat (159643) 500000))⟩,
    ⟨48, true, ((mkRat (351021) 1000000))⟩,
    ⟨129, true, ((mkRat (345359) 1000000))⟩,
    ⟨248, true, ((mkRat (210723) 500000))⟩,
    ⟨249, true, ((mkRat (341927) 1000000))⟩,
    ⟨348, true, ((mkRat (155883) 500000))⟩,
    ⟨467, true, ((mkRat (341927) 1000000))⟩,
    ⟨134, true, ((mkRat (137869) 1000000))⟩,
    ⟨456, true, ((mkRat (122907) 1000000))⟩,
    ⟨458, true, ((mkRat (165037) 1000000))⟩,
    ⟨459, true, ((mkRat (174953) 1000000))⟩,
    ⟨345, true, ((mkRat (131069) 500000))⟩,
    ⟨35, false, ((mkRat (126689) 200000))⟩,
    ⟨346, true, ((mkRat (83991) 500000))⟩,
    ⟨469, true, ((mkRat (19493) 125000))⟩,
    ⟨567, true, ((mkRat (35807) 250000))⟩,
    ⟨489, true, ((mkRat (5031) 40000))⟩,
    ⟨468, true, ((mkRat (235477) 1000000))⟩,
    ⟨49, true, ((mkRat (439811) 1000000))⟩,
    ⟨149, true, ((mkRat (104641) 1000000))⟩,
    ⟨48, true, ((mkRat (351037) 1000000))⟩,
    ⟨248, true, ((mkRat (421477) 1000000))⟩,
    ⟨249, true, ((mkRat (42743) 125000))⟩,
    ⟨257, true, ((mkRat (177369) 500000))⟩,
    ⟨348, true, ((mkRat (12471) 40000))⟩,
    ⟨467, true, ((mkRat (42743) 125000))⟩,
    ⟨134, true, ((mkRat (13787) 100000))⟩,
    ⟨157, true, ((mkRat (206447) 1000000))⟩,
    ⟨139, true, ((mkRat (7203) 62500))⟩,
    ⟨89, true, ((mkRat (178437) 1000000))⟩,
    ⟨78, true, ((mkRat (364437) 1000000))⟩,
    ⟨458, true, ((mkRat (165043) 1000000))⟩,
    ⟨459, true, ((mkRat (2187) 12500))⟩,
    ⟨345, true, ((mkRat (262139) 1000000))⟩,
    ⟨35, false, ((mkRat (158361) 250000))⟩,
    ⟨469, true, ((mkRat (3119) 20000))⟩,
    ⟨468, true, ((mkRat (7359) 31250))⟩,
    ⟨156, true, ((mkRat (13143) 125000))⟩,
    ⟨136, false, ((mkRat (248011) 500000))⟩,
    ⟨48, true, ((mkRat (351043) 1000000))⟩,
    ⟨248, true, ((mkRat (26343) 62500))⟩,
    ⟨467, true, ((mkRat (6839) 20000))⟩,
    ⟨68, true, ((mkRat (104539) 500000))⟩,
    ⟨458, true, ((mkRat (33009) 200000))⟩,
    ⟨567, true, ((mkRat (143231) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmmmEndRecords_eq : bittt_node_rmpppmmmmpppmmmmmmmEndRecords = bittt_node_rmpppmmmmpppmmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea0_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea1_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea2_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea3_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea4_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea5_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea6_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea7_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea8_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea9_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea10_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea11_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea12_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea13_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea14_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea15_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea16_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea17_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea18_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea19_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea20_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea21_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea22_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea23_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea24_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea25_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea26_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea27_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea28_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 bittt_node_rmpppmmmmpppmmmmmmmEndRecords (336,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmmmEndArea_checked :
    bittt_node_rmpppmmmmpppmmmmmmmEnd.area.check .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput bittt_node_rmpppmmmmpppmmmmmmmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 10)] bittt_node_rmpppmmmmpppmmmmmmmEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmmmEndArea0_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea1_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea2_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea3_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea4_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea5_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea6_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea7_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea8_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea9_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea10_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea11_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea12_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea13_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea14_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea15_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea16_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea17_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea18_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea19_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea20_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea21_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea22_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea23_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea24_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea25_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea26_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea27_checked, bittt_node_rmpppmmmmpppmmmmmmmEndArea28_checked]

theorem bittt_node_rmpppmmmmpppmmmmmmmEnd_checked : bittt_node_rmpppmmmmpppmmmmmmmEnd.check .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmpppmmmmpppmmmmmmmEndSigns_checked bittt_node_rmpppmmmmpppmmmmmmmEndArea_checked
  rw [← bittt_node_rmpppmmmmpppmmmmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmmm : Branch :=
  .refine bittt_node_rmpppmmmmpppmmmmmmmStage0 (.refine bittt_node_rmpppmmmmpppmmmmmmmStage1 (.weighted bittt_node_rmpppmmmmpppmmmmmmmEnd))

theorem bittt_node_rmpppmmmmpppmmmmmmm_checked : bittt_node_rmpppmmmmpppmmmmmmm.check .bittt [((mkRat (347) 500), (mkRat (97367) 100000)), ((mkRat (339207) 1000000), (mkRat (239503) 250000)), ((mkRat (97067) 1000000), (mkRat (100193) 250000)), ((mkRat (23877) 250000), (mkRat (37693) 125000)), ((mkRat (120759) 1000000), (mkRat (264261) 500000)), ((mkRat (1817) 6250), (mkRat (376931) 500000)), ((mkRat (312759) 1000000), (mkRat (855571) 1000000)), ((mkRat (61679) 500000), (mkRat (3053) 5000)), ((mkRat (204583) 250000), 1), ((mkRat (405523) 1000000), (mkRat (440841) 500000)), ((mkRat (496863) 1000000), (mkRat (881473) 1000000)), ((mkRat (742227) 1000000), 1), ((mkRat (229263) 500000), (mkRat (881473) 1000000)), ((mkRat (20219) 62500), (mkRat (167699) 200000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppmmmmmmmStage0.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage0Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) && (bittt_node_rmpppmmmmpppmmmmmmmStage1.check .bittt bittt_node_rmpppmmmmpppmmmmmmmStage1Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) && (bittt_node_rmpppmmmmpppmmmmmmmEnd.check .bittt bittt_node_rmpppmmmmpppmmmmmmmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppmmmmmmmStage0_checked, bittt_node_rmpppmmmmpppmmmmmmmStage1_checked, bittt_node_rmpppmmmmpppmmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
