module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 2, ((2, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (37029505677) 62500000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨2, 0, 6, 7, 9⟩ ((2, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (150080382441) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (21086650967) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (1331599239) 12500000000))),
    (.cost (1, 2, 8) true [9], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (2617659597) 25000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (206314325039) 250000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (82358502983) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (37029505677) 62500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (39346124317) 50000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [34, 8, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (354693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 42, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 6), [62, 28, 32], ⟨areaIndex (3, 6, 7), false, ((mkRat (28687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [9, 15, 12, 14, 55], ⟨areaIndex (0, 4, 9), true, ((mkRat (84581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [29, 69, 33, 5, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (90813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 10, 20, 9, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (101291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 9, 35, 5, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (51279) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 9, 35, 5, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (202987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 9, 37, 5, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (202987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 11, 40, 5, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (380093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [36, 76, 40, 9, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (42419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [29, 21, 40, 16, 63], ⟨areaIndex (1, 3, 7), true, ((mkRat (175177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 6, 7, 8⟩), [63, 71, 28, 40, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (273593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [36, 2, 22, 9, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (75817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [44, 2, 22, 13, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (113419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [75, 13, 79, 6, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (415869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [79, 14, 44, 9, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (328369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [79, 72, 45, 9, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (63727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [86, 14, 46, 9, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (93809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [38, 24, 20, 47, 81], ⟨areaIndex (1, 6, 7), true, ((mkRat (2529) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 3⟩), [29, 3, 80, 73, 54], ⟨areaIndex (1, 2, 7), true, ((mkRat (226961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [40, 13, 44, 76, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (9381) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [41, 13, 45, 76, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (42217) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [29, 44, 84, 40, 66], ⟨areaIndex (2, 7, 8), true, ((mkRat (253297) 1000000))⟩⟩,
    ⟨.relation (.six 0 1 2 3 6 7), [28, 3, 38, 0, 32, 1, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (15751) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 7), [32, 1, 88, 5, 89, 10, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (5339) 40000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 7), [28, 13, 38, 6, 32, 9, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (111993) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [75, 15, 86, 69, 30, 14, 55], ⟨areaIndex (2, 4, 9), true, ((mkRat (87117) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 7 8), [29, 24, 40, 94, 92, 20, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (96047) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 26, 79, 4, 76, 23, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (162113) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [9, 32, 79, 7, 13, 28, 54], ⟨areaIndex (2, 4, 6), true, ((mkRat (31409) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [40, 7, 90, 28, 11, 32, 54], ⟨areaIndex (2, 6, 8), true, ((mkRat (50777) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 9), [41, 7, 91, 28, 77, 32, 54], ⟨areaIndex (2, 6, 9), true, ((mkRat (62043) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [69, 86, 34, 9, 15, 75, 67], ⟨areaIndex (0, 2, 9), true, ((mkRat (140071) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 8 9), [18, 86, 34, 82, 27, 75, 67], ⟨areaIndex (1, 2, 9), true, ((mkRat (150693) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 7 8), [44, 28, 92, 74, 31, 38, 64], ⟨areaIndex (3, 6, 8), true, ((mkRat (98549) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 8 9), [34, 76, 15, 29, 102, 40, 52], ⟨areaIndex (3, 7, 9), true, ((mkRat (100597) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 2 3 7 8), [29, 43, 40, 99, 92, 74, 63], ⟨areaIndex (4, 6, 7), true, ((mkRat (22399) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [76, 46, 40, 87, 11, 45, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (69517) 500000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 6 7), [28, 45, 38, 96, 32, 107, 62], ⟨areaIndex (4, 6, 9), true, ((mkRat (11469) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 106, 9, 32, 6, 38, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (108569) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [5, 108, 9, 101, 6, 39, 61], ⟨areaIndex (0, 6, 9), true, ((mkRat (30727) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 48, 14, 105, 11, 45, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (3459) 12500))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 7), [5, 48, 29, 15, 76, 34, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (6613) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [29, 50, 54], ⟨areaIndex (0, 2, 7), false, ((mkRat (230723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [78, 50, 55], ⟨areaIndex (0, 2, 8), false, ((mkRat (777507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [34, 102, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (233071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [85, 9, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (40769) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [107, 9, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (322817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [39, 10, 110], ⟨areaIndex (0, 3, 9), true, ((mkRat (53977) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [111, 15, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (1446) 3125))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [34, 103, 27], ⟨areaIndex (1, 2, 8), true, ((mkRat (336693) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [112, 98, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (387373) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [28, 100, 104], ⟨areaIndex (2, 3, 8), true, ((mkRat (394657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [107, 112, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (182147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [49, 20, 10, 93, 2, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (790353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [49, 20, 10, 93, 9, 82], ⟨areaIndex (3, 4, 6), true, ((mkRat (10581) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [114, 34, 15, 102, 5, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (355549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [114, 34, 15, 102, 9, 75, 67], ⟨areaIndex (3, 4, 9), false, ((mkRat (79213) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [114, 34, 15, 102, 76, 29, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (152683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [53, 125, 95, 10, 119, 40, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (37497) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 9, true⟩, [54, 38, 109, 10, 117, 107, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (18993) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 112, 15, 118, 2, 82, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (12343) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 8, false⟩, [61, 125, 99, 28, 122, 123], ⟨areaIndex (3, 6, 8), true, ((mkRat (28131) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 4, true⟩, [62, 38, 32, 28, 6, 9, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (620949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 8, true⟩, [62, 38, 32, 28, 115, 11, 119], ⟨areaIndex (0, 6, 8), true, ((mkRat (33061) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 4, true⟩, [62, 38, 32, 28, 17, 82, 83], ⟨areaIndex (1, 4, 6), true, ((mkRat (60603) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 1, 8, true⟩, [62, 38, 32, 28, 120, 121, 25], ⟨areaIndex (1, 6, 8), true, ((mkRat (8147) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 3, 8, true⟩, [62, 38, 32, 28, 63, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (115853) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [62, 38, 32, 28, 34, 112, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (104083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 2, false⟩, [63, 132, 100, 28, 5, 115], ⟨areaIndex (0, 2, 6), true, ((mkRat (105051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [63, 132, 100, 28, 65, 67], ⟨areaIndex (4, 6, 8), false, ((mkRat (582191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [140, 138, 46, 130, 124, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (127809) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 48, 46, 45, 9, 76, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (138891) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 6, false⟩, [68, 48, 46, 45, 133, 109, 134], ⟨areaIndex (0, 6, 9), true, ((mkRat (346249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [68, 48, 46, 45, 135, 97, 136], ⟨areaIndex (1, 6, 9), true, ((mkRat (4273) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 6, false⟩, [68, 48, 46, 45, 99, 32, 100], ⟨areaIndex (2, 6, 9), true, ((mkRat (9547) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [68, 48, 46, 45, 125, 38, 132], ⟨areaIndex (3, 6, 9), true, ((mkRat (98833) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (509) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 8) false), ((mkRat (259889) 1000000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1798281) 1000000)⟩, [9, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (666827) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (104117748943) 125000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (16835285477) 100000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (3308914153) 6250000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1404662045321) 1000000000000)⟩, [9, 126], ⟨areaIndex (0, 4, 9), true, ((mkRat (87507) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [112, 142, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (97603) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [126, 146, 10], ⟨areaIndex (0, 6, 9), false, ((mkRat (103853) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [15, 143, 138], ⟨areaIndex (0, 6, 8), true, ((mkRat (135833) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [27, 144, 138], ⟨areaIndex (1, 6, 8), true, ((mkRat (368003) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [28, 145, 146], ⟨areaIndex (2, 3, 9), true, ((mkRat (68917) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [29, 115, 92, 5, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (25927) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 9, 79, 5, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (266801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 9, 79, 5, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (422451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [29, 149, 40, 5, 54], ⟨areaIndex (2, 3, 8), true, ((mkRat (106403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [107, 156, 128, 9, 126], ⟨areaIndex (3, 4, 7), true, ((mkRat (57191) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [107, 2, 131, 9, 141], ⟨areaIndex (1, 3, 4), true, ((mkRat (83289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [158, 148, 45, 9, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (193479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [158, 131, 45, 159, 127], ⟨areaIndex (1, 4, 7), true, ((mkRat (138007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [20, 151, 152, 10, 137], ⟨areaIndex (0, 1, 6), true, ((mkRat (365783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [29, 119, 40, 154, 54], ⟨areaIndex (2, 7, 8), true, ((mkRat (287897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [128, 148, 45, 142, 127], ⟨areaIndex (0, 7, 9), true, ((mkRat (165867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [130, 15, 148, 138, 150], ⟨areaIndex (4, 8, 9), true, ((mkRat (97373) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [48, 9, 165, 156, 45, 149, 126], ⟨areaIndex (4, 7, 8), true, ((mkRat (35479) 125000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [155, 15, 160, 115, 153, 116, 55], ⟨areaIndex (2, 4, 9), true, ((mkRat (265663) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [158, 15, 45, 149, 128, 116, 127], ⟨areaIndex (0, 7, 8), true, ((mkRat (470277) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [9, 32, 158, 139, 147, 28, 54], ⟨areaIndex (2, 4, 6), true, ((mkRat (84623) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [40, 139, 168, 28, 149, 32, 54], ⟨areaIndex (2, 6, 8), true, ((mkRat (47399) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 9), [128, 139, 164, 28, 142, 32, 54], ⟨areaIndex (2, 6, 9), true, ((mkRat (463) 2500))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 34, 160, 115, 148, 157, 126], ⟨areaIndex (2, 4, 8), true, ((mkRat (460197) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [115, 160, 34, 9, 15, 155, 67], ⟨areaIndex (0, 2, 9), true, ((mkRat (352767) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [151, 160, 138, 9, 15, 125, 150], ⟨areaIndex (3, 4, 8), true, ((mkRat (205619) 500000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 7 8), [166, 28, 163, 125, 172, 38, 64], ⟨areaIndex (3, 6, 8), true, ((mkRat (126641) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 4 6 7), [133, 128, 109, 160, 147, 146, 126], ⟨areaIndex (4, 6, 7), true, ((mkRat (142543) 500000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [29, 165, 40, 167, 157, 45, 127], ⟨areaIndex (2, 7, 8), true, ((mkRat (144319) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 176, 9, 32, 6, 38, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (225591) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 1 4 7 9), [161, 138, 45, 152, 131, 129, 140], ⟨areaIndex (1, 7, 9), true, ((mkRat (108897) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 7), [5, 48, 29, 15, 156, 34, 113], ⟨areaIndex (3, 8, 9), true, ((mkRat (160113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [157, 50, 55], ⟨areaIndex (0, 2, 8), false, ((mkRat (182997) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [34, 173, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (538767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [174, 9, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (409021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [160, 9, 126], ⟨areaIndex (0, 4, 9), true, ((mkRat (429489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [180, 142, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (808677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [164, 15, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (258867) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [28, 169, 125], ⟨areaIndex (2, 3, 4), true, ((mkRat (268651) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [28, 170, 175], ⟨areaIndex (2, 3, 8), true, ((mkRat (114159) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [160, 180, 165], ⟨areaIndex (3, 4, 8), true, ((mkRat (90193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [49, 20, 10, 162, 9, 159], ⟨areaIndex (3, 4, 6), true, ((mkRat (107249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 3, true⟩, [181, 34, 15, 173, 50, 63], ⟨areaIndex (2, 3, 9), false, ((mkRat (93677) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [181, 34, 15, 173, 9, 187, 67], ⟨areaIndex (3, 4, 9), false, ((mkRat (293269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [181, 34, 15, 173, 156, 29, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (19811) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [181, 34, 15, 173, 185, 188], ⟨areaIndex (3, 8, 9), true, ((mkRat (160759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 7, 8, false⟩, [181, 34, 15, 173, 186, 177], ⟨areaIndex (7, 8, 9), true, ((mkRat (2049) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 4, false⟩, [53, 190, 133, 10, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (394867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [53, 190, 133, 10, 186, 40, 166], ⟨areaIndex (6, 7, 8), true, ((mkRat (7847) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [53, 190, 133, 10, 164, 193, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (159939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 9, true⟩, [54, 38, 178, 10, 184, 160, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (194397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 194, 15, 142, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (347783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 194, 15, 142, 2, 159, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (6263) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 194, 15, 142, 183, 189], ⟨areaIndex (4, 8, 9), true, ((mkRat (56721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 8, false⟩, [200, 146, 143, 10, 185, 194], ⟨areaIndex (3, 6, 8), true, ((mkRat (136399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 6, true⟩, [60, 195, 27, 179, 20, 38, 203], ⟨areaIndex (3, 6, 9), true, ((mkRat (9983) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 9, true⟩, [62, 38, 32, 28, 173, 142, 164], ⟨areaIndex (0, 6, 9), true, ((mkRat (400859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 8, 9, false⟩, [62, 38, 32, 28, 34, 194, 195], ⟨areaIndex (6, 8, 9), true, ((mkRat (28699) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 2, false⟩, [63, 203, 170, 28, 5, 182], ⟨areaIndex (0, 2, 6), true, ((mkRat (12177) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 4, 8, false⟩, [63, 203, 170, 28, 65, 67], ⟨areaIndex (4, 6, 8), false, ((mkRat (288947) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 2, 8, false⟩, [191, 204, 171, 28, 63, 34], ⟨areaIndex (2, 6, 8), false, ((mkRat (330091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [208, 206, 202, 199, 196, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (620163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 195, 202, 45, 9, 156, 185], ⟨areaIndex (0, 3, 9), true, ((mkRat (596403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [68, 195, 202, 45, 190, 38, 203], ⟨areaIndex (3, 6, 9), true, ((mkRat (103661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [194, 211, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (425081) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [212, 10, 205], ⟨areaIndex (0, 3, 9), true, ((mkRat (7469) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [200, 212, 10], ⟨areaIndex (0, 6, 9), false, ((mkRat (99781) 200000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [15, 205, 206], ⟨areaIndex (0, 6, 8), true, ((mkRat (121731) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [28, 170, 203], ⟨areaIndex (2, 3, 8), true, ((mkRat (233197) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [28, 171, 212], ⟨areaIndex (2, 3, 9), true, ((mkRat (381861) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [160, 194, 202], ⟨areaIndex (3, 4, 8), true, ((mkRat (2923) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [200, 56, 156, 184, 9], ⟨areaIndex (0, 7, 9), false, ((mkRat (522699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [29, 182, 177, 5, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (299017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 9, 158, 5, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (54651) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 9, 158, 5, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (43267) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [160, 223, 193, 9, 200], ⟨areaIndex (3, 4, 7), true, ((mkRat (168077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 6, 7, 9⟩), [29, 212, 28, 193, 191], ⟨areaIndex (3, 6, 7), true, ((mkRat (18643) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [222, 2, 159, 6, 53], ⟨areaIndex (1, 2, 4), true, ((mkRat (118367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [160, 2, 201, 9, 210], ⟨areaIndex (1, 3, 4), true, ((mkRat (182051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [224, 184, 45, 9, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (23901) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [224, 184, 45, 9, 192], ⟨areaIndex (0, 4, 7), true, ((mkRat (158527) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [224, 201, 45, 227, 192], ⟨areaIndex (1, 4, 7), true, ((mkRat (10787) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [217, 15, 34, 213, 181], ⟨areaIndex (3, 8, 9), true, ((mkRat (16727) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [218, 184, 228, 173, 200], ⟨areaIndex (2, 4, 9), true, ((mkRat (89251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [193, 184, 45, 214, 192], ⟨areaIndex (0, 7, 9), true, ((mkRat (210793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [45, 205, 184, 198, 220], ⟨areaIndex (4, 6, 9), true, ((mkRat (202739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [234, 15, 184, 206, 215], ⟨areaIndex (4, 8, 9), true, ((mkRat (27323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 7⟩), [218, 45, 232, 193, 192], ⟨areaIndex (2, 7, 9), true, ((mkRat (12561) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [193, 235, 231, 45, 192], ⟨areaIndex (7, 8, 9), true, ((mkRat (126873) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [237, 9, 235, 223, 45, 213, 200], ⟨areaIndex (4, 7, 8), true, ((mkRat (74281) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [224, 15, 45, 213, 193, 183, 192], ⟨areaIndex (0, 7, 8), true, ((mkRat (597241) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 7 8), [29, 15, 40, 173, 217, 233, 200], ⟨areaIndex (2, 7, 8), true, ((mkRat (367153) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [9, 32, 224, 207, 229, 28, 54], ⟨areaIndex (2, 4, 6), true, ((mkRat (95237) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [40, 207, 239, 28, 213, 32, 209], ⟨areaIndex (0, 3, 7), true, ((mkRat (442099) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [40, 207, 239, 28, 213, 32, 54], ⟨areaIndex (2, 6, 8), true, ((mkRat (137111) 500000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 8), [238, 28, 40, 241, 219, 32, 209], ⟨areaIndex (3, 4, 7), true, ((mkRat (85933) 250000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [200, 64, 228, 221, 184, 29, 9], ⟨areaIndex (2, 7, 9), false, ((mkRat (187973) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [9, 236, 228, 221, 184, 29, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (7763) 12500))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [9, 236, 228, 221, 184, 29, 200], ⟨areaIndex (2, 4, 7), true, ((mkRat (702609) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 34, 228, 182, 184, 217, 200], ⟨areaIndex (2, 4, 8), true, ((mkRat (119949) 200000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 9), [10, 34, 212, 182, 246, 243, 215], ⟨areaIndex (2, 3, 8), true, ((mkRat (58829) 125000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 7 8), [55, 245, 242, 34, 40, 173, 218], ⟨areaIndex (0, 7, 8), false, ((mkRat (185259) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 7), [207, 244, 32, 9, 221, 190, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (60253) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [182, 228, 34, 9, 15, 222, 67], ⟨areaIndex (0, 2, 9), true, ((mkRat (103587) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 7), [226, 225, 247, 20, 230, 28, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (55999) 500000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 7 8), [238, 28, 240, 253, 248, 225, 64], ⟨areaIndex (3, 6, 8), true, ((mkRat (16719) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 6 7 8), [251, 235, 197, 184, 216, 45, 250], ⟨areaIndex (4, 6, 9), true, ((mkRat (211777) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 3 6 7 8), [225, 235, 40, 255, 254, 45, 192], ⟨areaIndex (6, 7, 8), true, ((mkRat (81799) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 8), [5, 256, 213, 32, 182, 225, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (121947) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [67, 245, 222, 237, 249, 45, 248], ⟨areaIndex (3, 7, 9), false, ((mkRat (216363) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 4 6 8), [208, 245, 241, 237, 243, 45, 248], ⟨areaIndex (6, 7, 9), false, ((mkRat (239139) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [222, 237, 244, 34, 29, 235, 64], ⟨areaIndex (3, 8, 9), true, ((mkRat (177171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [249, 50, 55], ⟨areaIndex (0, 2, 8), false, ((mkRat (85871) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [34, 252, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (150087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [258, 242, 233], ⟨areaIndex (0, 3, 9), true, ((mkRat (323661) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [260, 263, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (917493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [233, 257, 259], ⟨areaIndex (0, 6, 9), true, ((mkRat (426341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [233, 15, 237], ⟨areaIndex (0, 7, 8), true, ((mkRat (641459) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [28, 32, 225], ⟨areaIndex (2, 3, 7), true, ((mkRat (55843) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [28, 243, 254], ⟨areaIndex (2, 3, 8), true, ((mkRat (133603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [261, 34, 15, 252, 264, 268], ⟨areaIndex (3, 8, 9), true, ((mkRat (39311) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [55, 269, 15, 263, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (65977) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 8, false⟩, [55, 269, 15, 263, 55], ⟨areaIndex (0, 8, 9), false, ((mkRat (13181) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 8, false⟩, [270, 212, 265, 10, 55, 271], ⟨areaIndex (0, 6, 8), false, ((mkRat (681219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 7, false⟩, [61, 253, 241, 28, 267, 244], ⟨areaIndex (3, 6, 7), true, ((mkRat (47039) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 0, 8, true⟩, [62, 273, 32, 28, 262, 264, 266], ⟨areaIndex (0, 6, 8), true, ((mkRat (175371) 250000))⟩⟩]⟩, .interval 274 272⟩

def ppmp_node_rpmmmpEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmmmpEndSignData1 : List SignStep := (ppmp_node_rpmmmpEnd.signs.drop 0).take 8
def ppmp_node_rpmmmpEndFacts1 : List SFact := ppmp_node_rpmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmpEndFacts0
theorem ppmp_node_rpmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts0 ppmp_node_rpmmmpEndSignData1 = some ppmp_node_rpmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rpmmmpEndSignData2 : List SignStep := (ppmp_node_rpmmmpEnd.signs.drop 8).take 8
def ppmp_node_rpmmmpEndFacts2 : List SFact := ppmp_node_rpmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmpEndFacts1
theorem ppmp_node_rpmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts1 ppmp_node_rpmmmpEndSignData2 = some ppmp_node_rpmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rpmmmpEndSignData3 : List SignStep := (ppmp_node_rpmmmpEnd.signs.drop 16).take 8
def ppmp_node_rpmmmpEndFacts3 : List SFact := ppmp_node_rpmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmpEndFacts2
theorem ppmp_node_rpmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts2 ppmp_node_rpmmmpEndSignData3 = some ppmp_node_rpmmmpEndFacts3 := by
  decide +kernel

def ppmp_node_rpmmmpEndSignData4 : List SignStep := (ppmp_node_rpmmmpEnd.signs.drop 24).take 1
def ppmp_node_rpmmmpEndFacts4 : List SFact := ppmp_node_rpmmmpEndSignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmpEndFacts3
theorem ppmp_node_rpmmmpEndSigns4_checked :
    replaySigns .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts3 ppmp_node_rpmmmpEndSignData4 = some ppmp_node_rpmmmpEndFacts4 := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts0 ppmp_node_rpmmmpEnd.signs = some ppmp_node_rpmmmpEndFacts4 := by
  let chunks := ppmp_node_rpmmmpEndSignData1 ++ (ppmp_node_rpmmmpEndSignData2 ++ (ppmp_node_rpmmmpEndSignData3 ++ (ppmp_node_rpmmmpEndSignData4)))
  have hSteps : chunks = ppmp_node_rpmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts0 steps = some ppmp_node_rpmmmpEndFacts4)
    hSteps (replaySigns_compose ppmp_node_rpmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rpmmmpEndSigns2_checked (replaySigns_compose ppmp_node_rpmmmpEndSigns3_checked (ppmp_node_rpmmmpEndSigns4_checked))))

theorem ppmp_node_rpmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds4_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds5_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds6_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds7_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds8_checked :
    (listSlice ppmp_node_rpmmmpEnd.area.seeds (64,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndSeeds_checked : ppmp_node_rpmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmpEndSeeds0_checked, ppmp_node_rpmmmpEndSeeds1_checked, ppmp_node_rpmmmpEndSeeds2_checked, ppmp_node_rpmmmpEndSeeds3_checked, ppmp_node_rpmmmpEndSeeds4_checked, ppmp_node_rpmmmpEndSeeds5_checked, ppmp_node_rpmmmpEndSeeds6_checked, ppmp_node_rpmmmpEndSeeds7_checked, ppmp_node_rpmmmpEndSeeds8_checked]

def ppmp_node_rpmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨19, true, ((mkRat (150080382441) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨29, true, ((mkRat (21086650967) 125000000000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (1331599239) 12500000000))⟩,
    ⟨128, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (2617659597) 25000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨127, false, ((mkRat (206314325039) 250000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨237, false, ((mkRat (82358502983) 250000000000))⟩,
    ⟨238, false, ((mkRat (37029505677) 62500000000))⟩,
    ⟨247, false, ((mkRat (39346124317) 50000000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨28, true, ((mkRat (354693) 1000000))⟩,
    ⟨39, false, ((mkRat (30533) 40000))⟩,
    ⟨367, false, ((mkRat (28687) 200000))⟩,
    ⟨49, true, ((mkRat (84581) 500000))⟩,
    ⟨27, true, ((mkRat (90813) 500000))⟩,
    ⟨346, true, ((mkRat (101291) 1000000))⟩,
    ⟨234, true, ((mkRat (51279) 100000))⟩,
    ⟨37, true, ((mkRat (202987) 500000))⟩,
    ⟨39, true, ((mkRat (202987) 500000))⟩,
    ⟨238, true, ((mkRat (380093) 1000000))⟩,
    ⟨347, true, ((mkRat (42419) 200000))⟩,
    ⟨137, true, ((mkRat (175177) 1000000))⟩,
    ⟨368, false, ((mkRat (273593) 1000000))⟩,
    ⟨134, true, ((mkRat (75817) 500000))⟩,
    ⟨147, true, ((mkRat (113419) 1000000))⟩,
    ⟨247, true, ((mkRat (415869) 1000000))⟩,
    ⟨348, true, ((mkRat (328369) 1000000))⟩,
    ⟨349, true, ((mkRat (63727) 500000))⟩,
    ⟨49, true, ((mkRat (93809) 500000))⟩,
    ⟨167, true, ((mkRat (2529) 20000))⟩,
    ⟨127, true, ((mkRat (226961) 1000000))⟩,
    ⟨78, true, ((mkRat (9381) 25000))⟩,
    ⟨79, true, ((mkRat (42217) 200000))⟩,
    ⟨278, true, ((mkRat (253297) 1000000))⟩,
    ⟨16, true, ((mkRat (15751) 62500))⟩,
    ⟨126, true, ((mkRat (5339) 40000))⟩,
    ⟨46, true, ((mkRat (111993) 200000))⟩,
    ⟨249, true, ((mkRat (87117) 500000))⟩,
    ⟨167, true, ((mkRat (96047) 500000))⟩,
    ⟨139, true, ((mkRat (162113) 1000000))⟩,
    ⟨246, true, ((mkRat (31409) 100000))⟩,
    ⟨268, true, ((mkRat (50777) 250000))⟩,
    ⟨269, true, ((mkRat (62043) 500000))⟩,
    ⟨29, true, ((mkRat (140071) 500000))⟩,
    ⟨129, true, ((mkRat (150693) 1000000))⟩,
    ⟨368, true, ((mkRat (98549) 1000000))⟩,
    ⟨379, true, ((mkRat (100597) 1000000))⟩,
    ⟨467, true, ((mkRat (22399) 100000))⟩,
    ⟨349, true, ((mkRat (69517) 500000))⟩,
    ⟨469, true, ((mkRat (11469) 100000))⟩,
    ⟨67, true, ((mkRat (108569) 500000))⟩,
    ⟨69, true, ((mkRat (30727) 125000))⟩,
    ⟨79, true, ((mkRat (3459) 12500))⟩,
    ⟨389, true, ((mkRat (6613) 50000))⟩,
    ⟨27, false, ((mkRat (230723) 500000))⟩,
    ⟨28, false, ((mkRat (777507) 1000000))⟩,
    ⟨28, true, ((mkRat (233071) 500000))⟩,
    ⟨48, true, ((mkRat (40769) 125000))⟩,
    ⟨49, true, ((mkRat (322817) 1000000))⟩,
    ⟨39, true, ((mkRat (53977) 125000))⟩,
    ⟨78, true, ((mkRat (1446) 3125))⟩,
    ⟨128, true, ((mkRat (336693) 1000000))⟩,
    ⟨138, true, ((mkRat (387373) 1000000))⟩,
    ⟨238, true, ((mkRat (394657) 1000000))⟩,
    ⟨348, true, ((mkRat (182147) 500000))⟩,
    ⟨46, false, ((mkRat (790353) 1000000))⟩,
    ⟨346, true, ((mkRat (10581) 100000))⟩,
    ⟨39, false, ((mkRat (355549) 500000))⟩,
    ⟨349, false, ((mkRat (79213) 250000))⟩,
    ⟨379, true, ((mkRat (152683) 1000000))⟩,
    ⟨678, true, ((mkRat (37497) 250000))⟩,
    ⟨469, true, ((mkRat (18993) 125000))⟩,
    ⟨149, true, ((mkRat (12343) 125000))⟩,
    ⟨368, true, ((mkRat (28131) 250000))⟩,
    ⟨46, true, ((mkRat (620949) 1000000))⟩,
    ⟨68, true, ((mkRat (33061) 62500))⟩,
    ⟨146, true, ((mkRat (60603) 500000))⟩,
    ⟨168, true, ((mkRat (8147) 25000))⟩,
    ⟨368, false, ((mkRat (115853) 500000))⟩,
    ⟨689, true, ((mkRat (104083) 1000000))⟩,
    ⟨26, true, ((mkRat (105051) 1000000))⟩,
    ⟨468, false, ((mkRat (582191) 1000000))⟩,
    ⟨49, false, ((mkRat (127809) 200000))⟩,
    ⟨39, true, ((mkRat (138891) 250000))⟩,
    ⟨69, true, ((mkRat (346249) 1000000))⟩,
    ⟨169, true, ((mkRat (4273) 25000))⟩,
    ⟨269, true, ((mkRat (9547) 62500))⟩,
    ⟨369, true, ((mkRat (98833) 1000000))⟩,
    ⟨47, true, ((mkRat (666827) 1000000))⟩,
    ⟨49, true, ((mkRat (87507) 250000))⟩,
    ⟨38, true, ((mkRat (97603) 125000))⟩,
    ⟨69, false, ((mkRat (103853) 200000))⟩,
    ⟨68, true, ((mkRat (135833) 250000))⟩,
    ⟨168, true, ((mkRat (368003) 1000000))⟩,
    ⟨239, true, ((mkRat (68917) 200000))⟩,
    ⟨27, true, ((mkRat (25927) 100000))⟩,
    ⟨234, true, ((mkRat (266801) 500000))⟩,
    ⟨37, true, ((mkRat (422451) 1000000))⟩,
    ⟨238, true, ((mkRat (106403) 250000))⟩,
    ⟨347, true, ((mkRat (57191) 200000))⟩,
    ⟨134, true, ((mkRat (83289) 500000))⟩,
    ⟨349, true, ((mkRat (193479) 1000000))⟩,
    ⟨147, true, ((mkRat (138007) 1000000))⟩,
    ⟨16, true, ((mkRat (365783) 1000000))⟩,
    ⟨278, true, ((mkRat (287897) 1000000))⟩,
    ⟨79, true, ((mkRat (165867) 500000))⟩,
    ⟨489, true, ((mkRat (97373) 1000000))⟩,
    ⟨478, true, ((mkRat (35479) 125000))⟩,
    ⟨249, true, ((mkRat (265663) 1000000))⟩,
    ⟨78, true, ((mkRat (470277) 1000000))⟩,
    ⟨246, true, ((mkRat (84623) 250000))⟩,
    ⟨268, true, ((mkRat (47399) 200000))⟩,
    ⟨269, true, ((mkRat (463) 2500))⟩,
    ⟨248, true, ((mkRat (460197) 1000000))⟩,
    ⟨29, true, ((mkRat (352767) 1000000))⟩,
    ⟨348, true, ((mkRat (205619) 500000))⟩,
    ⟨368, true, ((mkRat (126641) 1000000))⟩,
    ⟨467, true, ((mkRat (142543) 500000))⟩,
    ⟨278, true, ((mkRat (144319) 500000))⟩,
    ⟨67, true, ((mkRat (225591) 1000000))⟩,
    ⟨179, true, ((mkRat (108897) 1000000))⟩,
    ⟨389, true, ((mkRat (160113) 1000000))⟩,
    ⟨28, false, ((mkRat (182997) 250000))⟩,
    ⟨28, true, ((mkRat (538767) 1000000))⟩,
    ⟨48, true, ((mkRat (409021) 1000000))⟩,
    ⟨49, true, ((mkRat (429489) 1000000))⟩,
    ⟨38, true, ((mkRat (808677) 1000000))⟩,
    ⟨78, true, ((mkRat (258867) 500000))⟩,
    ⟨234, true, ((mkRat (268651) 500000))⟩,
    ⟨238, true, ((mkRat (114159) 250000))⟩,
    ⟨348, true, ((mkRat (90193) 200000))⟩,
    ⟨346, true, ((mkRat (107249) 1000000))⟩,
    ⟨239, false, ((mkRat (93677) 200000))⟩,
    ⟨349, false, ((mkRat (293269) 1000000))⟩,
    ⟨379, true, ((mkRat (19811) 125000))⟩,
    ⟨389, true, ((mkRat (160759) 1000000))⟩,
    ⟨789, true, ((mkRat (2049) 20000))⟩,
    ⟨46, false, ((mkRat (394867) 500000))⟩,
    ⟨678, true, ((mkRat (7847) 50000))⟩,
    ⟨679, true, ((mkRat (159939) 1000000))⟩,
    ⟨469, true, ((mkRat (194397) 1000000))⟩,
    ⟨39, false, ((mkRat (347783) 500000))⟩,
    ⟨149, true, ((mkRat (6263) 62500))⟩,
    ⟨489, true, ((mkRat (56721) 500000))⟩,
    ⟨368, true, ((mkRat (136399) 1000000))⟩,
    ⟨369, true, ((mkRat (9983) 100000))⟩,
    ⟨69, true, ((mkRat (400859) 1000000))⟩,
    ⟨689, true, ((mkRat (28699) 250000))⟩,
    ⟨26, true, ((mkRat (12177) 100000))⟩,
    ⟨468, false, ((mkRat (288947) 500000))⟩,
    ⟨268, false, ((mkRat (330091) 1000000))⟩,
    ⟨49, false, ((mkRat (620163) 1000000))⟩,
    ⟨39, true, ((mkRat (596403) 1000000))⟩,
    ⟨369, true, ((mkRat (103661) 1000000))⟩,
    ⟨38, true, ((mkRat (425081) 500000))⟩,
    ⟨39, true, ((mkRat (7469) 12500))⟩,
    ⟨69, false, ((mkRat (99781) 200000))⟩,
    ⟨68, true, ((mkRat (121731) 200000))⟩,
    ⟨238, true, ((mkRat (233197) 500000))⟩,
    ⟨239, true, ((mkRat (381861) 1000000))⟩,
    ⟨348, true, ((mkRat (2923) 6250))⟩,
    ⟨79, false, ((mkRat (522699) 1000000))⟩,
    ⟨27, true, ((mkRat (299017) 1000000))⟩,
    ⟨234, true, ((mkRat (54651) 100000))⟩,
    ⟨37, true, ((mkRat (43267) 100000))⟩,
    ⟨347, true, ((mkRat (168077) 500000))⟩,
    ⟨367, true, ((mkRat (18643) 200000))⟩,
    ⟨124, true, ((mkRat (118367) 1000000))⟩,
    ⟨134, true, ((mkRat (182051) 1000000))⟩,
    ⟨349, true, ((mkRat (23901) 100000))⟩,
    ⟨47, true, ((mkRat (158527) 200000))⟩,
    ⟨147, true, ((mkRat (10787) 62500))⟩,
    ⟨389, true, ((mkRat (16727) 100000))⟩,
    ⟨249, true, ((mkRat (89251) 250000))⟩,
    ⟨79, true, ((mkRat (210793) 500000))⟩,
    ⟨469, true, ((mkRat (202739) 1000000))⟩,
    ⟨489, true, ((mkRat (27323) 200000))⟩,
    ⟨279, true, ((mkRat (12561) 40000))⟩,
    ⟨789, true, ((mkRat (126873) 1000000))⟩,
    ⟨478, true, ((mkRat (74281) 200000))⟩,
    ⟨78, true, ((mkRat (597241) 1000000))⟩,
    ⟨278, true, ((mkRat (367153) 1000000))⟩,
    ⟨246, true, ((mkRat (95237) 250000))⟩,
    ⟨37, true, ((mkRat (442099) 1000000))⟩,
    ⟨268, true, ((mkRat (137111) 500000))⟩,
    ⟨347, true, ((mkRat (85933) 250000))⟩,
    ⟨279, false, ((mkRat (187973) 500000))⟩,
    ⟨39, true, ((mkRat (7763) 12500))⟩,
    ⟨247, true, ((mkRat (702609) 1000000))⟩,
    ⟨248, true, ((mkRat (119949) 200000))⟩,
    ⟨238, true, ((mkRat (58829) 125000))⟩,
    ⟨78, false, ((mkRat (185259) 250000))⟩,
    ⟨67, true, ((mkRat (60253) 250000))⟩,
    ⟨29, true, ((mkRat (103587) 250000))⟩,
    ⟨346, true, ((mkRat (55999) 500000))⟩,
    ⟨368, true, ((mkRat (16719) 100000))⟩,
    ⟨469, true, ((mkRat (211777) 1000000))⟩,
    ⟨678, true, ((mkRat (81799) 500000))⟩,
    ⟨67, true, ((mkRat (121947) 500000))⟩,
    ⟨379, false, ((mkRat (216363) 1000000))⟩,
    ⟨679, false, ((mkRat (239139) 1000000))⟩,
    ⟨389, true, ((mkRat (177171) 1000000))⟩,
    ⟨28, false, ((mkRat (85871) 125000))⟩,
    ⟨28, true, ((mkRat (150087) 250000))⟩,
    ⟨39, true, ((mkRat (323661) 500000))⟩,
    ⟨38, true, ((mkRat (917493) 1000000))⟩,
    ⟨69, true, ((mkRat (426341) 1000000))⟩,
    ⟨78, true, ((mkRat (641459) 1000000))⟩,
    ⟨237, true, ((mkRat (55843) 200000))⟩,
    ⟨238, true, ((mkRat (133603) 250000))⟩,
    ⟨389, true, ((mkRat (39311) 200000))⟩,
    ⟨39, false, ((mkRat (65977) 100000))⟩,
    ⟨89, false, ((mkRat (13181) 125000))⟩,
    ⟨68, false, ((mkRat (681219) 1000000))⟩,
    ⟨367, true, ((mkRat (47039) 500000))⟩,
    ⟨68, true, ((mkRat (175371) 250000))⟩]
theorem ppmp_node_rpmmmpEndRecords_eq : ppmp_node_rpmmmpEndRecords = ppmp_node_rpmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmmpEndArea0_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea1_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea2_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea3_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea4_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea5_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea6_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea7_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea8_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea9_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea10_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea11_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea12_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea13_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea14_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea15_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea16_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea17_checked :
    ppmp_node_rpmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 ppmp_node_rpmmmpEndRecords (204,2) = true := by
  decide +kernel

theorem ppmp_node_rpmmmpEndArea_checked :
    ppmp_node_rpmmmpEnd.area.check .ppmp ppmp_node_rpmmmpEndInput ppmp_node_rpmmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 2)] ppmp_node_rpmmmpEndRecords_eq (by decide +kernel) ppmp_node_rpmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmpEndArea0_checked, ppmp_node_rpmmmpEndArea1_checked, ppmp_node_rpmmmpEndArea2_checked, ppmp_node_rpmmmpEndArea3_checked, ppmp_node_rpmmmpEndArea4_checked, ppmp_node_rpmmmpEndArea5_checked, ppmp_node_rpmmmpEndArea6_checked, ppmp_node_rpmmmpEndArea7_checked, ppmp_node_rpmmmpEndArea8_checked, ppmp_node_rpmmmpEndArea9_checked, ppmp_node_rpmmmpEndArea10_checked, ppmp_node_rpmmmpEndArea11_checked, ppmp_node_rpmmmpEndArea12_checked, ppmp_node_rpmmmpEndArea13_checked, ppmp_node_rpmmmpEndArea14_checked, ppmp_node_rpmmmpEndArea15_checked, ppmp_node_rpmmmpEndArea16_checked, ppmp_node_rpmmmpEndArea17_checked]

theorem ppmp_node_rpmmmpEnd_checked : ppmp_node_rpmmmpEnd.check .ppmp ppmp_node_rpmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmmmpEndSigns_checked ppmp_node_rpmmmpEndArea_checked
  rw [← ppmp_node_rpmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rpmmmp : Branch :=
  .area ppmp_node_rpmmmpEnd

theorem ppmp_node_rpmmmp_checked : ppmp_node_rpmmmp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpmmmpEnd.check .ppmp ppmp_node_rpmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rpmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
