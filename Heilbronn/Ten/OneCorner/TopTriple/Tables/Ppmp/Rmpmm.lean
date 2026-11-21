module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 9) true, ((mkRat (23270584663) 100000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (19731267883) 25000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [36, 24, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (23093) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [39, 13, 30], ⟨areaIndex (0, 7, 9), false, ((mkRat (489269) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [42, 27, 30], ⟨areaIndex (4, 8, 9), false, ((mkRat (329487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 9, 5, 7, 37], ⟨areaIndex (0, 3, 6), true, ((mkRat (99457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 10, 46, 8, 36], ⟨areaIndex (0, 4, 6), true, ((mkRat (12001) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 12, 5, 8, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (350339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 12, 5, 8, 36], ⟨areaIndex (0, 4, 7), true, ((mkRat (717839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [4, 13, 6, 8, 36], ⟨areaIndex (0, 4, 9), true, ((mkRat (171027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 19, 3, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [21, 51, 23, 4, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (43937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 1, 16, 4, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (75817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [26, 1, 16, 49, 38], ⟨areaIndex (1, 4, 7), true, ((mkRat (1541) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [52, 8, 26, 4, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (318657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [52, 50, 27, 4, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (1219) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [22, 13, 24, 12, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (95319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [56, 13, 24, 50, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (128737) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [57, 4, 58, 51, 27, 48, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (301331) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [55, 11, 24, 47, 56, 10, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (6673) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [52, 13, 27, 48, 23, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (80327) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [52, 2, 49, 14, 51, 15, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (48731) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [59, 2, 12, 15, 8, 62, 37], ⟨areaIndex (1, 6, 8), true, ((mkRat (121219) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [48, 27, 24, 49, 13, 52, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (351039) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 28, 52, 11, 51, 25, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (12113) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 57, 8, 23, 48, 27, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (183549) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 57, 8, 23, 48, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (11121) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [52, 4, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (150281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [66, 4, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (364881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (530437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [24, 64, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (723039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [61, 24, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (382391) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 65, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (30713) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [31, 14, 60, 2, 4, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (58701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [31, 14, 60, 2, 49, 54, 52], ⟨areaIndex (4, 6, 7), true, ((mkRat (185589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [31, 14, 60, 2, 70, 17, 61], ⟨areaIndex (4, 6, 9), true, ((mkRat (141641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [35, 74, 47, 60, 67, 23, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (57471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [36, 73, 10, 60, 1, 53, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (12343) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 7, true⟩, [36, 24, 13, 64, 68, 39], ⟨areaIndex (0, 7, 9), false, ((mkRat (59951) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [36, 24, 13, 64, 1, 53, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (13779) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [36, 24, 13, 64, 69, 72], ⟨areaIndex (4, 8, 9), true, ((mkRat (148127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [42, 57, 81, 27, 4, 68, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (80191) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [42, 57, 81, 27, 78, 62, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (20397) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [83, 2, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (57597) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [24, 82, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (154591) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 24, 82], ⟨areaIndex (0, 8, 9), false, ((mkRat (45537) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [61, 24, 81], ⟨areaIndex (3, 4, 8), true, ((mkRat (401781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [85, 1, 69, 0, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (27983) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [88, 11, 84, 10, 86], ⟨areaIndex (0, 1, 6), true, ((mkRat (52267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 12, 68, 69, 36], ⟨areaIndex (0, 4, 7), true, ((mkRat (750141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [85, 11, 82, 10, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (239747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [69, 11, 70, 10, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (3657) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 52, 3, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (155351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [61, 93, 23, 4, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (195797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [87, 1, 16, 4, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (83409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [94, 70, 27, 4, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (197351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [96, 13, 24, 70, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (180819) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [87, 89, 69, 14, 85, 78, 35], ⟨areaIndex (1, 6, 8), true, ((mkRat (153799) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [96, 89, 70, 14, 82, 78, 35], ⟨areaIndex (1, 6, 9), true, ((mkRat (5533) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [85, 27, 24, 90, 13, 94, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (339973) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [10, 27, 13, 75, 11, 100, 37], ⟨areaIndex (6, 8, 9), true, ((mkRat (94641) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 77, 94, 11, 93, 76, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (153279) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 57, 69, 23, 85, 27, 79], ⟨areaIndex (3, 4, 8), true, ((mkRat (408867) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 57, 69, 23, 85, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (60709) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [99, 89, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (154097) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [94, 4, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (17033) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [103, 4, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (8133) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [96, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (283567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 11, 101], ⟨areaIndex (0, 8, 9), true, ((mkRat (280641) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [96, 24, 97], ⟨areaIndex (3, 4, 8), true, ((mkRat (47117) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 102, 101], ⟨areaIndex (3, 6, 8), true, ((mkRat (8523) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [31, 14, 91, 89, 4, 95], ⟨areaIndex (3, 4, 6), true, ((mkRat (132621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [31, 14, 91, 89, 108, 80, 96], ⟨areaIndex (4, 6, 9), true, ((mkRat (81831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [35, 112, 92, 91, 104, 23, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (24241) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [36, 111, 10, 91, 1, 95, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (100231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [36, 24, 109, 82, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (143921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [36, 24, 109, 82, 1, 95, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (57411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 7, 8, false⟩, [36, 24, 109, 82, 12, 22], ⟨areaIndex (7, 8, 9), true, ((mkRat (2387) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 0, 1, true⟩, [86, 101, 11, 10, 88, 105], ⟨areaIndex (0, 1, 6), true, ((mkRat (108661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [41, 97, 24, 96, 14, 115, 98], ⟨areaIndex (1, 6, 9), true, ((mkRat (56307) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [42, 118, 97, 27, 4, 106, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (26433) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 91, 119], ⟨areaIndex (0, 1, 3), true, ((mkRat (6897) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [120, 119, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (12571) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [24, 121, 109], ⟨areaIndex (0, 3, 8), true, ((mkRat (796569) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 24, 121], ⟨areaIndex (0, 8, 9), false, ((mkRat (433397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [124, 1, 107, 122, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (51229) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [126, 11, 123, 10, 125], ⟨areaIndex (0, 1, 6), true, ((mkRat (61201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [124, 11, 121, 10, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (65421) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [107, 11, 108, 10, 125], ⟨areaIndex (0, 4, 6), true, ((mkRat (104479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [96, 106, 23, 4, 116], ⟨areaIndex (3, 4, 7), true, ((mkRat (211393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [110, 1, 16, 4, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (175399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [130, 108, 27, 4, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (213833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [132, 109, 24, 108, 116], ⟨areaIndex (4, 8, 9), true, ((mkRat (9793) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [131, 11, 115, 121, 14, 108, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (35301) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [132, 127, 108, 14, 121, 115, 35], ⟨areaIndex (1, 6, 9), true, ((mkRat (24507) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [10, 132, 109, 134, 11, 110, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (52189) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 114, 130, 11, 106, 113, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (166907) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 118, 107, 23, 124, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (313193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [135, 127, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (337937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [130, 4, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (92963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [110, 4, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (468953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [132, 4, 116], ⟨areaIndex (0, 4, 9), true, ((mkRat (585257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 11, 136], ⟨areaIndex (0, 8, 9), true, ((mkRat (145189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [138, 143, 118], ⟨areaIndex (0, 7, 8), true, ((mkRat (699051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [132, 24, 133], ⟨areaIndex (3, 4, 8), true, ((mkRat (502693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 137, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (72857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [31, 14, 128, 127, 142, 117, 132], ⟨areaIndex (4, 6, 9), true, ((mkRat (6907) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [35, 134, 129, 128, 138, 23, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (62203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [36, 146, 10, 128, 1, 131, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (6317) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [36, 24, 143, 121, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (565947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [36, 24, 143, 121, 1, 131, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (29551) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [36, 24, 143, 121, 4, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (292347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [36, 24, 143, 121, 141, 145], ⟨areaIndex (4, 8, 9), true, ((mkRat (199703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 7, 8, false⟩, [36, 24, 143, 121, 144, 22], ⟨areaIndex (7, 8, 9), true, ((mkRat (3029) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 6, 0, 1, true⟩, [125, 136, 11, 10, 126, 139], ⟨areaIndex (0, 1, 6), true, ((mkRat (3187) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [42, 154, 153, 27, 4, 140, 124], ⟨areaIndex (0, 3, 9), true, ((mkRat (21961) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 128, 155], ⟨areaIndex (0, 1, 3), true, ((mkRat (120541) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [135, 155, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (68603) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [24, 156, 143], ⟨areaIndex (0, 3, 8), true, ((mkRat (411299) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 24, 156], ⟨areaIndex (0, 8, 9), false, ((mkRat (83421) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [132, 24, 153], ⟨areaIndex (3, 4, 8), true, ((mkRat (63317) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [159, 1, 141, 157, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (76419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [162, 11, 158, 10, 160], ⟨areaIndex (0, 1, 6), true, ((mkRat (28927) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [159, 11, 156, 10, 160], ⟨areaIndex (0, 3, 6), true, ((mkRat (281341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [141, 11, 142, 10, 160], ⟨areaIndex (0, 4, 6), true, ((mkRat (58763) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [132, 140, 23, 4, 150], ⟨areaIndex (3, 4, 7), true, ((mkRat (225883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [161, 1, 16, 4, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (179773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [166, 142, 27, 4, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (56623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 142, 27, 156, 152], ⟨areaIndex (0, 7, 9), true, ((mkRat (325901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [168, 143, 24, 142, 150], ⟨areaIndex (4, 8, 9), true, ((mkRat (106191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [23, 143, 24, 169, 150], ⟨areaIndex (7, 8, 9), true, ((mkRat (10127) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [167, 11, 149, 156, 14, 142, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (18299) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [10, 168, 143, 172, 11, 161, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (559) 5000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 148, 166, 11, 140, 147, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (175757) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 171, 141, 23, 159, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (167199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [166, 4, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (6263) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [161, 4, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (504319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [168, 4, 150], ⟨areaIndex (0, 4, 9), true, ((mkRat (607653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 11, 173], ⟨areaIndex (0, 8, 9), true, ((mkRat (1489) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [168, 24, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (265937) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 174, 173], ⟨areaIndex (3, 6, 8), true, ((mkRat (380557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [31, 14, 164, 163, 178, 151, 168], ⟨areaIndex (4, 6, 9), true, ((mkRat (45389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [35, 172, 165, 164, 175, 23, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (16087) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [36, 181, 10, 164, 1, 167, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (203) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [36, 24, 179, 156, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (22341) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [36, 24, 179, 156, 4, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (4489) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [36, 24, 179, 156, 177, 180], ⟨areaIndex (4, 8, 9), true, ((mkRat (54063) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 0, 1, false⟩, [39, 171, 179, 175, 32, 33], ⟨areaIndex (0, 1, 9), false, ((mkRat (48979) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [42, 171, 187, 27, 4, 176, 159], ⟨areaIndex (0, 3, 9), true, ((mkRat (114839) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [24, 189, 179], ⟨areaIndex (0, 3, 8), true, ((mkRat (212539) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 24, 189], ⟨areaIndex (0, 8, 9), false, ((mkRat (396969) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [168, 24, 187], ⟨areaIndex (3, 4, 8), true, ((mkRat (8371) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [190, 11, 189, 10, 191], ⟨areaIndex (0, 3, 6), true, ((mkRat (153393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [168, 176, 23, 4, 185], ⟨areaIndex (3, 4, 7), true, ((mkRat (9559) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [192, 1, 16, 4, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (36677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [194, 178, 27, 4, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (239873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [23, 178, 27, 189, 186], ⟨areaIndex (0, 7, 9), true, ((mkRat (345399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [196, 179, 24, 178, 185], ⟨areaIndex (4, 8, 9), true, ((mkRat (114539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [23, 179, 24, 197, 185], ⟨areaIndex (7, 8, 9), true, ((mkRat (107099) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [195, 11, 184, 189, 14, 178, 188], ⟨areaIndex (3, 4, 6), true, ((mkRat (15337) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [10, 196, 179, 200, 11, 192, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (59499) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 183, 194, 11, 176, 182, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (18559) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 199, 177, 23, 190, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (176001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [194, 4, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (53377) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [192, 4, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (533527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [196, 4, 185], ⟨areaIndex (0, 4, 9), true, ((mkRat (78557) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 11, 201], ⟨areaIndex (0, 8, 9), true, ((mkRat (152499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [203, 207, 199], ⟨areaIndex (0, 7, 8), true, ((mkRat (764099) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [196, 24, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (561951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [24, 202, 201], ⟨areaIndex (3, 6, 8), true, ((mkRat (99397) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [36, 210, 10, 193, 1, 195, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (50927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [36, 24, 207, 189, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (551327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [36, 24, 207, 189, 1, 195, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (61019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [36, 24, 207, 189, 4, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (141199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [36, 24, 207, 189, 205, 209], ⟨areaIndex (4, 8, 9), true, ((mkRat (232809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [42, 199, 215, 27, 4, 204, 190], ⟨areaIndex (0, 3, 9), true, ((mkRat (240391) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 4, false⟩, [42, 199, 215, 27, 37, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (146143) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [24, 216, 207], ⟨areaIndex (0, 3, 8), true, ((mkRat (43939) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 24, 216], ⟨areaIndex (0, 8, 9), false, ((mkRat (375543) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [196, 24, 215], ⟨areaIndex (3, 4, 8), true, ((mkRat (282841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 208, 204, 205, 36], ⟨areaIndex (0, 4, 7), true, ((mkRat (882307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [218, 11, 216, 10, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (336683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [205, 11, 206, 10, 219], ⟨areaIndex (0, 4, 6), true, ((mkRat (57551) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [196, 204, 23, 4, 212], ⟨areaIndex (3, 4, 7), true, ((mkRat (50531) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [196, 1, 213, 4, 217], ⟨areaIndex (1, 3, 4), true, ((mkRat (188707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [224, 206, 27, 4, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (3966) 15625))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [224, 11, 27, 222, 23, 223, 214], ⟨areaIndex (0, 6, 7), true, ((mkRat (144423) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [225, 227, 211, 204, 14, 221, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (20491) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [10, 226, 207, 228, 11, 220, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (1992) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [224, 4, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (56797) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [226, 4, 212], ⟨areaIndex (0, 4, 9), true, ((mkRat (129921) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 11, 229], ⟨areaIndex (0, 8, 9), true, ((mkRat (19593) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [36, 24, 232, 216, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (542837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [36, 24, 232, 216, 4, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (13831) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [226, 230, 23, 4, 233], ⟨areaIndex (3, 4, 7), true, ((mkRat (26849) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [235, 231, 27, 4, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (53979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [234, 37, 27, 4, 235], ⟨areaIndex (0, 4, 9), false, ((mkRat (134793) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [236, 233, 237], ⟨areaIndex (0, 3, 4), false, ((mkRat (946907) 1000000))⟩⟩]⟩, .interval 4 238⟩

def ppmp_node_rmpmmEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmpmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))

def ppmp_node_rmpmmEndSignData1 : List SignStep := (ppmp_node_rmpmmEnd.signs.drop 0).take 8
def ppmp_node_rmpmmEndFacts1 : List SFact := ppmp_node_rmpmmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpmmEndFacts0
theorem ppmp_node_rmpmmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts0 ppmp_node_rmpmmEndSignData1 = some ppmp_node_rmpmmEndFacts1 := by
  decide +kernel

def ppmp_node_rmpmmEndSignData2 : List SignStep := (ppmp_node_rmpmmEnd.signs.drop 8).take 8
def ppmp_node_rmpmmEndFacts2 : List SFact := ppmp_node_rmpmmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpmmEndFacts1
theorem ppmp_node_rmpmmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts1 ppmp_node_rmpmmEndSignData2 = some ppmp_node_rmpmmEndFacts2 := by
  decide +kernel

def ppmp_node_rmpmmEndSignData3 : List SignStep := (ppmp_node_rmpmmEnd.signs.drop 16).take 7
def ppmp_node_rmpmmEndFacts3 : List SFact := ppmp_node_rmpmmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpmmEndFacts2
theorem ppmp_node_rmpmmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts2 ppmp_node_rmpmmEndSignData3 = some ppmp_node_rmpmmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpmmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts0 ppmp_node_rmpmmEnd.signs = some ppmp_node_rmpmmEndFacts3 := by
  let chunks := ppmp_node_rmpmmEndSignData1 ++ (ppmp_node_rmpmmEndSignData2 ++ (ppmp_node_rmpmmEndSignData3))
  have hSteps : chunks = ppmp_node_rmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts0 steps = some ppmp_node_rmpmmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpmmEndSigns1_checked (replaySigns_compose ppmp_node_rmpmmEndSigns2_checked (ppmp_node_rmpmmEndSigns3_checked)))

theorem ppmp_node_rmpmmEndSeeds0_checked :
    (listSlice ppmp_node_rmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndSeeds1_checked :
    (listSlice ppmp_node_rmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndSeeds2_checked :
    (listSlice ppmp_node_rmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndSeeds3_checked :
    (listSlice ppmp_node_rmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndSeeds4_checked :
    (listSlice ppmp_node_rmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndSeeds5_checked :
    (listSlice ppmp_node_rmpmmEnd.area.seeds (40,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndSeeds_checked : ppmp_node_rmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpmmEndSeeds0_checked, ppmp_node_rmpmmEndSeeds1_checked, ppmp_node_rmpmmEndSeeds2_checked, ppmp_node_rmpmmEndSeeds3_checked, ppmp_node_rmpmmEndSeeds4_checked, ppmp_node_rmpmmEndSeeds5_checked]

def ppmp_node_rmpmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (23270584663) 100000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨17, false, ((mkRat (241429) 250000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨19, false, ((mkRat (19731267883) 25000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨39, false, ((mkRat (23093) 40000))⟩,
    ⟨79, false, ((mkRat (489269) 1000000))⟩,
    ⟨489, false, ((mkRat (329487) 1000000))⟩,
    ⟨36, true, ((mkRat (99457) 1000000))⟩,
    ⟨46, true, ((mkRat (12001) 100000))⟩,
    ⟨38, true, ((mkRat (350339) 500000))⟩,
    ⟨47, true, ((mkRat (717839) 1000000))⟩,
    ⟨49, true, ((mkRat (171027) 500000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (43937) 250000))⟩,
    ⟨134, true, ((mkRat (75817) 500000))⟩,
    ⟨147, true, ((mkRat (1541) 12500))⟩,
    ⟨348, true, ((mkRat (318657) 1000000))⟩,
    ⟨349, true, ((mkRat (1219) 8000))⟩,
    ⟨789, true, ((mkRat (95319) 1000000))⟩,
    ⟨489, true, ((mkRat (128737) 1000000))⟩,
    ⟨478, true, ((mkRat (301331) 1000000))⟩,
    ⟨36, true, ((mkRat (6673) 40000))⟩,
    ⟨349, true, ((mkRat (80327) 500000))⟩,
    ⟨167, true, ((mkRat (48731) 500000))⟩,
    ⟨168, true, ((mkRat (121219) 1000000))⟩,
    ⟨39, true, ((mkRat (351039) 1000000))⟩,
    ⟨369, true, ((mkRat (12113) 100000))⟩,
    ⟨348, true, ((mkRat (183549) 500000))⟩,
    ⟨79, true, ((mkRat (11121) 40000))⟩,
    ⟨37, true, ((mkRat (150281) 1000000))⟩,
    ⟨48, true, ((mkRat (364881) 1000000))⟩,
    ⟨49, true, ((mkRat (530437) 1000000))⟩,
    ⟨38, true, ((mkRat (723039) 1000000))⟩,
    ⟨348, true, ((mkRat (382391) 1000000))⟩,
    ⟨368, true, ((mkRat (30713) 100000))⟩,
    ⟨346, true, ((mkRat (58701) 500000))⟩,
    ⟨467, true, ((mkRat (185589) 1000000))⟩,
    ⟨469, true, ((mkRat (141641) 1000000))⟩,
    ⟨679, true, ((mkRat (57471) 500000))⟩,
    ⟨146, true, ((mkRat (12343) 125000))⟩,
    ⟨79, false, ((mkRat (59951) 125000))⟩,
    ⟨149, true, ((mkRat (13779) 125000))⟩,
    ⟨489, true, ((mkRat (148127) 1000000))⟩,
    ⟨39, true, ((mkRat (80191) 200000))⟩,
    ⟨169, true, ((mkRat (20397) 200000))⟩,
    ⟨19, true, ((mkRat (57597) 200000))⟩,
    ⟨38, true, ((mkRat (154591) 200000))⟩,
    ⟨89, false, ((mkRat (45537) 100000))⟩,
    ⟨348, true, ((mkRat (401781) 1000000))⟩,
    ⟨18, true, ((mkRat (27983) 125000))⟩,
    ⟨16, true, ((mkRat (52267) 500000))⟩,
    ⟨47, true, ((mkRat (750141) 1000000))⟩,
    ⟨36, true, ((mkRat (239747) 1000000))⟩,
    ⟨46, true, ((mkRat (3657) 20000))⟩,
    ⟨37, true, ((mkRat (155351) 1000000))⟩,
    ⟨347, true, ((mkRat (195797) 1000000))⟩,
    ⟨134, true, ((mkRat (83409) 500000))⟩,
    ⟨349, true, ((mkRat (197351) 1000000))⟩,
    ⟨489, true, ((mkRat (180819) 1000000))⟩,
    ⟨168, true, ((mkRat (153799) 1000000))⟩,
    ⟨169, true, ((mkRat (5533) 50000))⟩,
    ⟨478, true, ((mkRat (339973) 1000000))⟩,
    ⟨689, true, ((mkRat (94641) 1000000))⟩,
    ⟨369, true, ((mkRat (153279) 1000000))⟩,
    ⟨348, true, ((mkRat (408867) 1000000))⟩,
    ⟨79, true, ((mkRat (60709) 200000))⟩,
    ⟨19, true, ((mkRat (154097) 500000))⟩,
    ⟨37, true, ((mkRat (17033) 100000))⟩,
    ⟨48, true, ((mkRat (8133) 20000))⟩,
    ⟨49, true, ((mkRat (283567) 500000))⟩,
    ⟨89, true, ((mkRat (280641) 1000000))⟩,
    ⟨348, true, ((mkRat (47117) 100000))⟩,
    ⟨368, true, ((mkRat (8523) 25000))⟩,
    ⟨346, true, ((mkRat (132621) 1000000))⟩,
    ⟨469, true, ((mkRat (81831) 500000))⟩,
    ⟨679, true, ((mkRat (24241) 200000))⟩,
    ⟨146, true, ((mkRat (100231) 1000000))⟩,
    ⟨39, false, ((mkRat (143921) 250000))⟩,
    ⟨149, true, ((mkRat (57411) 500000))⟩,
    ⟨789, true, ((mkRat (2387) 25000))⟩,
    ⟨16, true, ((mkRat (108661) 1000000))⟩,
    ⟨169, true, ((mkRat (56307) 500000))⟩,
    ⟨39, true, ((mkRat (26433) 62500))⟩,
    ⟨13, true, ((mkRat (6897) 15625))⟩,
    ⟨19, true, ((mkRat (12571) 40000))⟩,
    ⟨38, true, ((mkRat (796569) 1000000))⟩,
    ⟨89, false, ((mkRat (433397) 1000000))⟩,
    ⟨18, true, ((mkRat (51229) 200000))⟩,
    ⟨16, true, ((mkRat (61201) 500000))⟩,
    ⟨36, true, ((mkRat (65421) 250000))⟩,
    ⟨46, true, ((mkRat (104479) 500000))⟩,
    ⟨347, true, ((mkRat (211393) 1000000))⟩,
    ⟨134, true, ((mkRat (175399) 1000000))⟩,
    ⟨349, true, ((mkRat (213833) 1000000))⟩,
    ⟨489, true, ((mkRat (9793) 50000))⟩,
    ⟨346, true, ((mkRat (35301) 250000))⟩,
    ⟨169, true, ((mkRat (24507) 200000))⟩,
    ⟨689, true, ((mkRat (52189) 500000))⟩,
    ⟨369, true, ((mkRat (166907) 1000000))⟩,
    ⟨79, true, ((mkRat (313193) 1000000))⟩,
    ⟨19, true, ((mkRat (337937) 1000000))⟩,
    ⟨37, true, ((mkRat (92963) 500000))⟩,
    ⟨48, true, ((mkRat (468953) 1000000))⟩,
    ⟨49, true, ((mkRat (585257) 1000000))⟩,
    ⟨89, true, ((mkRat (145189) 500000))⟩,
    ⟨78, true, ((mkRat (699051) 1000000))⟩,
    ⟨348, true, ((mkRat (502693) 1000000))⟩,
    ⟨368, true, ((mkRat (72857) 200000))⟩,
    ⟨469, true, ((mkRat (6907) 40000))⟩,
    ⟨679, true, ((mkRat (62203) 500000))⟩,
    ⟨146, true, ((mkRat (6317) 62500))⟩,
    ⟨39, false, ((mkRat (565947) 1000000))⟩,
    ⟨149, true, ((mkRat (29551) 250000))⟩,
    ⟨349, false, ((mkRat (292347) 1000000))⟩,
    ⟨489, true, ((mkRat (199703) 1000000))⟩,
    ⟨789, true, ((mkRat (3029) 31250))⟩,
    ⟨16, true, ((mkRat (3187) 25000))⟩,
    ⟨39, true, ((mkRat (21961) 50000))⟩,
    ⟨13, true, ((mkRat (120541) 250000))⟩,
    ⟨19, true, ((mkRat (68603) 200000))⟩,
    ⟨38, true, ((mkRat (411299) 500000))⟩,
    ⟨89, false, ((mkRat (83421) 200000))⟩,
    ⟨348, true, ((mkRat (63317) 125000))⟩,
    ⟨18, true, ((mkRat (76419) 250000))⟩,
    ⟨16, true, ((mkRat (28927) 200000))⟩,
    ⟨36, true, ((mkRat (281341) 1000000))⟩,
    ⟨46, true, ((mkRat (58763) 250000))⟩,
    ⟨347, true, ((mkRat (225883) 1000000))⟩,
    ⟨134, true, ((mkRat (179773) 1000000))⟩,
    ⟨349, true, ((mkRat (56623) 250000))⟩,
    ⟨79, true, ((mkRat (325901) 1000000))⟩,
    ⟨489, true, ((mkRat (106191) 500000))⟩,
    ⟨789, true, ((mkRat (10127) 100000))⟩,
    ⟨346, true, ((mkRat (18299) 125000))⟩,
    ⟨689, true, ((mkRat (559) 5000))⟩,
    ⟨369, true, ((mkRat (175757) 1000000))⟩,
    ⟨79, true, ((mkRat (167199) 500000))⟩,
    ⟨37, true, ((mkRat (6263) 31250))⟩,
    ⟨48, true, ((mkRat (504319) 1000000))⟩,
    ⟨49, true, ((mkRat (607653) 1000000))⟩,
    ⟨89, true, ((mkRat (1489) 5000))⟩,
    ⟨348, true, ((mkRat (265937) 500000))⟩,
    ⟨368, true, ((mkRat (380557) 1000000))⟩,
    ⟨469, true, ((mkRat (45389) 250000))⟩,
    ⟨679, true, ((mkRat (16087) 125000))⟩,
    ⟨146, true, ((mkRat (203) 2000))⟩,
    ⟨39, false, ((mkRat (22341) 40000))⟩,
    ⟨349, false, ((mkRat (4489) 15625))⟩,
    ⟨489, true, ((mkRat (54063) 250000))⟩,
    ⟨19, false, ((mkRat (48979) 62500))⟩,
    ⟨39, true, ((mkRat (114839) 250000))⟩,
    ⟨38, true, ((mkRat (212539) 250000))⟩,
    ⟨89, false, ((mkRat (396969) 1000000))⟩,
    ⟨348, true, ((mkRat (8371) 15625))⟩,
    ⟨36, true, ((mkRat (153393) 500000))⟩,
    ⟨347, true, ((mkRat (9559) 40000))⟩,
    ⟨134, true, ((mkRat (36677) 200000))⟩,
    ⟨349, true, ((mkRat (239873) 1000000))⟩,
    ⟨79, true, ((mkRat (345399) 1000000))⟩,
    ⟨489, true, ((mkRat (114539) 500000))⟩,
    ⟨789, true, ((mkRat (107099) 1000000))⟩,
    ⟨346, true, ((mkRat (15337) 100000))⟩,
    ⟨689, true, ((mkRat (59499) 500000))⟩,
    ⟨369, true, ((mkRat (18559) 100000))⟩,
    ⟨79, true, ((mkRat (176001) 500000))⟩,
    ⟨37, true, ((mkRat (53377) 250000))⟩,
    ⟨48, true, ((mkRat (533527) 1000000))⟩,
    ⟨49, true, ((mkRat (78557) 125000))⟩,
    ⟨89, true, ((mkRat (152499) 500000))⟩,
    ⟨78, true, ((mkRat (764099) 1000000))⟩,
    ⟨348, true, ((mkRat (561951) 1000000))⟩,
    ⟨368, true, ((mkRat (99397) 250000))⟩,
    ⟨146, true, ((mkRat (50927) 500000))⟩,
    ⟨39, false, ((mkRat (551327) 1000000))⟩,
    ⟨149, true, ((mkRat (61019) 500000))⟩,
    ⟨349, false, ((mkRat (141199) 500000))⟩,
    ⟨489, true, ((mkRat (232809) 1000000))⟩,
    ⟨39, true, ((mkRat (240391) 500000))⟩,
    ⟨49, false, ((mkRat (146143) 200000))⟩,
    ⟨38, true, ((mkRat (43939) 50000))⟩,
    ⟨89, false, ((mkRat (375543) 1000000))⟩,
    ⟨348, true, ((mkRat (282841) 500000))⟩,
    ⟨47, true, ((mkRat (882307) 1000000))⟩,
    ⟨36, true, ((mkRat (336683) 1000000))⟩,
    ⟨46, true, ((mkRat (57551) 200000))⟩,
    ⟨347, true, ((mkRat (50531) 200000))⟩,
    ⟨134, true, ((mkRat (188707) 1000000))⟩,
    ⟨349, true, ((mkRat (3966) 15625))⟩,
    ⟨67, true, ((mkRat (144423) 500000))⟩,
    ⟨346, true, ((mkRat (20491) 125000))⟩,
    ⟨689, true, ((mkRat (1992) 15625))⟩,
    ⟨37, true, ((mkRat (56797) 250000))⟩,
    ⟨49, true, ((mkRat (129921) 200000))⟩,
    ⟨89, true, ((mkRat (19593) 62500))⟩,
    ⟨39, false, ((mkRat (542837) 1000000))⟩,
    ⟨349, false, ((mkRat (13831) 50000))⟩,
    ⟨347, true, ((mkRat (26849) 100000))⟩,
    ⟨349, true, ((mkRat (53979) 200000))⟩,
    ⟨49, false, ((mkRat (134793) 200000))⟩,
    ⟨34, false, ((mkRat (946907) 1000000))⟩]
theorem ppmp_node_rmpmmEndRecords_eq : ppmp_node_rmpmmEndRecords = ppmp_node_rmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpmmEndArea0_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea1_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea2_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea3_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea4_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea5_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea6_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea7_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea8_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea9_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea10_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea11_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea12_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea13_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea14_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea15_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea16_checked :
    ppmp_node_rmpmmEnd.area.checkSlice .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 ppmp_node_rmpmmEndRecords (192,4) = true := by
  decide +kernel

theorem ppmp_node_rmpmmEndArea_checked :
    ppmp_node_rmpmmEnd.area.check .ppmp ppmp_node_rmpmmEndInput ppmp_node_rmpmmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 4)] ppmp_node_rmpmmEndRecords_eq (by decide +kernel) ppmp_node_rmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpmmEndArea0_checked, ppmp_node_rmpmmEndArea1_checked, ppmp_node_rmpmmEndArea2_checked, ppmp_node_rmpmmEndArea3_checked, ppmp_node_rmpmmEndArea4_checked, ppmp_node_rmpmmEndArea5_checked, ppmp_node_rmpmmEndArea6_checked, ppmp_node_rmpmmEndArea7_checked, ppmp_node_rmpmmEndArea8_checked, ppmp_node_rmpmmEndArea9_checked, ppmp_node_rmpmmEndArea10_checked, ppmp_node_rmpmmEndArea11_checked, ppmp_node_rmpmmEndArea12_checked, ppmp_node_rmpmmEndArea13_checked, ppmp_node_rmpmmEndArea14_checked, ppmp_node_rmpmmEndArea15_checked, ppmp_node_rmpmmEndArea16_checked]

theorem ppmp_node_rmpmmEnd_checked : ppmp_node_rmpmmEnd.check .ppmp ppmp_node_rmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmpmmEndSigns_checked ppmp_node_rmpmmEndArea_checked
  rw [← ppmp_node_rmpmmEndRecords_eq]
  decide +kernel

def ppmp_node_rmpmm : Branch :=
  .area ppmp_node_rmpmmEnd

theorem ppmp_node_rmpmm_checked : ppmp_node_rmpmm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true := by
  change ppmp_node_rmpmmEnd.check .ppmp ppmp_node_rmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true
  rw [ppmp_node_rmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
