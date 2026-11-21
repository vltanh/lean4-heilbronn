module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14255421721) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-13462689029) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((0, 4, 5), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (185592530201) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17437062341) 25000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [39, 6, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 22, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 8, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 31, 9], ⟨areaIndex (0, 6, 8), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 6, 9, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 7, 50, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (31669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 9, 13, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (114353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 23, 2, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 52, 29, 5, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (54991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [24, 54, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (96057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [23, 11, 32, 5, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [29, 11, 55, 52, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (118001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [34, 52, 30, 11, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (63827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 58, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (97867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [22, 39, 57], ⟨areaIndex (0, 3, 6), false, ((mkRat (15607) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 5, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [56, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (36761) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 51, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (78169) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (283867) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 55, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (282057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [39, 22, 57, 63, 11, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (98893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [60, 26, 12, 51, 5, 57], ⟨areaIndex (0, 4, 5), true, ((mkRat (14879) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [42, 65, 13, 67, 5, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (13673) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [42, 65, 13, 67, 2, 53, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (6043) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 65, 13, 67, 39, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (695983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [42, 66, 14, 57, 42], ⟨areaIndex (0, 6, 8), false, ((mkRat (12183) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [71, 36, 13, 12, 57, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (123969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [70, 29, 26, 22, 5, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (128549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [70, 29, 26, 22, 43, 45], ⟨areaIndex (3, 6, 7), false, ((mkRat (617681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 22, 73], ⟨areaIndex (0, 3, 6), false, ((mkRat (384901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 72, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (24363) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 66, 73], ⟨areaIndex (0, 6, 8), false, ((mkRat (299301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [5, 12, 68, 73, 75], ⟨areaIndex (0, 4, 5), true, ((mkRat (62039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 62, 78, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (69263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 14, 62, 73, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (328823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 73, 13, 77], ⟨areaIndex (0, 4, 5), true, ((mkRat (7987) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 81, 29, 5, 70], ⟨areaIndex (0, 4, 6), true, ((mkRat (6453) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [64, 82, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (5103) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [59, 81, 30, 11, 76], ⟨areaIndex (0, 4, 9), true, ((mkRat (67687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 84, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (24933) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [22, 39, 82], ⟨areaIndex (0, 3, 6), false, ((mkRat (769291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [64, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (295881) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (71433) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 83, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (14403) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [39, 22, 82, 80, 11, 88], ⟨areaIndex (4, 6, 8), true, ((mkRat (102303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [86, 26, 12, 79, 40, 74], ⟨areaIndex (3, 5, 7), false, ((mkRat (688667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 89, 13, 81, 39, 88], ⟨areaIndex (3, 4, 5), false, ((mkRat (682171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [42, 90, 14, 82, 42], ⟨areaIndex (0, 6, 8), false, ((mkRat (594681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [93, 36, 13, 12, 82, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (25743) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [92, 29, 26, 22, 5, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (131799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [92, 29, 26, 22, 43, 91], ⟨areaIndex (3, 6, 7), false, ((mkRat (307247) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 94, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (604329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 90, 95], ⟨areaIndex (0, 6, 8), false, ((mkRat (295971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 87, 94, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (140457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 14, 87, 95, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (330267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 95, 13, 98], ⟨areaIndex (0, 4, 5), true, ((mkRat (129741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 101, 29, 5, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (131939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [88, 102, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (103133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [85, 101, 30, 11, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (341809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 104, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (50029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [22, 39, 102], ⟨areaIndex (0, 3, 6), false, ((mkRat (191603) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [88, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (148873) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (143029) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 103, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (289133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [39, 22, 102, 100, 11, 108], ⟨areaIndex (4, 6, 8), true, ((mkRat (12897) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [106, 26, 12, 99, 40, 96], ⟨areaIndex (3, 5, 7), false, ((mkRat (343521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 109, 13, 101, 39, 108], ⟨areaIndex (3, 4, 5), false, ((mkRat (339553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [42, 110, 14, 102, 42], ⟨areaIndex (0, 6, 8), false, ((mkRat (590929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [113, 36, 13, 12, 102, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (25997) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [112, 29, 26, 22, 5, 114], ⟨areaIndex (0, 4, 6), true, ((mkRat (16571) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [112, 29, 26, 22, 43, 111], ⟨areaIndex (3, 6, 7), false, ((mkRat (306907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 114, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (603059) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 110, 115], ⟨areaIndex (0, 6, 8), false, ((mkRat (5903) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 107, 114, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (28241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 14, 107, 115, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (330841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 115, 13, 118], ⟨areaIndex (0, 4, 5), true, ((mkRat (130223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 121, 29, 5, 112], ⟨areaIndex (0, 4, 6), true, ((mkRat (663) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [108, 122, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (103367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [105, 121, 30, 11, 117], ⟨areaIndex (0, 4, 9), true, ((mkRat (342679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 124, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (50071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [22, 39, 122], ⟨areaIndex (0, 3, 6), false, ((mkRat (765751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [108, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (37259) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 125], ⟨areaIndex (3, 4, 8), true, ((mkRat (143071) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 123, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (289367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [39, 22, 122, 120, 11, 128], ⟨areaIndex (4, 6, 8), true, ((mkRat (51689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [126, 26, 12, 119, 40, 116], ⟨areaIndex (3, 5, 7), false, ((mkRat (68659) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 129, 13, 121, 39, 128], ⟨areaIndex (3, 4, 5), false, ((mkRat (169587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [42, 130, 14, 122, 42], ⟨areaIndex (0, 6, 8), false, ((mkRat (295033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [133, 36, 13, 12, 122, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (3257) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [132, 29, 26, 22, 5, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (33189) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [132, 29, 26, 22, 43, 131], ⟨areaIndex (3, 6, 7), false, ((mkRat (306819) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 134, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (150691) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 130, 135], ⟨areaIndex (0, 6, 8), false, ((mkRat (58991) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 127, 134, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (141363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 14, 127, 135, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (330961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 135, 13, 138], ⟨areaIndex (0, 4, 5), true, ((mkRat (130339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [128, 0, 19, 5, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (126567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 141, 29, 5, 132], ⟨areaIndex (0, 4, 6), true, ((mkRat (33191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [128, 143, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (4137) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [125, 141, 30, 11, 137], ⟨areaIndex (0, 4, 9), true, ((mkRat (85721) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 145, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (100161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [22, 39, 143], ⟨areaIndex (0, 3, 6), false, ((mkRat (765587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [128, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (74539) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 146], ⟨areaIndex (3, 4, 8), true, ((mkRat (286161) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 144, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (11577) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [39, 22, 143, 140, 11, 149], ⟨areaIndex (4, 6, 8), true, ((mkRat (25857) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [147, 26, 12, 139, 0, 142, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (97077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [147, 26, 12, 139, 40, 136], ⟨areaIndex (3, 5, 7), false, ((mkRat (171621) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 150, 13, 141, 39, 149], ⟨areaIndex (3, 4, 5), false, ((mkRat (135633) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [42, 151, 14, 143, 42], ⟨areaIndex (0, 6, 8), false, ((mkRat (147463) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [155, 36, 13, 12, 143, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (130353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [154, 29, 26, 22, 5, 156], ⟨areaIndex (0, 4, 6), true, ((mkRat (66401) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [154, 29, 26, 22, 43, 153], ⟨areaIndex (3, 6, 7), false, ((mkRat (153399) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 156, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (602691) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 151, 157], ⟨areaIndex (0, 6, 8), false, ((mkRat (294907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 148, 156, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (70701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 14, 148, 157, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (20687) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 157, 13, 160], ⟨areaIndex (0, 4, 5), true, ((mkRat (130367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [149, 0, 19, 5, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (12657) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 163, 29, 5, 154], ⟨areaIndex (0, 4, 6), true, ((mkRat (33201) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [149, 165, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (103439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [146, 163, 30, 11, 159], ⟨areaIndex (0, 4, 9), true, ((mkRat (171467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 167, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (50083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [27, 11, 32, 148, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (8057) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [16, 13, 152, 4, 17, 11, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (3231) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [22, 39, 165], ⟨areaIndex (0, 3, 6), false, ((mkRat (765547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [149, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (11927) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (143083) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 166, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (289439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [39, 22, 165, 162, 11, 173], ⟨areaIndex (4, 6, 8), true, ((mkRat (1293) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [171, 26, 12, 161, 0, 164, 18], ⟨areaIndex (1, 4, 5), true, ((mkRat (48539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [171, 26, 12, 161, 40, 158], ⟨areaIndex (3, 5, 7), false, ((mkRat (343229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 174, 13, 163, 39, 173], ⟨areaIndex (3, 4, 5), false, ((mkRat (678121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [42, 175, 14, 165, 42], ⟨areaIndex (0, 6, 8), false, ((mkRat (2949) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [42, 175, 14, 165, 61, 23, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (327) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [179, 36, 13, 12, 165, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (13037) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [178, 29, 26, 22, 5, 181], ⟨areaIndex (0, 4, 6), true, ((mkRat (132813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [178, 29, 26, 22, 43, 177], ⟨areaIndex (3, 6, 7), false, ((mkRat (306793) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 181, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (301337) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 175, 182], ⟨areaIndex (0, 6, 8), false, ((mkRat (589791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 13, 172, 181, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (141411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 14, 172, 182, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (330999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 182, 13, 185], ⟨areaIndex (0, 4, 5), true, ((mkRat (65187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 13, 188, 169, 42], ⟨areaIndex (0, 5, 7), true, ((mkRat (1231) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 188, 29, 5, 178], ⟨areaIndex (0, 4, 6), true, ((mkRat (66407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [173, 190, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (103443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [168, 188, 30, 11, 184], ⟨areaIndex (0, 4, 9), true, ((mkRat (171473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 192, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (100167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [27, 11, 32, 172, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (64457) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [15, 188, 69, 0, 17, 5, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (6191) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [173, 1, 11, 195, 172, 176, 39], ⟨areaIndex (1, 5, 8), true, ((mkRat (125389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [196, 1, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (311389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [22, 39, 190], ⟨areaIndex (0, 3, 6), false, ((mkRat (765537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [191, 42, 190], ⟨areaIndex (0, 6, 8), false, ((mkRat (589787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [189, 12, 35], ⟨areaIndex (0, 6, 7), true, ((mkRat (889) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (286167) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 191, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (289443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [39, 22, 190, 187, 194, 27, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (96369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [198, 26, 12, 186, 40, 183], ⟨areaIndex (3, 5, 7), false, ((mkRat (171613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 202, 13, 188, 39, 201], ⟨areaIndex (3, 4, 5), false, ((mkRat (67811) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [199, 36, 13, 12, 190, 11], ⟨areaIndex (0, 4, 5), true, ((mkRat (1043) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [205, 29, 26, 22, 5, 206], ⟨areaIndex (0, 4, 6), true, ((mkRat (8301) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [205, 29, 26, 22, 43, 204], ⟨areaIndex (3, 6, 7), false, ((mkRat (613583) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [42, 206, 13], ⟨areaIndex (4, 5, 8), false, ((mkRat (602669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [42, 191, 207], ⟨areaIndex (0, 6, 8), false, ((mkRat (117957) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [11, 12, 207, 13, 210], ⟨areaIndex (0, 4, 5), true, ((mkRat (16297) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [201, 207, 22, 11, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (25861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [193, 211, 30, 11, 209], ⟨areaIndex (0, 4, 9), true, ((mkRat (6859) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [32, 213, 33, 11, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (12521) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [5, 203, 23, 14, 61, 212, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (181321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [170, 3, 211], ⟨areaIndex (0, 2, 4), true, ((mkRat (20423) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [201, 5, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (298181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [212, 42, 14], ⟨areaIndex (0, 4, 6), false, ((mkRat (1109) 2500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 28, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (35771) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [29, 212, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (72361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [42, 220, 13, 211, 5, 217], ⟨areaIndex (0, 3, 5), true, ((mkRat (28283) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [42, 220, 13, 211, 42], ⟨areaIndex (0, 4, 5), false, ((mkRat (1109) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [42, 220, 13, 211, 39, 219], ⟨areaIndex (3, 4, 5), false, ((mkRat (678107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 3, false⟩, [42, 212, 14, 207, 5, 217], ⟨areaIndex (0, 3, 6), true, ((mkRat (331001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [223, 29, 26, 22, 5, 211], ⟨areaIndex (0, 4, 6), true, ((mkRat (132817) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [195, 221, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (333471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 22, 225], ⟨areaIndex (0, 3, 6), false, ((mkRat (382767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [39, 22, 225, 224, 61, 41], ⟨areaIndex (0, 6, 7), false, ((mkRat (722769) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 216 (0, 2, 4) true, [((mkRat (-20423) 62500), []), (1, [1])]⟩,
    ⟨.endpoint 226 (0, 1, 3) false, [((mkRat (-333471) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 11 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 197 (0, 1, 8) false, [((mkRat (-311389) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 220 (4, 5, 8) true, [((mkRat (-72361) 250000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 180 (3, 6, 7) false, [((mkRat (-327) 2000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 29 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 221 (0, 3, 5) true, [((mkRat (-28283) 200000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 189 (0, 5, 7) false, [((mkRat (-1231) 12500), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 13 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 224 (0, 3, 6) true, [((mkRat (-331001) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 170 (2, 4, 5) true, [((mkRat (-3231) 31250), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 215 (3, 6, 8) false, [((mkRat (-181321) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 200 (0, 6, 7) false, [((mkRat (-889) 3125), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 14 (0, 6, 8) false, [((mkRat (-279) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 211 (0, 4, 5) false, [((mkRat (-16297) 125000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 222 (0, 4, 5) false, [((mkRat (1109) 2500), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 218 (0, 4, 6) false, [((mkRat (1109) 2500), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (194) 625), (mkRat (2641) 5000)), ⟨.record 27, (mkRat (93) 1000)⟩, ⟨.record 203, (mkRat (96369) 1000000)⟩, ⟨.record 14, (mkRat (279) 1000)⟩, ⟨.record 61, (mkRat (154313) 1000000)⟩, ⟨.record 208, (mkRat (613583) 1000000)⟩, ⟨.record 224, (mkRat (331001) 1000000)⟩, ⟨.record 228, (mkRat (722769) 1000000)⟩⟩, false, ⟨.record 227, (mkRat (382767) 500000)⟩⟩, [((mkRat (5230369) 4000000), [2, 6]), ((mkRat (-382767) 500000), [2, 8]), ((mkRat (-5230369) 4000000), [6, 9]), ((mkRat (-5230369) 4000000), [7]), ((mkRat (5230369) 4000000), [7, 8]), ((mkRat (382767) 500000), [9])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 33 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 212 (4, 6, 8) true, [((mkRat (-25861) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 12 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (20423) 62500))⟩,
    ⟨1, 0, true, ((mkRat (333471) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 3, false, ((mkRat (311853) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (75011) 100000))⟩,
    ⟨4, 0, true, ((mkRat (352987) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (795817) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (465163) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (633223) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (396409) 500000))⟩,
    ⟨8, 12, false, ((mkRat (440803) 500000))⟩,
    ⟨9, 6, true, ((mkRat (90373) 500000))⟩,
    ⟨10, 5, true, ((mkRat (76109) 500000))⟩,
    ⟨11, 5, true, ((mkRat (76259) 500000))⟩,
    ⟨12, 4, false, ((mkRat (771701) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (92439) 500000))⟩,
    ⟨13, 7, true, ((mkRat (34781) 100000))⟩,
    ⟨14, 4, false, ((mkRat (153877) 200000))⟩,
    ⟨15, 6, false, ((mkRat (38349) 50000))⟩,
    ⟨16, 12, true, ((mkRat (27459) 62500))⟩,
    ⟨17, 7, true, ((mkRat (92139) 250000))⟩,
    ⟨18, 7, true, ((mkRat (439891) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (147569) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (641073) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (726451) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (292727) 500000))⟩,
    ⟨23, 1, false, ((mkRat (977421) 1000000))⟩,
    ⟨24, 13, true, ((mkRat (313929) 1000000))⟩,
    ⟨25, 13, false, ((mkRat (852467) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (881377) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (213319) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (12897) 62500))⟩,
    ⟨16, 12, true, ((mkRat (90937) 200000))⟩,
    ⟨18, 7, true, ((mkRat (462169) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (74783) 500000))⟩,
    ⟨26, 2, true, ((mkRat (23787) 250000))⟩,
    ⟨5, 8, true, ((mkRat (79601) 100000))⟩,
    ⟨5, 9, true, ((mkRat (467311) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (110229) 125000))⟩,
    ⟨27, 9, false, ((mkRat (176421) 200000))⟩,
    ⟨28, 0, true, ((mkRat (355971) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (633073) 1000000))⟩,
    ⟨29, 7, false, ((mkRat (221771) 250000))⟩,
    ⟨24, 13, true, ((mkRat (12641) 40000))⟩,
    ⟨25, 13, false, ((mkRat (212613) 250000))⟩,
    ⟨8, 12, false, ((mkRat (880501) 1000000))⟩,
    ⟨30, 4, true, ((mkRat (154459) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (54731) 250000))⟩,
    ⟨12, 5, true, ((mkRat (211141) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (229163) 500000))⟩,
    ⟨18, 7, true, ((mkRat (116543) 250000))⟩,
    ⟨20, 4, false, ((mkRat (320513) 500000))⟩,
    ⟨31, 11, true, ((mkRat (302773) 500000))⟩],
    [((mkRat (355971) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (154459) 1000000), (mkRat (320513) 500000)), ((mkRat (211141) 1000000), (mkRat (633073) 1000000)), ((mkRat (54731) 250000), (mkRat (292727) 500000)), ((mkRat (116543) 250000), (mkRat (221771) 250000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (229163) 500000), (mkRat (880501) 1000000)), ((mkRat (12641) 40000), (mkRat (212613) 250000))]⟩⟩

def bittt_node_rpmpmmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-26141204477) 113375000000)),
    .box (0, 3, 9) true ((mkRat (8686166999) 226750000000)),
    .box (0, 4, 5) false ((mkRat (42966714269) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (14428951663) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48277498111) 250000000000)),
    .box (2, 6, 7) false ((mkRat (4720366203) 500000000000)),
    .box (2, 6, 8) false ((mkRat (7666976647) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-6929002495719) 453500000000000)),
    .box (3, 6, 8) false ((mkRat (8368845599027) 226750000000000)),
    .box (4, 5, 7) true ((mkRat (8493517911) 250000000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (19446163209) 31250000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((0, 5, 9), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨9, 0, 2, 5, 6⟩ ((0, 6, 9), false),
    .capacity ⟨(0, 6, 8), [5], 9, ((0, 8, 9), false)⟩ false ((mkRat (81211313173) 125000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (198293725603) 226750000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (101037122517) 1000000000000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .box, ((mkRat (977421) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247787809) 250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20159156013) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (956540077) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (412758111) 500000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (685269229961) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (713769999) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (5576376663) 7812500000))),
    (.cap (3, 5, 7) false .box, ((mkRat (665404408737) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [38, 21, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (25161) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [41, 29, 7], ⟨areaIndex (0, 6, 8), false, ((mkRat (639517) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [44, 24, 27], ⟨areaIndex (4, 8, 9), false, ((mkRat (527777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 7, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (13969) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 6, 49, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (136287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 6, 7, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (326987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [8, 10, 7, 11, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (114447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 22, 2, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (33259) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 52, 28, 4, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (134213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [23, 54, 21, 8, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (102897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [22, 8, 31, 4, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (287447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 9, 32, 8, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (33737) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [31, 13, 8, 35, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (138677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 54], ⟨areaIndex (0, 3, 6), false, ((mkRat (763939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [22, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (196963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [56, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (168217) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 27, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (80237) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [28, 55, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (288897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [38, 21, 54, 51, 8, 62], ⟨areaIndex (4, 6, 8), true, ((mkRat (54289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [59, 25, 10, 50, 4, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (130403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 63, 11, 65, 4, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (151663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [41, 63, 11, 65, 2, 53, 20], ⟨areaIndex (2, 3, 5), true, ((mkRat (9751) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 63, 11, 65, 38, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (336113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [41, 64, 12, 54, 41], ⟨areaIndex (0, 4, 6), false, ((mkRat (437939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [41, 64, 12, 54, 41], ⟨areaIndex (0, 6, 8), false, ((mkRat (291363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [70, 33, 11, 10, 54, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (66089) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [68, 28, 25, 21, 4, 71], ⟨areaIndex (0, 4, 6), true, ((mkRat (13927) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [44, 57, 27, 24, 4, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (9861) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [44, 57, 27, 24, 38, 41], ⟨areaIndex (0, 4, 9), false, ((mkRat (840431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 72], ⟨areaIndex (0, 3, 6), false, ((mkRat (379441) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [27, 73, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (10743) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 66, 72, 75], ⟨areaIndex (0, 4, 5), true, ((mkRat (67501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 76, 77, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (77369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 76, 72, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (353553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 77, 13, 41], ⟨areaIndex (0, 5, 9), true, ((mkRat (5837) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [62, 0, 18, 4, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (5387) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 77, 28, 4, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (139661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [62, 82, 21, 8, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (55171) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 28, 79, 69], ⟨areaIndex (3, 5, 6), true, ((mkRat (94829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 82], ⟨areaIndex (0, 3, 6), false, ((mkRat (758491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [62, 4, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (73987) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [83, 41, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (17447) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [80, 10, 34], ⟨areaIndex (0, 6, 9), true, ((mkRat (8731) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [28, 83, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (148171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [85, 84, 10, 78, 4, 82], ⟨areaIndex (0, 4, 5), true, ((mkRat (33929) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 89, 11, 90, 4, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (19917) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 89, 11, 90, 38, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (663781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [74, 30, 88, 82, 58, 31, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (49027) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [92, 28, 84, 21, 4, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (70769) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [92, 28, 84, 21, 43, 45], ⟨areaIndex (3, 6, 7), false, ((mkRat (60699) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 94], ⟨areaIndex (0, 3, 6), false, ((mkRat (378307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 91, 94, 96], ⟨areaIndex (0, 4, 5), true, ((mkRat (137297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 86, 97, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (32009) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 86, 94, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (358983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 97, 28, 4, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (141759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [62, 100, 21, 8, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (111021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 28, 99, 87], ⟨areaIndex (3, 5, 6), true, ((mkRat (9637) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 100], ⟨areaIndex (0, 3, 6), false, ((mkRat (756393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [101, 41, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (54437) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [28, 101, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (297021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [103, 102, 10, 98, 4, 100], ⟨areaIndex (0, 4, 5), true, ((mkRat (34379) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [103, 102, 10, 98, 39, 95], ⟨areaIndex (3, 5, 7), false, ((mkRat (166259) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 105, 11, 106, 4, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (160143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 105, 11, 106, 38, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (16523) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [109, 28, 102, 21, 4, 106], ⟨areaIndex (0, 4, 6), true, ((mkRat (35601) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [109, 28, 102, 21, 43, 107], ⟨areaIndex (3, 6, 7), false, ((mkRat (151619) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 110], ⟨areaIndex (0, 3, 6), false, ((mkRat (188937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 108, 110, 112], ⟨areaIndex (0, 4, 5), true, ((mkRat (137789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 86, 113, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (32053) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 86, 110, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (359371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 113, 28, 4, 109], ⟨areaIndex (0, 4, 6), true, ((mkRat (71221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [62, 116, 21, 8, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (55621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 28, 115, 104], ⟨areaIndex (3, 5, 6), true, ((mkRat (96603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 116], ⟨areaIndex (0, 3, 6), false, ((mkRat (75571) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [117, 41, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (17411) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [28, 117, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (148621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [119, 118, 10, 114, 4, 116], ⟨areaIndex (0, 4, 5), true, ((mkRat (137827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [119, 118, 10, 114, 39, 111], ⟨areaIndex (3, 5, 7), false, ((mkRat (332371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 121, 11, 122, 4, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (80141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 121, 11, 122, 38, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (330213) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [125, 28, 118, 21, 4, 122], ⟨areaIndex (0, 4, 6), true, ((mkRat (71277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [125, 28, 118, 21, 43, 123], ⟨areaIndex (3, 6, 7), false, ((mkRat (121271) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 126], ⟨areaIndex (0, 3, 6), false, ((mkRat (377799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 124, 126, 128], ⟨areaIndex (0, 4, 5), true, ((mkRat (68937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 86, 129, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (160303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 86, 126, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (179719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 129, 28, 4, 125], ⟨areaIndex (0, 4, 6), true, ((mkRat (142561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [62, 132, 21, 8, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (111281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 28, 131, 120], ⟨areaIndex (3, 5, 6), true, ((mkRat (96667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 132], ⟨areaIndex (0, 3, 6), false, ((mkRat (755591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [133, 41, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (108809) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [28, 133, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (297281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [135, 134, 10, 130, 4, 132], ⟨areaIndex (0, 4, 5), true, ((mkRat (137881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [135, 134, 10, 130, 0, 81, 17], ⟨areaIndex (1, 4, 5), true, ((mkRat (98129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [135, 134, 10, 130, 39, 127], ⟨areaIndex (3, 5, 7), false, ((mkRat (166171) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [41, 137, 11, 138, 4, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (80153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 137, 11, 138, 38, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (33017) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [142, 28, 134, 21, 4, 138], ⟨areaIndex (0, 4, 6), true, ((mkRat (7129) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [142, 28, 134, 21, 43, 140], ⟨areaIndex (3, 6, 7), false, ((mkRat (606333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 143], ⟨areaIndex (0, 3, 6), false, ((mkRat (188893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 141, 143, 145], ⟨areaIndex (0, 4, 5), true, ((mkRat (137889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 86, 146, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (16031) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 86, 143, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (7189) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 146, 28, 4, 142], ⟨areaIndex (0, 4, 6), true, ((mkRat (142581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [62, 149, 21, 8, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (111287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 28, 148, 136], ⟨areaIndex (3, 5, 6), true, ((mkRat (48339) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [15, 147, 139, 2, 16, 4, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (105363) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [14, 146, 67, 0, 16, 4, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (106739) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [62, 1, 8, 153, 86, 139, 38], ⟨areaIndex (1, 5, 8), true, ((mkRat (70739) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [154, 1, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (163739) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [21, 38, 149], ⟨areaIndex (0, 3, 6), false, ((mkRat (755571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [150, 41, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (43523) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [28, 150, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (297287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [156, 151, 10, 147, 4, 149], ⟨areaIndex (0, 4, 5), true, ((mkRat (13789) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [156, 151, 10, 147, 39, 144], ⟨areaIndex (3, 5, 7), false, ((mkRat (664673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 158, 11, 159, 38, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (26413) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [161, 28, 151, 21, 4, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (28517) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [161, 28, 151, 21, 43, 160], ⟨areaIndex (3, 6, 7), false, ((mkRat (606329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 162], ⟨areaIndex (0, 3, 6), false, ((mkRat (755567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 147, 162, 164], ⟨areaIndex (0, 4, 5), true, ((mkRat (34473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 86, 165, 41], ⟨areaIndex (0, 3, 5), true, ((mkRat (160311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 86, 162, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (89863) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [62, 162, 21, 8, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (111289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [21, 10, 28, 167, 157], ⟨areaIndex (3, 5, 6), true, ((mkRat (96679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [153, 166, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (7201) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [152, 3, 165], ⟨areaIndex (0, 2, 4), true, ((mkRat (67251) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [28, 168, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (297289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 3, 7, true⟩, [164, 169, 10, 166, 39, 163], ⟨areaIndex (3, 5, 7), false, ((mkRat (20771) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [41, 172, 11, 165, 41], ⟨areaIndex (0, 4, 5), false, ((mkRat (108807) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [41, 172, 11, 165, 38, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (330161) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [175, 28, 169, 21, 4, 165], ⟨areaIndex (0, 4, 6), true, ((mkRat (71293) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [175, 28, 169, 21, 43, 173], ⟨areaIndex (3, 6, 7), false, ((mkRat (75791) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [38, 21, 176], ⟨areaIndex (0, 3, 6), false, ((mkRat (377783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [38, 21, 176, 167, 60, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (350423) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 171 (0, 2, 4) true, [((mkRat (-67251) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 170 (0, 1, 3) false, [((mkRat (-7201) 20000), []), (1, [0])]⟩,
    ⟨.endpoint 8 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 155 (0, 1, 8) false, [((mkRat (-163739) 500000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 172 (4, 5, 8) true, [((mkRat (-297289) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 168 (4, 6, 8) true, [((mkRat (-111289) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 57 (4, 8, 9) false, [((mkRat (-33737) 250000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 27 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 28 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 174 (0, 4, 5) false, [((mkRat (108807) 250000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 9 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 12 (0, 6, 8) false, [((mkRat (-279) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (3131) 10000), (mkRat (2641) 5000)), ⟨.record 26, (mkRat (93) 1000)⟩, ⟨.record 93, (mkRat (49027) 500000)⟩, ⟨.record 12, (mkRat (279) 1000)⟩, ⟨.record 60, (mkRat (196963) 1000000)⟩, ⟨.record 177, (mkRat (75791) 125000)⟩, ⟨.record 167, (mkRat (89863) 250000)⟩, ⟨.record 179, (mkRat (350423) 500000)⟩⟩, false, ⟨.record 178, (mkRat (377783) 500000)⟩⟩, [((mkRat (32844361) 25000000), [2, 6]), ((mkRat (-377783) 500000), [2, 8]), ((mkRat (-32844361) 25000000), [6, 9]), ((mkRat (-32844361) 25000000), [7]), ((mkRat (32844361) 25000000), [7, 8]), ((mkRat (377783) 500000), [9])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 35 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (67251) 200000))⟩,
    ⟨1, 0, true, ((mkRat (7201) 20000))⟩,
    ⟨2, 3, false, ((mkRat (310187) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (150063) 200000))⟩,
    ⟨3, 0, true, ((mkRat (2321) 6250))⟩,
    ⟨4, 1, false, ((mkRat (122157) 125000))⟩,
    ⟨5, 8, true, ((mkRat (398617) 500000))⟩,
    ⟨5, 9, true, ((mkRat (467617) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (77891) 125000))⟩,
    ⟨7, 7, false, ((mkRat (868293) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (828927) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (316899) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (440053) 500000))⟩,
    ⟨11, 4, true, ((mkRat (160341) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (111067) 500000))⟩,
    ⟨13, 5, true, ((mkRat (107783) 500000))⟩,
    ⟨14, 4, false, ((mkRat (125703) 200000))⟩,
    ⟨15, 12, true, ((mkRat (723471) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (117231) 250000))⟩,
    ⟨17, 6, false, ((mkRat (575111) 1000000))⟩,
    ⟨18, 2, true, ((mkRat (23791) 250000))⟩,
    ⟨4, 1, false, ((mkRat (976229) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (467633) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (881821) 1000000))⟩,
    ⟨19, 0, true, ((mkRat (74383) 200000))⟩,
    ⟨7, 7, false, ((mkRat (34643) 40000))⟩,
    ⟨20, 8, true, ((mkRat (432769) 500000))⟩,
    ⟨9, 13, true, ((mkRat (317307) 1000000))⟩,
    ⟨21, 13, false, ((mkRat (407757) 500000))⟩,
    ⟨10, 12, false, ((mkRat (13749) 15625))⟩,
    ⟨11, 4, true, ((mkRat (16267) 100000))⟩,
    ⟨12, 6, true, ((mkRat (223451) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (13573) 62500))⟩,
    ⟨15, 12, true, ((mkRat (723509) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (234917) 500000))⟩,
    ⟨22, 11, true, ((mkRat (605563) 1000000))⟩,
    ⟨18, 2, true, ((mkRat (2977) 31250))⟩,
    ⟨2, 3, false, ((mkRat (3877) 12500))⟩,
    ⟨4, 1, false, ((mkRat (918927) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (467733) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (440903) 500000))⟩,
    ⟨19, 0, true, ((mkRat (193427) 500000))⟩,
    ⟨19, 4, false, ((mkRat (313183) 500000))⟩,
    ⟨6, 5, false, ((mkRat (155779) 250000))⟩,
    ⟨7, 7, false, ((mkRat (216287) 250000))⟩,
    ⟨20, 8, true, ((mkRat (21641) 25000))⟩,
    ⟨9, 13, true, ((mkRat (79391) 250000))⟩,
    ⟨10, 12, false, ((mkRat (219957) 250000))⟩,
    ⟨11, 4, true, ((mkRat (81793) 500000))⟩,
    ⟨12, 6, true, ((mkRat (111979) 500000))⟩,
    ⟨13, 5, true, ((mkRat (54451) 250000))⟩,
    ⟨15, 12, true, ((mkRat (723533) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (235097) 500000))⟩,
    ⟨22, 11, true, ((mkRat (121133) 200000))⟩],
    [((mkRat (193427) 500000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (54451) 250000), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]⟩⟩

def bittt_node_rpmpmmpmmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmpmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmpmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmmStage0Facts1 : List SFact := bittt_node_rpmpmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage0Facts0
theorem bittt_node_rpmpmmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts0 bittt_node_rpmpmmpmmStage0SignData1 = some bittt_node_rpmpmmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmmStage0Facts2 : List SFact := bittt_node_rpmpmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage0Facts1
theorem bittt_node_rpmpmmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts1 bittt_node_rpmpmmpmmStage0SignData2 = some bittt_node_rpmpmmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmmStage0Facts3 : List SFact := bittt_node_rpmpmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage0Facts2
theorem bittt_node_rpmpmmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts2 bittt_node_rpmpmmpmmStage0SignData3 = some bittt_node_rpmpmmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmmStage0Facts4 : List SFact := bittt_node_rpmpmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage0Facts3
theorem bittt_node_rpmpmmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts3 bittt_node_rpmpmmpmmStage0SignData4 = some bittt_node_rpmpmmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmmStage0.signs.drop 32).take 1
def bittt_node_rpmpmmpmmStage0Facts5 : List SFact := bittt_node_rpmpmmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage0Facts4
theorem bittt_node_rpmpmmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts4 bittt_node_rpmpmmpmmStage0SignData5 = some bittt_node_rpmpmmpmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts0 bittt_node_rpmpmmpmmStage0.signs = some bittt_node_rpmpmmpmmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpmmStage0SignData1 ++ (bittt_node_rpmpmmpmmStage0SignData2 ++ (bittt_node_rpmpmmpmmStage0SignData3 ++ (bittt_node_rpmpmmpmmStage0SignData4 ++ (bittt_node_rpmpmmpmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts0 steps = some bittt_node_rpmpmmpmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmStage0Signs4_checked (bittt_node_rpmpmmpmmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Seeds_checked : bittt_node_rpmpmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmStage0Seeds0_checked, bittt_node_rpmpmmpmmStage0Seeds1_checked, bittt_node_rpmpmmpmmStage0Seeds2_checked, bittt_node_rpmpmmpmmStage0Seeds3_checked, bittt_node_rpmpmmpmmStage0Seeds4_checked, bittt_node_rpmpmmpmmStage0Seeds5_checked]

def bittt_node_rpmpmmpmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (185592530201) 1000000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (17437062341) 25000000000))⟩,
    ⟨345, false, ((mkRat (805351) 1000000))⟩,
    ⟨36, false, ((mkRat (805351) 1000000))⟩,
    ⟨458, false, ((mkRat (160011) 250000))⟩,
    ⟨68, false, ((mkRat (160011) 250000))⟩,
    ⟨45, true, ((mkRat (26879) 250000))⟩,
    ⟨35, true, ((mkRat (31669) 250000))⟩,
    ⟨45, true, ((mkRat (114353) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨46, true, ((mkRat (54991) 500000))⟩,
    ⟨468, true, ((mkRat (96057) 1000000))⟩,
    ⟨348, true, ((mkRat (141037) 500000))⟩,
    ⟨46, true, ((mkRat (118001) 1000000))⟩,
    ⟨49, true, ((mkRat (63827) 200000))⟩,
    ⟨489, true, ((mkRat (97867) 1000000))⟩,
    ⟨36, false, ((mkRat (15607) 20000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (36761) 125000))⟩,
    ⟨36, true, ((mkRat (78169) 250000))⟩,
    ⟨348, true, ((mkRat (283867) 1000000))⟩,
    ⟨458, true, ((mkRat (282057) 1000000))⟩,
    ⟨468, true, ((mkRat (98893) 1000000))⟩,
    ⟨45, true, ((mkRat (14879) 125000))⟩,
    ⟨35, true, ((mkRat (13673) 100000))⟩,
    ⟨235, true, ((mkRat (6043) 62500))⟩,
    ⟨345, false, ((mkRat (695983) 1000000))⟩,
    ⟨68, false, ((mkRat (12183) 20000))⟩,
    ⟨45, true, ((mkRat (123969) 1000000))⟩,
    ⟨46, true, ((mkRat (128549) 1000000))⟩,
    ⟨367, false, ((mkRat (617681) 1000000))⟩,
    ⟨36, false, ((mkRat (384901) 500000))⟩,
    ⟨458, false, ((mkRat (24363) 40000))⟩,
    ⟨68, false, ((mkRat (299301) 500000))⟩,
    ⟨45, true, ((mkRat (62039) 500000))⟩,
    ⟨35, true, ((mkRat (69263) 500000))⟩,
    ⟨36, true, ((mkRat (328823) 1000000))⟩,
    ⟨45, true, ((mkRat (7987) 62500))⟩,
    ⟨46, true, ((mkRat (6453) 50000))⟩,
    ⟨468, true, ((mkRat (5103) 50000))⟩,
    ⟨49, true, ((mkRat (67687) 200000))⟩,
    ⟨489, true, ((mkRat (24933) 250000))⟩,
    ⟨36, false, ((mkRat (769291) 1000000))⟩,
    ⟨38, true, ((mkRat (295881) 1000000))⟩,
    ⟨348, true, ((mkRat (71433) 250000))⟩,
    ⟨458, true, ((mkRat (14403) 50000))⟩,
    ⟨468, true, ((mkRat (102303) 1000000))⟩,
    ⟨357, false, ((mkRat (688667) 1000000))⟩,
    ⟨345, false, ((mkRat (682171) 1000000))⟩,
    ⟨68, false, ((mkRat (594681) 1000000))⟩,
    ⟨45, true, ((mkRat (25743) 200000))⟩,
    ⟨46, true, ((mkRat (131799) 1000000))⟩,
    ⟨367, false, ((mkRat (307247) 500000))⟩,
    ⟨458, false, ((mkRat (604329) 1000000))⟩,
    ⟨68, false, ((mkRat (295971) 500000))⟩,
    ⟨35, true, ((mkRat (140457) 1000000))⟩,
    ⟨36, true, ((mkRat (330267) 1000000))⟩,
    ⟨45, true, ((mkRat (129741) 1000000))⟩,
    ⟨46, true, ((mkRat (131939) 1000000))⟩,
    ⟨468, true, ((mkRat (103133) 1000000))⟩,
    ⟨49, true, ((mkRat (341809) 1000000))⟩,
    ⟨489, true, ((mkRat (50029) 500000))⟩,
    ⟨36, false, ((mkRat (191603) 250000))⟩,
    ⟨38, true, ((mkRat (148873) 500000))⟩,
    ⟨348, true, ((mkRat (143029) 500000))⟩,
    ⟨458, true, ((mkRat (289133) 1000000))⟩,
    ⟨468, true, ((mkRat (12897) 125000))⟩,
    ⟨357, false, ((mkRat (343521) 500000))⟩,
    ⟨345, false, ((mkRat (339553) 500000))⟩,
    ⟨68, false, ((mkRat (590929) 1000000))⟩,
    ⟨45, true, ((mkRat (25997) 200000))⟩,
    ⟨46, true, ((mkRat (16571) 125000))⟩,
    ⟨367, false, ((mkRat (306907) 500000))⟩,
    ⟨458, false, ((mkRat (603059) 1000000))⟩,
    ⟨68, false, ((mkRat (5903) 10000))⟩,
    ⟨35, true, ((mkRat (28241) 200000))⟩,
    ⟨36, true, ((mkRat (330841) 1000000))⟩,
    ⟨45, true, ((mkRat (130223) 1000000))⟩,
    ⟨46, true, ((mkRat (663) 5000))⟩,
    ⟨468, true, ((mkRat (103367) 1000000))⟩,
    ⟨49, true, ((mkRat (342679) 1000000))⟩,
    ⟨489, true, ((mkRat (50071) 500000))⟩,
    ⟨36, false, ((mkRat (765751) 1000000))⟩,
    ⟨38, true, ((mkRat (37259) 125000))⟩,
    ⟨348, true, ((mkRat (143071) 500000))⟩,
    ⟨458, true, ((mkRat (289367) 1000000))⟩,
    ⟨468, true, ((mkRat (51689) 500000))⟩,
    ⟨357, false, ((mkRat (68659) 100000))⟩,
    ⟨345, false, ((mkRat (169587) 250000))⟩,
    ⟨68, false, ((mkRat (295033) 500000))⟩,
    ⟨45, true, ((mkRat (3257) 25000))⟩,
    ⟨46, true, ((mkRat (33189) 250000))⟩,
    ⟨367, false, ((mkRat (306819) 500000))⟩,
    ⟨458, false, ((mkRat (150691) 250000))⟩,
    ⟨68, false, ((mkRat (58991) 100000))⟩,
    ⟨35, true, ((mkRat (141363) 1000000))⟩,
    ⟨36, true, ((mkRat (330961) 1000000))⟩,
    ⟨45, true, ((mkRat (130339) 1000000))⟩,
    ⟨134, true, ((mkRat (126567) 1000000))⟩,
    ⟨46, true, ((mkRat (33191) 250000))⟩,
    ⟨468, true, ((mkRat (4137) 40000))⟩,
    ⟨49, true, ((mkRat (85721) 250000))⟩,
    ⟨489, true, ((mkRat (100161) 1000000))⟩,
    ⟨36, false, ((mkRat (765587) 1000000))⟩,
    ⟨38, true, ((mkRat (74539) 250000))⟩,
    ⟨348, true, ((mkRat (286161) 1000000))⟩,
    ⟨458, true, ((mkRat (11577) 40000))⟩,
    ⟨468, true, ((mkRat (25857) 250000))⟩,
    ⟨145, true, ((mkRat (97077) 1000000))⟩,
    ⟨357, false, ((mkRat (171621) 250000))⟩,
    ⟨345, false, ((mkRat (135633) 200000))⟩,
    ⟨68, false, ((mkRat (147463) 250000))⟩,
    ⟨45, true, ((mkRat (130353) 1000000))⟩,
    ⟨46, true, ((mkRat (66401) 500000))⟩,
    ⟨367, false, ((mkRat (153399) 250000))⟩,
    ⟨458, false, ((mkRat (602691) 1000000))⟩,
    ⟨68, false, ((mkRat (294907) 500000))⟩,
    ⟨35, true, ((mkRat (70701) 500000))⟩,
    ⟨36, true, ((mkRat (20687) 62500))⟩,
    ⟨45, true, ((mkRat (130367) 1000000))⟩,
    ⟨134, true, ((mkRat (12657) 100000))⟩,
    ⟨46, true, ((mkRat (33201) 250000))⟩,
    ⟨468, true, ((mkRat (103439) 1000000))⟩,
    ⟨49, true, ((mkRat (171467) 500000))⟩,
    ⟨489, true, ((mkRat (50083) 500000))⟩,
    ⟨78, true, ((mkRat (8057) 62500))⟩,
    ⟨245, true, ((mkRat (3231) 31250))⟩,
    ⟨36, false, ((mkRat (765547) 1000000))⟩,
    ⟨38, true, ((mkRat (11927) 40000))⟩,
    ⟨348, true, ((mkRat (143083) 500000))⟩,
    ⟨458, true, ((mkRat (289439) 1000000))⟩,
    ⟨468, true, ((mkRat (1293) 12500))⟩,
    ⟨145, true, ((mkRat (48539) 500000))⟩,
    ⟨357, false, ((mkRat (343229) 500000))⟩,
    ⟨345, false, ((mkRat (678121) 1000000))⟩,
    ⟨68, false, ((mkRat (2949) 5000))⟩,
    ⟨367, true, ((mkRat (327) 2000))⟩,
    ⟨45, true, ((mkRat (13037) 100000))⟩,
    ⟨46, true, ((mkRat (132813) 1000000))⟩,
    ⟨367, false, ((mkRat (306793) 500000))⟩,
    ⟨458, false, ((mkRat (301337) 500000))⟩,
    ⟨68, false, ((mkRat (589791) 1000000))⟩,
    ⟨35, true, ((mkRat (141411) 1000000))⟩,
    ⟨36, true, ((mkRat (330999) 1000000))⟩,
    ⟨45, true, ((mkRat (65187) 500000))⟩,
    ⟨57, true, ((mkRat (1231) 12500))⟩,
    ⟨46, true, ((mkRat (66407) 500000))⟩,
    ⟨468, true, ((mkRat (103443) 1000000))⟩,
    ⟨49, true, ((mkRat (171473) 500000))⟩,
    ⟨489, true, ((mkRat (100167) 1000000))⟩,
    ⟨78, true, ((mkRat (64457) 500000))⟩,
    ⟨135, true, ((mkRat (6191) 62500))⟩,
    ⟨158, true, ((mkRat (125389) 1000000))⟩,
    ⟨18, true, ((mkRat (311389) 1000000))⟩,
    ⟨36, false, ((mkRat (765537) 1000000))⟩,
    ⟨68, false, ((mkRat (589787) 1000000))⟩,
    ⟨67, true, ((mkRat (889) 3125))⟩,
    ⟨348, true, ((mkRat (286167) 1000000))⟩,
    ⟨458, true, ((mkRat (289443) 1000000))⟩,
    ⟨678, true, ((mkRat (96369) 1000000))⟩,
    ⟨357, false, ((mkRat (171613) 250000))⟩,
    ⟨345, false, ((mkRat (67811) 100000))⟩,
    ⟨45, true, ((mkRat (1043) 8000))⟩,
    ⟨46, true, ((mkRat (8301) 62500))⟩,
    ⟨367, false, ((mkRat (613583) 1000000))⟩,
    ⟨458, false, ((mkRat (602669) 1000000))⟩,
    ⟨68, false, ((mkRat (117957) 200000))⟩,
    ⟨45, true, ((mkRat (16297) 125000))⟩,
    ⟨468, true, ((mkRat (25861) 250000))⟩,
    ⟨49, true, ((mkRat (6859) 20000))⟩,
    ⟨489, true, ((mkRat (12521) 125000))⟩,
    ⟨368, true, ((mkRat (181321) 1000000))⟩,
    ⟨24, true, ((mkRat (20423) 62500))⟩,
    ⟨38, true, ((mkRat (298181) 1000000))⟩,
    ⟨46, false, ((mkRat (1109) 2500))⟩,
    ⟨348, true, ((mkRat (35771) 125000))⟩,
    ⟨458, true, ((mkRat (72361) 250000))⟩,
    ⟨35, true, ((mkRat (28283) 200000))⟩,
    ⟨45, false, ((mkRat (1109) 2500))⟩,
    ⟨345, false, ((mkRat (678107) 1000000))⟩,
    ⟨36, true, ((mkRat (331001) 1000000))⟩,
    ⟨46, true, ((mkRat (132817) 1000000))⟩,
    ⟨13, true, ((mkRat (333471) 1000000))⟩,
    ⟨36, false, ((mkRat (382767) 500000))⟩,
    ⟨67, false, ((mkRat (722769) 1000000))⟩]
theorem bittt_node_rpmpmmpmmStage0Records_eq : bittt_node_rpmpmmpmmStage0Records = bittt_node_rpmpmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmStage0Area0_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area1_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area2_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area3_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area4_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area5_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area6_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area7_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area8_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area9_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area10_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area11_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area12_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area13_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area14_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area15_checked :
    bittt_node_rpmpmmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records (180,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Area_checked :
    bittt_node_rpmpmmpmmStage0.area.check .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 3)] bittt_node_rpmpmmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmStage0Area0_checked, bittt_node_rpmpmmpmmStage0Area1_checked, bittt_node_rpmpmmpmmStage0Area2_checked, bittt_node_rpmpmmpmmStage0Area3_checked, bittt_node_rpmpmmpmmStage0Area4_checked, bittt_node_rpmpmmpmmStage0Area5_checked, bittt_node_rpmpmmpmmStage0Area6_checked, bittt_node_rpmpmmpmmStage0Area7_checked, bittt_node_rpmpmmpmmStage0Area8_checked, bittt_node_rpmpmmpmmStage0Area9_checked, bittt_node_rpmpmmpmmStage0Area10_checked, bittt_node_rpmpmmpmmStage0Area11_checked, bittt_node_rpmpmmpmmStage0Area12_checked, bittt_node_rpmpmmpmmStage0Area13_checked, bittt_node_rpmpmmpmmStage0Area14_checked, bittt_node_rpmpmmpmmStage0Area15_checked]

theorem bittt_node_rpmpmmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Factors_checked : bittt_node_rpmpmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmStage0Factors0_checked, bittt_node_rpmpmmpmmStage0Factors1_checked, bittt_node_rpmpmmpmmStage0Factors2_checked, bittt_node_rpmpmmpmmStage0Factors3_checked]

def bittt_node_rpmpmmpmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmStage0CutBox1 : Box := [((mkRat (333471) 1000000), 1), ((mkRat (20423) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0CutData1 = some bittt_node_rpmpmmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmStage0CutBox2 : Box := [((mkRat (352987) 1000000), 1), ((mkRat (20423) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (633223) 1000000)), ((mkRat (132989) 1000000), (mkRat (396409) 500000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox1 bittt_node_rpmpmmpmmStage0CutData2 = some bittt_node_rpmpmmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmStage0CutBox3 : Box := [((mkRat (352987) 1000000), 1), ((mkRat (20423) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (116171) 1000000), (mkRat (771701) 1000000)), ((mkRat (76259) 500000), (mkRat (633223) 1000000)), ((mkRat (90373) 500000), (mkRat (396409) 500000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (440803) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox2 bittt_node_rpmpmmpmmStage0CutData3 = some bittt_node_rpmpmmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmStage0CutBox4 : Box := [((mkRat (352987) 1000000), 1), ((mkRat (20423) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (116171) 1000000), (mkRat (153877) 200000)), ((mkRat (92439) 500000), (mkRat (633223) 1000000)), ((mkRat (90373) 500000), (mkRat (38349) 50000)), ((mkRat (34781) 100000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (27459) 62500), (mkRat (440803) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox3 bittt_node_rpmpmmpmmStage0CutData4 = some bittt_node_rpmpmmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmStage0CutBox5 : Box := [((mkRat (352987) 1000000), 1), ((mkRat (20423) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (147569) 1000000), (mkRat (641073) 1000000)), ((mkRat (92439) 500000), (mkRat (633223) 1000000)), ((mkRat (90373) 500000), (mkRat (726451) 1000000)), ((mkRat (439891) 1000000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (27459) 62500), (mkRat (440803) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox4 bittt_node_rpmpmmpmmStage0CutData5 = some bittt_node_rpmpmmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmStage0CutBox6 : Box := [((mkRat (352987) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (147569) 1000000), (mkRat (641073) 1000000)), ((mkRat (92439) 500000), (mkRat (633223) 1000000)), ((mkRat (90373) 500000), (mkRat (292727) 500000)), ((mkRat (439891) 1000000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (27459) 62500), (mkRat (881377) 1000000)), ((mkRat (313929) 1000000), (mkRat (852467) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox5 bittt_node_rpmpmmpmmStage0CutData6 = some bittt_node_rpmpmmpmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmStage0CutBox7 : Box := [((mkRat (352987) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (74783) 500000), (mkRat (641073) 1000000)), ((mkRat (12897) 62500), (mkRat (633223) 1000000)), ((mkRat (213319) 1000000), (mkRat (292727) 500000)), ((mkRat (462169) 1000000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (90937) 200000), (mkRat (881377) 1000000)), ((mkRat (313929) 1000000), (mkRat (852467) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox6 bittt_node_rpmpmmpmmStage0CutData7 = some bittt_node_rpmpmmpmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData8 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmStage0CutBox8 : Box := [((mkRat (352987) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (74783) 500000), (mkRat (641073) 1000000)), ((mkRat (12897) 62500), (mkRat (633223) 1000000)), ((mkRat (213319) 1000000), (mkRat (292727) 500000)), ((mkRat (462169) 1000000), (mkRat (907) 1000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (90937) 200000), (mkRat (881377) 1000000)), ((mkRat (313929) 1000000), (mkRat (852467) 1000000))]
theorem bittt_node_rpmpmmpmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox7 bittt_node_rpmpmmpmmStage0CutData8 = some bittt_node_rpmpmmpmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData9 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmStage0CutBox9 : Box := [((mkRat (355971) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (74783) 500000), (mkRat (641073) 1000000)), ((mkRat (12897) 62500), (mkRat (633073) 1000000)), ((mkRat (213319) 1000000), (mkRat (292727) 500000)), ((mkRat (462169) 1000000), (mkRat (221771) 250000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (90937) 200000), (mkRat (881377) 1000000)), ((mkRat (12641) 40000), (mkRat (212613) 250000))]
theorem bittt_node_rpmpmmpmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox8 bittt_node_rpmpmmpmmStage0CutData9 = some bittt_node_rpmpmmpmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData10 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmStage0CutBox10 : Box := [((mkRat (355971) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (154459) 1000000), (mkRat (641073) 1000000)), ((mkRat (211141) 1000000), (mkRat (633073) 1000000)), ((mkRat (54731) 250000), (mkRat (292727) 500000)), ((mkRat (462169) 1000000), (mkRat (221771) 250000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (229163) 500000), (mkRat (880501) 1000000)), ((mkRat (12641) 40000), (mkRat (212613) 250000))]
theorem bittt_node_rpmpmmpmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox9 bittt_node_rpmpmmpmmStage0CutData10 = some bittt_node_rpmpmmpmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage0CutData11 : List Cut := (bittt_node_rpmpmmpmmStage0.coordinate.updates.drop 50).take 3
def bittt_node_rpmpmmpmmStage0CutBox11 : Box := [((mkRat (355971) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (154459) 1000000), (mkRat (320513) 500000)), ((mkRat (211141) 1000000), (mkRat (633073) 1000000)), ((mkRat (54731) 250000), (mkRat (292727) 500000)), ((mkRat (116543) 250000), (mkRat (221771) 250000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (229163) 500000), (mkRat (880501) 1000000)), ((mkRat (12641) 40000), (mkRat (212613) 250000))]
theorem bittt_node_rpmpmmpmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0CutBox10 bittt_node_rpmpmmpmmStage0CutData11 = some bittt_node_rpmpmmpmmStage0CutBox11 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0.coordinate.updates = some bittt_node_rpmpmmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmStage0CutData1 ++ (bittt_node_rpmpmmpmmStage0CutData2 ++ (bittt_node_rpmpmmpmmStage0CutData3 ++ (bittt_node_rpmpmmpmmStage0CutData4 ++ (bittt_node_rpmpmmpmmStage0CutData5 ++ (bittt_node_rpmpmmpmmStage0CutData6 ++ (bittt_node_rpmpmmpmmStage0CutData7 ++ (bittt_node_rpmpmmpmmStage0CutData8 ++ (bittt_node_rpmpmmpmmStage0CutData9 ++ (bittt_node_rpmpmmpmmStage0CutData10 ++ (bittt_node_rpmpmmpmmStage0CutData11))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmStage0CutBox11 = bittt_node_rpmpmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0Input updates = some bittt_node_rpmpmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage0Cut10_checked (bittt_node_rpmpmmpmmStage0Cut11_checked))))))))))))

theorem bittt_node_rpmpmmpmmStage0Coordinate_checked :
    bittt_node_rpmpmmpmmStage0.coordinate.check .bittt bittt_node_rpmpmmpmmStage0Input bittt_node_rpmpmmpmmStage0Facts5 bittt_node_rpmpmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmStage0Factors_checked bittt_node_rpmpmmpmmStage0Cuts_checked

theorem bittt_node_rpmpmmpmmStage0_checked : bittt_node_rpmpmmpmmStage0.check .bittt bittt_node_rpmpmmpmmStage0Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmStage0Signs_checked bittt_node_rpmpmmpmmStage0Area_checked (bittt_node_rpmpmmpmmStage0Records_eq ▸ bittt_node_rpmpmmpmmStage0Coordinate_checked)

def bittt_node_rpmpmmpmmStage1Input : Box := [((mkRat (355971) 1000000), 1), ((mkRat (20423) 62500), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (154459) 1000000), (mkRat (320513) 500000)), ((mkRat (211141) 1000000), (mkRat (633073) 1000000)), ((mkRat (54731) 250000), (mkRat (292727) 500000)), ((mkRat (116543) 250000), (mkRat (221771) 250000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (229163) 500000), (mkRat (880501) 1000000)), ((mkRat (12641) 40000), (mkRat (212613) 250000))]

def bittt_node_rpmpmmpmmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmpmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmmStage1Facts1 : List SFact := bittt_node_rpmpmmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage1Facts0
theorem bittt_node_rpmpmmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts0 bittt_node_rpmpmmpmmStage1SignData1 = some bittt_node_rpmpmmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmmStage1Facts2 : List SFact := bittt_node_rpmpmmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage1Facts1
theorem bittt_node_rpmpmmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts1 bittt_node_rpmpmmpmmStage1SignData2 = some bittt_node_rpmpmmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmmStage1Facts3 : List SFact := bittt_node_rpmpmmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage1Facts2
theorem bittt_node_rpmpmmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts2 bittt_node_rpmpmmpmmStage1SignData3 = some bittt_node_rpmpmmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmmStage1Facts4 : List SFact := bittt_node_rpmpmmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage1Facts3
theorem bittt_node_rpmpmmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts3 bittt_node_rpmpmmpmmStage1SignData4 = some bittt_node_rpmpmmpmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmmStage1.signs.drop 32).take 7
def bittt_node_rpmpmmpmmStage1Facts5 : List SFact := bittt_node_rpmpmmpmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmStage1Facts4
theorem bittt_node_rpmpmmpmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts4 bittt_node_rpmpmmpmmStage1SignData5 = some bittt_node_rpmpmmpmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts0 bittt_node_rpmpmmpmmStage1.signs = some bittt_node_rpmpmmpmmStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpmmStage1SignData1 ++ (bittt_node_rpmpmmpmmStage1SignData2 ++ (bittt_node_rpmpmmpmmStage1SignData3 ++ (bittt_node_rpmpmmpmmStage1SignData4 ++ (bittt_node_rpmpmmpmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts0 steps = some bittt_node_rpmpmmpmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmStage1Signs4_checked (bittt_node_rpmpmmpmmStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Seeds_checked : bittt_node_rpmpmmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmStage1Seeds0_checked, bittt_node_rpmpmmpmmStage1Seeds1_checked, bittt_node_rpmpmmpmmStage1Seeds2_checked, bittt_node_rpmpmmpmmStage1Seeds3_checked, bittt_node_rpmpmmpmmStage1Seeds4_checked, bittt_node_rpmpmmpmmStage1Seeds5_checked]

def bittt_node_rpmpmmpmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (198293725603) 226750000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (101037122517) 1000000000000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, ((mkRat (977421) 1000000))⟩,
    ⟨34, false, ((mkRat (247787809) 250000000))⟩,
    ⟨37, false, ((mkRat (20159156013) 25000000000))⟩,
    ⟨47, false, ((mkRat (956540077) 1000000000))⟩,
    ⟨48, false, ((mkRat (412758111) 500000000))⟩,
    ⟨345, false, ((mkRat (685269229961) 1000000000000))⟩,
    ⟨347, false, ((mkRat (713769999) 1000000000))⟩,
    ⟨348, false, ((mkRat (5576376663) 7812500000))⟩,
    ⟨357, false, ((mkRat (665404408737) 1000000000000))⟩,
    ⟨36, false, ((mkRat (25161) 31250))⟩,
    ⟨68, false, ((mkRat (639517) 1000000))⟩,
    ⟨489, false, ((mkRat (527777) 1000000))⟩,
    ⟨45, true, ((mkRat (13969) 125000))⟩,
    ⟨35, true, ((mkRat (136287) 1000000))⟩,
    ⟨36, true, ((mkRat (326987) 1000000))⟩,
    ⟨45, true, ((mkRat (114447) 1000000))⟩,
    ⟨234, true, ((mkRat (33259) 250000))⟩,
    ⟨46, true, ((mkRat (134213) 1000000))⟩,
    ⟨468, true, ((mkRat (102897) 1000000))⟩,
    ⟨348, true, ((mkRat (287447) 1000000))⟩,
    ⟨489, true, ((mkRat (33737) 250000))⟩,
    ⟨78, true, ((mkRat (138677) 1000000))⟩,
    ⟨36, false, ((mkRat (763939) 1000000))⟩,
    ⟨37, true, ((mkRat (196963) 1000000))⟩,
    ⟨38, true, ((mkRat (168217) 500000))⟩,
    ⟨348, true, ((mkRat (80237) 250000))⟩,
    ⟨458, true, ((mkRat (288897) 1000000))⟩,
    ⟨468, true, ((mkRat (54289) 500000))⟩,
    ⟨45, true, ((mkRat (130403) 1000000))⟩,
    ⟨35, true, ((mkRat (151663) 1000000))⟩,
    ⟨235, true, ((mkRat (9751) 100000))⟩,
    ⟨345, false, ((mkRat (336113) 500000))⟩,
    ⟨46, false, ((mkRat (437939) 1000000))⟩,
    ⟨68, false, ((mkRat (291363) 500000))⟩,
    ⟨45, true, ((mkRat (66089) 500000))⟩,
    ⟨46, true, ((mkRat (13927) 100000))⟩,
    ⟨39, true, ((mkRat (9861) 62500))⟩,
    ⟨49, false, ((mkRat (840431) 1000000))⟩,
    ⟨36, false, ((mkRat (379441) 500000))⟩,
    ⟨38, true, ((mkRat (10743) 31250))⟩,
    ⟨45, true, ((mkRat (67501) 500000))⟩,
    ⟨35, true, ((mkRat (77369) 500000))⟩,
    ⟨36, true, ((mkRat (353553) 1000000))⟩,
    ⟨59, true, ((mkRat (5837) 62500))⟩,
    ⟨134, true, ((mkRat (5387) 40000))⟩,
    ⟨46, true, ((mkRat (139661) 1000000))⟩,
    ⟨468, true, ((mkRat (55171) 500000))⟩,
    ⟨356, true, ((mkRat (94829) 1000000))⟩,
    ⟨36, false, ((mkRat (758491) 1000000))⟩,
    ⟨38, true, ((mkRat (73987) 200000))⟩,
    ⟨46, false, ((mkRat (17447) 40000))⟩,
    ⟨69, true, ((mkRat (8731) 31250))⟩,
    ⟨458, true, ((mkRat (148171) 500000))⟩,
    ⟨45, true, ((mkRat (33929) 250000))⟩,
    ⟨35, true, ((mkRat (19917) 125000))⟩,
    ⟨345, false, ((mkRat (663781) 1000000))⟩,
    ⟨678, true, ((mkRat (49027) 500000))⟩,
    ⟨46, true, ((mkRat (70769) 500000))⟩,
    ⟨367, false, ((mkRat (60699) 100000))⟩,
    ⟨36, false, ((mkRat (378307) 500000))⟩,
    ⟨45, true, ((mkRat (137297) 1000000))⟩,
    ⟨35, true, ((mkRat (32009) 200000))⟩,
    ⟨36, true, ((mkRat (358983) 1000000))⟩,
    ⟨46, true, ((mkRat (141759) 1000000))⟩,
    ⟨468, true, ((mkRat (111021) 1000000))⟩,
    ⟨356, true, ((mkRat (9637) 100000))⟩,
    ⟨36, false, ((mkRat (756393) 1000000))⟩,
    ⟨46, false, ((mkRat (54437) 125000))⟩,
    ⟨458, true, ((mkRat (297021) 1000000))⟩,
    ⟨45, true, ((mkRat (34379) 250000))⟩,
    ⟨357, false, ((mkRat (166259) 250000))⟩,
    ⟨35, true, ((mkRat (160143) 1000000))⟩,
    ⟨345, false, ((mkRat (16523) 25000))⟩,
    ⟨46, true, ((mkRat (35601) 250000))⟩,
    ⟨367, false, ((mkRat (151619) 250000))⟩,
    ⟨36, false, ((mkRat (188937) 250000))⟩,
    ⟨45, true, ((mkRat (137789) 1000000))⟩,
    ⟨35, true, ((mkRat (32053) 200000))⟩,
    ⟨36, true, ((mkRat (359371) 1000000))⟩,
    ⟨46, true, ((mkRat (71221) 500000))⟩,
    ⟨468, true, ((mkRat (55621) 500000))⟩,
    ⟨356, true, ((mkRat (96603) 1000000))⟩,
    ⟨36, false, ((mkRat (75571) 100000))⟩,
    ⟨46, false, ((mkRat (17411) 40000))⟩,
    ⟨458, true, ((mkRat (148621) 500000))⟩,
    ⟨45, true, ((mkRat (137827) 1000000))⟩,
    ⟨357, false, ((mkRat (332371) 500000))⟩,
    ⟨35, true, ((mkRat (80141) 500000))⟩,
    ⟨345, false, ((mkRat (330213) 500000))⟩,
    ⟨46, true, ((mkRat (71277) 500000))⟩,
    ⟨367, false, ((mkRat (121271) 200000))⟩,
    ⟨36, false, ((mkRat (377799) 500000))⟩,
    ⟨45, true, ((mkRat (68937) 500000))⟩,
    ⟨35, true, ((mkRat (160303) 1000000))⟩,
    ⟨36, true, ((mkRat (179719) 500000))⟩,
    ⟨46, true, ((mkRat (142561) 1000000))⟩,
    ⟨468, true, ((mkRat (111281) 1000000))⟩,
    ⟨356, true, ((mkRat (96667) 1000000))⟩,
    ⟨36, false, ((mkRat (755591) 1000000))⟩,
    ⟨46, false, ((mkRat (108809) 250000))⟩,
    ⟨458, true, ((mkRat (297281) 1000000))⟩,
    ⟨45, true, ((mkRat (137881) 1000000))⟩,
    ⟨145, true, ((mkRat (98129) 1000000))⟩,
    ⟨357, false, ((mkRat (166171) 250000))⟩,
    ⟨35, true, ((mkRat (80153) 500000))⟩,
    ⟨345, false, ((mkRat (33017) 50000))⟩,
    ⟨46, true, ((mkRat (7129) 50000))⟩,
    ⟨367, false, ((mkRat (606333) 1000000))⟩,
    ⟨36, false, ((mkRat (188893) 250000))⟩,
    ⟨45, true, ((mkRat (137889) 1000000))⟩,
    ⟨35, true, ((mkRat (16031) 100000))⟩,
    ⟨36, true, ((mkRat (7189) 20000))⟩,
    ⟨46, true, ((mkRat (142581) 1000000))⟩,
    ⟨468, true, ((mkRat (111287) 1000000))⟩,
    ⟨356, true, ((mkRat (48339) 500000))⟩,
    ⟨245, true, ((mkRat (105363) 1000000))⟩,
    ⟨135, true, ((mkRat (106739) 1000000))⟩,
    ⟨158, true, ((mkRat (70739) 500000))⟩,
    ⟨18, true, ((mkRat (163739) 500000))⟩,
    ⟨36, false, ((mkRat (755571) 1000000))⟩,
    ⟨46, false, ((mkRat (43523) 100000))⟩,
    ⟨458, true, ((mkRat (297287) 1000000))⟩,
    ⟨45, true, ((mkRat (13789) 100000))⟩,
    ⟨357, false, ((mkRat (664673) 1000000))⟩,
    ⟨345, false, ((mkRat (26413) 40000))⟩,
    ⟨46, true, ((mkRat (28517) 200000))⟩,
    ⟨367, false, ((mkRat (606329) 1000000))⟩,
    ⟨36, false, ((mkRat (755567) 1000000))⟩,
    ⟨45, true, ((mkRat (34473) 250000))⟩,
    ⟨35, true, ((mkRat (160311) 1000000))⟩,
    ⟨36, true, ((mkRat (89863) 250000))⟩,
    ⟨468, true, ((mkRat (111289) 1000000))⟩,
    ⟨356, true, ((mkRat (96679) 1000000))⟩,
    ⟨13, true, ((mkRat (7201) 20000))⟩,
    ⟨24, true, ((mkRat (67251) 200000))⟩,
    ⟨458, true, ((mkRat (297289) 1000000))⟩,
    ⟨357, false, ((mkRat (20771) 31250))⟩,
    ⟨45, false, ((mkRat (108807) 250000))⟩,
    ⟨345, false, ((mkRat (330161) 500000))⟩,
    ⟨46, true, ((mkRat (71293) 500000))⟩,
    ⟨367, false, ((mkRat (75791) 125000))⟩,
    ⟨36, false, ((mkRat (377783) 500000))⟩,
    ⟨67, false, ((mkRat (350423) 500000))⟩]
theorem bittt_node_rpmpmmpmmStage1Records_eq : bittt_node_rpmpmmpmmStage1Records = bittt_node_rpmpmmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmStage1Area0_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area1_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area2_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area3_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area4_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area5_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area6_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area7_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area8_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area9_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area10_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area11_checked :
    bittt_node_rpmpmmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records (132,2) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Area_checked :
    bittt_node_rpmpmmpmmStage1.area.check .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 2)] bittt_node_rpmpmmpmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmStage1Area0_checked, bittt_node_rpmpmmpmmStage1Area1_checked, bittt_node_rpmpmmpmmStage1Area2_checked, bittt_node_rpmpmmpmmStage1Area3_checked, bittt_node_rpmpmmpmmStage1Area4_checked, bittt_node_rpmpmmpmmStage1Area5_checked, bittt_node_rpmpmmpmmStage1Area6_checked, bittt_node_rpmpmmpmmStage1Area7_checked, bittt_node_rpmpmmpmmStage1Area8_checked, bittt_node_rpmpmmpmmStage1Area9_checked, bittt_node_rpmpmmpmmStage1Area10_checked, bittt_node_rpmpmmpmmStage1Area11_checked]

theorem bittt_node_rpmpmmpmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmStage1.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Factors_checked : bittt_node_rpmpmmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmStage1Factors0_checked, bittt_node_rpmpmmpmmStage1Factors1_checked, bittt_node_rpmpmmpmmStage1Factors2_checked]

def bittt_node_rpmpmmpmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmStage1CutBox1 : Box := [((mkRat (2321) 6250), 1), ((mkRat (67251) 200000), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (154459) 1000000), (mkRat (320513) 500000)), ((mkRat (211141) 1000000), (mkRat (633073) 1000000)), ((mkRat (54731) 250000), (mkRat (292727) 500000)), ((mkRat (116543) 250000), (mkRat (221771) 250000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (229163) 500000), (mkRat (880501) 1000000)), ((mkRat (12641) 40000), (mkRat (212613) 250000))]
theorem bittt_node_rpmpmmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1CutData1 = some bittt_node_rpmpmmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmStage1CutBox2 : Box := [((mkRat (2321) 6250), 1), ((mkRat (67251) 200000), (mkRat (122157) 125000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (154459) 1000000), (mkRat (320513) 500000)), ((mkRat (211141) 1000000), (mkRat (77891) 125000)), ((mkRat (54731) 250000), (mkRat (292727) 500000)), ((mkRat (116543) 250000), (mkRat (868293) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467617) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (229163) 500000), (mkRat (880501) 1000000)), ((mkRat (12641) 40000), (mkRat (212613) 250000))]
theorem bittt_node_rpmpmmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox1 bittt_node_rpmpmmpmmStage1CutData2 = some bittt_node_rpmpmmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmStage1CutBox3 : Box := [((mkRat (2321) 6250), 1), ((mkRat (67251) 200000), (mkRat (122157) 125000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (160341) 1000000), (mkRat (320513) 500000)), ((mkRat (211141) 1000000), (mkRat (77891) 125000)), ((mkRat (111067) 500000), (mkRat (292727) 500000)), ((mkRat (116543) 250000), (mkRat (868293) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467617) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (229163) 500000), (mkRat (440053) 500000)), ((mkRat (316899) 1000000), (mkRat (828927) 1000000))]
theorem bittt_node_rpmpmmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox2 bittt_node_rpmpmmpmmStage1CutData3 = some bittt_node_rpmpmmpmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmStage1CutBox4 : Box := [((mkRat (2321) 6250), 1), ((mkRat (67251) 200000), (mkRat (122157) 125000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (160341) 1000000), (mkRat (125703) 200000)), ((mkRat (107783) 500000), (mkRat (77891) 125000)), ((mkRat (111067) 500000), (mkRat (575111) 1000000)), ((mkRat (117231) 250000), (mkRat (868293) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467617) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (723471) 1000000), (mkRat (440053) 500000)), ((mkRat (316899) 1000000), (mkRat (828927) 1000000))]
theorem bittt_node_rpmpmmpmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox3 bittt_node_rpmpmmpmmStage1CutData4 = some bittt_node_rpmpmmpmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData5 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmStage1CutBox5 : Box := [((mkRat (74383) 200000), 1), ((mkRat (67251) 200000), (mkRat (976229) 1000000)), ((mkRat (23791) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (160341) 1000000), (mkRat (125703) 200000)), ((mkRat (107783) 500000), (mkRat (77891) 125000)), ((mkRat (111067) 500000), (mkRat (575111) 1000000)), ((mkRat (117231) 250000), (mkRat (868293) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467633) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (881821) 1000000)), ((mkRat (302773) 500000), 1), ((mkRat (723471) 1000000), (mkRat (440053) 500000)), ((mkRat (316899) 1000000), (mkRat (828927) 1000000))]
theorem bittt_node_rpmpmmpmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox4 bittt_node_rpmpmmpmmStage1CutData5 = some bittt_node_rpmpmmpmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData6 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmStage1CutBox6 : Box := [((mkRat (74383) 200000), 1), ((mkRat (67251) 200000), (mkRat (976229) 1000000)), ((mkRat (23791) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (160341) 1000000), (mkRat (125703) 200000)), ((mkRat (107783) 500000), (mkRat (77891) 125000)), ((mkRat (111067) 500000), (mkRat (575111) 1000000)), ((mkRat (117231) 250000), (mkRat (34643) 40000)), ((mkRat (432769) 500000), 1), ((mkRat (467633) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (881821) 1000000)), ((mkRat (302773) 500000), 1), ((mkRat (723471) 1000000), (mkRat (13749) 15625)), ((mkRat (317307) 1000000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox5 bittt_node_rpmpmmpmmStage1CutData6 = some bittt_node_rpmpmmpmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData7 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmStage1CutBox7 : Box := [((mkRat (74383) 200000), 1), ((mkRat (67251) 200000), (mkRat (976229) 1000000)), ((mkRat (23791) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (16267) 100000), (mkRat (125703) 200000)), ((mkRat (13573) 62500), (mkRat (77891) 125000)), ((mkRat (223451) 1000000), (mkRat (575111) 1000000)), ((mkRat (234917) 500000), (mkRat (34643) 40000)), ((mkRat (432769) 500000), 1), ((mkRat (467633) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (881821) 1000000)), ((mkRat (302773) 500000), 1), ((mkRat (723509) 1000000), (mkRat (13749) 15625)), ((mkRat (317307) 1000000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox6 bittt_node_rpmpmmpmmStage1CutData7 = some bittt_node_rpmpmmpmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData8 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmStage1CutBox8 : Box := [((mkRat (74383) 200000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (16267) 100000), (mkRat (125703) 200000)), ((mkRat (13573) 62500), (mkRat (77891) 125000)), ((mkRat (223451) 1000000), (mkRat (575111) 1000000)), ((mkRat (234917) 500000), (mkRat (34643) 40000)), ((mkRat (432769) 500000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (881821) 1000000)), ((mkRat (605563) 1000000), 1), ((mkRat (723509) 1000000), (mkRat (13749) 15625)), ((mkRat (317307) 1000000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox7 bittt_node_rpmpmmpmmStage1CutData8 = some bittt_node_rpmpmmpmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData9 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmStage1CutBox9 : Box := [((mkRat (193427) 500000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (16267) 100000), (mkRat (313183) 500000)), ((mkRat (13573) 62500), (mkRat (155779) 250000)), ((mkRat (223451) 1000000), (mkRat (575111) 1000000)), ((mkRat (234917) 500000), (mkRat (216287) 250000)), ((mkRat (432769) 500000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (605563) 1000000), 1), ((mkRat (723509) 1000000), (mkRat (13749) 15625)), ((mkRat (317307) 1000000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox8 bittt_node_rpmpmmpmmStage1CutData9 = some bittt_node_rpmpmmpmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData10 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmStage1CutBox10 : Box := [((mkRat (193427) 500000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (13573) 62500), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (234917) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (605563) 1000000), 1), ((mkRat (723509) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox9 bittt_node_rpmpmmpmmStage1CutData10 = some bittt_node_rpmpmmpmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmStage1CutData11 : List Cut := (bittt_node_rpmpmmpmmStage1.coordinate.updates.drop 50).take 4
def bittt_node_rpmpmmpmmStage1CutBox11 : Box := [((mkRat (193427) 500000), 1), ((mkRat (67251) 200000), (mkRat (918927) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (81793) 500000), (mkRat (313183) 500000)), ((mkRat (54451) 250000), (mkRat (155779) 250000)), ((mkRat (111979) 500000), (mkRat (575111) 1000000)), ((mkRat (235097) 500000), (mkRat (216287) 250000)), ((mkRat (21641) 25000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (723533) 1000000), (mkRat (219957) 250000)), ((mkRat (79391) 250000), (mkRat (407757) 500000))]
theorem bittt_node_rpmpmmpmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1CutBox10 bittt_node_rpmpmmpmmStage1CutData11 = some bittt_node_rpmpmmpmmStage1CutBox11 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1.coordinate.updates = some bittt_node_rpmpmmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmStage1CutData1 ++ (bittt_node_rpmpmmpmmStage1CutData2 ++ (bittt_node_rpmpmmpmmStage1CutData3 ++ (bittt_node_rpmpmmpmmStage1CutData4 ++ (bittt_node_rpmpmmpmmStage1CutData5 ++ (bittt_node_rpmpmmpmmStage1CutData6 ++ (bittt_node_rpmpmmpmmStage1CutData7 ++ (bittt_node_rpmpmmpmmStage1CutData8 ++ (bittt_node_rpmpmmpmmStage1CutData9 ++ (bittt_node_rpmpmmpmmStage1CutData10 ++ (bittt_node_rpmpmmpmmStage1CutData11))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmStage1CutBox11 = bittt_node_rpmpmmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1Input updates = some bittt_node_rpmpmmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmStage1Cut10_checked (bittt_node_rpmpmmpmmStage1Cut11_checked))))))))))))

theorem bittt_node_rpmpmmpmmStage1Coordinate_checked :
    bittt_node_rpmpmmpmmStage1.coordinate.check .bittt bittt_node_rpmpmmpmmStage1Input bittt_node_rpmpmmpmmStage1Facts5 bittt_node_rpmpmmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmStage1Factors_checked bittt_node_rpmpmmpmmStage1Cuts_checked

theorem bittt_node_rpmpmmpmmStage1_checked : bittt_node_rpmpmmpmmStage1.check .bittt bittt_node_rpmpmmpmmStage1Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmStage1Signs_checked bittt_node_rpmpmmpmmStage1Area_checked (bittt_node_rpmpmmpmmStage1Records_eq ▸ bittt_node_rpmpmmpmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
