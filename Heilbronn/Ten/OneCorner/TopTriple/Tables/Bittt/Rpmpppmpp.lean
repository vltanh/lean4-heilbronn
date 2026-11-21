module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpppmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpppmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (-28595917557) 226750000000)),
    .box (0, 4, 5) false ((mkRat (6413152847) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-20410765609) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 5, 7) true ((mkRat (114231157) 1250000000)),
    .box (1, 5, 8) true ((mkRat (42769540927) 500000000000)),
    .box (4, 5, 7) true ((mkRat (3945174672519) 181400000000000)),
    .support ⟨(0, 1, 5), [], 3, ((1, 3, 5), false)⟩ 2 3 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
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
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (79764347) 125000000)),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((5, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (21189) 50000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (21189) 50000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (118206629) 125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (8042061461) 11337500000))),
    (.cap (2, 3, 7) true .box, ((mkRat (2458094381) 5000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (542513053) 625000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (3464047247) 4535000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (1947120551) 3125000000)))], #[⟨.relation (.fan (0, 2, 3) 5), [47, 5, 9], ⟨areaIndex (2, 3, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 5), [47, 19, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [51, 41, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 1, 9, 0, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (162413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 9, 5, 8, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (72903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 28, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [28, 9, 31, 8, 55], ⟨areaIndex (0, 3, 7), true, ((mkRat (170037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 18, 8, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (33821) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 11, 41, 8, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (7257) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 7⟩), [24, 9, 31, 5, 60], ⟨areaIndex (0, 5, 7), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [25, 9, 32, 5, 60], ⟨areaIndex (0, 5, 9), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [67, 5, 8, 15, 2, 19, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (99169) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [13, 29, 45, 8, 14, 28, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (19653) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [8, 42, 64, 33, 9, 37, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (42877) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [3, 40, 65, 72, 4, 36, 48], ⟨areaIndex (2, 7, 9), true, ((mkRat (95837) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 4 7), [4, 45, 21, 14, 7, 41, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (12069) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 28, 14, 66, 41, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (143301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 63], ⟨areaIndex (0, 1, 2), true, ((mkRat (348413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [71, 5, 64], ⟨areaIndex (0, 2, 4), true, ((mkRat (483781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [24, 5, 69], ⟨areaIndex (0, 2, 7), true, ((mkRat (172927) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 10, 73], ⟨areaIndex (0, 3, 7), true, ((mkRat (89377) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 68, 72], ⟨areaIndex (0, 4, 7), true, ((mkRat (98841) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [22, 74, 40], ⟨areaIndex (2, 4, 7), true, ((mkRat (281837) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5, 6] false), [47], ⟨areaIndex (0, 3, 9), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.relation (.contact 0), [78], ⟨areaIndex (0, 1, 3), true, ((mkRat (483781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 19, 9, 5, 77, 84], ⟨areaIndex (0, 1, 5), true, ((mkRat (192321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 19, 9, 5, 78, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (152739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 4, true⟩, [47, 19, 9, 5, 48, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (348537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 3, 7, true⟩, [47, 19, 9, 5, 49, 53], ⟨areaIndex (3, 5, 7), false, ((mkRat (557861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 9, true⟩, [47, 19, 9, 5, 68, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (105049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 75, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (21089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [51, 41, 14, 68, 79, 82, 26], ⟨areaIndex (2, 7, 9), true, ((mkRat (142727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 41, 14, 68, 80, 28, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (3593) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 41, 14, 68, 73, 37, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (122779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [54, 40, 91, 22, 3, 48, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (167507) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 40, 92, 29, 8, 81], ⟨areaIndex (0, 4, 9), true, ((mkRat (80129) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 40, 92, 29, 19, 71, 24], ⟨areaIndex (2, 5, 9), true, ((mkRat (47119) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 9, true⟩, [88, 42, 33, 30, 83, 70, 72], ⟨areaIndex (0, 6, 9), true, ((mkRat (37679) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 90, 41, 89, 28, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (18071) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 85], ⟨areaIndex (0, 1, 2), true, ((mkRat (378321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [71, 5, 86], ⟨areaIndex (0, 2, 4), true, ((mkRat (497647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [96, 5, 70], ⟨areaIndex (0, 2, 9), true, ((mkRat (86773) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 10, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (74879) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [40, 95, 72], ⟨areaIndex (0, 4, 7), true, ((mkRat (205241) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 98, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (41321) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (308779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 84, 9, 99, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (3113) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [100, 9, 5, 8, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (154341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [101, 9, 5, 102, 47], ⟨areaIndex (0, 5, 9), true, ((mkRat (10421) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 104, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (103001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [104, 9, 31, 8, 87], ⟨areaIndex (0, 3, 7), true, ((mkRat (37953) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 103, 40, 8, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (162223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [35, 103, 39, 110, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (51323) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [104, 5, 103, 19, 110, 71, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (26871) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [112, 29, 45, 8, 14, 104, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (165177) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [8, 42, 107, 33, 9, 105, 87], ⟨areaIndex (0, 6, 7), true, ((mkRat (194187) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 41, 109, 14, 100, 76, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (58717) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 104, 14, 110, 41, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (38063) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 106], ⟨areaIndex (0, 1, 2), true, ((mkRat (24077) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [71, 5, 107], ⟨areaIndex (0, 2, 4), true, ((mkRat (500851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [96, 5, 108], ⟨areaIndex (0, 2, 9), true, ((mkRat (176987) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 10, 115], ⟨areaIndex (0, 3, 7), true, ((mkRat (380187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 111, 114], ⟨areaIndex (0, 4, 7), true, ((mkRat (1051) 2500))⟩⟩,
    ⟨.relation (.contact 0), [119], ⟨areaIndex (0, 1, 3), true, ((mkRat (500851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 19, 9, 5, 118, 123], ⟨areaIndex (0, 1, 5), true, ((mkRat (102387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 19, 9, 5, 119, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (309423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 9, true⟩, [47, 19, 9, 5, 120, 102], ⟨areaIndex (0, 5, 9), true, ((mkRat (84163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 9, true⟩, [47, 19, 9, 5, 111, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (108997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 116, 117], ⟨areaIndex (5, 8, 9), true, ((mkRat (112339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [94, 34, 97, 10, 112, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (94071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 41, 14, 111, 121, 104, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (152079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 41, 14, 111, 115, 105, 129], ⟨areaIndex (6, 7, 9), true, ((mkRat (25903) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 40, 130, 29, 8, 122], ⟨areaIndex (0, 4, 9), true, ((mkRat (163511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 9, true⟩, [88, 42, 33, 30, 102, 126, 114], ⟨areaIndex (0, 6, 9), true, ((mkRat (10029) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 128, 41, 127, 104, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (154453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [59, 131, 40, 38, 71, 23, 113], ⟨areaIndex (2, 5, 9), true, ((mkRat (24111) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 124], ⟨areaIndex (0, 1, 2), true, ((mkRat (195387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [71, 5, 125], ⟨areaIndex (0, 2, 4), true, ((mkRat (62699) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [135, 5, 126], ⟨areaIndex (0, 2, 9), true, ((mkRat (35777) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 10, 133], ⟨areaIndex (0, 3, 9), true, ((mkRat (19329) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [40, 132, 114], ⟨areaIndex (0, 4, 7), true, ((mkRat (52711) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 134, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (340453) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (63103) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 123, 9, 136, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (41211) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [137, 9, 5, 8, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (154797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [138, 9, 5, 139, 47], ⟨areaIndex (0, 5, 9), true, ((mkRat (8601) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 141, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (10467) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [141, 9, 31, 8, 87], ⟨areaIndex (0, 3, 7), true, ((mkRat (380849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 140, 40, 8, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (163679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [35, 140, 39, 147, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (104273) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [141, 5, 140, 19, 147, 71, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (21919) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [149, 29, 45, 8, 14, 141, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (166673) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [8, 42, 144, 33, 9, 142, 87], ⟨areaIndex (0, 6, 7), true, ((mkRat (24401) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 41, 146, 14, 137, 117, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (61423) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 141, 14, 147, 41, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (76677) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 143], ⟨areaIndex (0, 1, 2), true, ((mkRat (78411) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [71, 5, 144], ⟨areaIndex (0, 2, 4), true, ((mkRat (501763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [135, 5, 145], ⟨areaIndex (0, 2, 9), true, ((mkRat (45183) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 10, 152], ⟨areaIndex (0, 3, 7), true, ((mkRat (47651) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 148, 151], ⟨areaIndex (0, 4, 7), true, ((mkRat (52919) 125000))⟩⟩,
    ⟨.relation (.contact 0), [156], ⟨areaIndex (0, 1, 3), true, ((mkRat (501763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 19, 9, 5, 155, 160], ⟨areaIndex (0, 1, 5), true, ((mkRat (103281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 19, 9, 5, 156, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (154817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 9, true⟩, [47, 19, 9, 5, 157, 139], ⟨areaIndex (0, 5, 9), true, ((mkRat (172873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 9, true⟩, [47, 19, 9, 5, 148, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (109333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 153, 154], ⟨areaIndex (5, 8, 9), true, ((mkRat (22769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [94, 34, 133, 10, 149, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (94251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 41, 14, 148, 152, 142, 166], ⟨areaIndex (6, 7, 9), true, ((mkRat (4079) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 40, 134, 29, 8, 159], ⟨areaIndex (0, 4, 9), true, ((mkRat (32779) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 9, true⟩, [88, 42, 33, 30, 139, 163, 151], ⟨areaIndex (0, 6, 9), true, ((mkRat (102183) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 165, 41, 164, 141, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (6261) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [59, 167, 40, 38, 71, 23, 150], ⟨areaIndex (2, 5, 9), true, ((mkRat (96769) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 161], ⟨areaIndex (0, 1, 2), true, ((mkRat (196281) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [71, 5, 162], ⟨areaIndex (0, 2, 4), true, ((mkRat (501803) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [171, 5, 163], ⟨areaIndex (0, 2, 9), true, ((mkRat (181321) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 10, 169], ⟨areaIndex (0, 3, 9), true, ((mkRat (195183) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [40, 168, 151], ⟨areaIndex (0, 4, 7), true, ((mkRat (26473) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 170, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (13701) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 167], ⟨areaIndex (4, 6, 7), true, ((mkRat (19783) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 160, 9, 172, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (206679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [173, 9, 5, 8, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (309643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [174, 9, 5, 175, 47], ⟨areaIndex (0, 5, 9), true, ((mkRat (174021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 177, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (5251) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 176, 40, 8, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (163923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [35, 176, 39, 158, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (26141) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [177, 5, 176, 19, 158, 71, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (55001) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [184, 29, 45, 8, 14, 177, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (8349) 50000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [8, 42, 180, 33, 9, 178, 87], ⟨areaIndex (0, 6, 7), true, ((mkRat (195349) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 41, 182, 14, 173, 154, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (61751) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 177, 14, 158, 41, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (153593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 179], ⟨areaIndex (0, 1, 2), true, ((mkRat (392679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [71, 5, 180], ⟨areaIndex (0, 2, 4), true, ((mkRat (125453) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [171, 5, 181], ⟨areaIndex (0, 2, 9), true, ((mkRat (36379) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 10, 187], ⟨areaIndex (0, 3, 7), true, ((mkRat (381349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 183, 186], ⟨areaIndex (0, 4, 7), true, ((mkRat (423903) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [191], ⟨areaIndex (0, 1, 3), true, ((mkRat (125453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 19, 9, 5, 190, 195], ⟨areaIndex (0, 1, 5), true, ((mkRat (206717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 4, true⟩, [47, 19, 9, 5, 191, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (61929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 9, true⟩, [47, 19, 9, 5, 192, 175], ⟨areaIndex (0, 5, 9), true, ((mkRat (87143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 9, true⟩, [47, 19, 9, 5, 183, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (10939) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 188, 189], ⟨areaIndex (5, 8, 9), true, ((mkRat (28513) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [94, 34, 169, 10, 184, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (23571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 41, 14, 183, 187, 178, 201], ⟨areaIndex (6, 7, 9), true, ((mkRat (130683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 40, 170, 29, 8, 194], ⟨areaIndex (0, 4, 9), true, ((mkRat (81983) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 9, true⟩, [88, 42, 33, 30, 175, 198, 186], ⟨areaIndex (0, 6, 9), true, ((mkRat (102719) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 200, 41, 199, 177, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (156927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [59, 202, 40, 38, 71, 23, 185], ⟨areaIndex (2, 5, 9), true, ((mkRat (96831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [15, 5, 196], ⟨areaIndex (0, 1, 2), true, ((mkRat (392717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [71, 5, 197], ⟨areaIndex (0, 2, 4), true, ((mkRat (250907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [206, 5, 198], ⟨areaIndex (0, 2, 9), true, ((mkRat (364117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 10, 204], ⟨areaIndex (0, 3, 9), true, ((mkRat (195719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [40, 203, 186], ⟨areaIndex (0, 4, 7), true, ((mkRat (211973) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 205, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (342927) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 202], ⟨areaIndex (4, 6, 7), true, ((mkRat (316683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 5⟩), [5, 195, 9, 207, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (103363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [209, 9, 5, 210, 47], ⟨areaIndex (0, 5, 9), true, ((mkRat (174609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 212, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (3284) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 211, 40, 8, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (40993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [35, 211, 39, 193, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (13079) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [212, 5, 211, 19, 193, 71, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (110089) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [218, 29, 45, 8, 14, 212, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (167041) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [8, 42, 197, 33, 9, 213, 87], ⟨areaIndex (0, 6, 7), true, ((mkRat (19537) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 41, 216, 14, 208, 189, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (123637) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 212, 14, 193, 41, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (153647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [15, 5, 214], ⟨areaIndex (0, 1, 2), true, ((mkRat (196363) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [206, 5, 215], ⟨areaIndex (0, 2, 9), true, ((mkRat (9111) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 10, 221], ⟨areaIndex (0, 3, 7), true, ((mkRat (38137) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 217, 220], ⟨areaIndex (0, 4, 7), true, ((mkRat (424013) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [208], ⟨areaIndex (0, 1, 3), true, ((mkRat (250907) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 1, true⟩, [47, 19, 9, 5, 224, 228], ⟨areaIndex (0, 1, 5), true, ((mkRat (206729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 9, true⟩, [47, 19, 9, 5, 225, 210], ⟨areaIndex (0, 5, 9), true, ((mkRat (43671) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 9, true⟩, [47, 19, 9, 5, 217, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (109401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 222, 223], ⟨areaIndex (5, 8, 9), true, ((mkRat (22819) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [94, 34, 204, 10, 218, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (94291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 41, 14, 217, 221, 213, 233], ⟨areaIndex (6, 7, 9), true, ((mkRat (32677) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 40, 205, 29, 8, 227], ⟨areaIndex (0, 4, 9), true, ((mkRat (163981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 9, true⟩, [88, 42, 33, 30, 210, 230, 220], ⟨areaIndex (0, 6, 9), true, ((mkRat (205723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 232, 41, 231, 212, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (78503) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [59, 234, 40, 38, 71, 23, 219], ⟨areaIndex (2, 5, 9), true, ((mkRat (24211) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [238, 5, 230], ⟨areaIndex (0, 2, 9), true, ((mkRat (22783) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 10, 236], ⟨areaIndex (0, 3, 9), true, ((mkRat (391723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [40, 235, 220], ⟨areaIndex (0, 4, 7), true, ((mkRat (212011) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 237, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (171503) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 234], ⟨areaIndex (4, 6, 7), true, ((mkRat (79177) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 9⟩), [239, 9, 5, 240, 47], ⟨areaIndex (0, 5, 9), true, ((mkRat (17477) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 242, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (105101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 241, 40, 8, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (81991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [35, 241, 39, 226, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (26161) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [247, 29, 45, 8, 14, 242, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (167053) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 5), [8, 42, 197, 33, 9, 243, 87], ⟨areaIndex (0, 6, 7), true, ((mkRat (97687) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 41, 245, 14, 208, 223, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (123667) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 242, 14, 226, 41, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (153657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [238, 5, 244], ⟨areaIndex (0, 2, 9), true, ((mkRat (182307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 10, 249], ⟨areaIndex (0, 3, 7), true, ((mkRat (190687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 246, 248], ⟨areaIndex (0, 4, 7), true, ((mkRat (84807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 0, 9, true⟩, [47, 19, 9, 5, 252, 240], ⟨areaIndex (0, 5, 9), true, ((mkRat (17479) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 4, 9, true⟩, [47, 19, 9, 5, 246, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (27351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 250, 251], ⟨areaIndex (5, 8, 9), true, ((mkRat (22821) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [49, 33, 249, 10, 14, 251, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (53673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [94, 34, 236, 10, 247, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (23573) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 41, 14, 246, 249, 243, 259], ⟨areaIndex (6, 7, 9), true, ((mkRat (16339) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 40, 237, 29, 8, 254], ⟨areaIndex (0, 4, 9), true, ((mkRat (10249) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 9, true⟩, [88, 42, 33, 30, 240, 255, 248], ⟨areaIndex (0, 6, 9), true, ((mkRat (205797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 257, 41, 256, 242, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (78511) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [40, 261, 248], ⟨areaIndex (0, 4, 7), true, ((mkRat (424037) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 261, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (10937) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 263, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (171511) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 260], ⟨areaIndex (4, 6, 7), true, ((mkRat (39589) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 38, 258], ⟨areaIndex (4, 6, 8), true, ((mkRat (146673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 266, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (6569) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [35, 264, 39, 253, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (104647) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [270, 29, 45, 8, 14, 266, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (10441) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [8, 42, 266, 12, 264, 30, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (18071) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 41, 269, 14, 208, 251, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (123673) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 266, 14, 253, 41, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (153659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 261, 271], ⟨areaIndex (0, 4, 7), true, ((mkRat (10601) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 274, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (339659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 273, 274], ⟨areaIndex (5, 8, 9), true, ((mkRat (57053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [94, 34, 262, 10, 270, 35, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (94293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 5, 6, false⟩, [50, 40, 271, 261, 12, 272, 42], ⟨areaIndex (5, 6, 9), true, ((mkRat (54247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 41, 14, 261, 249, 267, 278], ⟨areaIndex (6, 7, 9), true, ((mkRat (65357) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [88, 42, 33, 30, 8, 197, 275], ⟨areaIndex (0, 4, 6), true, ((mkRat (208403) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 277, 41, 256, 266, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (6281) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 282, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (13721) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [30, 34, 279], ⟨areaIndex (3, 5, 9), true, ((mkRat (147247) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 280], ⟨areaIndex (4, 6, 7), true, ((mkRat (158357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 283, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (210209) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 41, 286, 14, 208, 274, 48], ⟨areaIndex (2, 8, 9), true, ((mkRat (61837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 5, 8, 9, false⟩, [47, 19, 9, 5, 14, 287, 274], ⟨areaIndex (5, 8, 9), true, ((mkRat (114107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 288, 41, 256, 283, 31, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (78513) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 289, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (171513) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 228 (0, 1, 3) false, [((mkRat (-250907) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 265 (0, 4, 8) false, [((mkRat (-10937) 31250), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 290 (3, 4, 7) false, [((mkRat (-671513) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 276 (3, 4, 8) false, [((mkRat (-1339659) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 229 (0, 1, 5) false, [((mkRat (-206729) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 61 (0, 2, 5) true, [((mkRat (108211) 500000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 31 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 33 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 268 (4, 6, 8) true, [((mkRat (-146673) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 289 (3, 7, 9) true, [((mkRat (-78513) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 40 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 274 (3, 8, 9) true, [((mkRat (-153659) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 5) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 281 (0, 4, 6) false, [((mkRat (-208403) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 285 (4, 6, 7) true, [((mkRat (-158357) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 284 (3, 5, 9) false, [((mkRat (-147247) 500000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 279 (5, 6, 9) true, [((mkRat (-54247) 500000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 258 (6, 8, 9) true, [((mkRat (-53673) 500000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 3, 7, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 8]), (-1, [4, 9]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 16 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 30 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 43 (5, 6, 8) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 42 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 288 (5, 8, 9) true, [((mkRat (-114107) 1000000), []), (1, [4, 11]), (-1, [4, 13]), (-1, [5, 10]), (1, [5, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.relation (.quad (0, 2, 3, 6) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (4, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 27 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.relation (.quad (3, 7, 4, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (-1, [7]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.quad (3, 7, 8, 5) [6] false), [((mkRat (-449) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (3, 8, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 0, true, ((mkRat (250907) 500000))⟩,
    ⟨2, 10, true, ((mkRat (203047) 500000))⟩,
    ⟨3, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (717003) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (328599) 500000))⟩,
    ⟨5, 3, false, ((mkRat (374719) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (282047) 500000))⟩,
    ⟨5, 11, true, ((mkRat (776053) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨7, 0, false, ((mkRat (12259) 12500))⟩,
    ⟨8, 4, true, ((mkRat (210793) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (312161) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (77641) 125000))⟩,
    ⟨11, 6, false, ((mkRat (109687) 125000))⟩,
    ⟨12, 7, false, ((mkRat (305167) 500000))⟩,
    ⟨13, 12, false, ((mkRat (36859) 50000))⟩,
    ⟨14, 13, false, ((mkRat (54779) 62500))⟩,
    ⟨15, 12, true, ((mkRat (23587) 62500))⟩,
    ⟨15, 13, true, ((mkRat (295229) 500000))⟩,
    ⟨16, 13, false, ((mkRat (85873) 100000))⟩,
    ⟨17, 12, false, ((mkRat (28811) 40000))⟩,
    ⟨18, 2, true, ((mkRat (59891) 200000))⟩,
    ⟨18, 4, true, ((mkRat (231101) 500000))⟩,
    ⟨18, 5, false, ((mkRat (39239) 250000))⟩,
    ⟨19, 6, true, ((mkRat (442753) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (24127) 40000))⟩,
    ⟨21, 13, true, ((mkRat (147949) 250000))⟩,
    ⟨22, 6, true, ((mkRat (547383) 1000000))⟩,
    ⟨23, 12, false, ((mkRat (357433) 500000))⟩,
    ⟨24, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (12259) 12500))⟩,
    ⟨25, 3, false, ((mkRat (226311) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (36301) 62500))⟩,
    ⟨26, 9, true, ((mkRat (170789) 250000))⟩,
    ⟨27, 8, true, ((mkRat (761119) 1000000))⟩,
    ⟨27, 11, true, ((mkRat (407747) 500000))⟩,
    ⟨28, 3, true, ((mkRat (23707) 250000))⟩,
    ⟨3, 10, false, ((mkRat (33553) 40000))⟩,
    ⟨5, 10, true, ((mkRat (579677) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (7) 8))⟩,
    ⟨29, 0, false, ((mkRat (972477) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (458169) 500000))⟩,
    ⟨30, 5, true, ((mkRat (23707) 250000))⟩,
    ⟨10, 9, true, ((mkRat (145469) 200000))⟩,
    ⟨31, 7, true, ((mkRat (71121) 250000))⟩,
    ⟨11, 6, false, ((mkRat (862823) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (102529) 250000))⟩,
    ⟨15, 13, true, ((mkRat (622873) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (426859) 500000))⟩,
    ⟨17, 12, false, ((mkRat (706249) 1000000))⟩,
    ⟨32, 7, true, ((mkRat (146077) 500000))⟩,
    ⟨33, 6, true, ((mkRat (295277) 500000))⟩,
    ⟨34, 6, true, ((mkRat (324001) 500000))⟩,
    ⟨18, 2, true, ((mkRat (161693) 500000))⟩,
    ⟨18, 4, true, ((mkRat (58343) 125000))⟩,
    ⟨18, 5, false, ((mkRat (140733) 1000000))⟩,
    ⟨35, 7, true, ((mkRat (151277) 500000))⟩,
    ⟨20, 7, false, ((mkRat (143429) 250000))⟩,
    ⟨36, 12, false, ((mkRat (28009) 40000))⟩,
    ⟨23, 12, false, ((mkRat (697889) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (458169) 500000))⟩,
    ⟨25, 2, false, ((mkRat (80243) 200000))⟩,
    ⟨25, 3, false, ((mkRat (198947) 1000000))⟩,
    ⟨37, 7, true, ((mkRat (341339) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (541209) 1000000))⟩,
    ⟨26, 9, true, ((mkRat (376407) 500000))⟩,
    ⟨27, 8, true, ((mkRat (394101) 500000))⟩,
    ⟨27, 11, true, ((mkRat (841681) 1000000))⟩,
    ⟨38, 7, false, ((mkRat (69509) 125000))⟩,
    ⟨0, 1, true, ((mkRat (695387) 1000000))⟩,
    ⟨28, 3, true, ((mkRat (10149) 100000))⟩,
    ⟨3, 10, false, ((mkRat (207851) 250000))⟩,
    ⟨5, 10, true, ((mkRat (18859) 31250))⟩,
    ⟨6, 9, false, ((mkRat (218147) 250000))⟩,
    ⟨6, 11, true, ((mkRat (872691) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (446501) 500000))⟩,
    ⟨30, 5, true, ((mkRat (10149) 100000))⟩,
    ⟨10, 9, true, ((mkRat (379227) 500000))⟩,
    ⟨39, 7, false, ((mkRat (137059) 250000))⟩,
    ⟨11, 6, false, ((mkRat (103833) 125000))⟩,
    ⟨15, 12, true, ((mkRat (216597) 500000))⟩,
    ⟨15, 13, true, ((mkRat (81799) 125000))⟩,
    ⟨16, 13, false, ((mkRat (849459) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (345211) 500000))⟩,
    ⟨32, 7, true, ((mkRat (175657) 500000))⟩,
    ⟨34, 6, true, ((mkRat (686313) 1000000))⟩,
    ⟨18, 2, true, ((mkRat (179681) 500000))⟩,
    ⟨18, 4, true, ((mkRat (30297) 62500))⟩,
    ⟨18, 5, false, ((mkRat (62071) 500000))⟩,
    ⟨36, 12, false, ((mkRat (337351) 500000))⟩,
    ⟨23, 12, false, ((mkRat (665751) 1000000))⟩,
    ⟨24, 0, true, ((mkRat (695387) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (446501) 500000))⟩,
    ⟨25, 2, false, ((mkRat (15871) 40000))⟩,
    ⟨25, 3, false, ((mkRat (153963) 1000000))⟩,
    ⟨37, 7, true, ((mkRat (36699) 100000))⟩,
    ⟨26, 1, true, ((mkRat (392827) 500000))⟩,
    ⟨26, 4, false, ((mkRat (65113) 125000))⟩,
    ⟨26, 8, false, ((mkRat (17911) 20000))⟩,
    ⟨26, 9, true, ((mkRat (202841) 250000))⟩,
    ⟨40, 7, false, ((mkRat (261029) 500000))⟩,
    ⟨27, 8, true, ((mkRat (208971) 250000))⟩,
    ⟨27, 11, true, ((mkRat (475931) 500000))⟩,
    ⟨41, 10, false, ((mkRat (75901) 100000))⟩,
    ⟨42, 12, false, ((mkRat (16247) 25000))⟩,
    ⟨38, 7, false, ((mkRat (225911) 500000))⟩,
    ⟨43, 0, true, ((mkRat (392827) 500000))⟩],
    [((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (179681) 500000), (mkRat (15871) 40000)), ((mkRat (10149) 100000), (mkRat (153963) 1000000)), ((mkRat (30297) 62500), (mkRat (65113) 125000)), ((mkRat (10149) 100000), (mkRat (62071) 500000)), ((mkRat (686313) 1000000), (mkRat (103833) 125000)), ((mkRat (36699) 100000), (mkRat (225911) 500000)), ((mkRat (208971) 250000), (mkRat (17911) 20000)), ((mkRat (202841) 250000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (75901) 100000)), ((mkRat (475931) 500000), 1), ((mkRat (216597) 500000), (mkRat (16247) 25000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]⟩⟩

def bittt_node_rpmpppmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-187016457) 5000000000)),
    .box (0, 3, 9) true ((mkRat (-396535863) 1000000000)),
    .box (0, 4, 5) false ((mkRat (-232819362627) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-308374564707) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-302408743983) 1000000000000)),
    .box (0, 5, 7) true ((mkRat (-70533738407) 250000000000)),
    .box (0, 5, 8) true ((mkRat (-91797997201) 250000000000)),
    .box (0, 5, 9) true ((mkRat (-14783776739) 62500000000)),
    .box (0, 6, 7) true ((mkRat (-4756889651) 31250000000)),
    .box (0, 6, 8) true ((mkRat (-155168924293) 500000000000)),
    .box (0, 6, 9) true ((mkRat (-19435956917) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-10860243823) 62500000000)),
    .box (1, 3, 5) false ((mkRat (-13732962251) 31250000000)),
    .box (1, 3, 6) false ((mkRat (633544309) 31250000000)),
    .box (1, 3, 9) true ((mkRat (11823720481) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-235920533) 1000000000)),
    .box (1, 5, 7) true ((mkRat (-8834535477) 15625000000)),
    .box (1, 5, 8) true ((mkRat (-1874157087) 3906250000)),
    .box (1, 5, 9) true ((mkRat (-1043863177) 5000000000)),
    .box (1, 6, 7) true ((mkRat (-148344967359) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-15332160951) 50000000000)),
    .box (1, 6, 9) true ((mkRat (177205203) 25000000000)),
    .box (1, 7, 9) false ((mkRat (4600315001) 100000000000)),
    .box (1, 8, 9) false ((mkRat (-11785837651) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-22477064089) 125000000000)),
    .box (2, 4, 6) false ((mkRat (-6453092261) 100000000000)),
    .box (2, 4, 9) false ((mkRat (-2976651161) 125000000000)),
    .box (2, 5, 6) false ((mkRat (-42414106039) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-2199064617) 10000000000)),
    .box (2, 5, 8) false ((mkRat (-3584234577) 15625000000)),
    .box (2, 5, 9) false ((mkRat (-3237379817) 25000000000)),
    .box (2, 6, 7) false ((mkRat (1042063909) 50000000000)),
    .box (2, 6, 9) true ((mkRat (86350488471) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-17879030737) 125000000000)),
    .box (2, 8, 9) true ((mkRat (12752218503) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-126482981597) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-165820894011) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-6839923131) 31250000000)),
    .box (3, 6, 8) false ((mkRat (-397938003) 6250000000)),
    .box (3, 6, 9) false ((mkRat (61192067) 25000000000)),
    .box (4, 5, 7) true ((mkRat (-264023840371) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-11774896007) 100000000000)),
    .box (4, 6, 7) true ((mkRat (-123081960051) 500000000000)),
    .box (4, 6, 9) true ((mkRat (8080498809) 100000000000)),
    .box (5, 6, 9) true ((mkRat (-4544526657) 100000000000)),
    .box (5, 7, 9) true ((mkRat (-7824793989) 125000000000)),
    .box (5, 8, 9) true ((mkRat (5169986713) 62500000000)),
    .box (6, 7, 9) true ((mkRat (-10849447789) 250000000000)),
    .box (6, 8, 9) true ((mkRat (18651853349) 1000000000000)),
    .capacity ⟨(2, 4, 8), [9], 6, ((2, 6, 8), true)⟩ false ((mkRat (8219) 12500))],
   .quadrilateral (2, 3, 7, 8) [6] ((mkRat (26024697919) 62500000000))⟩

def bittt_node_rpmpppmppStage0Input : Box := [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]

def bittt_node_rpmpppmppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpppmppStage0SignData1 : List SignStep := (bittt_node_rpmpppmppStage0.signs.drop 0).take 8
def bittt_node_rpmpppmppStage0Facts1 : List SFact := bittt_node_rpmpppmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppStage0Facts0
theorem bittt_node_rpmpppmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts0 bittt_node_rpmpppmppStage0SignData1 = some bittt_node_rpmpppmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpppmppStage0SignData2 : List SignStep := (bittt_node_rpmpppmppStage0.signs.drop 8).take 8
def bittt_node_rpmpppmppStage0Facts2 : List SFact := bittt_node_rpmpppmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppStage0Facts1
theorem bittt_node_rpmpppmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts1 bittt_node_rpmpppmppStage0SignData2 = some bittt_node_rpmpppmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpppmppStage0SignData3 : List SignStep := (bittt_node_rpmpppmppStage0.signs.drop 16).take 8
def bittt_node_rpmpppmppStage0Facts3 : List SFact := bittt_node_rpmpppmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppStage0Facts2
theorem bittt_node_rpmpppmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts2 bittt_node_rpmpppmppStage0SignData3 = some bittt_node_rpmpppmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpppmppStage0SignData4 : List SignStep := (bittt_node_rpmpppmppStage0.signs.drop 24).take 8
def bittt_node_rpmpppmppStage0Facts4 : List SFact := bittt_node_rpmpppmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppStage0Facts3
theorem bittt_node_rpmpppmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts3 bittt_node_rpmpppmppStage0SignData4 = some bittt_node_rpmpppmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpppmppStage0SignData5 : List SignStep := (bittt_node_rpmpppmppStage0.signs.drop 32).take 8
def bittt_node_rpmpppmppStage0Facts5 : List SFact := bittt_node_rpmpppmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppStage0Facts4
theorem bittt_node_rpmpppmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts4 bittt_node_rpmpppmppStage0SignData5 = some bittt_node_rpmpppmppStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpppmppStage0SignData6 : List SignStep := (bittt_node_rpmpppmppStage0.signs.drop 40).take 3
def bittt_node_rpmpppmppStage0Facts6 : List SFact := bittt_node_rpmpppmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppStage0Facts5
theorem bittt_node_rpmpppmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts5 bittt_node_rpmpppmppStage0SignData6 = some bittt_node_rpmpppmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts0 bittt_node_rpmpppmppStage0.signs = some bittt_node_rpmpppmppStage0Facts6 := by
  let chunks := bittt_node_rpmpppmppStage0SignData1 ++ (bittt_node_rpmpppmppStage0SignData2 ++ (bittt_node_rpmpppmppStage0SignData3 ++ (bittt_node_rpmpppmppStage0SignData4 ++ (bittt_node_rpmpppmppStage0SignData5 ++ (bittt_node_rpmpppmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpppmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts0 steps = some bittt_node_rpmpppmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpppmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpppmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpppmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpppmppStage0Signs4_checked (replaySigns_compose bittt_node_rpmpppmppStage0Signs5_checked (bittt_node_rpmpppmppStage0Signs6_checked))))))

theorem bittt_node_rpmpppmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds7_checked :
    (listSlice bittt_node_rpmpppmppStage0.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Seeds_checked : bittt_node_rpmpppmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmppStage0Seeds0_checked, bittt_node_rpmpppmppStage0Seeds1_checked, bittt_node_rpmpppmppStage0Seeds2_checked, bittt_node_rpmpppmppStage0Seeds3_checked, bittt_node_rpmpppmppStage0Seeds4_checked, bittt_node_rpmpppmppStage0Seeds5_checked, bittt_node_rpmpppmppStage0Seeds6_checked, bittt_node_rpmpppmppStage0Seeds7_checked]

def bittt_node_rpmpppmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (21189) 50000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨24, true, ((mkRat (21189) 50000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (93) 1000))⟩,
    ⟨259, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (118206629) 125000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨234, false, ((mkRat (8042061461) 11337500000))⟩,
    ⟨237, false, ((mkRat (2458094381) 5000000000))⟩,
    ⟨247, false, ((mkRat (542513053) 625000000))⟩,
    ⟨345, false, ((mkRat (3464047247) 4535000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨467, false, ((mkRat (1947120551) 3125000000))⟩,
    ⟨235, false, ((mkRat (108211) 500000))⟩,
    ⟨25, false, ((mkRat (108211) 500000))⟩,
    ⟨49, false, ((mkRat (160011) 250000))⟩,
    ⟨15, true, ((mkRat (162413) 1000000))⟩,
    ⟨45, true, ((mkRat (72903) 250000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨37, true, ((mkRat (170037) 500000))⟩,
    ⟨134, true, ((mkRat (33821) 250000))⟩,
    ⟨49, true, ((mkRat (7257) 50000))⟩,
    ⟨57, true, ((mkRat (79927) 500000))⟩,
    ⟨59, true, ((mkRat (79927) 500000))⟩,
    ⟨245, true, ((mkRat (99169) 1000000))⟩,
    ⟨79, true, ((mkRat (19653) 125000))⟩,
    ⟨67, true, ((mkRat (42877) 250000))⟩,
    ⟨279, true, ((mkRat (95837) 1000000))⟩,
    ⟨289, true, ((mkRat (12069) 125000))⟩,
    ⟨389, true, ((mkRat (143301) 1000000))⟩,
    ⟨12, true, ((mkRat (348413) 1000000))⟩,
    ⟨24, true, ((mkRat (483781) 1000000))⟩,
    ⟨27, true, ((mkRat (172927) 500000))⟩,
    ⟨37, true, ((mkRat (89377) 250000))⟩,
    ⟨47, true, ((mkRat (98841) 250000))⟩,
    ⟨247, true, ((mkRat (281837) 1000000))⟩,
    ⟨39, true, ((mkRat (170789) 500000))⟩,
    ⟨13, true, ((mkRat (483781) 1000000))⟩,
    ⟨15, true, ((mkRat (192321) 1000000))⟩,
    ⟨45, true, ((mkRat (152739) 500000))⟩,
    ⟨345, false, ((mkRat (348537) 500000))⟩,
    ⟨357, false, ((mkRat (557861) 1000000))⟩,
    ⟨459, true, ((mkRat (105049) 1000000))⟩,
    ⟨589, true, ((mkRat (21089) 200000))⟩,
    ⟨279, true, ((mkRat (142727) 1000000))⟩,
    ⟨379, true, ((mkRat (3593) 25000))⟩,
    ⟨679, true, ((mkRat (122779) 1000000))⟩,
    ⟨39, false, ((mkRat (167507) 200000))⟩,
    ⟨49, true, ((mkRat (80129) 500000))⟩,
    ⟨259, true, ((mkRat (47119) 500000))⟩,
    ⟨69, true, ((mkRat (37679) 200000))⟩,
    ⟨379, true, ((mkRat (18071) 125000))⟩,
    ⟨12, true, ((mkRat (378321) 1000000))⟩,
    ⟨24, true, ((mkRat (497647) 1000000))⟩,
    ⟨29, true, ((mkRat (86773) 250000))⟩,
    ⟨39, true, ((mkRat (74879) 200000))⟩,
    ⟨47, true, ((mkRat (205241) 500000))⟩,
    ⟨347, true, ((mkRat (41321) 125000))⟩,
    ⟨467, true, ((mkRat (308779) 1000000))⟩,
    ⟨15, true, ((mkRat (3113) 15625))⟩,
    ⟨45, true, ((mkRat (154341) 500000))⟩,
    ⟨59, true, ((mkRat (10421) 62500))⟩,
    ⟨234, true, ((mkRat (103001) 500000))⟩,
    ⟨37, true, ((mkRat (37953) 100000))⟩,
    ⟨49, true, ((mkRat (162223) 1000000))⟩,
    ⟨78, true, ((mkRat (51323) 500000))⟩,
    ⟨257, true, ((mkRat (26871) 250000))⟩,
    ⟨79, true, ((mkRat (165177) 1000000))⟩,
    ⟨67, true, ((mkRat (194187) 1000000))⟩,
    ⟨289, true, ((mkRat (58717) 500000))⟩,
    ⟨389, true, ((mkRat (38063) 250000))⟩,
    ⟨12, true, ((mkRat (24077) 62500))⟩,
    ⟨24, true, ((mkRat (500851) 1000000))⟩,
    ⟨29, true, ((mkRat (176987) 500000))⟩,
    ⟨37, true, ((mkRat (380187) 1000000))⟩,
    ⟨47, true, ((mkRat (1051) 2500))⟩,
    ⟨13, true, ((mkRat (500851) 1000000))⟩,
    ⟨15, true, ((mkRat (102387) 500000))⟩,
    ⟨45, true, ((mkRat (309423) 1000000))⟩,
    ⟨59, true, ((mkRat (84163) 500000))⟩,
    ⟨459, true, ((mkRat (108997) 1000000))⟩,
    ⟨589, true, ((mkRat (112339) 1000000))⟩,
    ⟨678, true, ((mkRat (94071) 1000000))⟩,
    ⟨379, true, ((mkRat (152079) 1000000))⟩,
    ⟨679, true, ((mkRat (25903) 200000))⟩,
    ⟨49, true, ((mkRat (163511) 1000000))⟩,
    ⟨69, true, ((mkRat (10029) 50000))⟩,
    ⟨379, true, ((mkRat (154453) 1000000))⟩,
    ⟨259, true, ((mkRat (24111) 250000))⟩,
    ⟨12, true, ((mkRat (195387) 500000))⟩,
    ⟨24, true, ((mkRat (62699) 125000))⟩,
    ⟨29, true, ((mkRat (35777) 100000))⟩,
    ⟨39, true, ((mkRat (19329) 50000))⟩,
    ⟨47, true, ((mkRat (52711) 125000))⟩,
    ⟨347, true, ((mkRat (340453) 1000000))⟩,
    ⟨467, true, ((mkRat (63103) 200000))⟩,
    ⟨15, true, ((mkRat (41211) 200000))⟩,
    ⟨45, true, ((mkRat (154797) 500000))⟩,
    ⟨59, true, ((mkRat (8601) 50000))⟩,
    ⟨234, true, ((mkRat (10467) 50000))⟩,
    ⟨37, true, ((mkRat (380849) 1000000))⟩,
    ⟨49, true, ((mkRat (163679) 1000000))⟩,
    ⟨78, true, ((mkRat (104273) 1000000))⟩,
    ⟨257, true, ((mkRat (21919) 200000))⟩,
    ⟨79, true, ((mkRat (166673) 1000000))⟩,
    ⟨67, true, ((mkRat (24401) 125000))⟩,
    ⟨289, true, ((mkRat (61423) 500000))⟩,
    ⟨389, true, ((mkRat (76677) 500000))⟩,
    ⟨12, true, ((mkRat (78411) 200000))⟩,
    ⟨24, true, ((mkRat (501763) 1000000))⟩,
    ⟨29, true, ((mkRat (45183) 125000))⟩,
    ⟨37, true, ((mkRat (47651) 125000))⟩,
    ⟨47, true, ((mkRat (52919) 125000))⟩,
    ⟨13, true, ((mkRat (501763) 1000000))⟩,
    ⟨15, true, ((mkRat (103281) 500000))⟩,
    ⟨45, true, ((mkRat (154817) 500000))⟩,
    ⟨59, true, ((mkRat (172873) 1000000))⟩,
    ⟨459, true, ((mkRat (109333) 1000000))⟩,
    ⟨589, true, ((mkRat (22769) 200000))⟩,
    ⟨678, true, ((mkRat (94251) 1000000))⟩,
    ⟨679, true, ((mkRat (4079) 31250))⟩,
    ⟨49, true, ((mkRat (32779) 200000))⟩,
    ⟨69, true, ((mkRat (102183) 500000))⟩,
    ⟨379, true, ((mkRat (6261) 40000))⟩,
    ⟨259, true, ((mkRat (96769) 1000000))⟩,
    ⟨12, true, ((mkRat (196281) 500000))⟩,
    ⟨24, true, ((mkRat (501803) 1000000))⟩,
    ⟨29, true, ((mkRat (181321) 500000))⟩,
    ⟨39, true, ((mkRat (195183) 500000))⟩,
    ⟨47, true, ((mkRat (26473) 62500))⟩,
    ⟨347, true, ((mkRat (13701) 40000))⟩,
    ⟨467, true, ((mkRat (19783) 62500))⟩,
    ⟨15, true, ((mkRat (206679) 1000000))⟩,
    ⟨45, true, ((mkRat (309643) 1000000))⟩,
    ⟨59, true, ((mkRat (174021) 1000000))⟩,
    ⟨234, true, ((mkRat (5251) 25000))⟩,
    ⟨49, true, ((mkRat (163923) 1000000))⟩,
    ⟨78, true, ((mkRat (26141) 250000))⟩,
    ⟨257, true, ((mkRat (55001) 500000))⟩,
    ⟨79, true, ((mkRat (8349) 50000))⟩,
    ⟨67, true, ((mkRat (195349) 1000000))⟩,
    ⟨289, true, ((mkRat (61751) 500000))⟩,
    ⟨389, true, ((mkRat (153593) 1000000))⟩,
    ⟨12, true, ((mkRat (392679) 1000000))⟩,
    ⟨24, true, ((mkRat (125453) 250000))⟩,
    ⟨29, true, ((mkRat (36379) 100000))⟩,
    ⟨37, true, ((mkRat (381349) 1000000))⟩,
    ⟨47, true, ((mkRat (423903) 1000000))⟩,
    ⟨13, true, ((mkRat (125453) 250000))⟩,
    ⟨15, true, ((mkRat (206717) 1000000))⟩,
    ⟨45, true, ((mkRat (61929) 200000))⟩,
    ⟨59, true, ((mkRat (87143) 500000))⟩,
    ⟨459, true, ((mkRat (10939) 100000))⟩,
    ⟨589, true, ((mkRat (28513) 250000))⟩,
    ⟨678, true, ((mkRat (23571) 250000))⟩,
    ⟨679, true, ((mkRat (130683) 1000000))⟩,
    ⟨49, true, ((mkRat (81983) 500000))⟩,
    ⟨69, true, ((mkRat (102719) 500000))⟩,
    ⟨379, true, ((mkRat (156927) 1000000))⟩,
    ⟨259, true, ((mkRat (96831) 1000000))⟩,
    ⟨12, true, ((mkRat (392717) 1000000))⟩,
    ⟨24, true, ((mkRat (250907) 500000))⟩,
    ⟨29, true, ((mkRat (364117) 1000000))⟩,
    ⟨39, true, ((mkRat (195719) 500000))⟩,
    ⟨47, true, ((mkRat (211973) 500000))⟩,
    ⟨347, true, ((mkRat (342927) 1000000))⟩,
    ⟨467, true, ((mkRat (316683) 1000000))⟩,
    ⟨15, true, ((mkRat (103363) 500000))⟩,
    ⟨59, true, ((mkRat (174609) 1000000))⟩,
    ⟨234, true, ((mkRat (3284) 15625))⟩,
    ⟨49, true, ((mkRat (40993) 250000))⟩,
    ⟨78, true, ((mkRat (13079) 125000))⟩,
    ⟨257, true, ((mkRat (110089) 1000000))⟩,
    ⟨79, true, ((mkRat (167041) 1000000))⟩,
    ⟨67, true, ((mkRat (19537) 100000))⟩,
    ⟨289, true, ((mkRat (123637) 1000000))⟩,
    ⟨389, true, ((mkRat (153647) 1000000))⟩,
    ⟨12, true, ((mkRat (196363) 500000))⟩,
    ⟨29, true, ((mkRat (9111) 25000))⟩,
    ⟨37, true, ((mkRat (38137) 100000))⟩,
    ⟨47, true, ((mkRat (424013) 1000000))⟩,
    ⟨13, true, ((mkRat (250907) 500000))⟩,
    ⟨15, true, ((mkRat (206729) 1000000))⟩,
    ⟨59, true, ((mkRat (43671) 250000))⟩,
    ⟨459, true, ((mkRat (109401) 1000000))⟩,
    ⟨589, true, ((mkRat (22819) 200000))⟩,
    ⟨678, true, ((mkRat (94291) 1000000))⟩,
    ⟨679, true, ((mkRat (32677) 250000))⟩,
    ⟨49, true, ((mkRat (163981) 1000000))⟩,
    ⟨69, true, ((mkRat (205723) 1000000))⟩,
    ⟨379, true, ((mkRat (78503) 500000))⟩,
    ⟨259, true, ((mkRat (24211) 250000))⟩,
    ⟨29, true, ((mkRat (22783) 62500))⟩,
    ⟨39, true, ((mkRat (391723) 1000000))⟩,
    ⟨47, true, ((mkRat (212011) 500000))⟩,
    ⟨347, true, ((mkRat (171503) 500000))⟩,
    ⟨467, true, ((mkRat (79177) 250000))⟩,
    ⟨59, true, ((mkRat (17477) 100000))⟩,
    ⟨234, true, ((mkRat (105101) 500000))⟩,
    ⟨49, true, ((mkRat (81991) 500000))⟩,
    ⟨78, true, ((mkRat (26161) 250000))⟩,
    ⟨79, true, ((mkRat (167053) 1000000))⟩,
    ⟨67, true, ((mkRat (97687) 500000))⟩,
    ⟨289, true, ((mkRat (123667) 1000000))⟩,
    ⟨389, true, ((mkRat (153657) 1000000))⟩,
    ⟨29, true, ((mkRat (182307) 500000))⟩,
    ⟨37, true, ((mkRat (190687) 500000))⟩,
    ⟨47, true, ((mkRat (84807) 200000))⟩,
    ⟨59, true, ((mkRat (17479) 100000))⟩,
    ⟨459, true, ((mkRat (27351) 250000))⟩,
    ⟨589, true, ((mkRat (22821) 200000))⟩,
    ⟨689, true, ((mkRat (53673) 500000))⟩,
    ⟨678, true, ((mkRat (23573) 250000))⟩,
    ⟨679, true, ((mkRat (16339) 125000))⟩,
    ⟨49, true, ((mkRat (10249) 62500))⟩,
    ⟨69, true, ((mkRat (205797) 1000000))⟩,
    ⟨379, true, ((mkRat (78511) 500000))⟩,
    ⟨47, true, ((mkRat (424037) 1000000))⟩,
    ⟨48, true, ((mkRat (10937) 31250))⟩,
    ⟨347, true, ((mkRat (171511) 500000))⟩,
    ⟨467, true, ((mkRat (39589) 125000))⟩,
    ⟨468, true, ((mkRat (146673) 500000))⟩,
    ⟨234, true, ((mkRat (6569) 31250))⟩,
    ⟨78, true, ((mkRat (104647) 1000000))⟩,
    ⟨79, true, ((mkRat (10441) 62500))⟩,
    ⟨456, true, ((mkRat (18071) 100000))⟩,
    ⟨289, true, ((mkRat (123673) 1000000))⟩,
    ⟨389, true, ((mkRat (153659) 1000000))⟩,
    ⟨47, true, ((mkRat (10601) 25000))⟩,
    ⟨348, true, ((mkRat (339659) 1000000))⟩,
    ⟨589, true, ((mkRat (57053) 500000))⟩,
    ⟨678, true, ((mkRat (94293) 1000000))⟩,
    ⟨569, true, ((mkRat (54247) 500000))⟩,
    ⟨679, true, ((mkRat (65357) 500000))⟩,
    ⟨46, true, ((mkRat (208403) 500000))⟩,
    ⟨379, true, ((mkRat (6281) 40000))⟩,
    ⟨347, true, ((mkRat (13721) 40000))⟩,
    ⟨359, true, ((mkRat (147247) 500000))⟩,
    ⟨467, true, ((mkRat (158357) 500000))⟩,
    ⟨234, true, ((mkRat (210209) 1000000))⟩,
    ⟨289, true, ((mkRat (61837) 500000))⟩,
    ⟨589, true, ((mkRat (114107) 1000000))⟩,
    ⟨379, true, ((mkRat (78513) 500000))⟩,
    ⟨347, true, ((mkRat (171513) 500000))⟩]
theorem bittt_node_rpmpppmppStage0Records_eq : bittt_node_rpmpppmppStage0Records = bittt_node_rpmpppmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpppmppStage0Area0_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area1_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area2_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area3_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area4_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area5_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area6_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area7_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area8_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area9_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area10_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area11_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area12_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area13_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area14_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area15_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area16_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area17_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area18_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area19_checked :
    bittt_node_rpmpppmppStage0.area.checkSlice .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records (228,3) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Area_checked :
    bittt_node_rpmpppmppStage0.area.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpppmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 3)] bittt_node_rpmpppmppStage0Records_eq (by decide +kernel) bittt_node_rpmpppmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmppStage0Area0_checked, bittt_node_rpmpppmppStage0Area1_checked, bittt_node_rpmpppmppStage0Area2_checked, bittt_node_rpmpppmppStage0Area3_checked, bittt_node_rpmpppmppStage0Area4_checked, bittt_node_rpmpppmppStage0Area5_checked, bittt_node_rpmpppmppStage0Area6_checked, bittt_node_rpmpppmppStage0Area7_checked, bittt_node_rpmpppmppStage0Area8_checked, bittt_node_rpmpppmppStage0Area9_checked, bittt_node_rpmpppmppStage0Area10_checked, bittt_node_rpmpppmppStage0Area11_checked, bittt_node_rpmpppmppStage0Area12_checked, bittt_node_rpmpppmppStage0Area13_checked, bittt_node_rpmpppmppStage0Area14_checked, bittt_node_rpmpppmppStage0Area15_checked, bittt_node_rpmpppmppStage0Area16_checked, bittt_node_rpmpppmppStage0Area17_checked, bittt_node_rpmpppmppStage0Area18_checked, bittt_node_rpmpppmppStage0Area19_checked]

theorem bittt_node_rpmpppmppStage0Factors0_checked :
    (listSlice bittt_node_rpmpppmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Factors1_checked :
    (listSlice bittt_node_rpmpppmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Factors2_checked :
    (listSlice bittt_node_rpmpppmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Factors3_checked :
    (listSlice bittt_node_rpmpppmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Factors4_checked :
    (listSlice bittt_node_rpmpppmppStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Factors5_checked :
    (listSlice bittt_node_rpmpppmppStage0.coordinate.factors (40,4)).all (CoordinateFactor.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Factors_checked : bittt_node_rpmpppmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppmppStage0Factors0_checked, bittt_node_rpmpppmppStage0Factors1_checked, bittt_node_rpmpppmppStage0Factors2_checked, bittt_node_rpmpppmppStage0Factors3_checked, bittt_node_rpmpppmppStage0Factors4_checked, bittt_node_rpmpppmppStage0Factors5_checked]

def bittt_node_rpmpppmppStage0CutData1 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpppmppStage0CutBox1 : Box := [((mkRat (250907) 500000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (203047) 500000), (mkRat (845813) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0CutData1 = some bittt_node_rpmpppmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData2 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpppmppStage0CutBox2 : Box := [((mkRat (250907) 500000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (374719) 1000000)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (717003) 1000000), 1), ((mkRat (328599) 500000), (mkRat (11027) 12500)), ((mkRat (282047) 500000), (mkRat (845813) 1000000)), ((mkRat (776053) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox1 bittt_node_rpmpppmppStage0CutData2 = some bittt_node_rpmpppmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData3 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpppmppStage0CutBox3 : Box := [((mkRat (250907) 500000), (mkRat (12259) 12500)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (374719) 1000000)), ((mkRat (210793) 1000000), (mkRat (77641) 125000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (717003) 1000000), 1), ((mkRat (328599) 500000), (mkRat (54779) 62500)), ((mkRat (282047) 500000), (mkRat (845813) 1000000)), ((mkRat (776053) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox2 bittt_node_rpmpppmppStage0CutData3 = some bittt_node_rpmpppmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData4 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpppmppStage0CutBox4 : Box := [((mkRat (250907) 500000), (mkRat (12259) 12500)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (374719) 1000000)), ((mkRat (210793) 1000000), (mkRat (77641) 125000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (44369) 125000), (mkRat (109687) 125000)), ((mkRat (279) 1000), (mkRat (305167) 500000)), ((mkRat (717003) 1000000), 1), ((mkRat (328599) 500000), (mkRat (54779) 62500)), ((mkRat (282047) 500000), (mkRat (845813) 1000000)), ((mkRat (776053) 1000000), 1), ((mkRat (23587) 62500), (mkRat (36859) 50000)), ((mkRat (46769) 100000), (mkRat (54779) 62500))]
theorem bittt_node_rpmpppmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox3 bittt_node_rpmpppmppStage0CutData4 = some bittt_node_rpmpppmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData5 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpppmppStage0CutBox5 : Box := [((mkRat (250907) 500000), (mkRat (12259) 12500)), ((mkRat (693303) 1000000), 1), ((mkRat (59891) 200000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (374719) 1000000)), ((mkRat (231101) 500000), (mkRat (77641) 125000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (44369) 125000), (mkRat (109687) 125000)), ((mkRat (279) 1000), (mkRat (305167) 500000)), ((mkRat (717003) 1000000), 1), ((mkRat (328599) 500000), (mkRat (54779) 62500)), ((mkRat (282047) 500000), (mkRat (845813) 1000000)), ((mkRat (776053) 1000000), 1), ((mkRat (23587) 62500), (mkRat (28811) 40000)), ((mkRat (295229) 500000), (mkRat (85873) 100000))]
theorem bittt_node_rpmpppmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox4 bittt_node_rpmpppmppStage0CutData5 = some bittt_node_rpmpppmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData6 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpppmppStage0CutBox6 : Box := [((mkRat (250907) 500000), (mkRat (12259) 12500)), ((mkRat (693303) 1000000), 1), ((mkRat (59891) 200000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (374719) 1000000)), ((mkRat (231101) 500000), (mkRat (77641) 125000)), ((mkRat (93) 1000), (mkRat (39239) 250000)), ((mkRat (547383) 1000000), (mkRat (109687) 125000)), ((mkRat (279) 1000), (mkRat (24127) 40000)), ((mkRat (717003) 1000000), 1), ((mkRat (328599) 500000), (mkRat (54779) 62500)), ((mkRat (282047) 500000), (mkRat (845813) 1000000)), ((mkRat (776053) 1000000), 1), ((mkRat (23587) 62500), (mkRat (28811) 40000)), ((mkRat (147949) 250000), (mkRat (85873) 100000))]
theorem bittt_node_rpmpppmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox5 bittt_node_rpmpppmppStage0CutData6 = some bittt_node_rpmpppmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData7 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpppmppStage0CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (59891) 200000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (226311) 1000000)), ((mkRat (231101) 500000), (mkRat (36301) 62500)), ((mkRat (93) 1000), (mkRat (39239) 250000)), ((mkRat (547383) 1000000), (mkRat (109687) 125000)), ((mkRat (279) 1000), (mkRat (24127) 40000)), ((mkRat (717003) 1000000), 1), ((mkRat (328599) 500000), (mkRat (54779) 62500)), ((mkRat (282047) 500000), (mkRat (845813) 1000000)), ((mkRat (776053) 1000000), 1), ((mkRat (23587) 62500), (mkRat (357433) 500000)), ((mkRat (147949) 250000), (mkRat (85873) 100000))]
theorem bittt_node_rpmpppmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox6 bittt_node_rpmpppmppStage0CutData7 = some bittt_node_rpmpppmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData8 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpppmppStage0CutBox8 : Box := [((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (59891) 200000), (mkRat (91249) 226750)), ((mkRat (23707) 250000), (mkRat (226311) 1000000)), ((mkRat (231101) 500000), (mkRat (36301) 62500)), ((mkRat (93) 1000), (mkRat (39239) 250000)), ((mkRat (547383) 1000000), (mkRat (109687) 125000)), ((mkRat (279) 1000), (mkRat (24127) 40000)), ((mkRat (761119) 1000000), 1), ((mkRat (170789) 250000), (mkRat (54779) 62500)), ((mkRat (282047) 500000), (mkRat (33553) 40000)), ((mkRat (407747) 500000), 1), ((mkRat (23587) 62500), (mkRat (357433) 500000)), ((mkRat (147949) 250000), (mkRat (85873) 100000))]
theorem bittt_node_rpmpppmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox7 bittt_node_rpmpppmppStage0CutData8 = some bittt_node_rpmpppmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData9 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpppmppStage0CutBox9 : Box := [((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (59891) 200000), (mkRat (91249) 226750)), ((mkRat (23707) 250000), (mkRat (226311) 1000000)), ((mkRat (231101) 500000), (mkRat (36301) 62500)), ((mkRat (23707) 250000), (mkRat (39239) 250000)), ((mkRat (547383) 1000000), (mkRat (109687) 125000)), ((mkRat (279) 1000), (mkRat (24127) 40000)), ((mkRat (761119) 1000000), 1), ((mkRat (170789) 250000), (mkRat (7) 8)), ((mkRat (579677) 1000000), (mkRat (33553) 40000)), ((mkRat (407747) 500000), 1), ((mkRat (23587) 62500), (mkRat (357433) 500000)), ((mkRat (147949) 250000), (mkRat (85873) 100000))]
theorem bittt_node_rpmpppmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox8 bittt_node_rpmpppmppStage0CutData9 = some bittt_node_rpmpppmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData10 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpppmppStage0CutBox10 : Box := [((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (59891) 200000), (mkRat (91249) 226750)), ((mkRat (23707) 250000), (mkRat (226311) 1000000)), ((mkRat (231101) 500000), (mkRat (36301) 62500)), ((mkRat (23707) 250000), (mkRat (39239) 250000)), ((mkRat (547383) 1000000), (mkRat (862823) 1000000)), ((mkRat (71121) 250000), (mkRat (24127) 40000)), ((mkRat (761119) 1000000), 1), ((mkRat (145469) 200000), (mkRat (7) 8)), ((mkRat (579677) 1000000), (mkRat (33553) 40000)), ((mkRat (407747) 500000), 1), ((mkRat (102529) 250000), (mkRat (357433) 500000)), ((mkRat (622873) 1000000), (mkRat (85873) 100000))]
theorem bittt_node_rpmpppmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox9 bittt_node_rpmpppmppStage0CutData10 = some bittt_node_rpmpppmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData11 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpppmppStage0CutBox11 : Box := [((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (59891) 200000), (mkRat (91249) 226750)), ((mkRat (23707) 250000), (mkRat (226311) 1000000)), ((mkRat (231101) 500000), (mkRat (36301) 62500)), ((mkRat (23707) 250000), (mkRat (39239) 250000)), ((mkRat (324001) 500000), (mkRat (862823) 1000000)), ((mkRat (146077) 500000), (mkRat (24127) 40000)), ((mkRat (761119) 1000000), 1), ((mkRat (145469) 200000), (mkRat (7) 8)), ((mkRat (579677) 1000000), (mkRat (33553) 40000)), ((mkRat (407747) 500000), 1), ((mkRat (102529) 250000), (mkRat (706249) 1000000)), ((mkRat (622873) 1000000), (mkRat (426859) 500000))]
theorem bittt_node_rpmpppmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox10 bittt_node_rpmpppmppStage0CutData11 = some bittt_node_rpmpppmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData12 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpppmppStage0CutBox12 : Box := [((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (693303) 1000000), (mkRat (12259) 12500)), ((mkRat (161693) 500000), (mkRat (91249) 226750)), ((mkRat (23707) 250000), (mkRat (226311) 1000000)), ((mkRat (58343) 125000), (mkRat (36301) 62500)), ((mkRat (23707) 250000), (mkRat (140733) 1000000)), ((mkRat (324001) 500000), (mkRat (862823) 1000000)), ((mkRat (151277) 500000), (mkRat (143429) 250000)), ((mkRat (761119) 1000000), 1), ((mkRat (145469) 200000), (mkRat (7) 8)), ((mkRat (579677) 1000000), (mkRat (33553) 40000)), ((mkRat (407747) 500000), 1), ((mkRat (102529) 250000), (mkRat (706249) 1000000)), ((mkRat (622873) 1000000), (mkRat (426859) 500000))]
theorem bittt_node_rpmpppmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox11 bittt_node_rpmpppmppStage0CutData12 = some bittt_node_rpmpppmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData13 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpppmppStage0CutBox13 : Box := [((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (161693) 500000), (mkRat (80243) 200000)), ((mkRat (23707) 250000), (mkRat (198947) 1000000)), ((mkRat (58343) 125000), (mkRat (36301) 62500)), ((mkRat (23707) 250000), (mkRat (140733) 1000000)), ((mkRat (324001) 500000), (mkRat (862823) 1000000)), ((mkRat (151277) 500000), (mkRat (143429) 250000)), ((mkRat (761119) 1000000), 1), ((mkRat (145469) 200000), (mkRat (7) 8)), ((mkRat (579677) 1000000), (mkRat (33553) 40000)), ((mkRat (407747) 500000), 1), ((mkRat (102529) 250000), (mkRat (697889) 1000000)), ((mkRat (622873) 1000000), (mkRat (426859) 500000))]
theorem bittt_node_rpmpppmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox12 bittt_node_rpmpppmppStage0CutData13 = some bittt_node_rpmpppmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData14 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpppmppStage0CutBox14 : Box := [((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (161693) 500000), (mkRat (80243) 200000)), ((mkRat (23707) 250000), (mkRat (198947) 1000000)), ((mkRat (58343) 125000), (mkRat (541209) 1000000)), ((mkRat (23707) 250000), (mkRat (140733) 1000000)), ((mkRat (324001) 500000), (mkRat (862823) 1000000)), ((mkRat (341339) 1000000), (mkRat (143429) 250000)), ((mkRat (394101) 500000), 1), ((mkRat (376407) 500000), (mkRat (7) 8)), ((mkRat (579677) 1000000), (mkRat (33553) 40000)), ((mkRat (841681) 1000000), 1), ((mkRat (102529) 250000), (mkRat (697889) 1000000)), ((mkRat (622873) 1000000), (mkRat (426859) 500000))]
theorem bittt_node_rpmpppmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox13 bittt_node_rpmpppmppStage0CutData14 = some bittt_node_rpmpppmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData15 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpppmppStage0CutBox15 : Box := [((mkRat (693303) 1000000), (mkRat (458169) 500000)), ((mkRat (695387) 1000000), (mkRat (458169) 500000)), ((mkRat (161693) 500000), (mkRat (80243) 200000)), ((mkRat (10149) 100000), (mkRat (198947) 1000000)), ((mkRat (58343) 125000), (mkRat (541209) 1000000)), ((mkRat (23707) 250000), (mkRat (140733) 1000000)), ((mkRat (324001) 500000), (mkRat (862823) 1000000)), ((mkRat (341339) 1000000), (mkRat (69509) 125000)), ((mkRat (394101) 500000), 1), ((mkRat (376407) 500000), (mkRat (7) 8)), ((mkRat (18859) 31250), (mkRat (207851) 250000)), ((mkRat (841681) 1000000), 1), ((mkRat (102529) 250000), (mkRat (697889) 1000000)), ((mkRat (622873) 1000000), (mkRat (426859) 500000))]
theorem bittt_node_rpmpppmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox14 bittt_node_rpmpppmppStage0CutData15 = some bittt_node_rpmpppmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData16 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpppmppStage0CutBox16 : Box := [((mkRat (693303) 1000000), (mkRat (446501) 500000)), ((mkRat (695387) 1000000), (mkRat (458169) 500000)), ((mkRat (161693) 500000), (mkRat (80243) 200000)), ((mkRat (10149) 100000), (mkRat (198947) 1000000)), ((mkRat (58343) 125000), (mkRat (541209) 1000000)), ((mkRat (10149) 100000), (mkRat (140733) 1000000)), ((mkRat (324001) 500000), (mkRat (862823) 1000000)), ((mkRat (341339) 1000000), (mkRat (69509) 125000)), ((mkRat (394101) 500000), 1), ((mkRat (379227) 500000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (207851) 250000)), ((mkRat (872691) 1000000), 1), ((mkRat (102529) 250000), (mkRat (697889) 1000000)), ((mkRat (622873) 1000000), (mkRat (426859) 500000))]
theorem bittt_node_rpmpppmppStage0Cut16_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox15 bittt_node_rpmpppmppStage0CutData16 = some bittt_node_rpmpppmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData17 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpppmppStage0CutBox17 : Box := [((mkRat (693303) 1000000), (mkRat (446501) 500000)), ((mkRat (695387) 1000000), (mkRat (458169) 500000)), ((mkRat (161693) 500000), (mkRat (80243) 200000)), ((mkRat (10149) 100000), (mkRat (198947) 1000000)), ((mkRat (58343) 125000), (mkRat (541209) 1000000)), ((mkRat (10149) 100000), (mkRat (140733) 1000000)), ((mkRat (324001) 500000), (mkRat (103833) 125000)), ((mkRat (341339) 1000000), (mkRat (137059) 250000)), ((mkRat (394101) 500000), 1), ((mkRat (379227) 500000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (207851) 250000)), ((mkRat (872691) 1000000), 1), ((mkRat (216597) 500000), (mkRat (697889) 1000000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut17_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox16 bittt_node_rpmpppmppStage0CutData17 = some bittt_node_rpmpppmppStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData18 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmpppmppStage0CutBox18 : Box := [((mkRat (693303) 1000000), (mkRat (446501) 500000)), ((mkRat (695387) 1000000), (mkRat (458169) 500000)), ((mkRat (179681) 500000), (mkRat (80243) 200000)), ((mkRat (10149) 100000), (mkRat (198947) 1000000)), ((mkRat (30297) 62500), (mkRat (541209) 1000000)), ((mkRat (10149) 100000), (mkRat (140733) 1000000)), ((mkRat (686313) 1000000), (mkRat (103833) 125000)), ((mkRat (175657) 500000), (mkRat (137059) 250000)), ((mkRat (394101) 500000), 1), ((mkRat (379227) 500000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (207851) 250000)), ((mkRat (872691) 1000000), 1), ((mkRat (216597) 500000), (mkRat (345211) 500000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut18_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox17 bittt_node_rpmpppmppStage0CutData18 = some bittt_node_rpmpppmppStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData19 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmpppmppStage0CutBox19 : Box := [((mkRat (695387) 1000000), (mkRat (446501) 500000)), ((mkRat (695387) 1000000), (mkRat (446501) 500000)), ((mkRat (179681) 500000), (mkRat (80243) 200000)), ((mkRat (10149) 100000), (mkRat (198947) 1000000)), ((mkRat (30297) 62500), (mkRat (541209) 1000000)), ((mkRat (10149) 100000), (mkRat (62071) 500000)), ((mkRat (686313) 1000000), (mkRat (103833) 125000)), ((mkRat (175657) 500000), (mkRat (137059) 250000)), ((mkRat (394101) 500000), 1), ((mkRat (379227) 500000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (207851) 250000)), ((mkRat (872691) 1000000), 1), ((mkRat (216597) 500000), (mkRat (665751) 1000000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut19_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox18 bittt_node_rpmpppmppStage0CutData19 = some bittt_node_rpmpppmppStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData20 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmpppmppStage0CutBox20 : Box := [((mkRat (695387) 1000000), (mkRat (446501) 500000)), ((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (179681) 500000), (mkRat (15871) 40000)), ((mkRat (10149) 100000), (mkRat (153963) 1000000)), ((mkRat (30297) 62500), (mkRat (65113) 125000)), ((mkRat (10149) 100000), (mkRat (62071) 500000)), ((mkRat (686313) 1000000), (mkRat (103833) 125000)), ((mkRat (36699) 100000), (mkRat (137059) 250000)), ((mkRat (394101) 500000), 1), ((mkRat (379227) 500000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (207851) 250000)), ((mkRat (872691) 1000000), 1), ((mkRat (216597) 500000), (mkRat (665751) 1000000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut20_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox19 bittt_node_rpmpppmppStage0CutData20 = some bittt_node_rpmpppmppStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData21 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 100).take 5
def bittt_node_rpmpppmppStage0CutBox21 : Box := [((mkRat (695387) 1000000), (mkRat (446501) 500000)), ((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (179681) 500000), (mkRat (15871) 40000)), ((mkRat (10149) 100000), (mkRat (153963) 1000000)), ((mkRat (30297) 62500), (mkRat (65113) 125000)), ((mkRat (10149) 100000), (mkRat (62071) 500000)), ((mkRat (686313) 1000000), (mkRat (103833) 125000)), ((mkRat (36699) 100000), (mkRat (261029) 500000)), ((mkRat (208971) 250000), (mkRat (17911) 20000)), ((mkRat (202841) 250000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (207851) 250000)), ((mkRat (475931) 500000), 1), ((mkRat (216597) 500000), (mkRat (665751) 1000000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut21_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox20 bittt_node_rpmpppmppStage0CutData21 = some bittt_node_rpmpppmppStage0CutBox21 := by
  decide +kernel

def bittt_node_rpmpppmppStage0CutData22 : List Cut := (bittt_node_rpmpppmppStage0.coordinate.updates.drop 105).take 4
def bittt_node_rpmpppmppStage0CutBox22 : Box := [((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (179681) 500000), (mkRat (15871) 40000)), ((mkRat (10149) 100000), (mkRat (153963) 1000000)), ((mkRat (30297) 62500), (mkRat (65113) 125000)), ((mkRat (10149) 100000), (mkRat (62071) 500000)), ((mkRat (686313) 1000000), (mkRat (103833) 125000)), ((mkRat (36699) 100000), (mkRat (225911) 500000)), ((mkRat (208971) 250000), (mkRat (17911) 20000)), ((mkRat (202841) 250000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (75901) 100000)), ((mkRat (475931) 500000), 1), ((mkRat (216597) 500000), (mkRat (16247) 25000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]
theorem bittt_node_rpmpppmppStage0Cut22_checked : fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0CutBox21 bittt_node_rpmpppmppStage0CutData22 = some bittt_node_rpmpppmppStage0CutBox22 := by
  decide +kernel

theorem bittt_node_rpmpppmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0.coordinate.updates = some bittt_node_rpmpppmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpppmppStage0CutData1 ++ (bittt_node_rpmpppmppStage0CutData2 ++ (bittt_node_rpmpppmppStage0CutData3 ++ (bittt_node_rpmpppmppStage0CutData4 ++ (bittt_node_rpmpppmppStage0CutData5 ++ (bittt_node_rpmpppmppStage0CutData6 ++ (bittt_node_rpmpppmppStage0CutData7 ++ (bittt_node_rpmpppmppStage0CutData8 ++ (bittt_node_rpmpppmppStage0CutData9 ++ (bittt_node_rpmpppmppStage0CutData10 ++ (bittt_node_rpmpppmppStage0CutData11 ++ (bittt_node_rpmpppmppStage0CutData12 ++ (bittt_node_rpmpppmppStage0CutData13 ++ (bittt_node_rpmpppmppStage0CutData14 ++ (bittt_node_rpmpppmppStage0CutData15 ++ (bittt_node_rpmpppmppStage0CutData16 ++ (bittt_node_rpmpppmppStage0CutData17 ++ (bittt_node_rpmpppmppStage0CutData18 ++ (bittt_node_rpmpppmppStage0CutData19 ++ (bittt_node_rpmpppmppStage0CutData20 ++ (bittt_node_rpmpppmppStage0CutData21 ++ (bittt_node_rpmpppmppStage0CutData22)))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpppmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpppmppStage0CutBox22 = bittt_node_rpmpppmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0Input updates = some bittt_node_rpmpppmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut20_checked (fastRefineBox_compose bittt_node_rpmpppmppStage0Cut21_checked (bittt_node_rpmpppmppStage0Cut22_checked)))))))))))))))))))))))

theorem bittt_node_rpmpppmppStage0Coordinate_checked :
    bittt_node_rpmpppmppStage0.coordinate.check .bittt bittt_node_rpmpppmppStage0Input bittt_node_rpmpppmppStage0Facts6 bittt_node_rpmpppmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpppmppStage0Factors_checked bittt_node_rpmpppmppStage0Cuts_checked

theorem bittt_node_rpmpppmppStage0_checked : bittt_node_rpmpppmppStage0.check .bittt bittt_node_rpmpppmppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpppmppStage0Signs_checked bittt_node_rpmpppmppStage0Area_checked (bittt_node_rpmpppmppStage0Records_eq ▸ bittt_node_rpmpppmppStage0Coordinate_checked)

def bittt_node_rpmpppmppEndInput : Box := [((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (392827) 500000), (mkRat (446501) 500000)), ((mkRat (179681) 500000), (mkRat (15871) 40000)), ((mkRat (10149) 100000), (mkRat (153963) 1000000)), ((mkRat (30297) 62500), (mkRat (65113) 125000)), ((mkRat (10149) 100000), (mkRat (62071) 500000)), ((mkRat (686313) 1000000), (mkRat (103833) 125000)), ((mkRat (36699) 100000), (mkRat (225911) 500000)), ((mkRat (208971) 250000), (mkRat (17911) 20000)), ((mkRat (202841) 250000), (mkRat (218147) 250000)), ((mkRat (18859) 31250), (mkRat (75901) 100000)), ((mkRat (475931) 500000), 1), ((mkRat (216597) 500000), (mkRat (16247) 25000)), ((mkRat (81799) 125000), (mkRat (849459) 1000000))]

def bittt_node_rpmpppmppEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpppmppEndSignData1 : List SignStep := (bittt_node_rpmpppmppEnd.signs.drop 0).take 8
def bittt_node_rpmpppmppEndFacts1 : List SFact := bittt_node_rpmpppmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppEndFacts0
theorem bittt_node_rpmpppmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts0 bittt_node_rpmpppmppEndSignData1 = some bittt_node_rpmpppmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpppmppEndSignData2 : List SignStep := (bittt_node_rpmpppmppEnd.signs.drop 8).take 8
def bittt_node_rpmpppmppEndFacts2 : List SFact := bittt_node_rpmpppmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppEndFacts1
theorem bittt_node_rpmpppmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts1 bittt_node_rpmpppmppEndSignData2 = some bittt_node_rpmpppmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpppmppEndSignData3 : List SignStep := (bittt_node_rpmpppmppEnd.signs.drop 16).take 8
def bittt_node_rpmpppmppEndFacts3 : List SFact := bittt_node_rpmpppmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppEndFacts2
theorem bittt_node_rpmpppmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts2 bittt_node_rpmpppmppEndSignData3 = some bittt_node_rpmpppmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpppmppEndSignData4 : List SignStep := (bittt_node_rpmpppmppEnd.signs.drop 24).take 8
def bittt_node_rpmpppmppEndFacts4 : List SFact := bittt_node_rpmpppmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppEndFacts3
theorem bittt_node_rpmpppmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts3 bittt_node_rpmpppmppEndSignData4 = some bittt_node_rpmpppmppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpppmppEndSignData5 : List SignStep := (bittt_node_rpmpppmppEnd.signs.drop 32).take 8
def bittt_node_rpmpppmppEndFacts5 : List SFact := bittt_node_rpmpppmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppEndFacts4
theorem bittt_node_rpmpppmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts4 bittt_node_rpmpppmppEndSignData5 = some bittt_node_rpmpppmppEndFacts5 := by
  decide +kernel

def bittt_node_rpmpppmppEndSignData6 : List SignStep := (bittt_node_rpmpppmppEnd.signs.drop 40).take 8
def bittt_node_rpmpppmppEndFacts6 : List SFact := bittt_node_rpmpppmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppEndFacts5
theorem bittt_node_rpmpppmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts5 bittt_node_rpmpppmppEndSignData6 = some bittt_node_rpmpppmppEndFacts6 := by
  decide +kernel

def bittt_node_rpmpppmppEndSignData7 : List SignStep := (bittt_node_rpmpppmppEnd.signs.drop 48).take 2
def bittt_node_rpmpppmppEndFacts7 : List SFact := bittt_node_rpmpppmppEndSignData7.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppmppEndFacts6
theorem bittt_node_rpmpppmppEndSigns7_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts6 bittt_node_rpmpppmppEndSignData7 = some bittt_node_rpmpppmppEndFacts7 := by
  decide +kernel

theorem bittt_node_rpmpppmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts0 bittt_node_rpmpppmppEnd.signs = some bittt_node_rpmpppmppEndFacts7 := by
  let chunks := bittt_node_rpmpppmppEndSignData1 ++ (bittt_node_rpmpppmppEndSignData2 ++ (bittt_node_rpmpppmppEndSignData3 ++ (bittt_node_rpmpppmppEndSignData4 ++ (bittt_node_rpmpppmppEndSignData5 ++ (bittt_node_rpmpppmppEndSignData6 ++ (bittt_node_rpmpppmppEndSignData7))))))
  have hSteps : chunks = bittt_node_rpmpppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppmppEndInput bittt_node_rpmpppmppEndFacts0 steps = some bittt_node_rpmpppmppEndFacts7)
    hSteps (replaySigns_compose bittt_node_rpmpppmppEndSigns1_checked (replaySigns_compose bittt_node_rpmpppmppEndSigns2_checked (replaySigns_compose bittt_node_rpmpppmppEndSigns3_checked (replaySigns_compose bittt_node_rpmpppmppEndSigns4_checked (replaySigns_compose bittt_node_rpmpppmppEndSigns5_checked (replaySigns_compose bittt_node_rpmpppmppEndSigns6_checked (bittt_node_rpmpppmppEndSigns7_checked)))))))

theorem bittt_node_rpmpppmppEnd_checked : bittt_node_rpmpppmppEnd.check .bittt bittt_node_rpmpppmppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmpppmppEndSigns_checked
  decide +kernel

def bittt_node_rpmpppmpp : Branch :=
  .refine bittt_node_rpmpppmppStage0 (.geometry bittt_node_rpmpppmppEnd)

theorem bittt_node_rpmpppmpp_checked : bittt_node_rpmpppmpp.check .bittt [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmpppmppStage0.check .bittt bittt_node_rpmpppmppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmpppmppEnd.check .bittt bittt_node_rpmpppmppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpppmppStage0_checked, bittt_node_rpmpppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
