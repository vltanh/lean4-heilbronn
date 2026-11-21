module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmppppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmppppmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (8442165941) 113375000000)),
    .box (0, 3, 9) true ((mkRat (-97454479727) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-6876466187) 45350000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 6, 8) true ((mkRat (20065727739) 250000000000)),
    .box (2, 7, 9) true ((mkRat (46393070529) 500000000000)),
    .box (3, 5, 8) false ((mkRat (7565849117) 250000000000)),
    .box (4, 5, 7) true ((mkRat (15815585669) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (42686751781) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813278341) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47734427) 50000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953336227) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813398077) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (37776600279) 50000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (362455067149) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (15556862917) 22675000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (805870463) 1250000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (64328282887) 100000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (1407116107) 6250000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [51, 40, 18], ⟨areaIndex (0, 4, 9), false, ((mkRat (581337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [5, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (512011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 1, 9, 0, 47], ⟨areaIndex (0, 1, 8), true, ((mkRat (13021) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [61, 12, 62, 11, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (2377) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [5, 13, 7, 11, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (124827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [8, 12, 9, 11, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (14971) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [27, 64, 31, 4, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (130521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (74473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 8, 40, 4, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 18, 40, 7, 60], ⟨areaIndex (3, 7, 9), true, ((mkRat (19457) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [22, 14, 31, 61, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (3159) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [26, 14, 31, 8, 27, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (121899) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [32, 19, 69, 12, 33, 17, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (123877) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [37, 19, 40, 15, 38, 17, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (47849) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 29, 17, 26, 12, 28, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 28, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (162619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [70, 63, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (18073) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [34, 66, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (316521) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [71, 65, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (334667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 51, 68], ⟨areaIndex (0, 7, 9), false, ((mkRat (661277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [41, 68, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (19253) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 72], ⟨areaIndex (0, 7, 9), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 70], ⟨areaIndex (1, 3, 5), true, ((mkRat (17943) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 69, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (42707) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 75, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (348619) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 73], ⟨areaIndex (4, 6, 7), true, ((mkRat (140849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 83, 64, 63, 68, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (15431) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 66, 76, 4, 67], ⟨areaIndex (3, 4, 6), true, ((mkRat (97379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 23, 66, 76, 68, 24, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (102863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 88, 78, 66, 6, 85], ⟨areaIndex (3, 6, 8), true, ((mkRat (114069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [50, 33, 13, 64, 81, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 35, 16, 66, 81, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 82, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (27523) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [53, 91, 12, 11, 49, 36], ⟨areaIndex (3, 5, 8), false, ((mkRat (177053) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [53, 91, 12, 11, 51, 39], ⟨areaIndex (4, 5, 7), false, ((mkRat (707193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [79, 72, 13, 11, 77, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (35529) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [79, 72, 13, 11, 47, 84, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (325691) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [97, 71, 31, 88, 4, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (70449) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [56, 40, 69, 30, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (52463) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 34, 31, 75, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (51521) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [94, 43, 90, 31, 56, 95, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (608183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [58, 44, 41, 87, 84, 32, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (77919) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 87, 86, 42, 92], ⟨areaIndex (6, 7, 9), true, ((mkRat (31241) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [101, 103, 40, 89, 51, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (632097) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [34, 98, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (163449) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [88, 31, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (156139) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 102, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (170919) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 87, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (38681) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 103], ⟨areaIndex (4, 6, 7), true, ((mkRat (320827) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 100], ⟨areaIndex (4, 6, 8), true, ((mkRat (59781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [105, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (64563) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [6, 1, 80, 0, 47], ⟨areaIndex (0, 1, 8), true, ((mkRat (83667) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [96, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (7339) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 96, 80, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (69479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [105, 13, 7, 11, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (37551) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [67, 98, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (3957) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [117, 116, 31, 4, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (142463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 93], ⟨areaIndex (1, 3, 4), true, ((mkRat (157301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 82, 40, 7, 93], ⟨areaIndex (3, 7, 9), true, ((mkRat (42401) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [83, 14, 31, 112, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (102527) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [107, 14, 31, 8, 117, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (63191) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [122, 106, 111, 11, 109, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (106039) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [32, 19, 120, 12, 33, 106, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (73317) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 85, 106, 107, 12, 108, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (175723) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 108, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (168749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [121, 114, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (312951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [34, 118, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (328463) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [122, 115, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (17917) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 125], ⟨areaIndex (0, 7, 8), true, ((mkRat (361723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 124], ⟨areaIndex (0, 7, 9), true, ((mkRat (166317) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 121], ⟨areaIndex (1, 3, 5), true, ((mkRat (288527) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 120, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (88901) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 126, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (354749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 132, 116, 114, 68, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (123601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 118, 127, 4, 119], ⟨areaIndex (3, 4, 6), true, ((mkRat (25087) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 136, 129, 118, 6, 134], ⟨areaIndex (3, 6, 8), true, ((mkRat (30307) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [99, 33, 13, 116, 130, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (182317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 118, 130, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (30693) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 131, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (527703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [104, 124, 13, 11, 128, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (75217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [104, 124, 13, 11, 47, 133, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (126727) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [104, 124, 13, 11, 51, 59], ⟨areaIndex (4, 5, 7), false, ((mkRat (352967) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [142, 122, 31, 136, 4, 141], ⟨areaIndex (0, 3, 6), true, ((mkRat (146827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [142, 122, 31, 136, 133, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (96377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 145, 31, 126, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (103927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [94, 123, 137, 31, 56, 143, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (607881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 135, 110, 42, 139], ⟨areaIndex (6, 7, 9), true, ((mkRat (131657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [147, 148, 40, 89, 51, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (315969) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [145, 144, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (84051) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (368317) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [136, 31, 122], ⟨areaIndex (3, 4, 5), true, ((mkRat (31973) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 145, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (282377) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 135, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (309601) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 148], ⟨areaIndex (4, 6, 7), true, ((mkRat (2047) 6250))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (29979) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [150, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (517377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [141, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (6017) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 141, 80, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (142313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [150, 13, 7, 11, 149], ⟨areaIndex (0, 3, 5), true, ((mkRat (151611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [119, 144, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (20207) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [161, 160, 31, 4, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (73589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [133, 31, 161, 153, 142], ⟨areaIndex (3, 6, 7), true, ((mkRat (48609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 140], ⟨areaIndex (1, 3, 4), true, ((mkRat (32817) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 131, 40, 7, 140], ⟨areaIndex (3, 7, 9), true, ((mkRat (180929) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [132, 14, 31, 157, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (102791) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [152, 14, 31, 8, 161, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (5099) 40000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [167, 151, 156, 11, 154, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (13587) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [153, 19, 165, 12, 33, 151, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (15277) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 134, 151, 152, 12, 133, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (46357) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 133, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (42523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [166, 158, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (316131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [163, 162, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (84349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [167, 159, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (90697) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 170], ⟨areaIndex (0, 7, 8), true, ((mkRat (92857) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 169], ⟨areaIndex (0, 7, 9), true, ((mkRat (33877) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 166], ⟨areaIndex (1, 3, 5), true, ((mkRat (288791) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 165, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (366929) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 171, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (89023) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 163, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (141609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 177, 160, 158, 68, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (123629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 162, 172, 4, 164], ⟨areaIndex (3, 4, 6), true, ((mkRat (102089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 182, 174, 162, 6, 179], ⟨areaIndex (3, 6, 8), true, ((mkRat (62167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [99, 33, 13, 160, 175, 36, 45], ⟨areaIndex (5, 7, 8), true, ((mkRat (185543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 162, 175, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (123847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 176, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (521567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [149, 169, 13, 11, 173, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (75893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [149, 169, 13, 11, 47, 178, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (315939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [149, 169, 13, 11, 51, 59], ⟨areaIndex (4, 5, 7), false, ((mkRat (44117) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [188, 167, 31, 182, 4, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (36967) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [188, 167, 31, 182, 178, 180], ⟨areaIndex (3, 6, 7), true, ((mkRat (49881) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 191, 31, 171, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (2603) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [94, 168, 183, 31, 56, 189, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (607827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 181, 155, 42, 185], ⟨areaIndex (6, 7, 9), true, ((mkRat (132833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [193, 194, 40, 89, 51, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (631909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [191, 190, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (34063) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [11, 12, 184], ⟨areaIndex (0, 7, 8), true, ((mkRat (371543) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [182, 31, 167], ⟨areaIndex (3, 4, 5), true, ((mkRat (80641) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 191, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (142881) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 181, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (309629) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 194], ⟨areaIndex (4, 6, 7), true, ((mkRat (41087) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 192], ⟨areaIndex (4, 6, 8), true, ((mkRat (299983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [196, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (16181) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [187, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (60407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 187, 80, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (142859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [196, 13, 7, 11, 195], ⟨areaIndex (0, 3, 5), true, ((mkRat (152269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [164, 190, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (51101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [207, 206, 31, 4, 188], ⟨areaIndex (0, 3, 6), true, ((mkRat (73987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [178, 31, 207, 199, 188], ⟨areaIndex (3, 6, 7), true, ((mkRat (1566) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 186], ⟨areaIndex (1, 3, 4), true, ((mkRat (33203) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 176, 40, 7, 186], ⟨areaIndex (3, 7, 9), true, ((mkRat (23019) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [177, 14, 31, 203, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (102869) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [198, 14, 31, 8, 207, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (127933) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [213, 197, 202, 11, 200, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (6833) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [199, 19, 211, 12, 33, 197, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (38589) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 179, 197, 198, 12, 178, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (188719) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 178, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (171197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [212, 204, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (316683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [209, 208, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (170599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [213, 205, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (22737) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 216], ⟨areaIndex (0, 7, 8), true, ((mkRat (374719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 215], ⟨areaIndex (0, 7, 9), true, ((mkRat (85089) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 212], ⟨areaIndex (1, 3, 5), true, ((mkRat (288869) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 211, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (46269) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 217, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (357197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 209, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (17889) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 223, 206, 204, 68, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (123637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 208, 218, 4, 210], ⟨areaIndex (3, 4, 6), true, ((mkRat (20501) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 228, 220, 208, 6, 225], ⟨areaIndex (3, 6, 8), true, ((mkRat (31269) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 208, 221, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (31053) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 222, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (519981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [195, 215, 13, 11, 219, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (152353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [195, 215, 13, 11, 47, 224, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (157847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [195, 215, 13, 11, 51, 59], ⟨areaIndex (4, 5, 7), false, ((mkRat (35293) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [233, 213, 31, 228, 4, 232], ⟨areaIndex (0, 3, 6), true, ((mkRat (5927) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [233, 213, 31, 228, 224, 226], ⟨areaIndex (3, 6, 7), true, ((mkRat (100989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 236, 31, 217, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (2607) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [94, 214, 229, 31, 56, 234, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (303907) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 227, 201, 42, 230], ⟨areaIndex (6, 7, 9), true, ((mkRat (133073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [238, 239, 40, 89, 51, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (315951) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [236, 235, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (85541) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [228, 31, 213], ⟨areaIndex (3, 4, 5), true, ((mkRat (161719) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 236, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (286989) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 227, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (309637) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 239], ⟨areaIndex (4, 6, 7), true, ((mkRat (41117) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 237], ⟨areaIndex (4, 6, 8), true, ((mkRat (300143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [241, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (32371) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [232, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (30253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 232, 80, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (143087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [241, 13, 7, 11, 240], ⟨areaIndex (0, 3, 5), true, ((mkRat (152497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [210, 235, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (51269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [251, 250, 31, 4, 233], ⟨areaIndex (0, 3, 6), true, ((mkRat (74103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [224, 31, 251, 243, 233], ⟨areaIndex (3, 6, 7), true, ((mkRat (12641) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 231], ⟨areaIndex (1, 3, 4), true, ((mkRat (83261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 222, 40, 7, 231], ⟨areaIndex (3, 7, 9), true, ((mkRat (184997) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [223, 14, 31, 247, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (51447) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [242, 14, 31, 8, 251, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (128071) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [257, 221, 246, 11, 244, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (4393) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [243, 19, 255, 12, 33, 221, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (77743) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 225, 221, 242, 12, 224, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (190489) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 224, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (171511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [256, 248, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (158453) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [253, 252, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (171167) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [257, 249, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (182079) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 260], ⟨areaIndex (0, 7, 8), true, ((mkRat (376489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 259], ⟨areaIndex (0, 7, 9), true, ((mkRat (170743) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 256], ⟨areaIndex (1, 3, 5), true, ((mkRat (144447) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 255, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (370997) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 261, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (357511) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 253, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (35891) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 267, 250, 248, 68, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (3091) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 252, 262, 4, 254], ⟨areaIndex (3, 4, 6), true, ((mkRat (51309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 272, 264, 252, 6, 269], ⟨areaIndex (3, 6, 8), true, ((mkRat (25057) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 252, 265, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (15551) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 266, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (518851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [240, 259, 13, 11, 263, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (76261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [240, 259, 13, 11, 47, 268, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (631259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [240, 259, 13, 11, 51, 59], ⟨areaIndex (4, 5, 7), false, ((mkRat (705857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [277, 257, 31, 272, 4, 276], ⟨areaIndex (0, 3, 6), true, ((mkRat (7413) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [277, 257, 31, 272, 268, 270], ⟨areaIndex (3, 6, 7), true, ((mkRat (25333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 280, 31, 261, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (4173) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [94, 258, 273, 31, 56, 278, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (607811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 271, 245, 42, 274], ⟨areaIndex (6, 7, 9), true, ((mkRat (66573) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [282, 283, 40, 89, 51, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (631901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [280, 279, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (5353) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [272, 31, 257], ⟨areaIndex (3, 4, 5), true, ((mkRat (323689) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 280, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (71833) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 271, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (7741) 25000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 283], ⟨areaIndex (4, 6, 7), true, ((mkRat (329009) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 281], ⟨areaIndex (4, 6, 8), true, ((mkRat (75047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [285, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (517977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [276, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (7567) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 276, 80, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (35789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [285, 13, 7, 11, 284], ⟨areaIndex (0, 3, 5), true, ((mkRat (1907) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [254, 279, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (102627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [295, 294, 31, 4, 277], ⟨areaIndex (0, 3, 6), true, ((mkRat (37067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [268, 31, 295, 287, 277], ⟨areaIndex (3, 6, 7), true, ((mkRat (10137) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 275], ⟨areaIndex (1, 3, 4), true, ((mkRat (41721) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 266, 40, 7, 275], ⟨areaIndex (3, 7, 9), true, ((mkRat (92801) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [267, 14, 31, 291, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (51451) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [286, 14, 31, 8, 295, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (12811) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [301, 265, 290, 11, 288, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (55041) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [287, 19, 299, 12, 33, 265, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (2439) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 269, 265, 286, 12, 268, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (19127) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 268, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (171593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [300, 292, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (158487) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [297, 296, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (171319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [301, 293, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (182133) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 304], ⟨areaIndex (0, 7, 8), true, ((mkRat (37727) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 303], ⟨areaIndex (0, 7, 9), true, ((mkRat (21381) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 300], ⟨areaIndex (1, 3, 5), true, ((mkRat (144451) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 299, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (185801) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 305, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (357593) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 297, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (28737) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 296, 306, 4, 298], ⟨areaIndex (3, 4, 6), true, ((mkRat (51341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 315, 308, 296, 6, 313], ⟨areaIndex (3, 6, 8), true, ((mkRat (25073) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 296, 309, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (62247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 310, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (518241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [284, 303, 13, 11, 307, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (152567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [284, 303, 13, 11, 47, 312, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (63117) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [320, 301, 31, 315, 4, 319], ⟨areaIndex (0, 3, 6), true, ((mkRat (9269) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [320, 301, 31, 315, 312, 314], ⟨areaIndex (3, 6, 7), true, ((mkRat (1586) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [94, 302, 316, 31, 56, 278, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (60781) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 271, 289, 42, 317], ⟨areaIndex (6, 7, 9), true, ((mkRat (133173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [323, 324, 40, 89, 51, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (6319) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [322, 321, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (42851) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [315, 31, 301], ⟨areaIndex (3, 4, 5), true, ((mkRat (20237) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 322, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (17969) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 324], ⟨areaIndex (4, 6, 7), true, ((mkRat (82259) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [326, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (517997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [319, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (121087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [326, 13, 7, 11, 325], ⟨areaIndex (0, 3, 5), true, ((mkRat (9537) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [298, 321, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (3209) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [333, 332, 31, 4, 320], ⟨areaIndex (0, 3, 6), true, ((mkRat (148309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [312, 31, 333, 328, 320], ⟨areaIndex (3, 6, 7), true, ((mkRat (101529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 318], ⟨areaIndex (1, 3, 4), true, ((mkRat (167081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 310, 40, 7, 318], ⟨areaIndex (3, 7, 9), true, ((mkRat (18593) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [311, 14, 31, 330, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (20581) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [327, 14, 31, 8, 333, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (128129) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [328, 19, 337, 12, 33, 309, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (156373) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 313, 309, 327, 12, 312, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (191629) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 312, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (42913) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [338, 331, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (4953) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [335, 334, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (171419) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 341], ⟨areaIndex (0, 7, 8), true, ((mkRat (377629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 340], ⟨areaIndex (0, 7, 9), true, ((mkRat (342373) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 338], ⟨areaIndex (1, 3, 5), true, ((mkRat (57781) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 337, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (37193) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 342, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (89413) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 335, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (287529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 347, 332, 331, 68, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (123641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 334, 343, 4, 336], ⟨areaIndex (3, 4, 6), true, ((mkRat (51359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 334, 345, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (62267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 346, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (129491) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [325, 340, 13, 11, 344, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (38149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [325, 340, 13, 11, 47, 348, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (631121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [356, 339, 31, 352, 4, 355], ⟨areaIndex (0, 3, 6), true, ((mkRat (148329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [356, 339, 31, 352, 348, 350], ⟨areaIndex (3, 6, 7), true, ((mkRat (101603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 358, 31, 342, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (20869) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 351, 329, 42, 353], ⟨areaIndex (6, 7, 9), true, ((mkRat (2081) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [358, 357, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (85733) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [352, 31, 339], ⟨areaIndex (3, 4, 5), true, ((mkRat (323847) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 358, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (287603) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [41, 351, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (309641) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 360], ⟨areaIndex (4, 6, 7), true, ((mkRat (329047) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 359], ⟨areaIndex (4, 6, 8), true, ((mkRat (18763) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [361, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (64751) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [355, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (60549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 355, 80, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (28637) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [361, 13, 7, 11, 325], ⟨areaIndex (0, 3, 5), true, ((mkRat (15261) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [336, 357, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (51361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [371, 370, 31, 4, 356], ⟨areaIndex (0, 3, 6), true, ((mkRat (37083) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [348, 31, 371, 363, 356], ⟨areaIndex (3, 6, 7), true, ((mkRat (101617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 354], ⟨areaIndex (1, 3, 4), true, ((mkRat (16717) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 346, 40, 7, 354], ⟨areaIndex (3, 7, 9), true, ((mkRat (186079) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [347, 14, 31, 367, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (51453) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [362, 14, 31, 8, 371, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (128139) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [377, 345, 366, 11, 364, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (110249) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [363, 19, 375, 12, 33, 345, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (78251) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 349, 345, 362, 12, 348, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (47951) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 348, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (42921) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 372, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (189667) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [376, 368, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (79251) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [373, 372, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (342949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [377, 369, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (91081) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 380], ⟨areaIndex (0, 7, 8), true, ((mkRat (94451) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 379], ⟨areaIndex (0, 7, 9), true, ((mkRat (171251) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 376], ⟨areaIndex (1, 3, 5), true, ((mkRat (144453) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 375, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (372079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 381, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (89421) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 373, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (287617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 372, 383, 4, 374], ⟨areaIndex (3, 4, 6), true, ((mkRat (20547) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, false⟩, [382, 376, 10, 368, 2, 20, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (579) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [47, 392, 385, 372, 6, 390], ⟨areaIndex (3, 6, 8), true, ((mkRat (62719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 372, 386, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (62277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 387, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (103567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [325, 379, 13, 11, 384, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (152613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [325, 379, 13, 11, 47, 389, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (631099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [398, 377, 31, 392, 4, 397], ⟨areaIndex (0, 3, 6), true, ((mkRat (148341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [398, 377, 31, 392, 389, 391], ⟨areaIndex (3, 6, 7), true, ((mkRat (2033) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 400, 31, 381, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (2087) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [94, 378, 394, 31, 56, 278, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (9497) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 351, 365, 42, 395], ⟨areaIndex (6, 7, 9), true, ((mkRat (13319) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [402, 403, 40, 89, 51, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (631899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [400, 399, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (342991) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [392, 31, 377], ⟨areaIndex (3, 4, 5), true, ((mkRat (161937) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 400, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (5753) 20000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 403], ⟨areaIndex (4, 6, 7), true, ((mkRat (329053) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 401], ⟨areaIndex (4, 6, 8), true, ((mkRat (300213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [405, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (259007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [397, 113, 0, 12, 49], ⟨areaIndex (0, 1, 5), true, ((mkRat (7569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [405, 13, 7, 11, 404], ⟨areaIndex (0, 3, 5), true, ((mkRat (152619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [374, 399, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (102737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [413, 412, 31, 4, 398], ⟨areaIndex (0, 3, 6), true, ((mkRat (74171) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [390, 414, 413, 6, 47], ⟨areaIndex (3, 6, 8), true, ((mkRat (31361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [389, 31, 413, 407, 398], ⟨areaIndex (3, 6, 7), true, ((mkRat (101657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 396], ⟨areaIndex (1, 3, 4), true, ((mkRat (41803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 387, 40, 7, 396], ⟨areaIndex (3, 7, 9), true, ((mkRat (186149) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [388, 14, 31, 410, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (102907) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [406, 14, 31, 8, 413, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (8009) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [420, 386, 409, 11, 364, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (4411) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [407, 19, 418, 12, 33, 386, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (39141) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [11, 390, 386, 406, 12, 389, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (11993) 62500))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 389, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (171699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [419, 411, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (317011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [416, 414, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (342999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [11, 12, 423], ⟨areaIndex (0, 7, 8), true, ((mkRat (11809) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [11, 13, 422], ⟨areaIndex (0, 7, 9), true, ((mkRat (85641) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 23, 419], ⟨areaIndex (1, 3, 5), true, ((mkRat (288907) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 418, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (372149) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 416, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (287657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [31, 415, 421], ⟨areaIndex (3, 5, 8), true, ((mkRat (328719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 414, 425, 4, 417], ⟨areaIndex (3, 4, 6), true, ((mkRat (102743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [49, 432, 12, 412, 0, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (60553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [49, 432, 12, 412, 4, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (28639) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [99, 35, 16, 414, 427, 36, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (124563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [51, 40, 428, 68, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (517773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [404, 422, 13, 11, 426, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (7631) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [404, 422, 13, 11, 47, 430, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (39443) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [439, 420, 31, 433, 4, 438], ⟨areaIndex (0, 3, 6), true, ((mkRat (74173) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [439, 420, 31, 433, 430, 431], ⟨areaIndex (3, 6, 7), true, ((mkRat (12709) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [57, 42, 441, 31, 424, 44, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (3261) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [58, 44, 41, 351, 408, 42, 436], ⟨areaIndex (6, 7, 9), true, ((mkRat (16649) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [441, 440, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (171509) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [433, 31, 420], ⟨areaIndex (3, 4, 5), true, ((mkRat (323887) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 441, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (35959) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 89, 443], ⟨areaIndex (4, 6, 7), true, ((mkRat (65811) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [41, 89, 442], ⟨areaIndex (4, 6, 8), true, ((mkRat (60043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [444, 1, 8, 0, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (518017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [444, 13, 7, 11, 404], ⟨areaIndex (0, 3, 5), true, ((mkRat (152623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [417, 440, 23, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (12843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [451, 450, 31, 4, 439], ⟨areaIndex (0, 3, 6), true, ((mkRat (148347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [430, 31, 451, 446, 439], ⟨areaIndex (3, 6, 7), true, ((mkRat (4067) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 1, 24, 4, 437], ⟨areaIndex (1, 3, 4), true, ((mkRat (2613) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [30, 428, 40, 7, 437], ⟨areaIndex (3, 7, 9), true, ((mkRat (93091) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [429, 14, 31, 449, 23, 11, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (25727) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [445, 14, 31, 8, 451, 11, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (64073) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [457, 427, 448, 11, 364, 14, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (110287) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [446, 19, 455, 12, 33, 427, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (78297) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [454, 3, 4, 21, 1, 393, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (104261) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [6, 40, 19, 430, 7, 39, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (85853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [456, 434, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (158507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [460, 3, 435], ⟨areaIndex (0, 2, 4), true, ((mkRat (42557) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [12, 10, 458], ⟨areaIndex (0, 6, 8), true, ((mkRat (296287) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 455, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (186091) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 461, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (178853) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 453, 42], ⟨areaIndex (3, 5, 7), true, ((mkRat (11507) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [40, 351, 459], ⟨areaIndex (4, 5, 7), true, ((mkRat (74647) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 23, 452, 462, 4, 454], ⟨areaIndex (3, 4, 6), true, ((mkRat (102747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [404, 459, 13, 11, 47, 465, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (631083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [470, 457, 31, 469, 465, 467], ⟨areaIndex (3, 6, 7), true, ((mkRat (101683) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 463 (0, 2, 4) true, [((mkRat (-42557) 125000), []), (1, [1])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 465 (3, 4, 7) false, [((mkRat (-686091) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 466 (3, 4, 8) false, [((mkRat (-678853) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 467 (3, 5, 7) false, [((mkRat (-11507) 40000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 471 (3, 6, 7) false, [((mkRat (-101683) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 461 (3, 8, 9) true, [((mkRat (-85853) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 468 (4, 5, 7) true, [((mkRat (-74647) 200000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 447 (4, 6, 7) true, [((mkRat (-65811) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 464 (0, 6, 8) true, [((mkRat (-296287) 1000000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 8 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (42557) 125000))⟩,
    ⟨1, 0, true, ((mkRat (347) 500))⟩,
    ⟨2, 9, true, ((mkRat (503343) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (487383) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (635467) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (221963) 250000))⟩,
    ⟨6, 12, false, ((mkRat (364407) 500000))⟩,
    ⟨7, 7, true, ((mkRat (219447) 1000000))⟩,
    ⟨8, 5, true, ((mkRat (185141) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (91617) 500000))⟩,
    ⟨10, 5, false, ((mkRat (144193) 250000))⟩,
    ⟨11, 7, false, ((mkRat (597607) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (403241) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (369663) 500000))⟩,
    ⟨14, 8, true, ((mkRat (74081) 100000))⟩,
    ⟨5, 6, false, ((mkRat (443451) 500000))⟩,
    ⟨7, 7, true, ((mkRat (109811) 500000))⟩,
    ⟨8, 5, true, ((mkRat (185229) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (183277) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (298449) 500000))⟩,
    ⟨12, 6, true, ((mkRat (403327) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (886807) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (54913) 250000))⟩,
    ⟨8, 5, true, ((mkRat (185251) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (22911) 125000))⟩,
    ⟨11, 7, false, ((mkRat (596887) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (403341) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (22911) 125000), (mkRat (635467) 1000000)), ((mkRat (185251) 1000000), (mkRat (144193) 250000)), ((mkRat (403341) 1000000), (mkRat (886807) 1000000)), ((mkRat (54913) 250000), (mkRat (596887) 1000000)), ((mkRat (74081) 100000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmppppmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (15980064033) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-48734676657) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-36992229887) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (34312557139) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-20312203783) 500000000000)),
    .box (1, 5, 9) true ((mkRat (676575229) 15625000000)),
    .box (1, 6, 8) true ((mkRat (34697104639) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (11518207659) 125000000000)),
    .box (3, 5, 8) false ((mkRat (6191297783) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-4751297861) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (20749874) 244140625)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (132861903) 500000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (7950117) 62500000))),
    (.floor (0, 1, 7) false, ((mkRat (25706107) 50000000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (81326467) 100000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (954673381) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953189101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (406698341) 500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (754679178631) 1000000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (362207181987) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (155466724771) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (2014113881) 3125000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (321481216173) 500000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (1407116107) 6250000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [28, 4, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (403487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [55, 44, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (58119) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 15, 10, 13, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (124913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 67, 35, 7, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (65309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (18623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 4, 27, 10, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (36463) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 20, 44, 10, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (9731) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [24, 16, 35, 3, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (101331) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [30, 16, 35, 11, 31, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (121901) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [36, 21, 71, 14, 37, 19, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (61941) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [41, 21, 44, 17, 42, 19, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (47849) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 34, 65, 10, 26, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (26909) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 33, 19, 30, 14, 32, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 32, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (40661) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [72, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (80383) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [38, 68, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (158309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 55, 76], ⟨areaIndex (0, 7, 9), false, ((mkRat (322459) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 77], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 74], ⟨areaIndex (0, 7, 9), true, ((mkRat (154941) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 72], ⟨areaIndex (1, 3, 5), true, ((mkRat (287331) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [78, 70, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (50187) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 71, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (5339) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 78, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (87161) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (140849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 84, 67, 2, 76, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (32033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 68, 79, 7, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (97399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [50, 25, 68, 79, 9, 85], ⟨areaIndex (3, 6, 8), true, ((mkRat (14623) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 25, 68, 79, 76, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (104371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [54, 37, 15, 67, 82, 40, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 39, 18, 68, 82, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 83, 76, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (137577) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [57, 93, 14, 13, 53, 40], ⟨areaIndex (3, 5, 8), false, ((mkRat (353961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [57, 93, 14, 13, 55, 43], ⟨areaIndex (4, 5, 7), false, ((mkRat (176701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [81, 74, 15, 13, 80, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (29147) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [81, 74, 15, 13, 51, 86, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (10043) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [99, 73, 35, 90, 7, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (71671) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 71, 34, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (56451) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [61, 44, 71, 34, 51, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (419703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 38, 35, 78, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (103049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [96, 47, 91, 35, 61, 97, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (608039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [63, 48, 45, 89, 86, 36, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (1247) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 89, 88, 46, 94], ⟨areaIndex (6, 7, 9), true, ((mkRat (125157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [104, 106, 44, 92, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (314779) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 101, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (102951) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [38, 100, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (164671) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 93], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [90, 35, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (3123) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 105, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (547) 1600))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 89, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (78533) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 92, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (10079) 31250))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 92, 103], ⟨areaIndex (4, 6, 8), true, ((mkRat (15021) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [109, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (258367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [98, 108, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (13047) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [109, 15, 10, 13, 107], ⟨areaIndex (0, 3, 5), true, ((mkRat (15117) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [69, 100, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (49647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 69, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (84701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [119, 118, 35, 7, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (144611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 95], ⟨areaIndex (1, 3, 4), true, ((mkRat (31469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 83, 44, 10, 95], ⟨areaIndex (3, 7, 9), true, ((mkRat (42413) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [84, 16, 35, 116, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (51291) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [111, 16, 35, 11, 119, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (126429) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [125, 110, 115, 13, 113, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (106677) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [36, 21, 123, 14, 37, 110, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (146641) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 34, 108, 10, 26, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (216197) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 87, 110, 111, 14, 112, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (21967) 125000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 112, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (168779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [124, 117, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (81513) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [38, 121, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (330611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 129], ⟨areaIndex (0, 7, 8), true, ((mkRat (45217) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 127], ⟨areaIndex (0, 7, 9), true, ((mkRat (332641) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 124], ⟨areaIndex (1, 3, 5), true, ((mkRat (144291) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [130, 120, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (431181) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 123, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (88913) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 130, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (354779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 135, 118, 117, 128, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (16069) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 121, 131, 7, 122], ⟨areaIndex (3, 4, 6), true, ((mkRat (100693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [50, 25, 121, 131, 9, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (25379) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 25, 121, 131, 128, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (104457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [102, 37, 15, 118, 133, 40, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (182321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 121, 133, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (122773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 134, 128, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (527549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [107, 127, 15, 13, 132, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (75679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [107, 127, 15, 13, 51, 137, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (126437) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [107, 127, 15, 13, 55, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (11013) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [147, 125, 35, 140, 7, 146], ⟨areaIndex (0, 3, 6), true, ((mkRat (147393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [147, 125, 35, 140, 137, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (48379) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 123, 34, 0, 1, 116], ⟨areaIndex (0, 1, 9), true, ((mkRat (7067) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 150, 35, 130, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (51967) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [96, 126, 141, 35, 61, 148, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (15189) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 139, 114, 46, 144], ⟨areaIndex (6, 7, 9), true, ((mkRat (16519) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [153, 154, 44, 142, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (39323) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 151, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (25759) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [150, 149, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (337151) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 143], ⟨areaIndex (0, 7, 8), true, ((mkRat (368321) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [140, 35, 125], ⟨areaIndex (3, 4, 5), true, ((mkRat (160061) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 150, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (141379) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 139, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (39319) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 142, 154], ⟨areaIndex (4, 6, 7), true, ((mkRat (329609) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 142, 152], ⟨areaIndex (4, 6, 8), true, ((mkRat (301391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [157, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (258733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [146, 156, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (132949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [157, 15, 10, 13, 155], ⟨areaIndex (0, 3, 5), true, ((mkRat (76209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [122, 149, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (10113) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 122, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (35051) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [167, 166, 35, 7, 147], ⟨areaIndex (0, 3, 6), true, ((mkRat (147667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [137, 35, 167, 160, 147], ⟨areaIndex (3, 6, 7), true, ((mkRat (6097) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 145], ⟨areaIndex (1, 3, 4), true, ((mkRat (164133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 134, 44, 10, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (180983) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [135, 16, 35, 164, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (102809) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [159, 16, 35, 11, 167, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (127533) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [174, 158, 163, 13, 161, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (7) 64))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [160, 21, 172, 14, 37, 158, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (9551) 62500))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 34, 156, 10, 26, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (43247) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 138, 158, 159, 14, 137, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (92791) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 137, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (170123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [173, 165, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (164379) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [170, 169, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (338219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 178], ⟨areaIndex (0, 7, 8), true, ((mkRat (185791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 176], ⟨areaIndex (0, 7, 9), true, ((mkRat (5294) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 173], ⟨areaIndex (1, 3, 5), true, ((mkRat (288809) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [179, 168, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (219189) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 172, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (366983) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 179, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (356123) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 170, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (8861) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 184, 166, 165, 177, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (128591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 169, 180, 7, 171], ⟨areaIndex (3, 4, 6), true, ((mkRat (3193) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [50, 25, 169, 180, 9, 185], ⟨areaIndex (3, 6, 8), true, ((mkRat (5171) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 25, 169, 180, 177, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (5223) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [102, 37, 15, 166, 182, 40, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (92797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 169, 182, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (15483) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 183, 177, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (260687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [155, 176, 15, 13, 181, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (2384) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [155, 176, 15, 13, 51, 186, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (39393) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [155, 176, 15, 13, 55, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (352339) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [197, 174, 35, 190, 7, 196], ⟨areaIndex (0, 3, 6), true, ((mkRat (14839) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [197, 174, 35, 190, 186, 188], ⟨areaIndex (3, 6, 7), true, ((mkRat (20023) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 172, 34, 0, 1, 164], ⟨areaIndex (0, 1, 9), true, ((mkRat (226239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 200, 35, 179, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (1627) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [96, 175, 191, 35, 61, 198, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (121499) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 189, 162, 46, 194], ⟨areaIndex (6, 7, 9), true, ((mkRat (33349) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [203, 204, 44, 192, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (78641) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 201, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (412239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [200, 199, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (68301) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 193], ⟨areaIndex (0, 7, 8), true, ((mkRat (185797) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [190, 35, 174], ⟨areaIndex (3, 4, 5), true, ((mkRat (322709) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 200, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (57223) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 189, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (314591) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 192, 204], ⟨areaIndex (4, 6, 7), true, ((mkRat (41357) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 192, 202], ⟨areaIndex (4, 6, 8), true, ((mkRat (75397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [207, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (4143) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [196, 206, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (13349) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [207, 15, 10, 13, 205], ⟨areaIndex (0, 3, 5), true, ((mkRat (9567) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [171, 199, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (20459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 171, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (180007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [217, 216, 35, 7, 197], ⟨areaIndex (0, 3, 6), true, ((mkRat (297) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [186, 35, 217, 210, 197], ⟨areaIndex (3, 6, 7), true, ((mkRat (20117) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 195], ⟨areaIndex (1, 3, 4), true, ((mkRat (166077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 183, 44, 10, 195], ⟨areaIndex (3, 7, 9), true, ((mkRat (46057) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [184, 16, 35, 214, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (51441) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [209, 16, 35, 11, 217, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (63981) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [224, 208, 213, 13, 211, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (110003) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [210, 21, 222, 14, 37, 208, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (30883) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 34, 206, 10, 26, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (108123) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 187, 208, 209, 14, 186, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (94399) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 186, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (42807) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [223, 215, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (82343) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [220, 219, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (68417) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 228], ⟨areaIndex (0, 7, 8), true, ((mkRat (187399) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 226], ⟨areaIndex (0, 7, 9), true, ((mkRat (68083) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 223], ⟨areaIndex (1, 3, 5), true, ((mkRat (144441) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [229, 218, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (88847) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 222, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (92557) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 229, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (89307) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 220, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (57317) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 234, 216, 215, 227, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (128603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 219, 230, 7, 221], ⟨areaIndex (3, 4, 6), true, ((mkRat (102601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [50, 25, 219, 230, 9, 235], ⟨areaIndex (3, 6, 8), true, ((mkRat (13051) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 25, 219, 230, 227, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (104461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 219, 232, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 233, 227, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (20791) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [205, 226, 15, 13, 231, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (153157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [205, 226, 15, 13, 51, 236, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (125957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [205, 226, 15, 13, 55, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (704663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [246, 224, 35, 240, 7, 245], ⟨areaIndex (0, 3, 6), true, ((mkRat (74353) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [246, 224, 35, 240, 236, 238], ⟨areaIndex (3, 6, 7), true, ((mkRat (1267) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 222, 34, 0, 1, 214], ⟨areaIndex (0, 1, 9), true, ((mkRat (56573) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 249, 35, 229, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [96, 225, 241, 35, 61, 247, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (607473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 239, 212, 46, 243], ⟨areaIndex (6, 7, 9), true, ((mkRat (8353) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [252, 253, 44, 242, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (125823) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 250, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (103073) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [249, 248, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (171533) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [240, 35, 224], ⟨areaIndex (3, 4, 5), true, ((mkRat (323563) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 249, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (898) 3125))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 239, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (314603) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 242, 253], ⟨areaIndex (4, 6, 7), true, ((mkRat (331109) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 242, 251], ⟨areaIndex (4, 6, 8), true, ((mkRat (75437) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [256, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (518021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [245, 255, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (133749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [256, 15, 10, 13, 254], ⟨areaIndex (0, 3, 5), true, ((mkRat (76653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [221, 248, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (20527) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 221, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (22671) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [265, 264, 35, 7, 246], ⟨areaIndex (0, 3, 6), true, ((mkRat (148739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [236, 35, 265, 258, 246], ⟨areaIndex (3, 6, 7), true, ((mkRat (101501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 244], ⟨areaIndex (1, 3, 4), true, ((mkRat (41647) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 233, 44, 10, 244], ⟨areaIndex (3, 7, 9), true, ((mkRat (185081) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [234, 16, 35, 262, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (102907) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [257, 16, 35, 11, 265, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (128099) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [272, 232, 261, 13, 259, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (13813) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [258, 21, 270, 14, 37, 232, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (38889) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 34, 255, 10, 26, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (54063) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 237, 232, 257, 14, 236, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (47643) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 236, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (34309) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [271, 263, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (41207) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [268, 267, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (8581) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 276], ⟨areaIndex (0, 7, 8), true, ((mkRat (94143) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 274], ⟨areaIndex (0, 7, 9), true, ((mkRat (85389) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 271], ⟨areaIndex (1, 3, 5), true, ((mkRat (288907) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [277, 266, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (445913) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 270, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (371081) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 277, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (71509) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 268, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (287501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 282, 264, 263, 275, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (4019) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 267, 278, 7, 269], ⟨areaIndex (3, 4, 6), true, ((mkRat (102717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [50, 25, 267, 278, 9, 283], ⟨areaIndex (3, 6, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 25, 267, 278, 275, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (52231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 267, 280, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 281, 275, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (259317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [254, 274, 15, 13, 279, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (153331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [254, 274, 15, 13, 51, 284, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (157413) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [254, 274, 15, 13, 55, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (704657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [294, 272, 35, 288, 7, 293], ⟨areaIndex (0, 3, 6), true, ((mkRat (74397) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [294, 272, 35, 288, 284, 286], ⟨areaIndex (3, 6, 7), true, ((mkRat (101709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 270, 34, 0, 1, 262], ⟨areaIndex (0, 1, 9), true, ((mkRat (226311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 297, 35, 277, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [96, 273, 289, 35, 61, 295, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (303733) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 287, 260, 46, 291], ⟨areaIndex (6, 7, 9), true, ((mkRat (33431) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [300, 301, 44, 290, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (62911) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 298, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (412311) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [297, 296, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (343503) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [288, 35, 272], ⟨areaIndex (3, 4, 5), true, ((mkRat (40477) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 297, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (287709) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 287, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (19663) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 290, 301], ⟨areaIndex (4, 6, 7), true, ((mkRat (165593) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 290, 299], ⟨areaIndex (4, 6, 8), true, ((mkRat (60359) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [304, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (259031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [293, 303, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (33457) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [304, 15, 10, 13, 302], ⟨areaIndex (0, 3, 5), true, ((mkRat (153371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [269, 296, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (51363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 269, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (7269) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [313, 312, 35, 7, 294], ⟨areaIndex (0, 3, 6), true, ((mkRat (148803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [284, 35, 313, 306, 294], ⟨areaIndex (3, 6, 7), true, ((mkRat (101747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 292], ⟨areaIndex (1, 3, 4), true, ((mkRat (83477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 281, 44, 10, 292], ⟨areaIndex (3, 7, 9), true, ((mkRat (185693) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [282, 16, 35, 310, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (51457) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [305, 16, 35, 11, 313, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (64069) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [320, 280, 309, 13, 307, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (110763) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [306, 21, 318, 14, 37, 280, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (19521) 125000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 34, 303, 10, 26, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (108127) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 285, 280, 305, 14, 284, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (191357) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 284, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (42907) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [319, 311, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (164871) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [316, 315, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (6871) 20000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 324], ⟨areaIndex (0, 7, 8), true, ((mkRat (377357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 322], ⟨areaIndex (0, 7, 9), true, ((mkRat (42771) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 319], ⟨areaIndex (1, 3, 5), true, ((mkRat (144457) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [325, 314, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (446353) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 318, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (371693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 325, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (89407) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 316, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (287747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 330, 312, 311, 323, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (128609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 315, 326, 7, 317], ⟨areaIndex (3, 4, 6), true, ((mkRat (51391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [50, 25, 315, 326, 9, 331], ⟨areaIndex (3, 6, 8), true, ((mkRat (1637) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 315, 328, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (15563) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 329, 323, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (259011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [302, 322, 15, 13, 327, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (76689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [302, 322, 15, 13, 51, 332, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (314779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [302, 322, 15, 13, 55, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (44041) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [341, 320, 35, 336, 7, 340], ⟨areaIndex (0, 3, 6), true, ((mkRat (3721) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [341, 320, 35, 336, 332, 334], ⟨areaIndex (3, 6, 7), true, ((mkRat (20377) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 318, 34, 0, 1, 310], ⟨areaIndex (0, 1, 9), true, ((mkRat (56579) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 344, 35, 325, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (20869) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [96, 321, 337, 35, 61, 342, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (121493) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 335, 308, 46, 338], ⟨areaIndex (6, 7, 9), true, ((mkRat (133753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [347, 348, 44, 290, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (629109) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 345, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (103079) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [344, 343, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (13749) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [336, 35, 320], ⟨areaIndex (3, 4, 5), true, ((mkRat (4049) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 344, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (57577) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 335, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (314609) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 290, 348], ⟨areaIndex (4, 6, 7), true, ((mkRat (66243) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 290, 346], ⟨areaIndex (4, 6, 8), true, ((mkRat (301807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [351, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (518083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [340, 350, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (133849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [351, 15, 10, 13, 349], ⟨areaIndex (0, 3, 5), true, ((mkRat (38351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [317, 343, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (25697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 317, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (90991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [360, 359, 35, 7, 341], ⟨areaIndex (0, 3, 6), true, ((mkRat (74423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [332, 35, 360, 353, 341], ⟨areaIndex (3, 6, 7), true, ((mkRat (10191) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 339], ⟨areaIndex (1, 3, 4), true, ((mkRat (167151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 329, 44, 10, 339], ⟨areaIndex (3, 7, 9), true, ((mkRat (93011) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [330, 16, 35, 357, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (51459) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [352, 16, 35, 11, 360, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (128157) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [367, 328, 356, 13, 354, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (110877) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [353, 21, 365, 14, 37, 328, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (156447) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 333, 328, 352, 14, 332, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (95859) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 332, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (21461) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [366, 358, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (329767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [363, 362, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (85939) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 370], ⟨areaIndex (0, 7, 8), true, ((mkRat (188859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 369], ⟨areaIndex (0, 7, 9), true, ((mkRat (342447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 366], ⟨areaIndex (1, 3, 5), true, ((mkRat (144459) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [371, 361, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (44667) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 365, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (186011) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 371, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (44711) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 363, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (28791) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 376, 359, 358, 323, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (12861) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 362, 372, 7, 364], ⟨areaIndex (3, 4, 6), true, ((mkRat (102819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [50, 25, 362, 372, 9, 377], ⟨areaIndex (3, 6, 8), true, ((mkRat (131027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 362, 374, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (1946) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 375, 323, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (517743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [349, 369, 15, 13, 373, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (153409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [349, 369, 15, 13, 51, 378, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (629509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [349, 369, 15, 13, 55, 64], ⟨areaIndex (4, 5, 7), false, ((mkRat (140931) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [387, 367, 35, 382, 7, 386], ⟨areaIndex (0, 3, 6), true, ((mkRat (74433) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [387, 367, 35, 382, 378, 380], ⟨areaIndex (3, 6, 7), true, ((mkRat (20397) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 365, 34, 0, 1, 357], ⟨areaIndex (0, 1, 9), true, ((mkRat (226319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [96, 368, 383, 35, 61, 388, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (75933) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 381, 355, 46, 384], ⟨areaIndex (6, 7, 9), true, ((mkRat (26753) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [392, 393, 44, 290, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (157277) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 391, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (412319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [390, 389, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (343851) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [382, 35, 367], ⟨areaIndex (3, 4, 5), true, ((mkRat (40497) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 390, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (57597) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 381, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (31461) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 290, 393], ⟨areaIndex (4, 6, 7), true, ((mkRat (331227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [396, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (103619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [386, 395, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (133863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [396, 15, 10, 13, 394], ⟨areaIndex (0, 3, 5), true, ((mkRat (153423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [364, 389, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (51411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 364, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (182119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [404, 403, 35, 7, 387], ⟨areaIndex (0, 3, 6), true, ((mkRat (148869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [378, 35, 404, 398, 387], ⟨areaIndex (3, 6, 7), true, ((mkRat (50999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 385], ⟨areaIndex (1, 3, 4), true, ((mkRat (167241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 375, 44, 10, 385], ⟨areaIndex (3, 7, 9), true, ((mkRat (46543) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [376, 16, 35, 401, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (2573) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [397, 16, 35, 11, 404, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (128167) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [398, 21, 409, 14, 37, 374, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (156577) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 34, 395, 10, 26, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (43251) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 379, 374, 397, 14, 378, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (95947) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 378, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (4293) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [25, 406, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (758131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [410, 402, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (329783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [407, 406, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (343867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [45, 413, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (80451) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 414], ⟨areaIndex (0, 7, 8), true, ((mkRat (188947) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 412], ⟨areaIndex (0, 7, 9), true, ((mkRat (342577) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 25, 410], ⟨areaIndex (1, 3, 5), true, ((mkRat (7223) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [415, 405, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (446839) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 409, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (93043) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 415, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (8943) 25000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 407, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (143999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 406, 417, 7, 408], ⟨areaIndex (3, 4, 6), true, ((mkRat (25709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, false⟩, [416, 410, 12, 402, 5, 22, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (14477) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 406, 420, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (31141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 421, 413, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (517613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [394, 412, 15, 13, 418, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (76713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [394, 412, 15, 13, 51, 424, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (314743) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [432, 411, 35, 427, 7, 431], ⟨areaIndex (0, 3, 6), true, ((mkRat (74439) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [432, 411, 35, 427, 424, 426], ⟨areaIndex (3, 6, 7), true, ((mkRat (102033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 44, 409, 34, 0, 1, 401], ⟨areaIndex (0, 1, 9), true, ((mkRat (2829) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 434, 35, 415, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (52179) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 381, 400, 46, 429], ⟨areaIndex (6, 7, 9), true, ((mkRat (133771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 435, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (2577) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [434, 433, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (343911) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [427, 35, 411], ⟨areaIndex (3, 4, 5), true, ((mkRat (324003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 434, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (288033) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 290, 437], ⟨areaIndex (4, 6, 7), true, ((mkRat (331233) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 290, 436], ⟨areaIndex (4, 6, 8), true, ((mkRat (15091) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [431, 438, 0, 14, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (13387) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [439, 15, 10, 13, 394], ⟨areaIndex (0, 3, 5), true, ((mkRat (19179) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [408, 433, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (102837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 408, 10, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (91091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [423, 433, 25, 9, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (65533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [446, 445, 35, 7, 432], ⟨areaIndex (0, 3, 6), true, ((mkRat (148879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [424, 35, 446, 441, 432], ⟨areaIndex (3, 6, 7), true, ((mkRat (102039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 430], ⟨areaIndex (1, 3, 4), true, ((mkRat (167283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 421, 44, 10, 430], ⟨areaIndex (3, 7, 9), true, ((mkRat (93121) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [440, 16, 35, 11, 446, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (32043) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [453, 420, 443, 13, 399, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (110957) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [441, 21, 452, 14, 37, 420, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (156639) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 425, 420, 440, 14, 424, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (191979) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 424, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (34347) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [410, 444, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (32979) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [450, 449, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (171959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 456], ⟨areaIndex (0, 7, 8), true, ((mkRat (377979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 455], ⟨areaIndex (0, 7, 9), true, ((mkRat (342639) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [457, 447, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (446917) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 452, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (186121) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 450, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (288039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [35, 448, 454], ⟨areaIndex (3, 5, 8), true, ((mkRat (335023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 449, 458, 7, 451], ⟨areaIndex (3, 4, 6), true, ((mkRat (25711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [53, 465, 14, 445, 0, 438], ⟨areaIndex (0, 1, 5), true, ((mkRat (133873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 39, 18, 449, 460, 40, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [55, 44, 461, 413, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (517551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [394, 455, 15, 13, 459, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (153433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [394, 455, 15, 13, 51, 463, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (157369) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [471, 453, 35, 466, 7, 470], ⟨areaIndex (0, 3, 6), true, ((mkRat (37221) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [471, 453, 35, 466, 463, 464], ⟨areaIndex (3, 6, 7), true, ((mkRat (20411) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [62, 46, 473, 35, 457, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [63, 48, 45, 381, 442, 46, 468], ⟨areaIndex (6, 7, 9), true, ((mkRat (66887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [473, 472, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (343939) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [466, 35, 453], ⟨areaIndex (3, 4, 5), true, ((mkRat (20251) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 473, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (57611) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 290, 475], ⟨areaIndex (4, 6, 7), true, ((mkRat (82809) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 290, 474], ⟨areaIndex (4, 6, 8), true, ((mkRat (301823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [476, 1, 11, 0, 51], ⟨areaIndex (0, 1, 7), true, ((mkRat (518103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [7, 14, 470, 419, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (146289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [451, 472, 25, 7, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (20569) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [462, 472, 25, 9, 50], ⟨areaIndex (3, 6, 8), true, ((mkRat (3277) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [463, 35, 483, 478, 471], ⟨areaIndex (3, 6, 7), true, ((mkRat (51029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 7, 469], ⟨areaIndex (1, 3, 4), true, ((mkRat (167303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 461, 44, 10, 469], ⟨areaIndex (3, 7, 9), true, ((mkRat (46569) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [422, 16, 35, 481, 25, 13, 52], ⟨areaIndex (1, 5, 6), true, ((mkRat (102921) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [477, 16, 35, 11, 483, 13, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (64087) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [489, 460, 480, 13, 399, 16, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (110969) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [478, 21, 487, 14, 37, 460, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (15667) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [486, 6, 7, 23, 1, 428, 50], ⟨areaIndex (2, 4, 5), true, ((mkRat (104269) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [9, 44, 21, 463, 10, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (171741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [488, 467, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (164897) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [492, 6, 482], ⟨areaIndex (0, 2, 4), true, ((mkRat (171779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [14, 12, 490], ⟨areaIndex (0, 6, 8), true, ((mkRat (296969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 487, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (93069) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 493, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (357741) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 485, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (144029) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [35, 484, 490], ⟨areaIndex (3, 5, 8), true, ((mkRat (335049) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [44, 381, 491], ⟨areaIndex (4, 5, 7), true, ((mkRat (9457) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 25, 472, 494, 7, 486], ⟨areaIndex (3, 4, 6), true, ((mkRat (1607) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [394, 491, 15, 13, 51, 497, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (629471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [503, 489, 35, 502, 497, 499], ⟨areaIndex (3, 6, 7), true, ((mkRat (51033) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 495 (0, 2, 4) true, [((mkRat (-171779) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 497 (3, 4, 7) false, [((mkRat (-343069) 250000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 498 (3, 4, 8) false, [((mkRat (-1357741) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 499 (3, 5, 7) false, [((mkRat (-144029) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 504 (3, 6, 7) false, [((mkRat (-51033) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 493 (3, 8, 9) true, [((mkRat (-171741) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 500 (3, 5, 8) false, [((mkRat (-335049) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 501 (4, 5, 7) true, [((mkRat (-9457) 25000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 479 (4, 6, 7) true, [((mkRat (-82809) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 496 (0, 6, 8) true, [((mkRat (-296969) 1000000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 11 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (171779) 500000))⟩,
    ⟨1, 9, true, ((mkRat (503447) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (243711) 500000))⟩,
    ⟨3, 4, false, ((mkRat (317491) 500000))⟩,
    ⟨4, 6, false, ((mkRat (885993) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (91097) 125000))⟩,
    ⟨6, 7, true, ((mkRat (54937) 250000))⟩,
    ⟨7, 5, true, ((mkRat (7411) 40000))⟩,
    ⟨8, 4, true, ((mkRat (183307) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (312791) 500000))⟩,
    ⟨10, 5, false, ((mkRat (357) 625))⟩,
    ⟨11, 7, false, ((mkRat (594481) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (404079) 1000000))⟩,
    ⟨13, 8, true, ((mkRat (37041) 50000))⟩,
    ⟨4, 6, false, ((mkRat (885937) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (219761) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (37057) 200000))⟩,
    ⟨11, 7, false, ((mkRat (118877) 200000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (171779) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (183307) 1000000), (mkRat (312791) 500000)), ((mkRat (37057) 200000), (mkRat (357) 625)), ((mkRat (404079) 1000000), (mkRat (885937) 1000000)), ((mkRat (219761) 1000000), (mkRat (118877) 200000)), ((mkRat (37041) 50000), 1), ((mkRat (503447) 1000000), (mkRat (11027) 12500)), ((mkRat (243711) 500000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (91097) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmppppmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (1883794771) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-12184102597) 28343750000)),
    .box (0, 4, 6) false ((mkRat (-7477575277) 45350000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (14116915423) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-11483397833) 250000000000)),
    .box (1, 5, 9) true ((mkRat (2426120537) 62500000000)),
    .box (1, 6, 8) true ((mkRat (259648961) 7812500000)),
    .box (2, 7, 9) true ((mkRat (23022376353) 250000000000)),
    .box (3, 5, 8) false ((mkRat (779677833) 250000000000)),
    .box (3, 5, 9) false ((mkRat (5775216963) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-6665013077) 500000000000)),
    .box (5, 7, 9) true ((mkRat (10613535621) 125000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (132861903) 500000000))], ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (63607529) 500000000))),
    (.floor (0, 1, 7) false, ((mkRat (12853227) 25000000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (40663187) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (477334877) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953179429) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (406698341) 500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (377304428183) 500000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (362190886123) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (86773270697) 226750000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (621832840617) 907000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (16112536197) 25000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (64293560111) 100000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (1407116107) 6250000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [28, 4, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (403487) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [57, 44, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (29059) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 14, 9, 12, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (62459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 72, 35, 6, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (65313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (148987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 4, 27, 9, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (29171) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 19, 44, 9, 71], ⟨areaIndex (3, 7, 9), true, ((mkRat (77849) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [23, 15, 35, 3, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (25333) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [30, 15, 35, 10, 31, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (121901) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [36, 20, 76, 13, 37, 18, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (123883) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [41, 20, 44, 16, 42, 18, 58], ⟨areaIndex (6, 7, 9), true, ((mkRat (47849) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [6, 28, 34, 70, 9, 26, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (26909) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 33, 18, 30, 13, 32, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 32, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (81323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [77, 2, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (321547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [38, 73, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (158313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [44, 57, 81], ⟨areaIndex (0, 7, 9), false, ((mkRat (161227) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 82], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 79], ⟨areaIndex (0, 7, 9), true, ((mkRat (309883) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 77], ⟨areaIndex (1, 3, 5), true, ((mkRat (71833) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [83, 75, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (401501) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 76, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (170849) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 83, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (174323) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 80], ⟨areaIndex (4, 6, 7), true, ((mkRat (140849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 89, 72, 2, 81, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (32033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 73, 84, 6, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (487) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [51, 24, 73, 84, 8, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (29247) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 24, 73, 84, 81, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (104371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [56, 37, 14, 72, 87, 40, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [56, 39, 17, 73, 87, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 88, 81, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (550297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [59, 98, 13, 12, 55, 40], ⟨areaIndex (3, 5, 8), false, ((mkRat (707897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [59, 98, 13, 12, 57, 43], ⟨areaIndex (4, 5, 7), false, ((mkRat (353387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [86, 79, 14, 12, 85, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (72869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [86, 79, 14, 12, 53, 91, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (321373) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [104, 78, 35, 95, 6, 103], ⟨areaIndex (0, 3, 6), true, ((mkRat (8959) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 76, 34, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (45161) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [66, 44, 76, 34, 53, 54], ⟨areaIndex (0, 3, 9), false, ((mkRat (419703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [67, 46, 38, 35, 83, 49, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (103049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [101, 47, 96, 35, 66, 102, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (60803) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [68, 49, 45, 94, 91, 36, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (77939) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 94, 93, 46, 99], ⟨areaIndex (6, 7, 9), true, ((mkRat (125159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [109, 111, 44, 97, 57, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (314773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 106, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (82361) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [38, 105, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (5146) 15625))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [95, 35, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (312301) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 110, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (170939) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 94, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (78533) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 97, 111], ⟨areaIndex (4, 6, 7), true, ((mkRat (32253) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 97, 108], ⟨areaIndex (4, 6, 8), true, ((mkRat (15021) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [114, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (258367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [103, 113, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (130471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [114, 14, 9, 12, 112], ⟨areaIndex (0, 3, 5), true, ((mkRat (75587) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [74, 105, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (19859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 74, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (42351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [124, 123, 35, 6, 104], ⟨areaIndex (0, 3, 6), true, ((mkRat (72307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 100], ⟨areaIndex (1, 3, 4), true, ((mkRat (39337) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 88, 44, 9, 100], ⟨areaIndex (3, 7, 9), true, ((mkRat (33931) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [89, 15, 35, 121, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (102583) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [116, 15, 35, 10, 124, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (126429) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [130, 115, 120, 12, 118, 15, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (106679) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [36, 20, 128, 13, 37, 115, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (146641) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [6, 28, 34, 113, 9, 26, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (216197) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 92, 115, 116, 13, 117, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (175737) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 117, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (168781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [129, 122, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (163027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [38, 126, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (165307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 134], ⟨areaIndex (0, 7, 8), true, ((mkRat (361737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 132], ⟨areaIndex (0, 7, 9), true, ((mkRat (332641) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 129], ⟨areaIndex (1, 3, 5), true, ((mkRat (288583) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [135, 125, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (86237) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 128, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (71131) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 135, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (354781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 140, 123, 122, 133, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (16069) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 126, 136, 6, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (50347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [51, 24, 126, 136, 8, 141], ⟨areaIndex (3, 6, 8), true, ((mkRat (126897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 24, 126, 136, 133, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (104457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [107, 37, 14, 123, 138, 40, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (91161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 126, 138, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (61387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 139, 133, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (527539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [112, 132, 14, 12, 137, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (151361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [112, 132, 14, 12, 53, 142, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (316089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [112, 132, 14, 12, 57, 69], ⟨areaIndex (4, 5, 7), false, ((mkRat (704821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [152, 130, 35, 145, 6, 151], ⟨areaIndex (0, 3, 6), true, ((mkRat (29479) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [152, 130, 35, 145, 142, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (96759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 128, 34, 0, 1, 121], ⟨areaIndex (0, 1, 9), true, ((mkRat (7067) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [67, 46, 155, 35, 135, 49, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (20787) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [101, 131, 146, 35, 66, 153, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (303777) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 144, 119, 46, 149], ⟨areaIndex (6, 7, 9), true, ((mkRat (66077) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [158, 159, 44, 147, 57, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (314579) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 156, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (25759) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [155, 154, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (168577) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 148], ⟨areaIndex (0, 7, 8), true, ((mkRat (184161) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [145, 35, 130], ⟨areaIndex (3, 4, 5), true, ((mkRat (320123) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 155, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (282759) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 144, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (39319) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 147, 159], ⟨areaIndex (4, 6, 7), true, ((mkRat (329611) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 147, 157], ⟨areaIndex (4, 6, 8), true, ((mkRat (18837) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [162, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (258733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [151, 161, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (132951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [162, 14, 9, 12, 160], ⟨areaIndex (0, 3, 5), true, ((mkRat (152421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [127, 154, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (101131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 127, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (175257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [172, 171, 35, 6, 152], ⟨areaIndex (0, 3, 6), true, ((mkRat (14767) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [142, 35, 172, 165, 152], ⟨areaIndex (3, 6, 7), true, ((mkRat (48777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 150], ⟨areaIndex (1, 3, 4), true, ((mkRat (20517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 139, 44, 9, 150], ⟨areaIndex (3, 7, 9), true, ((mkRat (90493) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [140, 15, 35, 169, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (102809) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [164, 15, 35, 10, 172, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (127533) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [179, 163, 168, 12, 166, 15, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (109377) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [165, 20, 177, 13, 37, 163, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (152817) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [6, 28, 34, 161, 9, 26, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (43247) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 143, 163, 164, 13, 142, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (11599) 62500))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 142, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (1361) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [178, 170, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (8219) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [175, 174, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (21139) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 183], ⟨areaIndex (0, 7, 8), true, ((mkRat (5806) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 181], ⟨areaIndex (0, 7, 9), true, ((mkRat (338817) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 178], ⟨areaIndex (1, 3, 5), true, ((mkRat (288809) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [184, 173, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (219191) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 177, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (183493) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 184, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (2849) 8000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 175, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (141777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 189, 171, 170, 182, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (128591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 174, 185, 6, 176], ⟨areaIndex (3, 4, 6), true, ((mkRat (102177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [51, 24, 174, 185, 8, 190], ⟨areaIndex (3, 6, 8), true, ((mkRat (129277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 24, 174, 185, 182, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (5223) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [107, 37, 14, 171, 187, 40, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (37119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 174, 187, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (24773) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 188, 182, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (521363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [160, 181, 14, 12, 186, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (152579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [160, 181, 14, 12, 53, 191, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (315141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [160, 181, 14, 12, 57, 69], ⟨areaIndex (4, 5, 7), false, ((mkRat (176167) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [202, 179, 35, 195, 6, 201], ⟨areaIndex (0, 3, 6), true, ((mkRat (18549) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [202, 179, 35, 195, 191, 193], ⟨areaIndex (3, 6, 7), true, ((mkRat (100117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 177, 34, 0, 1, 169], ⟨areaIndex (0, 1, 9), true, ((mkRat (226239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [67, 46, 205, 35, 184, 49, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (1627) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [101, 180, 196, 35, 66, 203, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (60749) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 194, 167, 46, 199], ⟨areaIndex (6, 7, 9), true, ((mkRat (66699) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [208, 209, 44, 197, 57, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (629119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 206, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (412239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [205, 204, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (341509) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [12, 13, 198], ⟨areaIndex (0, 7, 8), true, ((mkRat (74319) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [195, 35, 179], ⟨areaIndex (3, 4, 5), true, ((mkRat (32271) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 205, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (286117) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 194, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (314591) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 197, 209], ⟨areaIndex (4, 6, 7), true, ((mkRat (165429) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 197, 207], ⟨areaIndex (4, 6, 8), true, ((mkRat (75397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [212, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (4143) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [201, 211, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (33373) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [212, 14, 9, 12, 210], ⟨areaIndex (0, 3, 5), true, ((mkRat (76537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [176, 204, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (20459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 176, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (180009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [222, 221, 35, 6, 202], ⟨areaIndex (0, 3, 6), true, ((mkRat (148501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [191, 35, 222, 215, 202], ⟨areaIndex (3, 6, 7), true, ((mkRat (50293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 200], ⟨areaIndex (1, 3, 4), true, ((mkRat (519) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 188, 44, 9, 200], ⟨areaIndex (3, 7, 9), true, ((mkRat (23029) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [189, 15, 35, 219, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (51441) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [214, 15, 35, 10, 222, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (63981) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [229, 213, 218, 12, 216, 15, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (22001) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [215, 20, 227, 13, 37, 213, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (154417) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [6, 28, 34, 211, 9, 26, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (108123) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 192, 213, 214, 13, 191, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (188799) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 191, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (17123) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [228, 220, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (164687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [225, 224, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (342087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 233], ⟨areaIndex (0, 7, 8), true, ((mkRat (374799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 231], ⟨areaIndex (0, 7, 9), true, ((mkRat (340417) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 228], ⟨areaIndex (1, 3, 5), true, ((mkRat (144441) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [234, 223, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (444239) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 227, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (46279) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 234, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (35723) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 225, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (143293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 239, 221, 220, 232, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (128603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 224, 235, 6, 226], ⟨areaIndex (3, 4, 6), true, ((mkRat (51301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [51, 24, 224, 235, 8, 240], ⟨areaIndex (3, 6, 8), true, ((mkRat (130511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 24, 224, 235, 232, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (104461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 224, 237, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (124221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 238, 232, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (519763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [210, 231, 14, 12, 236, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (3829) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [210, 231, 14, 12, 53, 241, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (629779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [210, 231, 14, 12, 57, 69], ⟨areaIndex (4, 5, 7), false, ((mkRat (176163) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [251, 229, 35, 245, 6, 250], ⟨areaIndex (0, 3, 6), true, ((mkRat (148709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [251, 229, 35, 245, 241, 243], ⟨areaIndex (3, 6, 7), true, ((mkRat (50681) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 227, 34, 0, 1, 219], ⟨areaIndex (0, 1, 9), true, ((mkRat (56573) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [67, 46, 254, 35, 234, 49, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (3259) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [101, 230, 246, 35, 66, 252, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (607467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 244, 217, 46, 248], ⟨areaIndex (6, 7, 9), true, ((mkRat (2673) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [257, 258, 44, 247, 57, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (125821) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 255, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (103073) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [254, 253, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (343071) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [245, 35, 229], ⟨areaIndex (3, 4, 5), true, ((mkRat (80891) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 254, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (143681) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 244, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (314603) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 247, 258], ⟨areaIndex (4, 6, 7), true, ((mkRat (331111) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 247, 256], ⟨areaIndex (4, 6, 8), true, ((mkRat (301749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [261, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (518021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [250, 260, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (133751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [261, 14, 9, 12, 259], ⟨areaIndex (0, 3, 5), true, ((mkRat (153309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [226, 253, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (25659) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 226, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (18137) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [270, 269, 35, 6, 251], ⟨areaIndex (0, 3, 6), true, ((mkRat (148741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [241, 35, 270, 263, 251], ⟨areaIndex (3, 6, 7), true, ((mkRat (1586) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 249], ⟨areaIndex (1, 3, 4), true, ((mkRat (166591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 238, 44, 9, 249], ⟨areaIndex (3, 7, 9), true, ((mkRat (37017) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [239, 15, 35, 267, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (102907) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [262, 15, 35, 10, 270, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (128099) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [277, 237, 266, 12, 264, 15, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (55253) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [263, 20, 275, 13, 37, 237, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (155557) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [6, 28, 34, 260, 9, 26, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (54063) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 242, 237, 262, 13, 241, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (190573) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 241, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (171547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [276, 268, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (164829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [273, 272, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (68649) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 281], ⟨areaIndex (0, 7, 8), true, ((mkRat (376573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 279], ⟨areaIndex (0, 7, 9), true, ((mkRat (341557) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 276], ⟨areaIndex (1, 3, 5), true, ((mkRat (288907) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [282, 271, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (445917) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 275, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (74217) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 282, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (357547) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 273, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (17969) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 287, 269, 268, 280, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (4019) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 272, 283, 6, 274], ⟨areaIndex (3, 4, 6), true, ((mkRat (51359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [51, 24, 272, 283, 8, 288], ⟨areaIndex (3, 6, 8), true, ((mkRat (32717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 24, 272, 283, 280, 27, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (52231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 272, 285, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (124417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 286, 280, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (518623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [259, 279, 14, 12, 284, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (76667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [259, 279, 14, 12, 53, 289, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (125929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [259, 279, 14, 12, 57, 69], ⟨areaIndex (4, 5, 7), false, ((mkRat (704647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [299, 277, 35, 293, 6, 298], ⟨areaIndex (0, 3, 6), true, ((mkRat (148797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [299, 277, 35, 293, 289, 291], ⟨areaIndex (3, 6, 7), true, ((mkRat (6357) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 275, 34, 0, 1, 267], ⟨areaIndex (0, 1, 9), true, ((mkRat (226311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [67, 46, 302, 35, 282, 49, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (52167) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [101, 278, 294, 35, 66, 300, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (607461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 292, 265, 46, 296], ⟨areaIndex (6, 7, 9), true, ((mkRat (66863) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [305, 306, 44, 295, 57, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (6291) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 303, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (412311) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [302, 301, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (343509) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [293, 35, 277], ⟨areaIndex (3, 4, 5), true, ((mkRat (323817) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 302, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (8991) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 292, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (19663) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 295, 306], ⟨areaIndex (4, 6, 7), true, ((mkRat (82797) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 295, 304], ⟨areaIndex (4, 6, 8), true, ((mkRat (75449) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [309, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (518063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [298, 308, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (133829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [309, 14, 9, 12, 307], ⟨areaIndex (0, 3, 5), true, ((mkRat (1227) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [274, 301, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (102727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 274, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (181727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [318, 317, 35, 6, 299], ⟨areaIndex (0, 3, 6), true, ((mkRat (74403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [289, 35, 318, 311, 299], ⟨areaIndex (3, 6, 7), true, ((mkRat (407) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 297], ⟨areaIndex (1, 3, 4), true, ((mkRat (83479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 286, 44, 9, 297], ⟨areaIndex (3, 7, 9), true, ((mkRat (185697) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [287, 15, 35, 315, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (20583) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [310, 15, 35, 10, 318, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (64069) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [325, 285, 314, 12, 312, 15, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (27691) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [311, 20, 323, 13, 37, 285, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (15617) 100000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [6, 28, 34, 308, 9, 26, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (108127) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 290, 285, 310, 13, 289, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (95679) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 289, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (17163) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [324, 316, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (20609) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [321, 320, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (85889) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 329], ⟨areaIndex (0, 7, 8), true, ((mkRat (188679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 327], ⟨areaIndex (0, 7, 9), true, ((mkRat (34217) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 324], ⟨areaIndex (1, 3, 5), true, ((mkRat (57783) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [330, 319, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (446357) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 323, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (371697) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 330, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (35763) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 321, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (1151) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 335, 317, 316, 328, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (128609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 320, 331, 6, 322], ⟨areaIndex (3, 4, 6), true, ((mkRat (102783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [51, 24, 320, 331, 8, 336], ⟨areaIndex (3, 6, 8), true, ((mkRat (65481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 320, 333, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (15563) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 334, 328, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (51801) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [307, 327, 14, 12, 332, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (76691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [307, 327, 14, 12, 53, 337, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (39347) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [307, 327, 14, 12, 57, 69], ⟨areaIndex (4, 5, 7), false, ((mkRat (140929) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [346, 325, 35, 341, 6, 345], ⟨areaIndex (0, 3, 6), true, ((mkRat (74421) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [346, 325, 35, 341, 337, 339], ⟨areaIndex (3, 6, 7), true, ((mkRat (101887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 323, 34, 0, 1, 315], ⟨areaIndex (0, 1, 9), true, ((mkRat (56579) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [101, 326, 342, 35, 66, 347, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (607459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 340, 313, 46, 343], ⟨areaIndex (6, 7, 9), true, ((mkRat (26751) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [351, 352, 44, 295, 57, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (629099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 350, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (103079) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [349, 348, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (343729) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [341, 35, 325], ⟨areaIndex (3, 4, 5), true, ((mkRat (323921) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 349, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (287887) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 295, 352], ⟨areaIndex (4, 6, 7), true, ((mkRat (331217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [355, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (518083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [345, 354, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (133851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [355, 14, 9, 12, 353], ⟨areaIndex (0, 3, 5), true, ((mkRat (153407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [322, 348, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (102789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [362, 361, 35, 6, 346], ⟨areaIndex (0, 3, 6), true, ((mkRat (9303) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [337, 35, 362, 357, 346], ⟨areaIndex (3, 6, 7), true, ((mkRat (12739) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 344], ⟨areaIndex (1, 3, 4), true, ((mkRat (33431) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 334, 44, 9, 344], ⟨areaIndex (3, 7, 9), true, ((mkRat (93013) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [335, 15, 35, 359, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (51459) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [356, 15, 35, 10, 362, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (128157) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [357, 20, 366, 13, 37, 333, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (4889) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 338, 333, 356, 13, 337, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (191719) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 337, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (17169) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [367, 360, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (329769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [364, 363, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (4297) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 370], ⟨areaIndex (0, 7, 8), true, ((mkRat (377719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 369], ⟨areaIndex (0, 7, 9), true, ((mkRat (21403) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 367], ⟨areaIndex (1, 3, 5), true, ((mkRat (144459) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 366, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (186013) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 371, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (35769) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 364, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (35989) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [51, 376, 361, 360, 328, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (12861) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 363, 372, 6, 365], ⟨areaIndex (3, 4, 6), true, ((mkRat (5141) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 363, 374, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (1946) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 375, 328, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (129433) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [353, 369, 14, 12, 373, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (38353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [353, 369, 14, 12, 53, 377, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (629503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [353, 369, 14, 12, 57, 69], ⟨areaIndex (4, 5, 7), false, ((mkRat (176161) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [385, 368, 35, 381, 6, 384], ⟨areaIndex (0, 3, 6), true, ((mkRat (37217) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [385, 368, 35, 381, 377, 379], ⟨areaIndex (3, 6, 7), true, ((mkRat (101987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 366, 34, 0, 1, 359], ⟨areaIndex (0, 1, 9), true, ((mkRat (226319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [67, 46, 388, 35, 371, 49, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (52177) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 380, 358, 46, 382], ⟨areaIndex (6, 7, 9), true, ((mkRat (133767) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 389, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (412319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [388, 387, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (68771) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [381, 35, 368], ⟨areaIndex (3, 4, 5), true, ((mkRat (323977) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 388, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (287987) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [45, 380, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (31461) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 295, 391], ⟨areaIndex (4, 6, 7), true, ((mkRat (331229) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 295, 390], ⟨areaIndex (4, 6, 8), true, ((mkRat (37727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [393, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (103619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [384, 392, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (16733) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [393, 14, 9, 12, 353], ⟨areaIndex (0, 3, 5), true, ((mkRat (76713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [365, 387, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (102823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 365, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (91061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [402, 401, 35, 6, 385], ⟨areaIndex (0, 3, 6), true, ((mkRat (148871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [377, 35, 402, 395, 385], ⟨areaIndex (3, 6, 7), true, ((mkRat (102001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 383], ⟨areaIndex (1, 3, 4), true, ((mkRat (33449) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 375, 44, 9, 383], ⟨areaIndex (3, 7, 9), true, ((mkRat (2909) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [376, 15, 35, 399, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (2573) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [394, 15, 35, 10, 402, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (16021) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [409, 374, 398, 12, 396, 15, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (110933) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [395, 20, 407, 13, 37, 374, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (78289) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [6, 28, 34, 392, 9, 26, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (43251) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 378, 374, 394, 13, 377, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (38379) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 377, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (85861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [408, 400, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (41223) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [405, 404, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (5373) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [45, 412, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (80451) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 413], ⟨areaIndex (0, 7, 8), true, ((mkRat (75579) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 411], ⟨areaIndex (0, 7, 9), true, ((mkRat (171289) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 408], ⟨areaIndex (1, 3, 5), true, ((mkRat (7223) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [414, 403, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (111711) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 407, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (23261) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 414, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (178861) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 405, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (288001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 404, 415, 6, 406], ⟨areaIndex (3, 4, 6), true, ((mkRat (102837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 8, false⟩, [51, 24, 404, 415, 8, 421], ⟨areaIndex (3, 6, 8), true, ((mkRat (16383) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 404, 418, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (31141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 419, 412, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (258801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [353, 411, 14, 12, 416, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (153429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [353, 411, 14, 12, 53, 422, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (629481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [430, 409, 35, 425, 6, 429], ⟨areaIndex (0, 3, 6), true, ((mkRat (1861) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [430, 409, 35, 425, 422, 424], ⟨areaIndex (3, 6, 7), true, ((mkRat (20407) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 407, 34, 0, 1, 399], ⟨areaIndex (0, 1, 9), true, ((mkRat (2829) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [101, 410, 426, 35, 66, 386, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (607457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 380, 397, 46, 427], ⟨areaIndex (6, 7, 9), true, ((mkRat (133773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [434, 435, 44, 295, 57, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (314549) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 433, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (2577) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [432, 431, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (68783) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [425, 35, 409], ⟨areaIndex (3, 4, 5), true, ((mkRat (64801) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 432, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (57607) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 295, 435], ⟨areaIndex (4, 6, 7), true, ((mkRat (66247) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [438, 1, 10, 0, 53], ⟨areaIndex (0, 1, 7), true, ((mkRat (518101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [429, 437, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (8367) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [438, 14, 9, 12, 436], ⟨areaIndex (0, 3, 5), true, ((mkRat (30687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [406, 431, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (51419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 406, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (36437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [445, 444, 35, 6, 430], ⟨areaIndex (0, 3, 6), true, ((mkRat (148881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [422, 35, 445, 440, 430], ⟨areaIndex (3, 6, 7), true, ((mkRat (102041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 428], ⟨areaIndex (1, 3, 4), true, ((mkRat (167287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 419, 44, 9, 428], ⟨areaIndex (3, 7, 9), true, ((mkRat (93123) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [420, 15, 35, 442, 24, 12, 54], ⟨areaIndex (1, 5, 6), true, ((mkRat (102921) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [439, 15, 35, 10, 445, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (32043) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [440, 20, 450, 13, 37, 418, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (156641) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 423, 418, 439, 13, 422, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (9599) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 44, 20, 422, 9, 43, 57], ⟨areaIndex (3, 8, 9), true, ((mkRat (171737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [451, 443, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (329793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [448, 447, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (171961) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 454], ⟨areaIndex (0, 7, 8), true, ((mkRat (18899) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 453], ⟨areaIndex (0, 7, 9), true, ((mkRat (342641) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 24, 451], ⟨areaIndex (1, 3, 5), true, ((mkRat (288921) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [455, 446, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (223461) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 450, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (186123) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 455, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (357737) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 448, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (288041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 447, 456, 6, 449], ⟨areaIndex (3, 4, 6), true, ((mkRat (20569) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 447, 458, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (124573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [57, 44, 459, 412, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (517539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [436, 453, 14, 12, 457, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (38359) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [436, 453, 14, 12, 53, 462, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (62947) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [469, 452, 35, 465, 6, 468], ⟨areaIndex (0, 3, 6), true, ((mkRat (74443) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [469, 452, 35, 465, 462, 464], ⟨areaIndex (3, 6, 7), true, ((mkRat (51029) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [66, 44, 450, 34, 0, 1, 442], ⟨areaIndex (0, 1, 9), true, ((mkRat (226321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [67, 46, 471, 35, 455, 49, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (104361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 380, 441, 46, 466], ⟨areaIndex (6, 7, 9), true, ((mkRat (8361) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (66) 125), (mkRat (833) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 3) false [5, 6]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (19729) 25000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (110889) 40000)⟩, [462, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (16043) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [28, 472, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (412321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [471, 470, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (42993) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [465, 35, 452], ⟨areaIndex (3, 4, 5), true, ((mkRat (324017) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 471, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (144029) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 295, 474], ⟨areaIndex (4, 6, 7), true, ((mkRat (165619) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [45, 295, 473], ⟨areaIndex (4, 6, 8), true, ((mkRat (301823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [468, 476, 0, 13, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (1071) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [477, 14, 9, 12, 436], ⟨areaIndex (0, 3, 5), true, ((mkRat (153439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [449, 470, 24, 6, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (51423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 449, 9, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (36443) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [461, 470, 24, 8, 51], ⟨areaIndex (3, 6, 8), true, ((mkRat (65541) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [484, 483, 35, 6, 469], ⟨areaIndex (0, 3, 6), true, ((mkRat (148887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [462, 35, 484, 479, 469], ⟨areaIndex (3, 6, 7), true, ((mkRat (102061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 27, 6, 467], ⟨areaIndex (1, 3, 4), true, ((mkRat (167307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 459, 44, 9, 467], ⟨areaIndex (3, 7, 9), true, ((mkRat (4657) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [478, 15, 35, 10, 484, 12, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (5127) 40000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [491, 458, 481, 12, 396, 15, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (110971) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [479, 20, 490, 13, 37, 458, 55], ⟨areaIndex (5, 7, 9), true, ((mkRat (156671) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [12, 463, 458, 478, 13, 462, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (192021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [451, 482, 11], ⟨areaIndex (0, 1, 6), true, ((mkRat (82449) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [488, 487, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (85987) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [12, 13, 494], ⟨areaIndex (0, 7, 8), true, ((mkRat (378021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 493], ⟨areaIndex (0, 7, 9), true, ((mkRat (342671) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 490, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (9307) 25000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 488, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (288061) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [35, 486, 492], ⟨areaIndex (3, 5, 8), true, ((mkRat (335053) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [44, 380, 493], ⟨areaIndex (4, 5, 7), true, ((mkRat (378281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [51, 24, 487, 495, 1, 53], ⟨areaIndex (0, 4, 6), false, ((mkRat (73771) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 24, 487, 495, 6, 489], ⟨areaIndex (3, 4, 6), true, ((mkRat (102849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [55, 501, 13, 483, 0, 476], ⟨areaIndex (0, 1, 5), true, ((mkRat (33469) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [55, 501, 13, 483, 6, 417], ⟨areaIndex (0, 4, 5), true, ((mkRat (36573) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [107, 37, 14, 483, 1, 489, 27], ⟨areaIndex (1, 4, 5), true, ((mkRat (6327) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [107, 39, 17, 487, 497, 40, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (62289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [57, 502, 12, 506, 52, 25], ⟨areaIndex (1, 5, 7), false, ((mkRat (739881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [57, 44, 498, 412, 0, 61, 62], ⟨areaIndex (1, 3, 9), false, ((mkRat (557701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [436, 493, 14, 12, 496, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (959) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 1, 3, false⟩, [436, 493, 14, 12, 51, 475, 485], ⟨areaIndex (1, 3, 5), false, ((mkRat (629969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [436, 493, 14, 12, 53, 499, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (125893) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 1, 5, true⟩, [512, 35, 451, 24, 512], ⟨areaIndex (1, 5, 6), false, ((mkRat (443969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 5, true⟩, [512, 35, 451, 24, 507, 513], ⟨areaIndex (4, 5, 6), false, ((mkRat (42867) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [513, 491, 35, 504, 6, 511], ⟨areaIndex (0, 3, 6), true, ((mkRat (148889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, false⟩, [513, 491, 35, 504, 54, 10, 12], ⟨areaIndex (0, 6, 7), false, ((mkRat (442499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [386, 493, 44, 380, 513, 67], ⟨areaIndex (3, 5, 9), false, ((mkRat (8689) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [68, 49, 45, 380, 480, 46, 508], ⟨areaIndex (6, 7, 9), true, ((mkRat (133777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 6, true⟩, [434, 519, 44, 295, 503, 517], ⟨areaIndex (0, 6, 9), false, ((mkRat (574003) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 6 true,
    .endpoint 9 false,
    .physical ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    .endpoint 1 true,
    .endpoint 2 false,
    .endpoint 5 true,
    .endpoint 6 false,
    .endpoint 10 true,
    .physical ⟨.endpoint 505 (0, 1, 5) false, [((mkRat (-33469) 250000), []), (1, [0, 4])]⟩,
    .endpoint 11 false,
    .physical ⟨.endpoint 472 (0, 1, 9) false, [((mkRat (-226321) 1000000), []), (1, [0, 12])]⟩,
    .physical ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 0 true,
    .endpoint 4 false,
    .endpoint 7 false,
    .endpoint 12 true,
    .endpoint 13 false,
    .physical ⟨.endpoint 6 (0, 3, 4) true, [((mkRat (8326380001) 51415562500), []), (-1, [2, 3])]⟩,
    .physical ⟨.endpoint 516 (0, 3, 6) true, [((mkRat (-148889) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 54 (0, 3, 7) true, [((mkRat (40663187) 50000000), []), (1, [2, 8]), (-1, [9])]⟩,
    .physical ⟨.endpoint 9 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    .endpoint 13 true,
    .physical ⟨.endpoint 11 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    .endpoint 2 true,
    .endpoint 3 true,
    .endpoint 5 false,
    .endpoint 12 false,
    .physical ⟨.endpoint 12 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    .endpoint 3 false,
    .endpoint 4 true,
    .endpoint 8 true,
    .endpoint 9 true,
    .endpoint 11 true,
    .physical ⟨.endpoint 13 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    .physical ⟨.endpoint 14 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    .physical ⟨.endpoint 15 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    .physical ⟨.endpoint 520 (0, 6, 9) true, [((mkRat (574003) 1000000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    .physical ⟨.endpoint 498 (0, 7, 9) true, [((mkRat (-342671) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.endpoint 20 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    .endpoint 7 true,
    .physical ⟨.endpoint 21 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    .physical ⟨.endpoint 22 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    .physical ⟨.endpoint 460 (1, 3, 5) false, [((mkRat (-288921) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    .physical ⟨.endpoint 24 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    .physical ⟨.endpoint 510 (1, 3, 9) true, [((mkRat (557701) 1000000), []), (1, [0]), (-1, [0, 12]), (1, [2, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 27 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    .endpoint 1 false,
    .endpoint 10 false,
    .physical ⟨.endpoint 451 (1, 5, 6) true, [((mkRat (-102921) 1000000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    .physical ⟨.endpoint 514 (1, 5, 6) true, [((mkRat (443969) 1000000), []), (1, [0, 4]), (-1, [0, 6]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 509 (1, 5, 7) true, [((mkRat (739881) 1000000), []), (1, [0, 4]), (-1, [0, 8]), (-1, [4, 9]), (1, [5, 8])]⟩,
    .physical ⟨.endpoint 28 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 29 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    .physical ⟨.endpoint 513 (3, 4, 5) true, [((mkRat (-74107) 200000), []), (1, [2, 3]), (-1, [2, 4]), (-1, [3, 5]), (1, [4]), (1, [5])]⟩,
    .physical ⟨.endpoint 34 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 35 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 500 (3, 5, 7) false, [((mkRat (-288061) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    .physical ⟨.endpoint 101 (3, 5, 8) false, [((mkRat (707897) 1000000), []), (-1, [2, 4]), (1, [2, 10]), (1, [4, 11]), (1, [5]), (-1, [5, 10]), (-1, [11])]⟩,
    .physical ⟨.endpoint 518 (3, 5, 9) false, [((mkRat (8689) 15625), []), (-1, [2, 4]), (1, [2, 12]), (1, [4, 13]), (1, [5]), (-1, [5, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .physical ⟨.endpoint 515 (4, 5, 6) true, [((mkRat (42867) 100000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    .physical ⟨.endpoint 44 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 45 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 46 (5, 6, 7) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 9]), (-1, [5, 6]), (1, [5, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    .physical ⟨.endpoint 48 (5, 6, 9) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    .physical ⟨.endpoint 49 (5, 8, 9) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [4, 13]), (-1, [5, 10]), (1, [5, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 3, 7, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (0, 3, 7, 5) [6] true), [((mkRat (-449) 1000), []), (-1, [2, 8]), (-1, [4, 9]), (1, [5, 8]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (0, 5, 8, 4) [9] false), [((mkRat (-449) 1000), []), (-1, [3, 11]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (0, 6, 8, 9) [5] false), [((mkRat (-449) 1000), []), (1, [6, 11]), (-1, [7, 10]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    .endpoint 0 false], [(1, [0, 1]), (1, [0, 2]), (43, [3, 4]), (3, [5, 6]), (50, [5, 7]), (141, [5, 8]), (106, [5, 9]), (10, [5, 10]), (148, [11, 12]), (73, [13, 4]), (9, [14, 15]), (8, [14, 16]), (11, [14, 17]), (14, [14, 2]), (2, [14, 18]), (81, [14, 19]), (190, [20, 4]), (38, [21, 4]), (4, [22, 12]), (13, [23, 24]), (124, [25]), (18, [25, 15]), (40, [25, 6]), (74, [25, 26]), (68, [25, 27]), (28, [25, 28]), (3, [25, 10]), (1, [25, 29]), (15, [25, 19]), (824, [30]), (1, [30, 15]), (227, [30, 31]), (4, [30, 32]), (28, [30, 8]), (250, [30, 9]), (4, [30, 33]), (67, [30, 34]), (105, [30, 10]), (35, [30, 35]), (654, [30, 18]), (181, [30, 24]), (801, [36]), (174, [36, 15]), (9, [36, 6]), (5, [36, 7]), (4, [36, 1]), (157, [36, 33]), (44, [36, 10]), (11, [36, 18]), (126, [36, 24]), (3, [37, 6]), (130, [37, 7]), (2, [37, 32]), (676, [37, 34]), (183, [37, 12]), (230, [38, 16]), (9, [39, 4]), (33, [40, 12]), (9, [41, 32]), (545, [41, 8]), (1, [41, 42]), (80, [41, 34]), (7, [41, 12]), (26, [41, 19]), (1, [43, 18]), (6, [43, 19]), (9, [44, 26]), (27, [45, 26]), (416, [45, 1]), (160, [46]), (3, [46, 6]), (22, [46, 7]), (68, [46, 31]), (419, [46, 16]), (28, [46, 8]), (95, [46, 33]), (38, [46, 34]), (15, [46, 24]), (13, [47, 12]), (277, [48]), (2, [48, 49]), (602, [48, 7]), (141, [48, 28]), (851, [48, 34]), (10, [48, 50]), (44, [48, 24]), (4, [51, 26]), (95, [52, 4]), (13, [53, 12]), (47, [54, 26]), (239, [54, 8]), (2, [54, 2]), (10, [54, 10]), (44, [54, 19]), (1, [55, 8]), (190, [56, 4]), (752, [57, 15]), (5, [57, 6]), (144, [57, 26]), (768, [57, 32]), (229, [57, 8]), (169, [57, 2]), (11, [57, 10]), (27, [57, 19]), (1000, [58]), (4, [58, 15]), (15, [58, 6]), (68, [58, 31]), (28, [58, 8]), (230, [58, 33]), (1, [58, 18]), (51, [58, 24]), (66, [59, 24]), (1, [60, 4]), (22, [61, 12]), (2, [62, 24]), (1, [63, 4]), (218, [64]), (685, [64, 15]), (138, [64, 7]), (697, [64, 32]), (689, [64, 8]), (7, [64, 34]), (5, [65, 12]), (36, [66, 24]), (71, [67, 26]), (226, [68]), (15, [68, 15]), (3, [68, 6]), (5, [68, 26]), (2, [68, 32]), (24, [68, 33]), (10, [68, 10]), (1, [68, 35]), (5, [69, 4]), (4, [70, 4]), (1, [71, 12]), (77, [72, 2]), (1, [73, 26]), (40, [73, 1]), (1, [73, 2]), (1, [74, 6, 24]), (10, [74, 26, 27]), (5, [74, 26, 1]), (6, [15, 26, 50]), (1, [74, 27, 24]), (13, [15, 16, 4]), (6, [74, 9, 34]), (2, [74, 9, 24]), (1, [15, 4, 35]), (9, [15, 4, 29]), (28, [15, 4, 19]), (1, [74, 50, 50]), (4, [74, 50, 24]), (6, [49, 26, 1]), (3, [49, 26, 2]), (18, [49, 26, 19]), (1, [6, 32, 12]), (7, [26, 26, 31]), (7, [26, 7, 27]), (4, [26, 26, 16]), (10, [26, 27, 16]), (55, [7, 27, 32]), (22, [7, 27, 8]), (1, [26, 27, 50]), (13, [7, 27, 24]), (4, [7, 32, 8]), (48, [26, 32, 4]), (9, [7, 16, 4]), (3, [26, 32, 12]), (2, [26, 32, 19]), (3, [26, 28, 18]), (14, [26, 9, 4]), (6, [26, 1, 2]), (1, [7, 4, 4]), (2, [26, 18, 19]), (6, [27, 8, 19]), (24, [27, 28, 24]), (1, [27, 35, 12]), (16, [32, 33, 12]), (5, [32, 4, 35]), (30, [32, 4, 19]), (4, [32, 2, 12]), (6, [32, 10, 12]), (3, [8, 8, 4]), (7, [8, 4, 34]), (17, [8, 4, 50]), (2, [8, 4, 35]), (69, [8, 4, 18]), (1, [9, 4, 19]), (3, [1, 2, 2]), (3, [9, 34, 34]), (10, [1, 2, 12]), (7, [9, 34, 24]), (1, [17, 4, 18]), (4, [42, 4, 19]), (11, [42, 2, 10]), (1, [4, 50, 19]), (3, [33, 12, 29]), (1, [33, 12, 19]), (1, [34, 34, 29]), (5, [2, 12, 29]), (1, [50, 24, 24]), (2, [12, 18, 19])]⟩⟩

def bittt_node_rmmppppmmppppmStage0Input : Box := [((mkRat (170583) 500000), 1), ((mkRat (33863) 100000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (40273) 62500)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppppmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmppppmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmppppmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmppppmStage0Facts1 : List SFact := bittt_node_rmmppppmmppppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage0Facts0
theorem bittt_node_rmmppppmmppppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts0 bittt_node_rmmppppmmppppmStage0SignData1 = some bittt_node_rmmppppmmppppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmppppmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmppppmStage0Facts2 : List SFact := bittt_node_rmmppppmmppppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage0Facts1
theorem bittt_node_rmmppppmmppppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts1 bittt_node_rmmppppmmppppmStage0SignData2 = some bittt_node_rmmppppmmppppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmppppmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmppppmStage0Facts3 : List SFact := bittt_node_rmmppppmmppppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage0Facts2
theorem bittt_node_rmmppppmmppppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts2 bittt_node_rmmppppmmppppmStage0SignData3 = some bittt_node_rmmppppmmppppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmppppmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmppppmStage0Facts4 : List SFact := bittt_node_rmmppppmmppppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage0Facts3
theorem bittt_node_rmmppppmmppppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts3 bittt_node_rmmppppmmppppmStage0SignData4 = some bittt_node_rmmppppmmppppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmppppmStage0.signs.drop 32).take 7
def bittt_node_rmmppppmmppppmStage0Facts5 : List SFact := bittt_node_rmmppppmmppppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage0Facts4
theorem bittt_node_rmmppppmmppppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts4 bittt_node_rmmppppmmppppmStage0SignData5 = some bittt_node_rmmppppmmppppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts0 bittt_node_rmmppppmmppppmStage0.signs = some bittt_node_rmmppppmmppppmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmppppmStage0SignData1 ++ (bittt_node_rmmppppmmppppmStage0SignData2 ++ (bittt_node_rmmppppmmppppmStage0SignData3 ++ (bittt_node_rmmppppmmppppmStage0SignData4 ++ (bittt_node_rmmppppmmppppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts0 steps = some bittt_node_rmmppppmmppppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmppppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmppppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmppppmStage0Signs4_checked (bittt_node_rmmppppmmppppmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmppppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Seeds_checked : bittt_node_rmmppppmmppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmStage0Seeds0_checked, bittt_node_rmmppppmmppppmStage0Seeds1_checked, bittt_node_rmmppppmmppppmStage0Seeds2_checked, bittt_node_rmmppppmmppppmStage0Seeds3_checked, bittt_node_rmmppppmmppppmStage0Seeds4_checked, bittt_node_rmmppppmmppppmStage0Seeds5_checked, bittt_node_rmmppppmmppppmStage0Seeds6_checked, bittt_node_rmmppppmmppppmStage0Seeds7_checked]

def bittt_node_rmmppppmmppppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813278341) 1000000000))⟩,
    ⟨38, false, ((mkRat (47734427) 50000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (953336227) 1000000000))⟩,
    ⟨48, false, ((mkRat (813398077) 1000000000))⟩,
    ⟨78, false, ((mkRat (37776600279) 50000000000))⟩,
    ⟨79, false, ((mkRat (362455067149) 500000000000))⟩,
    ⟨345, false, ((mkRat (15556862917) 22675000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (805870463) 1250000000))⟩,
    ⟨458, false, ((mkRat (64328282887) 100000000000))⟩,
    ⟨479, false, ((mkRat (1407116107) 6250000000))⟩,
    ⟨49, false, ((mkRat (581337) 1000000))⟩,
    ⟨17, true, ((mkRat (512011) 1000000))⟩,
    ⟨18, true, ((mkRat (13021) 50000))⟩,
    ⟨15, true, ((mkRat (2377) 25000))⟩,
    ⟨35, true, ((mkRat (124827) 1000000))⟩,
    ⟨45, true, ((mkRat (14971) 125000))⟩,
    ⟨36, true, ((mkRat (130521) 1000000))⟩,
    ⟨134, true, ((mkRat (74473) 500000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (19457) 125000))⟩,
    ⟨156, true, ((mkRat (3159) 31250))⟩,
    ⟨456, true, ((mkRat (121899) 1000000))⟩,
    ⟨579, true, ((mkRat (123877) 1000000))⟩,
    ⟨679, true, ((mkRat (47849) 500000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨389, true, ((mkRat (162619) 1000000))⟩,
    ⟨16, true, ((mkRat (18073) 62500))⟩,
    ⟨37, true, ((mkRat (316521) 1000000))⟩,
    ⟨46, true, ((mkRat (334667) 1000000))⟩,
    ⟨79, false, ((mkRat (661277) 1000000))⟩,
    ⟨48, true, ((mkRat (19253) 50000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (309877) 1000000))⟩,
    ⟨135, true, ((mkRat (17943) 62500))⟩,
    ⟨347, true, ((mkRat (42707) 125000))⟩,
    ⟨348, true, ((mkRat (348619) 1000000))⟩,
    ⟨467, true, ((mkRat (140849) 500000))⟩,
    ⟨459, true, ((mkRat (15431) 125000))⟩,
    ⟨346, true, ((mkRat (97379) 1000000))⟩,
    ⟨469, true, ((mkRat (102863) 1000000))⟩,
    ⟨368, true, ((mkRat (114069) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨49, false, ((mkRat (27523) 50000))⟩,
    ⟨358, false, ((mkRat (177053) 250000))⟩,
    ⟨457, false, ((mkRat (707193) 1000000))⟩,
    ⟨35, true, ((mkRat (35529) 250000))⟩,
    ⟨345, false, ((mkRat (325691) 500000))⟩,
    ⟨36, true, ((mkRat (70449) 500000))⟩,
    ⟨39, false, ((mkRat (52463) 62500))⟩,
    ⟨689, true, ((mkRat (51521) 500000))⟩,
    ⟨467, false, ((mkRat (608183) 1000000))⟩,
    ⟨379, true, ((mkRat (77919) 500000))⟩,
    ⟨679, true, ((mkRat (31241) 250000))⟩,
    ⟨79, false, ((mkRat (632097) 1000000))⟩,
    ⟨37, true, ((mkRat (163449) 500000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨345, true, ((mkRat (156139) 500000))⟩,
    ⟨347, true, ((mkRat (170919) 500000))⟩,
    ⟨458, true, ((mkRat (38681) 125000))⟩,
    ⟨467, true, ((mkRat (320827) 1000000))⟩,
    ⟨468, true, ((mkRat (59781) 200000))⟩,
    ⟨17, true, ((mkRat (64563) 125000))⟩,
    ⟨18, true, ((mkRat (83667) 250000))⟩,
    ⟨15, true, ((mkRat (7339) 62500))⟩,
    ⟨45, true, ((mkRat (69479) 500000))⟩,
    ⟨35, true, ((mkRat (37551) 250000))⟩,
    ⟨346, true, ((mkRat (3957) 40000))⟩,
    ⟨36, true, ((mkRat (142463) 1000000))⟩,
    ⟨134, true, ((mkRat (157301) 1000000))⟩,
    ⟨379, true, ((mkRat (42401) 250000))⟩,
    ⟨156, true, ((mkRat (102527) 1000000))⟩,
    ⟨456, true, ((mkRat (63191) 500000))⟩,
    ⟨568, true, ((mkRat (106039) 1000000))⟩,
    ⟨579, true, ((mkRat (73317) 500000))⟩,
    ⟨578, true, ((mkRat (175723) 1000000))⟩,
    ⟨389, true, ((mkRat (168749) 1000000))⟩,
    ⟨16, true, ((mkRat (312951) 1000000))⟩,
    ⟨37, true, ((mkRat (328463) 1000000))⟩,
    ⟨46, true, ((mkRat (17917) 50000))⟩,
    ⟨78, true, ((mkRat (361723) 1000000))⟩,
    ⟨79, true, ((mkRat (166317) 500000))⟩,
    ⟨135, true, ((mkRat (288527) 1000000))⟩,
    ⟨347, true, ((mkRat (88901) 250000))⟩,
    ⟨348, true, ((mkRat (354749) 1000000))⟩,
    ⟨459, true, ((mkRat (123601) 1000000))⟩,
    ⟨346, true, ((mkRat (25087) 250000))⟩,
    ⟨368, true, ((mkRat (30307) 250000))⟩,
    ⟨578, true, ((mkRat (182317) 1000000))⟩,
    ⟨678, true, ((mkRat (30693) 250000))⟩,
    ⟨49, false, ((mkRat (527703) 1000000))⟩,
    ⟨35, true, ((mkRat (75217) 500000))⟩,
    ⟨345, false, ((mkRat (126727) 200000))⟩,
    ⟨457, false, ((mkRat (352967) 500000))⟩,
    ⟨36, true, ((mkRat (146827) 1000000))⟩,
    ⟨367, true, ((mkRat (96377) 1000000))⟩,
    ⟨689, true, ((mkRat (103927) 1000000))⟩,
    ⟨467, false, ((mkRat (607881) 1000000))⟩,
    ⟨679, true, ((mkRat (131657) 1000000))⟩,
    ⟨79, false, ((mkRat (315969) 500000))⟩,
    ⟨37, true, ((mkRat (84051) 250000))⟩,
    ⟨78, true, ((mkRat (368317) 1000000))⟩,
    ⟨345, true, ((mkRat (31973) 100000))⟩,
    ⟨357, true, ((mkRat (282377) 1000000))⟩,
    ⟨458, true, ((mkRat (309601) 1000000))⟩,
    ⟨467, true, ((mkRat (2047) 6250))⟩,
    ⟨468, true, ((mkRat (29979) 100000))⟩,
    ⟨17, true, ((mkRat (517377) 1000000))⟩,
    ⟨15, true, ((mkRat (6017) 50000))⟩,
    ⟨45, true, ((mkRat (142313) 1000000))⟩,
    ⟨35, true, ((mkRat (151611) 1000000))⟩,
    ⟨346, true, ((mkRat (20207) 200000))⟩,
    ⟨36, true, ((mkRat (73589) 500000))⟩,
    ⟨367, true, ((mkRat (48609) 500000))⟩,
    ⟨134, true, ((mkRat (32817) 200000))⟩,
    ⟨379, true, ((mkRat (180929) 1000000))⟩,
    ⟨156, true, ((mkRat (102791) 1000000))⟩,
    ⟨456, true, ((mkRat (5099) 40000))⟩,
    ⟨568, true, ((mkRat (13587) 125000))⟩,
    ⟨579, true, ((mkRat (15277) 100000))⟩,
    ⟨578, true, ((mkRat (46357) 250000))⟩,
    ⟨389, true, ((mkRat (42523) 250000))⟩,
    ⟨16, true, ((mkRat (316131) 1000000))⟩,
    ⟨37, true, ((mkRat (84349) 250000))⟩,
    ⟨46, true, ((mkRat (90697) 250000))⟩,
    ⟨78, true, ((mkRat (92857) 250000))⟩,
    ⟨79, true, ((mkRat (33877) 100000))⟩,
    ⟨135, true, ((mkRat (288791) 1000000))⟩,
    ⟨347, true, ((mkRat (366929) 1000000))⟩,
    ⟨348, true, ((mkRat (89023) 250000))⟩,
    ⟨357, true, ((mkRat (141609) 500000))⟩,
    ⟨459, true, ((mkRat (123629) 1000000))⟩,
    ⟨346, true, ((mkRat (102089) 1000000))⟩,
    ⟨368, true, ((mkRat (62167) 500000))⟩,
    ⟨578, true, ((mkRat (185543) 1000000))⟩,
    ⟨678, true, ((mkRat (123847) 1000000))⟩,
    ⟨49, false, ((mkRat (521567) 1000000))⟩,
    ⟨35, true, ((mkRat (75893) 500000))⟩,
    ⟨345, false, ((mkRat (315939) 500000))⟩,
    ⟨457, false, ((mkRat (44117) 62500))⟩,
    ⟨36, true, ((mkRat (36967) 250000))⟩,
    ⟨367, true, ((mkRat (49881) 500000))⟩,
    ⟨689, true, ((mkRat (2603) 25000))⟩,
    ⟨467, false, ((mkRat (607827) 1000000))⟩,
    ⟨679, true, ((mkRat (132833) 1000000))⟩,
    ⟨79, false, ((mkRat (631909) 1000000))⟩,
    ⟨37, true, ((mkRat (34063) 100000))⟩,
    ⟨78, true, ((mkRat (371543) 1000000))⟩,
    ⟨345, true, ((mkRat (80641) 250000))⟩,
    ⟨357, true, ((mkRat (142881) 500000))⟩,
    ⟨458, true, ((mkRat (309629) 1000000))⟩,
    ⟨467, true, ((mkRat (41087) 125000))⟩,
    ⟨468, true, ((mkRat (299983) 1000000))⟩,
    ⟨17, true, ((mkRat (16181) 31250))⟩,
    ⟨15, true, ((mkRat (60407) 500000))⟩,
    ⟨45, true, ((mkRat (142859) 1000000))⟩,
    ⟨35, true, ((mkRat (152269) 1000000))⟩,
    ⟨346, true, ((mkRat (51101) 500000))⟩,
    ⟨36, true, ((mkRat (73987) 500000))⟩,
    ⟨367, true, ((mkRat (1566) 15625))⟩,
    ⟨134, true, ((mkRat (33203) 200000))⟩,
    ⟨379, true, ((mkRat (23019) 125000))⟩,
    ⟨156, true, ((mkRat (102869) 1000000))⟩,
    ⟨456, true, ((mkRat (127933) 1000000))⟩,
    ⟨568, true, ((mkRat (6833) 62500))⟩,
    ⟨579, true, ((mkRat (38589) 250000))⟩,
    ⟨578, true, ((mkRat (188719) 1000000))⟩,
    ⟨389, true, ((mkRat (171197) 1000000))⟩,
    ⟨16, true, ((mkRat (316683) 1000000))⟩,
    ⟨37, true, ((mkRat (170599) 500000))⟩,
    ⟨46, true, ((mkRat (22737) 62500))⟩,
    ⟨78, true, ((mkRat (374719) 1000000))⟩,
    ⟨79, true, ((mkRat (85089) 250000))⟩,
    ⟨135, true, ((mkRat (288869) 1000000))⟩,
    ⟨347, true, ((mkRat (46269) 125000))⟩,
    ⟨348, true, ((mkRat (357197) 1000000))⟩,
    ⟨357, true, ((mkRat (17889) 62500))⟩,
    ⟨459, true, ((mkRat (123637) 1000000))⟩,
    ⟨346, true, ((mkRat (20501) 200000))⟩,
    ⟨368, true, ((mkRat (31269) 250000))⟩,
    ⟨678, true, ((mkRat (31053) 250000))⟩,
    ⟨49, false, ((mkRat (519981) 1000000))⟩,
    ⟨35, true, ((mkRat (152353) 1000000))⟩,
    ⟨345, false, ((mkRat (157847) 250000))⟩,
    ⟨457, false, ((mkRat (35293) 50000))⟩,
    ⟨36, true, ((mkRat (5927) 40000))⟩,
    ⟨367, true, ((mkRat (100989) 1000000))⟩,
    ⟨689, true, ((mkRat (2607) 25000))⟩,
    ⟨467, false, ((mkRat (303907) 500000))⟩,
    ⟨679, true, ((mkRat (133073) 1000000))⟩,
    ⟨79, false, ((mkRat (315951) 500000))⟩,
    ⟨37, true, ((mkRat (85541) 250000))⟩,
    ⟨345, true, ((mkRat (161719) 500000))⟩,
    ⟨357, true, ((mkRat (286989) 1000000))⟩,
    ⟨458, true, ((mkRat (309637) 1000000))⟩,
    ⟨467, true, ((mkRat (41117) 125000))⟩,
    ⟨468, true, ((mkRat (300143) 1000000))⟩,
    ⟨17, true, ((mkRat (32371) 62500))⟩,
    ⟨15, true, ((mkRat (30253) 250000))⟩,
    ⟨45, true, ((mkRat (143087) 1000000))⟩,
    ⟨35, true, ((mkRat (152497) 1000000))⟩,
    ⟨346, true, ((mkRat (51269) 500000))⟩,
    ⟨36, true, ((mkRat (74103) 500000))⟩,
    ⟨367, true, ((mkRat (12641) 125000))⟩,
    ⟨134, true, ((mkRat (83261) 500000))⟩,
    ⟨379, true, ((mkRat (184997) 1000000))⟩,
    ⟨156, true, ((mkRat (51447) 500000))⟩,
    ⟨456, true, ((mkRat (128071) 1000000))⟩,
    ⟨568, true, ((mkRat (4393) 40000))⟩,
    ⟨579, true, ((mkRat (77743) 500000))⟩,
    ⟨578, true, ((mkRat (190489) 1000000))⟩,
    ⟨389, true, ((mkRat (171511) 1000000))⟩,
    ⟨16, true, ((mkRat (158453) 500000))⟩,
    ⟨37, true, ((mkRat (171167) 500000))⟩,
    ⟨46, true, ((mkRat (182079) 500000))⟩,
    ⟨78, true, ((mkRat (376489) 1000000))⟩,
    ⟨79, true, ((mkRat (170743) 500000))⟩,
    ⟨135, true, ((mkRat (144447) 500000))⟩,
    ⟨347, true, ((mkRat (370997) 1000000))⟩,
    ⟨348, true, ((mkRat (357511) 1000000))⟩,
    ⟨357, true, ((mkRat (35891) 125000))⟩,
    ⟨459, true, ((mkRat (3091) 25000))⟩,
    ⟨346, true, ((mkRat (51309) 500000))⟩,
    ⟨368, true, ((mkRat (25057) 200000))⟩,
    ⟨678, true, ((mkRat (15551) 125000))⟩,
    ⟨49, false, ((mkRat (518851) 1000000))⟩,
    ⟨35, true, ((mkRat (76261) 500000))⟩,
    ⟨345, false, ((mkRat (631259) 1000000))⟩,
    ⟨457, false, ((mkRat (705857) 1000000))⟩,
    ⟨36, true, ((mkRat (7413) 50000))⟩,
    ⟨367, true, ((mkRat (25333) 250000))⟩,
    ⟨689, true, ((mkRat (4173) 40000))⟩,
    ⟨467, false, ((mkRat (607811) 1000000))⟩,
    ⟨679, true, ((mkRat (66573) 500000))⟩,
    ⟨79, false, ((mkRat (631901) 1000000))⟩,
    ⟨37, true, ((mkRat (5353) 15625))⟩,
    ⟨345, true, ((mkRat (323689) 1000000))⟩,
    ⟨357, true, ((mkRat (71833) 250000))⟩,
    ⟨458, true, ((mkRat (7741) 25000))⟩,
    ⟨467, true, ((mkRat (329009) 1000000))⟩,
    ⟨468, true, ((mkRat (75047) 250000))⟩,
    ⟨17, true, ((mkRat (517977) 1000000))⟩,
    ⟨15, true, ((mkRat (7567) 62500))⟩,
    ⟨45, true, ((mkRat (35789) 250000))⟩,
    ⟨35, true, ((mkRat (1907) 12500))⟩,
    ⟨346, true, ((mkRat (102627) 1000000))⟩,
    ⟨36, true, ((mkRat (37067) 250000))⟩,
    ⟨367, true, ((mkRat (10137) 100000))⟩,
    ⟨134, true, ((mkRat (41721) 250000))⟩,
    ⟨379, true, ((mkRat (92801) 500000))⟩,
    ⟨156, true, ((mkRat (51451) 500000))⟩,
    ⟨456, true, ((mkRat (12811) 100000))⟩,
    ⟨568, true, ((mkRat (55041) 500000))⟩,
    ⟨579, true, ((mkRat (2439) 15625))⟩,
    ⟨578, true, ((mkRat (19127) 100000))⟩,
    ⟨389, true, ((mkRat (171593) 1000000))⟩,
    ⟨16, true, ((mkRat (158487) 500000))⟩,
    ⟨37, true, ((mkRat (171319) 500000))⟩,
    ⟨46, true, ((mkRat (182133) 500000))⟩,
    ⟨78, true, ((mkRat (37727) 100000))⟩,
    ⟨79, true, ((mkRat (21381) 62500))⟩,
    ⟨135, true, ((mkRat (144451) 500000))⟩,
    ⟨347, true, ((mkRat (185801) 500000))⟩,
    ⟨348, true, ((mkRat (357593) 1000000))⟩,
    ⟨357, true, ((mkRat (28737) 100000))⟩,
    ⟨346, true, ((mkRat (51341) 500000))⟩,
    ⟨368, true, ((mkRat (25073) 200000))⟩,
    ⟨678, true, ((mkRat (62247) 500000))⟩,
    ⟨49, false, ((mkRat (518241) 1000000))⟩,
    ⟨35, true, ((mkRat (152567) 1000000))⟩,
    ⟨345, false, ((mkRat (63117) 100000))⟩,
    ⟨36, true, ((mkRat (9269) 62500))⟩,
    ⟨367, true, ((mkRat (1586) 15625))⟩,
    ⟨467, false, ((mkRat (60781) 100000))⟩,
    ⟨679, true, ((mkRat (133173) 1000000))⟩,
    ⟨79, false, ((mkRat (6319) 10000))⟩,
    ⟨37, true, ((mkRat (42851) 125000))⟩,
    ⟨345, true, ((mkRat (20237) 62500))⟩,
    ⟨357, true, ((mkRat (17969) 62500))⟩,
    ⟨467, true, ((mkRat (82259) 250000))⟩,
    ⟨17, true, ((mkRat (517997) 1000000))⟩,
    ⟨15, true, ((mkRat (121087) 1000000))⟩,
    ⟨35, true, ((mkRat (9537) 62500))⟩,
    ⟨346, true, ((mkRat (3209) 31250))⟩,
    ⟨36, true, ((mkRat (148309) 1000000))⟩,
    ⟨367, true, ((mkRat (101529) 1000000))⟩,
    ⟨134, true, ((mkRat (167081) 1000000))⟩,
    ⟨379, true, ((mkRat (18593) 100000))⟩,
    ⟨156, true, ((mkRat (20581) 200000))⟩,
    ⟨456, true, ((mkRat (128129) 1000000))⟩,
    ⟨579, true, ((mkRat (156373) 1000000))⟩,
    ⟨578, true, ((mkRat (191629) 1000000))⟩,
    ⟨389, true, ((mkRat (42913) 250000))⟩,
    ⟨16, true, ((mkRat (4953) 15625))⟩,
    ⟨37, true, ((mkRat (171419) 500000))⟩,
    ⟨78, true, ((mkRat (377629) 1000000))⟩,
    ⟨79, true, ((mkRat (342373) 1000000))⟩,
    ⟨135, true, ((mkRat (57781) 200000))⟩,
    ⟨347, true, ((mkRat (37193) 100000))⟩,
    ⟨348, true, ((mkRat (89413) 250000))⟩,
    ⟨357, true, ((mkRat (287529) 1000000))⟩,
    ⟨459, true, ((mkRat (123641) 1000000))⟩,
    ⟨346, true, ((mkRat (51359) 500000))⟩,
    ⟨678, true, ((mkRat (62267) 500000))⟩,
    ⟨49, false, ((mkRat (129491) 250000))⟩,
    ⟨35, true, ((mkRat (38149) 250000))⟩,
    ⟨345, false, ((mkRat (631121) 1000000))⟩,
    ⟨36, true, ((mkRat (148329) 1000000))⟩,
    ⟨367, true, ((mkRat (101603) 1000000))⟩,
    ⟨689, true, ((mkRat (20869) 200000))⟩,
    ⟨679, true, ((mkRat (2081) 15625))⟩,
    ⟨37, true, ((mkRat (85733) 250000))⟩,
    ⟨345, true, ((mkRat (323847) 1000000))⟩,
    ⟨357, true, ((mkRat (287603) 1000000))⟩,
    ⟨458, true, ((mkRat (309641) 1000000))⟩,
    ⟨467, true, ((mkRat (329047) 1000000))⟩,
    ⟨468, true, ((mkRat (18763) 62500))⟩,
    ⟨17, true, ((mkRat (64751) 125000))⟩,
    ⟨15, true, ((mkRat (60549) 500000))⟩,
    ⟨45, true, ((mkRat (28637) 200000))⟩,
    ⟨35, true, ((mkRat (15261) 100000))⟩,
    ⟨346, true, ((mkRat (51361) 500000))⟩,
    ⟨36, true, ((mkRat (37083) 250000))⟩,
    ⟨367, true, ((mkRat (101617) 1000000))⟩,
    ⟨134, true, ((mkRat (16717) 100000))⟩,
    ⟨379, true, ((mkRat (186079) 1000000))⟩,
    ⟨156, true, ((mkRat (51453) 500000))⟩,
    ⟨456, true, ((mkRat (128139) 1000000))⟩,
    ⟨568, true, ((mkRat (110249) 1000000))⟩,
    ⟨579, true, ((mkRat (78251) 500000))⟩,
    ⟨578, true, ((mkRat (47951) 250000))⟩,
    ⟨389, true, ((mkRat (42921) 250000))⟩,
    ⟨16, false, ((mkRat (189667) 250000))⟩,
    ⟨16, true, ((mkRat (79251) 250000))⟩,
    ⟨37, true, ((mkRat (342949) 1000000))⟩,
    ⟨46, true, ((mkRat (91081) 250000))⟩,
    ⟨78, true, ((mkRat (94451) 250000))⟩,
    ⟨79, true, ((mkRat (171251) 500000))⟩,
    ⟨135, true, ((mkRat (144453) 500000))⟩,
    ⟨347, true, ((mkRat (372079) 1000000))⟩,
    ⟨348, true, ((mkRat (89421) 250000))⟩,
    ⟨357, true, ((mkRat (287617) 1000000))⟩,
    ⟨346, true, ((mkRat (20547) 200000))⟩,
    ⟨235, true, ((mkRat (579) 5000))⟩,
    ⟨368, true, ((mkRat (62719) 500000))⟩,
    ⟨678, true, ((mkRat (62277) 500000))⟩,
    ⟨49, false, ((mkRat (103567) 200000))⟩,
    ⟨35, true, ((mkRat (152613) 1000000))⟩,
    ⟨345, false, ((mkRat (631099) 1000000))⟩,
    ⟨36, true, ((mkRat (148341) 1000000))⟩,
    ⟨367, true, ((mkRat (2033) 20000))⟩,
    ⟨689, true, ((mkRat (2087) 20000))⟩,
    ⟨467, false, ((mkRat (9497) 15625))⟩,
    ⟨679, true, ((mkRat (13319) 100000))⟩,
    ⟨79, false, ((mkRat (631899) 1000000))⟩,
    ⟨37, true, ((mkRat (342991) 1000000))⟩,
    ⟨345, true, ((mkRat (161937) 500000))⟩,
    ⟨357, true, ((mkRat (5753) 20000))⟩,
    ⟨467, true, ((mkRat (329053) 1000000))⟩,
    ⟨468, true, ((mkRat (300213) 1000000))⟩,
    ⟨17, true, ((mkRat (259007) 500000))⟩,
    ⟨15, true, ((mkRat (7569) 62500))⟩,
    ⟨35, true, ((mkRat (152619) 1000000))⟩,
    ⟨346, true, ((mkRat (102737) 1000000))⟩,
    ⟨36, true, ((mkRat (74171) 500000))⟩,
    ⟨368, true, ((mkRat (31361) 250000))⟩,
    ⟨367, true, ((mkRat (101657) 1000000))⟩,
    ⟨134, true, ((mkRat (41803) 250000))⟩,
    ⟨379, true, ((mkRat (186149) 1000000))⟩,
    ⟨156, true, ((mkRat (102907) 1000000))⟩,
    ⟨456, true, ((mkRat (8009) 62500))⟩,
    ⟨568, true, ((mkRat (4411) 40000))⟩,
    ⟨579, true, ((mkRat (39141) 250000))⟩,
    ⟨578, true, ((mkRat (11993) 62500))⟩,
    ⟨389, true, ((mkRat (171699) 1000000))⟩,
    ⟨16, true, ((mkRat (317011) 1000000))⟩,
    ⟨37, true, ((mkRat (342999) 1000000))⟩,
    ⟨78, true, ((mkRat (11809) 31250))⟩,
    ⟨79, true, ((mkRat (85641) 250000))⟩,
    ⟨135, true, ((mkRat (288907) 1000000))⟩,
    ⟨347, true, ((mkRat (372149) 1000000))⟩,
    ⟨357, true, ((mkRat (287657) 1000000))⟩,
    ⟨358, true, ((mkRat (328719) 1000000))⟩,
    ⟨346, true, ((mkRat (102743) 1000000))⟩,
    ⟨15, true, ((mkRat (60553) 500000))⟩,
    ⟨45, true, ((mkRat (28639) 200000))⟩,
    ⟨678, true, ((mkRat (124563) 1000000))⟩,
    ⟨49, false, ((mkRat (517773) 1000000))⟩,
    ⟨35, true, ((mkRat (7631) 50000))⟩,
    ⟨345, false, ((mkRat (39443) 62500))⟩,
    ⟨36, true, ((mkRat (74173) 500000))⟩,
    ⟨367, true, ((mkRat (12709) 125000))⟩,
    ⟨689, true, ((mkRat (3261) 31250))⟩,
    ⟨679, true, ((mkRat (16649) 125000))⟩,
    ⟨37, true, ((mkRat (171509) 500000))⟩,
    ⟨345, true, ((mkRat (323887) 1000000))⟩,
    ⟨357, true, ((mkRat (35959) 125000))⟩,
    ⟨467, true, ((mkRat (65811) 200000))⟩,
    ⟨468, true, ((mkRat (60043) 200000))⟩,
    ⟨17, true, ((mkRat (518017) 1000000))⟩,
    ⟨35, true, ((mkRat (152623) 1000000))⟩,
    ⟨346, true, ((mkRat (12843) 125000))⟩,
    ⟨36, true, ((mkRat (148347) 1000000))⟩,
    ⟨367, true, ((mkRat (4067) 40000))⟩,
    ⟨134, true, ((mkRat (2613) 15625))⟩,
    ⟨379, true, ((mkRat (93091) 500000))⟩,
    ⟨156, true, ((mkRat (25727) 250000))⟩,
    ⟨456, true, ((mkRat (64073) 500000))⟩,
    ⟨568, true, ((mkRat (110287) 1000000))⟩,
    ⟨579, true, ((mkRat (78297) 500000))⟩,
    ⟨245, true, ((mkRat (104261) 1000000))⟩,
    ⟨389, true, ((mkRat (85853) 500000))⟩,
    ⟨16, true, ((mkRat (158507) 500000))⟩,
    ⟨24, true, ((mkRat (42557) 125000))⟩,
    ⟨68, true, ((mkRat (296287) 1000000))⟩,
    ⟨347, true, ((mkRat (186091) 500000))⟩,
    ⟨348, true, ((mkRat (178853) 500000))⟩,
    ⟨357, true, ((mkRat (11507) 40000))⟩,
    ⟨457, true, ((mkRat (74647) 200000))⟩,
    ⟨346, true, ((mkRat (102747) 1000000))⟩,
    ⟨345, false, ((mkRat (631083) 1000000))⟩,
    ⟨367, true, ((mkRat (101683) 1000000))⟩]
theorem bittt_node_rmmppppmmppppmStage0Records_eq : bittt_node_rmmppppmmppppmStage0Records = bittt_node_rmmppppmmppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmppppmStage0Area0_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area1_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area2_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area3_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area4_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area5_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area6_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area7_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area8_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area9_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area10_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area11_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area12_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area13_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area14_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area15_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area16_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area17_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area18_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area19_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area20_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area21_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area22_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area23_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area24_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area25_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area26_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area27_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area28_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area29_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area30_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area31_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area32_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area33_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area34_checked :
    bittt_node_rmmppppmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records (408,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Area_checked :
    bittt_node_rmmppppmmppppmStage0.area.check .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 4)] bittt_node_rmmppppmmppppmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmStage0Area0_checked, bittt_node_rmmppppmmppppmStage0Area1_checked, bittt_node_rmmppppmmppppmStage0Area2_checked, bittt_node_rmmppppmmppppmStage0Area3_checked, bittt_node_rmmppppmmppppmStage0Area4_checked, bittt_node_rmmppppmmppppmStage0Area5_checked, bittt_node_rmmppppmmppppmStage0Area6_checked, bittt_node_rmmppppmmppppmStage0Area7_checked, bittt_node_rmmppppmmppppmStage0Area8_checked, bittt_node_rmmppppmmppppmStage0Area9_checked, bittt_node_rmmppppmmppppmStage0Area10_checked, bittt_node_rmmppppmmppppmStage0Area11_checked, bittt_node_rmmppppmmppppmStage0Area12_checked, bittt_node_rmmppppmmppppmStage0Area13_checked, bittt_node_rmmppppmmppppmStage0Area14_checked, bittt_node_rmmppppmmppppmStage0Area15_checked, bittt_node_rmmppppmmppppmStage0Area16_checked, bittt_node_rmmppppmmppppmStage0Area17_checked, bittt_node_rmmppppmmppppmStage0Area18_checked, bittt_node_rmmppppmmppppmStage0Area19_checked, bittt_node_rmmppppmmppppmStage0Area20_checked, bittt_node_rmmppppmmppppmStage0Area21_checked, bittt_node_rmmppppmmppppmStage0Area22_checked, bittt_node_rmmppppmmppppmStage0Area23_checked, bittt_node_rmmppppmmppppmStage0Area24_checked, bittt_node_rmmppppmmppppmStage0Area25_checked, bittt_node_rmmppppmmppppmStage0Area26_checked, bittt_node_rmmppppmmppppmStage0Area27_checked, bittt_node_rmmppppmmppppmStage0Area28_checked, bittt_node_rmmppppmmppppmStage0Area29_checked, bittt_node_rmmppppmmppppmStage0Area30_checked, bittt_node_rmmppppmmppppmStage0Area31_checked, bittt_node_rmmppppmmppppmStage0Area32_checked, bittt_node_rmmppppmmppppmStage0Area33_checked, bittt_node_rmmppppmmppppmStage0Area34_checked]

theorem bittt_node_rmmppppmmppppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmppppmStage0.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Factors_checked : bittt_node_rmmppppmmppppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmStage0Factors0_checked, bittt_node_rmmppppmmppppmStage0Factors1_checked]

def bittt_node_rmmppppmmppppmStage0CutData1 : List Cut := (bittt_node_rmmppppmmppppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmppppmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (635467) 1000000)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0CutData1 = some bittt_node_rmmppppmmppppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0CutData2 : List Cut := (bittt_node_rmmppppmmppppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmppppmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (91617) 500000), (mkRat (635467) 1000000)), ((mkRat (185141) 1000000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (221963) 250000)), ((mkRat (219447) 1000000), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0CutBox1 bittt_node_rmmppppmmppppmStage0CutData2 = some bittt_node_rmmppppmmppppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0CutData3 : List Cut := (bittt_node_rmmppppmmppppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmppppmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (91617) 500000), (mkRat (635467) 1000000)), ((mkRat (185141) 1000000), (mkRat (144193) 250000)), ((mkRat (403241) 1000000), (mkRat (221963) 250000)), ((mkRat (219447) 1000000), (mkRat (597607) 1000000)), ((mkRat (74081) 100000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0CutBox2 bittt_node_rmmppppmmppppmStage0CutData3 = some bittt_node_rmmppppmmppppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0CutData4 : List Cut := (bittt_node_rmmppppmmppppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmppppmStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (183277) 1000000), (mkRat (635467) 1000000)), ((mkRat (185229) 1000000), (mkRat (144193) 250000)), ((mkRat (403241) 1000000), (mkRat (443451) 500000)), ((mkRat (109811) 500000), (mkRat (298449) 500000)), ((mkRat (74081) 100000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0CutBox3 bittt_node_rmmppppmmppppmStage0CutData4 = some bittt_node_rmmppppmmppppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0CutData5 : List Cut := (bittt_node_rmmppppmmppppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmppppmStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (22911) 125000), (mkRat (635467) 1000000)), ((mkRat (185251) 1000000), (mkRat (144193) 250000)), ((mkRat (403327) 1000000), (mkRat (886807) 1000000)), ((mkRat (54913) 250000), (mkRat (298449) 500000)), ((mkRat (74081) 100000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0CutBox4 bittt_node_rmmppppmmppppmStage0CutData5 = some bittt_node_rmmppppmmppppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage0CutData6 : List Cut := (bittt_node_rmmppppmmppppmStage0.coordinate.updates.drop 25).take 2
def bittt_node_rmmppppmmppppmStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (22911) 125000), (mkRat (635467) 1000000)), ((mkRat (185251) 1000000), (mkRat (144193) 250000)), ((mkRat (403341) 1000000), (mkRat (886807) 1000000)), ((mkRat (54913) 250000), (mkRat (596887) 1000000)), ((mkRat (74081) 100000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0CutBox5 bittt_node_rmmppppmmppppmStage0CutData6 = some bittt_node_rmmppppmmppppmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0.coordinate.updates = some bittt_node_rmmppppmmppppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmppppmStage0CutData1 ++ (bittt_node_rmmppppmmppppmStage0CutData2 ++ (bittt_node_rmmppppmmppppmStage0CutData3 ++ (bittt_node_rmmppppmmppppmStage0CutData4 ++ (bittt_node_rmmppppmmppppmStage0CutData5 ++ (bittt_node_rmmppppmmppppmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rmmppppmmppppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmppppmStage0CutBox6 = bittt_node_rmmppppmmppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0Input updates = some bittt_node_rmmppppmmppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmppppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmppppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmppppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmppppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmppppmStage0Cut5_checked (bittt_node_rmmppppmmppppmStage0Cut6_checked)))))))

theorem bittt_node_rmmppppmmppppmStage0Coordinate_checked :
    bittt_node_rmmppppmmppppmStage0.coordinate.check .bittt bittt_node_rmmppppmmppppmStage0Input bittt_node_rmmppppmmppppmStage0Facts5 bittt_node_rmmppppmmppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmppppmStage0Factors_checked bittt_node_rmmppppmmppppmStage0Cuts_checked

theorem bittt_node_rmmppppmmppppmStage0_checked : bittt_node_rmmppppmmppppmStage0.check .bittt bittt_node_rmmppppmmppppmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmppppmStage0Signs_checked bittt_node_rmmppppmmppppmStage0Area_checked (bittt_node_rmmppppmmppppmStage0Records_eq ▸ bittt_node_rmmppppmmppppmStage0Coordinate_checked)

def bittt_node_rmmppppmmppppmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (42557) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (22911) 125000), (mkRat (635467) 1000000)), ((mkRat (185251) 1000000), (mkRat (144193) 250000)), ((mkRat (403341) 1000000), (mkRat (886807) 1000000)), ((mkRat (54913) 250000), (mkRat (596887) 1000000)), ((mkRat (74081) 100000), 1), ((mkRat (503343) 1000000), (mkRat (11027) 12500)), ((mkRat (487383) 1000000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppppmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmppppmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmppppmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmppppmStage1Facts1 : List SFact := bittt_node_rmmppppmmppppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage1Facts0
theorem bittt_node_rmmppppmmppppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts0 bittt_node_rmmppppmmppppmStage1SignData1 = some bittt_node_rmmppppmmppppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmppppmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmppppmStage1Facts2 : List SFact := bittt_node_rmmppppmmppppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage1Facts1
theorem bittt_node_rmmppppmmppppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts1 bittt_node_rmmppppmmppppmStage1SignData2 = some bittt_node_rmmppppmmppppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmppppmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmppppmStage1Facts3 : List SFact := bittt_node_rmmppppmmppppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage1Facts2
theorem bittt_node_rmmppppmmppppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts2 bittt_node_rmmppppmmppppmStage1SignData3 = some bittt_node_rmmppppmmppppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmppppmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmppppmStage1Facts4 : List SFact := bittt_node_rmmppppmmppppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage1Facts3
theorem bittt_node_rmmppppmmppppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts3 bittt_node_rmmppppmmppppmStage1SignData4 = some bittt_node_rmmppppmmppppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmppppmStage1.signs.drop 32).take 8
def bittt_node_rmmppppmmppppmStage1Facts5 : List SFact := bittt_node_rmmppppmmppppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmStage1Facts4
theorem bittt_node_rmmppppmmppppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts4 bittt_node_rmmppppmmppppmStage1SignData5 = some bittt_node_rmmppppmmppppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts0 bittt_node_rmmppppmmppppmStage1.signs = some bittt_node_rmmppppmmppppmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmppppmStage1SignData1 ++ (bittt_node_rmmppppmmppppmStage1SignData2 ++ (bittt_node_rmmppppmmppppmStage1SignData3 ++ (bittt_node_rmmppppmmppppmStage1SignData4 ++ (bittt_node_rmmppppmmppppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts0 steps = some bittt_node_rmmppppmmppppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppppmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmppppmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmppppmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmppppmStage1Signs4_checked (bittt_node_rmmppppmmppppmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmppppmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Seeds_checked : bittt_node_rmmppppmmppppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmStage1Seeds0_checked, bittt_node_rmmppppmmppppmStage1Seeds1_checked, bittt_node_rmmppppmmppppmStage1Seeds2_checked, bittt_node_rmmppppmmppppmStage1Seeds3_checked, bittt_node_rmmppppmmppppmStage1Seeds4_checked, bittt_node_rmmppppmmppppmStage1Seeds5_checked, bittt_node_rmmppppmmppppmStage1Seeds6_checked, bittt_node_rmmppppmmppppmStage1Seeds7_checked, bittt_node_rmmppppmmppppmStage1Seeds8_checked]

def bittt_node_rmmppppmmppppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (7950117) 62500000))⟩,
    ⟨17, true, ((mkRat (25706107) 50000000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (81326467) 100000000))⟩,
    ⟨38, false, ((mkRat (954673381) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (953189101) 1000000000))⟩,
    ⟨48, false, ((mkRat (406698341) 500000000))⟩,
    ⟨78, false, ((mkRat (754679178631) 1000000000000))⟩,
    ⟨79, false, ((mkRat (362207181987) 500000000000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨345, false, ((mkRat (155466724771) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (2014113881) 3125000000))⟩,
    ⟨458, false, ((mkRat (321481216173) 500000000000))⟩,
    ⟨479, false, ((mkRat (1407116107) 6250000000))⟩,
    ⟨18, true, ((mkRat (403487) 1000000))⟩,
    ⟨49, false, ((mkRat (58119) 100000))⟩,
    ⟨35, true, ((mkRat (124913) 1000000))⟩,
    ⟨36, true, ((mkRat (65309) 500000))⟩,
    ⟨134, true, ((mkRat (18623) 125000))⟩,
    ⟨139, true, ((mkRat (36463) 250000))⟩,
    ⟨379, true, ((mkRat (9731) 62500))⟩,
    ⟨156, true, ((mkRat (101331) 1000000))⟩,
    ⟨456, true, ((mkRat (121901) 1000000))⟩,
    ⟨579, true, ((mkRat (61941) 500000))⟩,
    ⟨679, true, ((mkRat (47849) 500000))⟩,
    ⟨49, true, ((mkRat (26909) 125000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨389, true, ((mkRat (40661) 250000))⟩,
    ⟨16, true, ((mkRat (80383) 250000))⟩,
    ⟨37, true, ((mkRat (158309) 500000))⟩,
    ⟨79, false, ((mkRat (322459) 500000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (154941) 500000))⟩,
    ⟨135, true, ((mkRat (287331) 1000000))⟩,
    ⟨138, true, ((mkRat (50187) 125000))⟩,
    ⟨347, true, ((mkRat (5339) 15625))⟩,
    ⟨348, true, ((mkRat (87161) 250000))⟩,
    ⟨467, true, ((mkRat (140849) 500000))⟩,
    ⟨459, true, ((mkRat (32033) 250000))⟩,
    ⟨346, true, ((mkRat (97399) 1000000))⟩,
    ⟨368, true, ((mkRat (14623) 125000))⟩,
    ⟨469, true, ((mkRat (104371) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨49, false, ((mkRat (137577) 250000))⟩,
    ⟨358, false, ((mkRat (353961) 500000))⟩,
    ⟨457, false, ((mkRat (176701) 250000))⟩,
    ⟨35, true, ((mkRat (29147) 200000))⟩,
    ⟨345, false, ((mkRat (10043) 15625))⟩,
    ⟨36, true, ((mkRat (71671) 500000))⟩,
    ⟨19, true, ((mkRat (56451) 250000))⟩,
    ⟨39, false, ((mkRat (419703) 500000))⟩,
    ⟨689, true, ((mkRat (103049) 1000000))⟩,
    ⟨467, false, ((mkRat (608039) 1000000))⟩,
    ⟨379, true, ((mkRat (1247) 8000))⟩,
    ⟨679, true, ((mkRat (125157) 1000000))⟩,
    ⟨79, false, ((mkRat (314779) 500000))⟩,
    ⟨18, true, ((mkRat (102951) 250000))⟩,
    ⟨37, true, ((mkRat (164671) 500000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨345, true, ((mkRat (3123) 10000))⟩,
    ⟨347, true, ((mkRat (547) 1600))⟩,
    ⟨458, true, ((mkRat (78533) 250000))⟩,
    ⟨467, true, ((mkRat (10079) 31250))⟩,
    ⟨468, true, ((mkRat (15021) 50000))⟩,
    ⟨17, true, ((mkRat (258367) 500000))⟩,
    ⟨15, true, ((mkRat (13047) 100000))⟩,
    ⟨35, true, ((mkRat (15117) 100000))⟩,
    ⟨346, true, ((mkRat (49647) 500000))⟩,
    ⟨139, true, ((mkRat (84701) 500000))⟩,
    ⟨36, true, ((mkRat (144611) 1000000))⟩,
    ⟨134, true, ((mkRat (31469) 200000))⟩,
    ⟨379, true, ((mkRat (42413) 250000))⟩,
    ⟨156, true, ((mkRat (51291) 500000))⟩,
    ⟨456, true, ((mkRat (126429) 1000000))⟩,
    ⟨568, true, ((mkRat (106677) 1000000))⟩,
    ⟨579, true, ((mkRat (146641) 1000000))⟩,
    ⟨49, true, ((mkRat (216197) 1000000))⟩,
    ⟨578, true, ((mkRat (21967) 125000))⟩,
    ⟨389, true, ((mkRat (168779) 1000000))⟩,
    ⟨16, true, ((mkRat (81513) 250000))⟩,
    ⟨37, true, ((mkRat (330611) 1000000))⟩,
    ⟨78, true, ((mkRat (45217) 125000))⟩,
    ⟨79, true, ((mkRat (332641) 1000000))⟩,
    ⟨135, true, ((mkRat (144291) 500000))⟩,
    ⟨138, true, ((mkRat (431181) 1000000))⟩,
    ⟨347, true, ((mkRat (88913) 250000))⟩,
    ⟨348, true, ((mkRat (354779) 1000000))⟩,
    ⟨459, true, ((mkRat (16069) 125000))⟩,
    ⟨346, true, ((mkRat (100693) 1000000))⟩,
    ⟨368, true, ((mkRat (25379) 200000))⟩,
    ⟨469, true, ((mkRat (104457) 1000000))⟩,
    ⟨578, true, ((mkRat (182321) 1000000))⟩,
    ⟨678, true, ((mkRat (122773) 1000000))⟩,
    ⟨49, false, ((mkRat (527549) 1000000))⟩,
    ⟨35, true, ((mkRat (75679) 500000))⟩,
    ⟨345, false, ((mkRat (126437) 200000))⟩,
    ⟨457, false, ((mkRat (11013) 15625))⟩,
    ⟨36, true, ((mkRat (147393) 1000000))⟩,
    ⟨367, true, ((mkRat (48379) 500000))⟩,
    ⟨19, true, ((mkRat (7067) 31250))⟩,
    ⟨689, true, ((mkRat (51967) 500000))⟩,
    ⟨467, false, ((mkRat (15189) 25000))⟩,
    ⟨679, true, ((mkRat (16519) 125000))⟩,
    ⟨79, false, ((mkRat (39323) 62500))⟩,
    ⟨18, true, ((mkRat (25759) 62500))⟩,
    ⟨37, true, ((mkRat (337151) 1000000))⟩,
    ⟨78, true, ((mkRat (368321) 1000000))⟩,
    ⟨345, true, ((mkRat (160061) 500000))⟩,
    ⟨357, true, ((mkRat (141379) 500000))⟩,
    ⟨458, true, ((mkRat (39319) 125000))⟩,
    ⟨467, true, ((mkRat (329609) 1000000))⟩,
    ⟨468, true, ((mkRat (301391) 1000000))⟩,
    ⟨17, true, ((mkRat (258733) 500000))⟩,
    ⟨15, true, ((mkRat (132949) 1000000))⟩,
    ⟨35, true, ((mkRat (76209) 500000))⟩,
    ⟨346, true, ((mkRat (10113) 100000))⟩,
    ⟨139, true, ((mkRat (35051) 200000))⟩,
    ⟨36, true, ((mkRat (147667) 1000000))⟩,
    ⟨367, true, ((mkRat (6097) 62500))⟩,
    ⟨134, true, ((mkRat (164133) 1000000))⟩,
    ⟨379, true, ((mkRat (180983) 1000000))⟩,
    ⟨156, true, ((mkRat (102809) 1000000))⟩,
    ⟨456, true, ((mkRat (127533) 1000000))⟩,
    ⟨568, true, ((mkRat (7) 64))⟩,
    ⟨579, true, ((mkRat (9551) 62500))⟩,
    ⟨49, true, ((mkRat (43247) 200000))⟩,
    ⟨578, true, ((mkRat (92791) 500000))⟩,
    ⟨389, true, ((mkRat (170123) 1000000))⟩,
    ⟨16, true, ((mkRat (164379) 500000))⟩,
    ⟨37, true, ((mkRat (338219) 1000000))⟩,
    ⟨78, true, ((mkRat (185791) 500000))⟩,
    ⟨79, true, ((mkRat (5294) 15625))⟩,
    ⟨135, true, ((mkRat (288809) 1000000))⟩,
    ⟨138, true, ((mkRat (219189) 500000))⟩,
    ⟨347, true, ((mkRat (366983) 1000000))⟩,
    ⟨348, true, ((mkRat (356123) 1000000))⟩,
    ⟨357, true, ((mkRat (8861) 31250))⟩,
    ⟨459, true, ((mkRat (128591) 1000000))⟩,
    ⟨346, true, ((mkRat (3193) 31250))⟩,
    ⟨368, true, ((mkRat (5171) 40000))⟩,
    ⟨469, true, ((mkRat (5223) 50000))⟩,
    ⟨578, true, ((mkRat (92797) 500000))⟩,
    ⟨678, true, ((mkRat (15483) 125000))⟩,
    ⟨49, false, ((mkRat (260687) 500000))⟩,
    ⟨35, true, ((mkRat (2384) 15625))⟩,
    ⟨345, false, ((mkRat (39393) 62500))⟩,
    ⟨457, false, ((mkRat (352339) 500000))⟩,
    ⟨36, true, ((mkRat (14839) 100000))⟩,
    ⟨367, true, ((mkRat (20023) 200000))⟩,
    ⟨19, true, ((mkRat (226239) 1000000))⟩,
    ⟨689, true, ((mkRat (1627) 15625))⟩,
    ⟨467, false, ((mkRat (121499) 200000))⟩,
    ⟨679, true, ((mkRat (33349) 250000))⟩,
    ⟨79, false, ((mkRat (78641) 125000))⟩,
    ⟨18, true, ((mkRat (412239) 1000000))⟩,
    ⟨37, true, ((mkRat (68301) 200000))⟩,
    ⟨78, true, ((mkRat (185797) 500000))⟩,
    ⟨345, true, ((mkRat (322709) 1000000))⟩,
    ⟨357, true, ((mkRat (57223) 200000))⟩,
    ⟨458, true, ((mkRat (314591) 1000000))⟩,
    ⟨467, true, ((mkRat (41357) 125000))⟩,
    ⟨468, true, ((mkRat (75397) 250000))⟩,
    ⟨17, true, ((mkRat (4143) 8000))⟩,
    ⟨15, true, ((mkRat (13349) 100000))⟩,
    ⟨35, true, ((mkRat (9567) 62500))⟩,
    ⟨346, true, ((mkRat (20459) 200000))⟩,
    ⟨139, true, ((mkRat (180007) 1000000))⟩,
    ⟨36, true, ((mkRat (297) 2000))⟩,
    ⟨367, true, ((mkRat (20117) 200000))⟩,
    ⟨134, true, ((mkRat (166077) 1000000))⟩,
    ⟨379, true, ((mkRat (46057) 250000))⟩,
    ⟨156, true, ((mkRat (51441) 500000))⟩,
    ⟨456, true, ((mkRat (63981) 500000))⟩,
    ⟨568, true, ((mkRat (110003) 1000000))⟩,
    ⟨579, true, ((mkRat (30883) 200000))⟩,
    ⟨49, true, ((mkRat (108123) 500000))⟩,
    ⟨578, true, ((mkRat (94399) 500000))⟩,
    ⟨389, true, ((mkRat (42807) 250000))⟩,
    ⟨16, true, ((mkRat (82343) 250000))⟩,
    ⟨37, true, ((mkRat (68417) 200000))⟩,
    ⟨78, true, ((mkRat (187399) 500000))⟩,
    ⟨79, true, ((mkRat (68083) 200000))⟩,
    ⟨135, true, ((mkRat (144441) 500000))⟩,
    ⟨138, true, ((mkRat (88847) 200000))⟩,
    ⟨347, true, ((mkRat (92557) 250000))⟩,
    ⟨348, true, ((mkRat (89307) 250000))⟩,
    ⟨357, true, ((mkRat (57317) 200000))⟩,
    ⟨459, true, ((mkRat (128603) 1000000))⟩,
    ⟨346, true, ((mkRat (102601) 1000000))⟩,
    ⟨368, true, ((mkRat (13051) 100000))⟩,
    ⟨469, true, ((mkRat (104461) 1000000))⟩,
    ⟨678, true, ((mkRat (124221) 1000000))⟩,
    ⟨49, false, ((mkRat (20791) 40000))⟩,
    ⟨35, true, ((mkRat (153157) 1000000))⟩,
    ⟨345, false, ((mkRat (125957) 200000))⟩,
    ⟨457, false, ((mkRat (704663) 1000000))⟩,
    ⟨36, true, ((mkRat (74353) 500000))⟩,
    ⟨367, true, ((mkRat (1267) 12500))⟩,
    ⟨19, true, ((mkRat (56573) 250000))⟩,
    ⟨689, true, ((mkRat (104287) 1000000))⟩,
    ⟨467, false, ((mkRat (607473) 1000000))⟩,
    ⟨679, true, ((mkRat (8353) 62500))⟩,
    ⟨79, false, ((mkRat (125823) 200000))⟩,
    ⟨18, true, ((mkRat (103073) 250000))⟩,
    ⟨37, true, ((mkRat (171533) 500000))⟩,
    ⟨345, true, ((mkRat (323563) 1000000))⟩,
    ⟨357, true, ((mkRat (898) 3125))⟩,
    ⟨458, true, ((mkRat (314603) 1000000))⟩,
    ⟨467, true, ((mkRat (331109) 1000000))⟩,
    ⟨468, true, ((mkRat (75437) 250000))⟩,
    ⟨17, true, ((mkRat (518021) 1000000))⟩,
    ⟨15, true, ((mkRat (133749) 1000000))⟩,
    ⟨35, true, ((mkRat (76653) 500000))⟩,
    ⟨346, true, ((mkRat (20527) 200000))⟩,
    ⟨139, true, ((mkRat (22671) 125000))⟩,
    ⟨36, true, ((mkRat (148739) 1000000))⟩,
    ⟨367, true, ((mkRat (101501) 1000000))⟩,
    ⟨134, true, ((mkRat (41647) 250000))⟩,
    ⟨379, true, ((mkRat (185081) 1000000))⟩,
    ⟨156, true, ((mkRat (102907) 1000000))⟩,
    ⟨456, true, ((mkRat (128099) 1000000))⟩,
    ⟨568, true, ((mkRat (13813) 125000))⟩,
    ⟨579, true, ((mkRat (38889) 250000))⟩,
    ⟨49, true, ((mkRat (54063) 250000))⟩,
    ⟨578, true, ((mkRat (47643) 250000))⟩,
    ⟨389, true, ((mkRat (34309) 200000))⟩,
    ⟨16, true, ((mkRat (41207) 125000))⟩,
    ⟨37, true, ((mkRat (8581) 25000))⟩,
    ⟨78, true, ((mkRat (94143) 250000))⟩,
    ⟨79, true, ((mkRat (85389) 250000))⟩,
    ⟨135, true, ((mkRat (288907) 1000000))⟩,
    ⟨138, true, ((mkRat (445913) 1000000))⟩,
    ⟨347, true, ((mkRat (371081) 1000000))⟩,
    ⟨348, true, ((mkRat (71509) 200000))⟩,
    ⟨357, true, ((mkRat (287501) 1000000))⟩,
    ⟨459, true, ((mkRat (4019) 31250))⟩,
    ⟨346, true, ((mkRat (102717) 1000000))⟩,
    ⟨368, true, ((mkRat (65433) 500000))⟩,
    ⟨469, true, ((mkRat (52231) 500000))⟩,
    ⟨678, true, ((mkRat (124417) 1000000))⟩,
    ⟨49, false, ((mkRat (259317) 500000))⟩,
    ⟨35, true, ((mkRat (153331) 1000000))⟩,
    ⟨345, false, ((mkRat (157413) 250000))⟩,
    ⟨457, false, ((mkRat (704657) 1000000))⟩,
    ⟨36, true, ((mkRat (74397) 500000))⟩,
    ⟨367, true, ((mkRat (101709) 1000000))⟩,
    ⟨19, true, ((mkRat (226311) 1000000))⟩,
    ⟨689, true, ((mkRat (104333) 1000000))⟩,
    ⟨467, false, ((mkRat (303733) 500000))⟩,
    ⟨679, true, ((mkRat (33431) 250000))⟩,
    ⟨79, false, ((mkRat (62911) 100000))⟩,
    ⟨18, true, ((mkRat (412311) 1000000))⟩,
    ⟨37, true, ((mkRat (343503) 1000000))⟩,
    ⟨345, true, ((mkRat (40477) 125000))⟩,
    ⟨357, true, ((mkRat (287709) 1000000))⟩,
    ⟨458, true, ((mkRat (19663) 62500))⟩,
    ⟨467, true, ((mkRat (165593) 500000))⟩,
    ⟨468, true, ((mkRat (60359) 200000))⟩,
    ⟨17, true, ((mkRat (259031) 500000))⟩,
    ⟨15, true, ((mkRat (33457) 250000))⟩,
    ⟨35, true, ((mkRat (153371) 1000000))⟩,
    ⟨346, true, ((mkRat (51363) 500000))⟩,
    ⟨139, true, ((mkRat (7269) 40000))⟩,
    ⟨36, true, ((mkRat (148803) 1000000))⟩,
    ⟨367, true, ((mkRat (101747) 1000000))⟩,
    ⟨134, true, ((mkRat (83477) 500000))⟩,
    ⟨379, true, ((mkRat (185693) 1000000))⟩,
    ⟨156, true, ((mkRat (51457) 500000))⟩,
    ⟨456, true, ((mkRat (64069) 500000))⟩,
    ⟨568, true, ((mkRat (110763) 1000000))⟩,
    ⟨579, true, ((mkRat (19521) 125000))⟩,
    ⟨49, true, ((mkRat (108127) 500000))⟩,
    ⟨578, true, ((mkRat (191357) 1000000))⟩,
    ⟨389, true, ((mkRat (42907) 250000))⟩,
    ⟨16, true, ((mkRat (164871) 500000))⟩,
    ⟨37, true, ((mkRat (6871) 20000))⟩,
    ⟨78, true, ((mkRat (377357) 1000000))⟩,
    ⟨79, true, ((mkRat (42771) 125000))⟩,
    ⟨135, true, ((mkRat (144457) 500000))⟩,
    ⟨138, true, ((mkRat (446353) 1000000))⟩,
    ⟨347, true, ((mkRat (371693) 1000000))⟩,
    ⟨348, true, ((mkRat (89407) 250000))⟩,
    ⟨357, true, ((mkRat (287747) 1000000))⟩,
    ⟨459, true, ((mkRat (128609) 1000000))⟩,
    ⟨346, true, ((mkRat (51391) 500000))⟩,
    ⟨368, true, ((mkRat (1637) 12500))⟩,
    ⟨678, true, ((mkRat (15563) 125000))⟩,
    ⟨49, false, ((mkRat (259011) 500000))⟩,
    ⟨35, true, ((mkRat (76689) 500000))⟩,
    ⟨345, false, ((mkRat (314779) 500000))⟩,
    ⟨457, false, ((mkRat (44041) 62500))⟩,
    ⟨36, true, ((mkRat (3721) 25000))⟩,
    ⟨367, true, ((mkRat (20377) 200000))⟩,
    ⟨19, true, ((mkRat (56579) 250000))⟩,
    ⟨689, true, ((mkRat (20869) 200000))⟩,
    ⟨467, false, ((mkRat (121493) 200000))⟩,
    ⟨679, true, ((mkRat (133753) 1000000))⟩,
    ⟨79, false, ((mkRat (629109) 1000000))⟩,
    ⟨18, true, ((mkRat (103079) 250000))⟩,
    ⟨37, true, ((mkRat (13749) 40000))⟩,
    ⟨345, true, ((mkRat (4049) 12500))⟩,
    ⟨357, true, ((mkRat (57577) 200000))⟩,
    ⟨458, true, ((mkRat (314609) 1000000))⟩,
    ⟨467, true, ((mkRat (66243) 200000))⟩,
    ⟨468, true, ((mkRat (301807) 1000000))⟩,
    ⟨17, true, ((mkRat (518083) 1000000))⟩,
    ⟨15, true, ((mkRat (133849) 1000000))⟩,
    ⟨35, true, ((mkRat (38351) 250000))⟩,
    ⟨346, true, ((mkRat (25697) 250000))⟩,
    ⟨139, true, ((mkRat (90991) 500000))⟩,
    ⟨36, true, ((mkRat (74423) 500000))⟩,
    ⟨367, true, ((mkRat (10191) 100000))⟩,
    ⟨134, true, ((mkRat (167151) 1000000))⟩,
    ⟨379, true, ((mkRat (93011) 500000))⟩,
    ⟨156, true, ((mkRat (51459) 500000))⟩,
    ⟨456, true, ((mkRat (128157) 1000000))⟩,
    ⟨568, true, ((mkRat (110877) 1000000))⟩,
    ⟨579, true, ((mkRat (156447) 1000000))⟩,
    ⟨578, true, ((mkRat (95859) 500000))⟩,
    ⟨389, true, ((mkRat (21461) 125000))⟩,
    ⟨16, true, ((mkRat (329767) 1000000))⟩,
    ⟨37, true, ((mkRat (85939) 250000))⟩,
    ⟨78, true, ((mkRat (188859) 500000))⟩,
    ⟨79, true, ((mkRat (342447) 1000000))⟩,
    ⟨135, true, ((mkRat (144459) 500000))⟩,
    ⟨138, true, ((mkRat (44667) 100000))⟩,
    ⟨347, true, ((mkRat (186011) 500000))⟩,
    ⟨348, true, ((mkRat (44711) 125000))⟩,
    ⟨357, true, ((mkRat (28791) 100000))⟩,
    ⟨459, true, ((mkRat (12861) 100000))⟩,
    ⟨346, true, ((mkRat (102819) 1000000))⟩,
    ⟨368, true, ((mkRat (131027) 1000000))⟩,
    ⟨678, true, ((mkRat (1946) 15625))⟩,
    ⟨49, false, ((mkRat (517743) 1000000))⟩,
    ⟨35, true, ((mkRat (153409) 1000000))⟩,
    ⟨345, false, ((mkRat (629509) 1000000))⟩,
    ⟨457, false, ((mkRat (140931) 200000))⟩,
    ⟨36, true, ((mkRat (74433) 500000))⟩,
    ⟨367, true, ((mkRat (20397) 200000))⟩,
    ⟨19, true, ((mkRat (226319) 1000000))⟩,
    ⟨467, false, ((mkRat (75933) 125000))⟩,
    ⟨679, true, ((mkRat (26753) 200000))⟩,
    ⟨79, false, ((mkRat (157277) 250000))⟩,
    ⟨18, true, ((mkRat (412319) 1000000))⟩,
    ⟨37, true, ((mkRat (343851) 1000000))⟩,
    ⟨345, true, ((mkRat (40497) 125000))⟩,
    ⟨357, true, ((mkRat (57597) 200000))⟩,
    ⟨458, true, ((mkRat (31461) 100000))⟩,
    ⟨467, true, ((mkRat (331227) 1000000))⟩,
    ⟨17, true, ((mkRat (103619) 200000))⟩,
    ⟨15, true, ((mkRat (133863) 1000000))⟩,
    ⟨35, true, ((mkRat (153423) 1000000))⟩,
    ⟨346, true, ((mkRat (51411) 500000))⟩,
    ⟨139, true, ((mkRat (182119) 1000000))⟩,
    ⟨36, true, ((mkRat (148869) 1000000))⟩,
    ⟨367, true, ((mkRat (50999) 500000))⟩,
    ⟨134, true, ((mkRat (167241) 1000000))⟩,
    ⟨379, true, ((mkRat (46543) 250000))⟩,
    ⟨156, true, ((mkRat (2573) 25000))⟩,
    ⟨456, true, ((mkRat (128167) 1000000))⟩,
    ⟨579, true, ((mkRat (156577) 1000000))⟩,
    ⟨49, true, ((mkRat (43251) 200000))⟩,
    ⟨578, true, ((mkRat (95947) 500000))⟩,
    ⟨389, true, ((mkRat (4293) 25000))⟩,
    ⟨16, false, ((mkRat (758131) 1000000))⟩,
    ⟨16, true, ((mkRat (329783) 1000000))⟩,
    ⟨37, true, ((mkRat (343867) 1000000))⟩,
    ⟨48, true, ((mkRat (80451) 200000))⟩,
    ⟨78, true, ((mkRat (188947) 500000))⟩,
    ⟨79, true, ((mkRat (342577) 1000000))⟩,
    ⟨135, true, ((mkRat (7223) 25000))⟩,
    ⟨138, true, ((mkRat (446839) 1000000))⟩,
    ⟨347, true, ((mkRat (93043) 250000))⟩,
    ⟨348, true, ((mkRat (8943) 25000))⟩,
    ⟨357, true, ((mkRat (143999) 500000))⟩,
    ⟨346, true, ((mkRat (25709) 250000))⟩,
    ⟨235, true, ((mkRat (14477) 125000))⟩,
    ⟨678, true, ((mkRat (31141) 250000))⟩,
    ⟨49, false, ((mkRat (517613) 1000000))⟩,
    ⟨35, true, ((mkRat (76713) 500000))⟩,
    ⟨345, false, ((mkRat (314743) 500000))⟩,
    ⟨36, true, ((mkRat (74439) 500000))⟩,
    ⟨367, true, ((mkRat (102033) 1000000))⟩,
    ⟨19, true, ((mkRat (2829) 12500))⟩,
    ⟨689, true, ((mkRat (52179) 500000))⟩,
    ⟨679, true, ((mkRat (133771) 1000000))⟩,
    ⟨18, true, ((mkRat (2577) 6250))⟩,
    ⟨37, true, ((mkRat (343911) 1000000))⟩,
    ⟨345, true, ((mkRat (324003) 1000000))⟩,
    ⟨357, true, ((mkRat (288033) 1000000))⟩,
    ⟨467, true, ((mkRat (331233) 1000000))⟩,
    ⟨468, true, ((mkRat (15091) 50000))⟩,
    ⟨15, true, ((mkRat (13387) 100000))⟩,
    ⟨35, true, ((mkRat (19179) 125000))⟩,
    ⟨346, true, ((mkRat (102837) 1000000))⟩,
    ⟨139, true, ((mkRat (91091) 500000))⟩,
    ⟨368, true, ((mkRat (65533) 500000))⟩,
    ⟨36, true, ((mkRat (148879) 1000000))⟩,
    ⟨367, true, ((mkRat (102039) 1000000))⟩,
    ⟨134, true, ((mkRat (167283) 1000000))⟩,
    ⟨379, true, ((mkRat (93121) 500000))⟩,
    ⟨456, true, ((mkRat (32043) 250000))⟩,
    ⟨568, true, ((mkRat (110957) 1000000))⟩,
    ⟨579, true, ((mkRat (156639) 1000000))⟩,
    ⟨578, true, ((mkRat (191979) 1000000))⟩,
    ⟨389, true, ((mkRat (34347) 200000))⟩,
    ⟨16, true, ((mkRat (32979) 100000))⟩,
    ⟨37, true, ((mkRat (171959) 500000))⟩,
    ⟨78, true, ((mkRat (377979) 1000000))⟩,
    ⟨79, true, ((mkRat (342639) 1000000))⟩,
    ⟨138, true, ((mkRat (446917) 1000000))⟩,
    ⟨347, true, ((mkRat (186121) 500000))⟩,
    ⟨357, true, ((mkRat (288039) 1000000))⟩,
    ⟨358, true, ((mkRat (335023) 1000000))⟩,
    ⟨346, true, ((mkRat (25711) 250000))⟩,
    ⟨15, true, ((mkRat (133873) 1000000))⟩,
    ⟨678, true, ((mkRat (124573) 1000000))⟩,
    ⟨49, false, ((mkRat (517551) 1000000))⟩,
    ⟨35, true, ((mkRat (153433) 1000000))⟩,
    ⟨345, false, ((mkRat (157369) 250000))⟩,
    ⟨36, true, ((mkRat (37221) 250000))⟩,
    ⟨367, true, ((mkRat (20411) 200000))⟩,
    ⟨689, true, ((mkRat (104361) 1000000))⟩,
    ⟨679, true, ((mkRat (66887) 500000))⟩,
    ⟨37, true, ((mkRat (343939) 1000000))⟩,
    ⟨345, true, ((mkRat (20251) 62500))⟩,
    ⟨357, true, ((mkRat (57611) 200000))⟩,
    ⟨467, true, ((mkRat (82809) 250000))⟩,
    ⟨468, true, ((mkRat (301823) 1000000))⟩,
    ⟨17, true, ((mkRat (518103) 1000000))⟩,
    ⟨45, true, ((mkRat (146289) 1000000))⟩,
    ⟨346, true, ((mkRat (20569) 200000))⟩,
    ⟨368, true, ((mkRat (3277) 25000))⟩,
    ⟨367, true, ((mkRat (51029) 500000))⟩,
    ⟨134, true, ((mkRat (167303) 1000000))⟩,
    ⟨379, true, ((mkRat (46569) 250000))⟩,
    ⟨156, true, ((mkRat (102921) 1000000))⟩,
    ⟨456, true, ((mkRat (64087) 500000))⟩,
    ⟨568, true, ((mkRat (110969) 1000000))⟩,
    ⟨579, true, ((mkRat (15667) 100000))⟩,
    ⟨245, true, ((mkRat (104269) 1000000))⟩,
    ⟨389, true, ((mkRat (171741) 1000000))⟩,
    ⟨16, true, ((mkRat (164897) 500000))⟩,
    ⟨24, true, ((mkRat (171779) 500000))⟩,
    ⟨68, true, ((mkRat (296969) 1000000))⟩,
    ⟨347, true, ((mkRat (93069) 250000))⟩,
    ⟨348, true, ((mkRat (357741) 1000000))⟩,
    ⟨357, true, ((mkRat (144029) 500000))⟩,
    ⟨358, true, ((mkRat (335049) 1000000))⟩,
    ⟨457, true, ((mkRat (9457) 25000))⟩,
    ⟨346, true, ((mkRat (1607) 15625))⟩,
    ⟨345, false, ((mkRat (629471) 1000000))⟩,
    ⟨367, true, ((mkRat (51033) 500000))⟩]
theorem bittt_node_rmmppppmmppppmStage1Records_eq : bittt_node_rmmppppmmppppmStage1Records = bittt_node_rmmppppmmppppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmppppmStage1Area0_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area1_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area2_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area3_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area4_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area5_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area6_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area7_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area8_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area9_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area10_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area11_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area12_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area13_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area14_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area15_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area16_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area17_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area18_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area19_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area20_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area21_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area22_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area23_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area24_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area25_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area26_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area27_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area28_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area29_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area30_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area31_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area32_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area33_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area34_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area35_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area36_checked :
    bittt_node_rmmppppmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records (432,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Area_checked :
    bittt_node_rmmppppmmppppmStage1.area.check .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmppppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 8)] bittt_node_rmmppppmmppppmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmppppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmStage1Area0_checked, bittt_node_rmmppppmmppppmStage1Area1_checked, bittt_node_rmmppppmmppppmStage1Area2_checked, bittt_node_rmmppppmmppppmStage1Area3_checked, bittt_node_rmmppppmmppppmStage1Area4_checked, bittt_node_rmmppppmmppppmStage1Area5_checked, bittt_node_rmmppppmmppppmStage1Area6_checked, bittt_node_rmmppppmmppppmStage1Area7_checked, bittt_node_rmmppppmmppppmStage1Area8_checked, bittt_node_rmmppppmmppppmStage1Area9_checked, bittt_node_rmmppppmmppppmStage1Area10_checked, bittt_node_rmmppppmmppppmStage1Area11_checked, bittt_node_rmmppppmmppppmStage1Area12_checked, bittt_node_rmmppppmmppppmStage1Area13_checked, bittt_node_rmmppppmmppppmStage1Area14_checked, bittt_node_rmmppppmmppppmStage1Area15_checked, bittt_node_rmmppppmmppppmStage1Area16_checked, bittt_node_rmmppppmmppppmStage1Area17_checked, bittt_node_rmmppppmmppppmStage1Area18_checked, bittt_node_rmmppppmmppppmStage1Area19_checked, bittt_node_rmmppppmmppppmStage1Area20_checked, bittt_node_rmmppppmmppppmStage1Area21_checked, bittt_node_rmmppppmmppppmStage1Area22_checked, bittt_node_rmmppppmmppppmStage1Area23_checked, bittt_node_rmmppppmmppppmStage1Area24_checked, bittt_node_rmmppppmmppppmStage1Area25_checked, bittt_node_rmmppppmmppppmStage1Area26_checked, bittt_node_rmmppppmmppppmStage1Area27_checked, bittt_node_rmmppppmmppppmStage1Area28_checked, bittt_node_rmmppppmmppppmStage1Area29_checked, bittt_node_rmmppppmmppppmStage1Area30_checked, bittt_node_rmmppppmmppppmStage1Area31_checked, bittt_node_rmmppppmmppppmStage1Area32_checked, bittt_node_rmmppppmmppppmStage1Area33_checked, bittt_node_rmmppppmmppppmStage1Area34_checked, bittt_node_rmmppppmmppppmStage1Area35_checked, bittt_node_rmmppppmmppppmStage1Area36_checked]

theorem bittt_node_rmmppppmmppppmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmppppmStage1.coordinate.factors (8,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Factors_checked : bittt_node_rmmppppmmppppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmStage1Factors0_checked, bittt_node_rmmppppmmppppmStage1Factors1_checked]

def bittt_node_rmmppppmmppppmStage1CutData1 : List Cut := (bittt_node_rmmppppmmppppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmppppmStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (171779) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (22911) 125000), (mkRat (317491) 500000)), ((mkRat (185251) 1000000), (mkRat (144193) 250000)), ((mkRat (403341) 1000000), (mkRat (885993) 1000000)), ((mkRat (54913) 250000), (mkRat (596887) 1000000)), ((mkRat (74081) 100000), 1), ((mkRat (503447) 1000000), (mkRat (11027) 12500)), ((mkRat (243711) 500000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (364407) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1CutData1 = some bittt_node_rmmppppmmppppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage1CutData2 : List Cut := (bittt_node_rmmppppmmppppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmppppmStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (171779) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (183307) 1000000), (mkRat (312791) 500000)), ((mkRat (7411) 40000), (mkRat (144193) 250000)), ((mkRat (403341) 1000000), (mkRat (885993) 1000000)), ((mkRat (54937) 250000), (mkRat (596887) 1000000)), ((mkRat (74081) 100000), 1), ((mkRat (503447) 1000000), (mkRat (11027) 12500)), ((mkRat (243711) 500000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (91097) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage1CutBox1 bittt_node_rmmppppmmppppmStage1CutData2 = some bittt_node_rmmppppmmppppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage1CutData3 : List Cut := (bittt_node_rmmppppmmppppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmppppmStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (171779) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (183307) 1000000), (mkRat (312791) 500000)), ((mkRat (7411) 40000), (mkRat (357) 625)), ((mkRat (404079) 1000000), (mkRat (885937) 1000000)), ((mkRat (54937) 250000), (mkRat (594481) 1000000)), ((mkRat (37041) 50000), 1), ((mkRat (503447) 1000000), (mkRat (11027) 12500)), ((mkRat (243711) 500000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (91097) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage1CutBox2 bittt_node_rmmppppmmppppmStage1CutData3 = some bittt_node_rmmppppmmppppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmppppmStage1CutData4 : List Cut := (bittt_node_rmmppppmmppppmStage1.coordinate.updates.drop 15).take 3
def bittt_node_rmmppppmmppppmStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (171779) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (183307) 1000000), (mkRat (312791) 500000)), ((mkRat (37057) 200000), (mkRat (357) 625)), ((mkRat (404079) 1000000), (mkRat (885937) 1000000)), ((mkRat (219761) 1000000), (mkRat (118877) 200000)), ((mkRat (37041) 50000), 1), ((mkRat (503447) 1000000), (mkRat (11027) 12500)), ((mkRat (243711) 500000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (91097) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmppppmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage1CutBox3 bittt_node_rmmppppmmppppmStage1CutData4 = some bittt_node_rmmppppmmppppmStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1.coordinate.updates = some bittt_node_rmmppppmmppppmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmppppmStage1CutData1 ++ (bittt_node_rmmppppmmppppmStage1CutData2 ++ (bittt_node_rmmppppmmppppmStage1CutData3 ++ (bittt_node_rmmppppmmppppmStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmppppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmppppmStage1CutBox4 = bittt_node_rmmppppmmppppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage1Input updates = some bittt_node_rmmppppmmppppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmppppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmppppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmppppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmppppmStage1Cut3_checked (bittt_node_rmmppppmmppppmStage1Cut4_checked)))))

theorem bittt_node_rmmppppmmppppmStage1Coordinate_checked :
    bittt_node_rmmppppmmppppmStage1.coordinate.check .bittt bittt_node_rmmppppmmppppmStage1Input bittt_node_rmmppppmmppppmStage1Facts5 bittt_node_rmmppppmmppppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmppppmStage1Factors_checked bittt_node_rmmppppmmppppmStage1Cuts_checked

theorem bittt_node_rmmppppmmppppmStage1_checked : bittt_node_rmmppppmmppppmStage1.check .bittt bittt_node_rmmppppmmppppmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmppppmStage1Signs_checked bittt_node_rmmppppmmppppmStage1Area_checked (bittt_node_rmmppppmmppppmStage1Records_eq ▸ bittt_node_rmmppppmmppppmStage1Coordinate_checked)

def bittt_node_rmmppppmmppppmEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (171779) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (183307) 1000000), (mkRat (312791) 500000)), ((mkRat (37057) 200000), (mkRat (357) 625)), ((mkRat (404079) 1000000), (mkRat (885937) 1000000)), ((mkRat (219761) 1000000), (mkRat (118877) 200000)), ((mkRat (37041) 50000), 1), ((mkRat (503447) 1000000), (mkRat (11027) 12500)), ((mkRat (243711) 500000), (mkRat (441077) 500000)), ((mkRat (369663) 500000), 1), ((mkRat (156691) 500000), (mkRat (91097) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmppppmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmppppmEndSignData1 : List SignStep := (bittt_node_rmmppppmmppppmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmppppmEndFacts1 : List SFact := bittt_node_rmmppppmmppppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmEndFacts0
theorem bittt_node_rmmppppmmppppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts0 bittt_node_rmmppppmmppppmEndSignData1 = some bittt_node_rmmppppmmppppmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmppppmEndSignData2 : List SignStep := (bittt_node_rmmppppmmppppmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmppppmEndFacts2 : List SFact := bittt_node_rmmppppmmppppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmEndFacts1
theorem bittt_node_rmmppppmmppppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts1 bittt_node_rmmppppmmppppmEndSignData2 = some bittt_node_rmmppppmmppppmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmppppmEndSignData3 : List SignStep := (bittt_node_rmmppppmmppppmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmppppmEndFacts3 : List SFact := bittt_node_rmmppppmmppppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmEndFacts2
theorem bittt_node_rmmppppmmppppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts2 bittt_node_rmmppppmmppppmEndSignData3 = some bittt_node_rmmppppmmppppmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmppppmEndSignData4 : List SignStep := (bittt_node_rmmppppmmppppmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmppppmEndFacts4 : List SFact := bittt_node_rmmppppmmppppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmEndFacts3
theorem bittt_node_rmmppppmmppppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts3 bittt_node_rmmppppmmppppmEndSignData4 = some bittt_node_rmmppppmmppppmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmppppmEndSignData5 : List SignStep := (bittt_node_rmmppppmmppppmEnd.signs.drop 32).take 8
def bittt_node_rmmppppmmppppmEndFacts5 : List SFact := bittt_node_rmmppppmmppppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmppppmEndFacts4
theorem bittt_node_rmmppppmmppppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts4 bittt_node_rmmppppmmppppmEndSignData5 = some bittt_node_rmmppppmmppppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts0 bittt_node_rmmppppmmppppmEnd.signs = some bittt_node_rmmppppmmppppmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmppppmEndSignData1 ++ (bittt_node_rmmppppmmppppmEndSignData2 ++ (bittt_node_rmmppppmmppppmEndSignData3 ++ (bittt_node_rmmppppmmppppmEndSignData4 ++ (bittt_node_rmmppppmmppppmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts0 steps = some bittt_node_rmmppppmmppppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmppppmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmppppmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmppppmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmppppmEndSigns4_checked (bittt_node_rmmppppmmppppmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmppppmEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmmppppmEnd.area.seeds (64,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndSeeds_checked : bittt_node_rmmppppmmppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmEndSeeds0_checked, bittt_node_rmmppppmmppppmEndSeeds1_checked, bittt_node_rmmppppmmppppmEndSeeds2_checked, bittt_node_rmmppppmmppppmEndSeeds3_checked, bittt_node_rmmppppmmppppmEndSeeds4_checked, bittt_node_rmmppppmmppppmEndSeeds5_checked, bittt_node_rmmppppmmppppmEndSeeds6_checked, bittt_node_rmmppppmmppppmEndSeeds7_checked, bittt_node_rmmppppmmppppmEndSeeds8_checked]

def bittt_node_rmmppppmmppppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (63607529) 500000000))⟩,
    ⟨17, true, ((mkRat (12853227) 25000000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (40663187) 50000000))⟩,
    ⟨38, false, ((mkRat (477334877) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (953179429) 1000000000))⟩,
    ⟨48, false, ((mkRat (406698341) 500000000))⟩,
    ⟨78, false, ((mkRat (377304428183) 500000000000))⟩,
    ⟨79, false, ((mkRat (362190886123) 500000000000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨147, false, ((mkRat (86773270697) 226750000000))⟩,
    ⟨345, false, ((mkRat (621832840617) 907000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (16112536197) 25000000000))⟩,
    ⟨458, false, ((mkRat (64293560111) 100000000000))⟩,
    ⟨479, false, ((mkRat (1407116107) 6250000000))⟩,
    ⟨18, true, ((mkRat (403487) 1000000))⟩,
    ⟨49, false, ((mkRat (29059) 50000))⟩,
    ⟨35, true, ((mkRat (62459) 500000))⟩,
    ⟨36, true, ((mkRat (65313) 500000))⟩,
    ⟨134, true, ((mkRat (148987) 1000000))⟩,
    ⟨139, true, ((mkRat (29171) 200000))⟩,
    ⟨379, true, ((mkRat (77849) 500000))⟩,
    ⟨156, true, ((mkRat (25333) 250000))⟩,
    ⟨456, true, ((mkRat (121901) 1000000))⟩,
    ⟨579, true, ((mkRat (123883) 1000000))⟩,
    ⟨679, true, ((mkRat (47849) 500000))⟩,
    ⟨49, true, ((mkRat (26909) 125000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨389, true, ((mkRat (81323) 500000))⟩,
    ⟨16, true, ((mkRat (321547) 1000000))⟩,
    ⟨37, true, ((mkRat (158313) 500000))⟩,
    ⟨79, false, ((mkRat (161227) 250000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (309883) 1000000))⟩,
    ⟨135, true, ((mkRat (71833) 250000))⟩,
    ⟨138, true, ((mkRat (401501) 1000000))⟩,
    ⟨347, true, ((mkRat (170849) 500000))⟩,
    ⟨348, true, ((mkRat (174323) 500000))⟩,
    ⟨467, true, ((mkRat (140849) 500000))⟩,
    ⟨459, true, ((mkRat (32033) 250000))⟩,
    ⟨346, true, ((mkRat (487) 5000))⟩,
    ⟨368, true, ((mkRat (29247) 250000))⟩,
    ⟨469, true, ((mkRat (104371) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨49, false, ((mkRat (550297) 1000000))⟩,
    ⟨358, false, ((mkRat (707897) 1000000))⟩,
    ⟨457, false, ((mkRat (353387) 500000))⟩,
    ⟨35, true, ((mkRat (72869) 500000))⟩,
    ⟨345, false, ((mkRat (321373) 500000))⟩,
    ⟨36, true, ((mkRat (8959) 62500))⟩,
    ⟨19, true, ((mkRat (45161) 200000))⟩,
    ⟨39, false, ((mkRat (419703) 500000))⟩,
    ⟨689, true, ((mkRat (103049) 1000000))⟩,
    ⟨467, false, ((mkRat (60803) 100000))⟩,
    ⟨379, true, ((mkRat (77939) 500000))⟩,
    ⟨679, true, ((mkRat (125159) 1000000))⟩,
    ⟨79, false, ((mkRat (314773) 500000))⟩,
    ⟨18, true, ((mkRat (82361) 200000))⟩,
    ⟨37, true, ((mkRat (5146) 15625))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨345, true, ((mkRat (312301) 1000000))⟩,
    ⟨347, true, ((mkRat (170939) 500000))⟩,
    ⟨458, true, ((mkRat (78533) 250000))⟩,
    ⟨467, true, ((mkRat (32253) 100000))⟩,
    ⟨468, true, ((mkRat (15021) 50000))⟩,
    ⟨17, true, ((mkRat (258367) 500000))⟩,
    ⟨15, true, ((mkRat (130471) 1000000))⟩,
    ⟨35, true, ((mkRat (75587) 500000))⟩,
    ⟨346, true, ((mkRat (19859) 200000))⟩,
    ⟨139, true, ((mkRat (42351) 250000))⟩,
    ⟨36, true, ((mkRat (72307) 500000))⟩,
    ⟨134, true, ((mkRat (39337) 250000))⟩,
    ⟨379, true, ((mkRat (33931) 200000))⟩,
    ⟨156, true, ((mkRat (102583) 1000000))⟩,
    ⟨456, true, ((mkRat (126429) 1000000))⟩,
    ⟨568, true, ((mkRat (106679) 1000000))⟩,
    ⟨579, true, ((mkRat (146641) 1000000))⟩,
    ⟨49, true, ((mkRat (216197) 1000000))⟩,
    ⟨578, true, ((mkRat (175737) 1000000))⟩,
    ⟨389, true, ((mkRat (168781) 1000000))⟩,
    ⟨16, true, ((mkRat (163027) 500000))⟩,
    ⟨37, true, ((mkRat (165307) 500000))⟩,
    ⟨78, true, ((mkRat (361737) 1000000))⟩,
    ⟨79, true, ((mkRat (332641) 1000000))⟩,
    ⟨135, true, ((mkRat (288583) 1000000))⟩,
    ⟨138, true, ((mkRat (86237) 200000))⟩,
    ⟨347, true, ((mkRat (71131) 200000))⟩,
    ⟨348, true, ((mkRat (354781) 1000000))⟩,
    ⟨459, true, ((mkRat (16069) 125000))⟩,
    ⟨346, true, ((mkRat (50347) 500000))⟩,
    ⟨368, true, ((mkRat (126897) 1000000))⟩,
    ⟨469, true, ((mkRat (104457) 1000000))⟩,
    ⟨578, true, ((mkRat (91161) 500000))⟩,
    ⟨678, true, ((mkRat (61387) 500000))⟩,
    ⟨49, false, ((mkRat (527539) 1000000))⟩,
    ⟨35, true, ((mkRat (151361) 1000000))⟩,
    ⟨345, false, ((mkRat (316089) 500000))⟩,
    ⟨457, false, ((mkRat (704821) 1000000))⟩,
    ⟨36, true, ((mkRat (29479) 200000))⟩,
    ⟨367, true, ((mkRat (96759) 1000000))⟩,
    ⟨19, true, ((mkRat (7067) 31250))⟩,
    ⟨689, true, ((mkRat (20787) 200000))⟩,
    ⟨467, false, ((mkRat (303777) 500000))⟩,
    ⟨679, true, ((mkRat (66077) 500000))⟩,
    ⟨79, false, ((mkRat (314579) 500000))⟩,
    ⟨18, true, ((mkRat (25759) 62500))⟩,
    ⟨37, true, ((mkRat (168577) 500000))⟩,
    ⟨78, true, ((mkRat (184161) 500000))⟩,
    ⟨345, true, ((mkRat (320123) 1000000))⟩,
    ⟨357, true, ((mkRat (282759) 1000000))⟩,
    ⟨458, true, ((mkRat (39319) 125000))⟩,
    ⟨467, true, ((mkRat (329611) 1000000))⟩,
    ⟨468, true, ((mkRat (18837) 62500))⟩,
    ⟨17, true, ((mkRat (258733) 500000))⟩,
    ⟨15, true, ((mkRat (132951) 1000000))⟩,
    ⟨35, true, ((mkRat (152421) 1000000))⟩,
    ⟨346, true, ((mkRat (101131) 1000000))⟩,
    ⟨139, true, ((mkRat (175257) 1000000))⟩,
    ⟨36, true, ((mkRat (14767) 100000))⟩,
    ⟨367, true, ((mkRat (48777) 500000))⟩,
    ⟨134, true, ((mkRat (20517) 125000))⟩,
    ⟨379, true, ((mkRat (90493) 500000))⟩,
    ⟨156, true, ((mkRat (102809) 1000000))⟩,
    ⟨456, true, ((mkRat (127533) 1000000))⟩,
    ⟨568, true, ((mkRat (109377) 1000000))⟩,
    ⟨579, true, ((mkRat (152817) 1000000))⟩,
    ⟨49, true, ((mkRat (43247) 200000))⟩,
    ⟨578, true, ((mkRat (11599) 62500))⟩,
    ⟨389, true, ((mkRat (1361) 8000))⟩,
    ⟨16, true, ((mkRat (8219) 25000))⟩,
    ⟨37, true, ((mkRat (21139) 62500))⟩,
    ⟨78, true, ((mkRat (5806) 15625))⟩,
    ⟨79, true, ((mkRat (338817) 1000000))⟩,
    ⟨135, true, ((mkRat (288809) 1000000))⟩,
    ⟨138, true, ((mkRat (219191) 500000))⟩,
    ⟨347, true, ((mkRat (183493) 500000))⟩,
    ⟨348, true, ((mkRat (2849) 8000))⟩,
    ⟨357, true, ((mkRat (141777) 500000))⟩,
    ⟨459, true, ((mkRat (128591) 1000000))⟩,
    ⟨346, true, ((mkRat (102177) 1000000))⟩,
    ⟨368, true, ((mkRat (129277) 1000000))⟩,
    ⟨469, true, ((mkRat (5223) 50000))⟩,
    ⟨578, true, ((mkRat (37119) 200000))⟩,
    ⟨678, true, ((mkRat (24773) 200000))⟩,
    ⟨49, false, ((mkRat (521363) 1000000))⟩,
    ⟨35, true, ((mkRat (152579) 1000000))⟩,
    ⟨345, false, ((mkRat (315141) 500000))⟩,
    ⟨457, false, ((mkRat (176167) 250000))⟩,
    ⟨36, true, ((mkRat (18549) 125000))⟩,
    ⟨367, true, ((mkRat (100117) 1000000))⟩,
    ⟨19, true, ((mkRat (226239) 1000000))⟩,
    ⟨689, true, ((mkRat (1627) 15625))⟩,
    ⟨467, false, ((mkRat (60749) 100000))⟩,
    ⟨679, true, ((mkRat (66699) 500000))⟩,
    ⟨79, false, ((mkRat (629119) 1000000))⟩,
    ⟨18, true, ((mkRat (412239) 1000000))⟩,
    ⟨37, true, ((mkRat (341509) 1000000))⟩,
    ⟨78, true, ((mkRat (74319) 200000))⟩,
    ⟨345, true, ((mkRat (32271) 100000))⟩,
    ⟨357, true, ((mkRat (286117) 1000000))⟩,
    ⟨458, true, ((mkRat (314591) 1000000))⟩,
    ⟨467, true, ((mkRat (165429) 500000))⟩,
    ⟨468, true, ((mkRat (75397) 250000))⟩,
    ⟨17, true, ((mkRat (4143) 8000))⟩,
    ⟨15, true, ((mkRat (33373) 250000))⟩,
    ⟨35, true, ((mkRat (76537) 500000))⟩,
    ⟨346, true, ((mkRat (20459) 200000))⟩,
    ⟨139, true, ((mkRat (180009) 1000000))⟩,
    ⟨36, true, ((mkRat (148501) 1000000))⟩,
    ⟨367, true, ((mkRat (50293) 500000))⟩,
    ⟨134, true, ((mkRat (519) 3125))⟩,
    ⟨379, true, ((mkRat (23029) 125000))⟩,
    ⟨156, true, ((mkRat (51441) 500000))⟩,
    ⟨456, true, ((mkRat (63981) 500000))⟩,
    ⟨568, true, ((mkRat (22001) 200000))⟩,
    ⟨579, true, ((mkRat (154417) 1000000))⟩,
    ⟨49, true, ((mkRat (108123) 500000))⟩,
    ⟨578, true, ((mkRat (188799) 1000000))⟩,
    ⟨389, true, ((mkRat (17123) 100000))⟩,
    ⟨16, true, ((mkRat (164687) 500000))⟩,
    ⟨37, true, ((mkRat (342087) 1000000))⟩,
    ⟨78, true, ((mkRat (374799) 1000000))⟩,
    ⟨79, true, ((mkRat (340417) 1000000))⟩,
    ⟨135, true, ((mkRat (144441) 500000))⟩,
    ⟨138, true, ((mkRat (444239) 1000000))⟩,
    ⟨347, true, ((mkRat (46279) 125000))⟩,
    ⟨348, true, ((mkRat (35723) 100000))⟩,
    ⟨357, true, ((mkRat (143293) 500000))⟩,
    ⟨459, true, ((mkRat (128603) 1000000))⟩,
    ⟨346, true, ((mkRat (51301) 500000))⟩,
    ⟨368, true, ((mkRat (130511) 1000000))⟩,
    ⟨469, true, ((mkRat (104461) 1000000))⟩,
    ⟨678, true, ((mkRat (124221) 1000000))⟩,
    ⟨49, false, ((mkRat (519763) 1000000))⟩,
    ⟨35, true, ((mkRat (3829) 25000))⟩,
    ⟨345, false, ((mkRat (629779) 1000000))⟩,
    ⟨457, false, ((mkRat (176163) 250000))⟩,
    ⟨36, true, ((mkRat (148709) 1000000))⟩,
    ⟨367, true, ((mkRat (50681) 500000))⟩,
    ⟨19, true, ((mkRat (56573) 250000))⟩,
    ⟨689, true, ((mkRat (3259) 31250))⟩,
    ⟨467, false, ((mkRat (607467) 1000000))⟩,
    ⟨679, true, ((mkRat (2673) 20000))⟩,
    ⟨79, false, ((mkRat (125821) 200000))⟩,
    ⟨18, true, ((mkRat (103073) 250000))⟩,
    ⟨37, true, ((mkRat (343071) 1000000))⟩,
    ⟨345, true, ((mkRat (80891) 250000))⟩,
    ⟨357, true, ((mkRat (143681) 500000))⟩,
    ⟨458, true, ((mkRat (314603) 1000000))⟩,
    ⟨467, true, ((mkRat (331111) 1000000))⟩,
    ⟨468, true, ((mkRat (301749) 1000000))⟩,
    ⟨17, true, ((mkRat (518021) 1000000))⟩,
    ⟨15, true, ((mkRat (133751) 1000000))⟩,
    ⟨35, true, ((mkRat (153309) 1000000))⟩,
    ⟨346, true, ((mkRat (25659) 250000))⟩,
    ⟨139, true, ((mkRat (18137) 100000))⟩,
    ⟨36, true, ((mkRat (148741) 1000000))⟩,
    ⟨367, true, ((mkRat (1586) 15625))⟩,
    ⟨134, true, ((mkRat (166591) 1000000))⟩,
    ⟨379, true, ((mkRat (37017) 200000))⟩,
    ⟨156, true, ((mkRat (102907) 1000000))⟩,
    ⟨456, true, ((mkRat (128099) 1000000))⟩,
    ⟨568, true, ((mkRat (55253) 500000))⟩,
    ⟨579, true, ((mkRat (155557) 1000000))⟩,
    ⟨49, true, ((mkRat (54063) 250000))⟩,
    ⟨578, true, ((mkRat (190573) 1000000))⟩,
    ⟨389, true, ((mkRat (171547) 1000000))⟩,
    ⟨16, true, ((mkRat (164829) 500000))⟩,
    ⟨37, true, ((mkRat (68649) 200000))⟩,
    ⟨78, true, ((mkRat (376573) 1000000))⟩,
    ⟨79, true, ((mkRat (341557) 1000000))⟩,
    ⟨135, true, ((mkRat (288907) 1000000))⟩,
    ⟨138, true, ((mkRat (445917) 1000000))⟩,
    ⟨347, true, ((mkRat (74217) 200000))⟩,
    ⟨348, true, ((mkRat (357547) 1000000))⟩,
    ⟨357, true, ((mkRat (17969) 62500))⟩,
    ⟨459, true, ((mkRat (4019) 31250))⟩,
    ⟨346, true, ((mkRat (51359) 500000))⟩,
    ⟨368, true, ((mkRat (32717) 250000))⟩,
    ⟨469, true, ((mkRat (52231) 500000))⟩,
    ⟨678, true, ((mkRat (124417) 1000000))⟩,
    ⟨49, false, ((mkRat (518623) 1000000))⟩,
    ⟨35, true, ((mkRat (76667) 500000))⟩,
    ⟨345, false, ((mkRat (125929) 200000))⟩,
    ⟨457, false, ((mkRat (704647) 1000000))⟩,
    ⟨36, true, ((mkRat (148797) 1000000))⟩,
    ⟨367, true, ((mkRat (6357) 62500))⟩,
    ⟨19, true, ((mkRat (226311) 1000000))⟩,
    ⟨689, true, ((mkRat (52167) 500000))⟩,
    ⟨467, false, ((mkRat (607461) 1000000))⟩,
    ⟨679, true, ((mkRat (66863) 500000))⟩,
    ⟨79, false, ((mkRat (6291) 10000))⟩,
    ⟨18, true, ((mkRat (412311) 1000000))⟩,
    ⟨37, true, ((mkRat (343509) 1000000))⟩,
    ⟨345, true, ((mkRat (323817) 1000000))⟩,
    ⟨357, true, ((mkRat (8991) 31250))⟩,
    ⟨458, true, ((mkRat (19663) 62500))⟩,
    ⟨467, true, ((mkRat (82797) 250000))⟩,
    ⟨468, true, ((mkRat (75449) 250000))⟩,
    ⟨17, true, ((mkRat (518063) 1000000))⟩,
    ⟨15, true, ((mkRat (133829) 1000000))⟩,
    ⟨35, true, ((mkRat (1227) 8000))⟩,
    ⟨346, true, ((mkRat (102727) 1000000))⟩,
    ⟨139, true, ((mkRat (181727) 1000000))⟩,
    ⟨36, true, ((mkRat (74403) 500000))⟩,
    ⟨367, true, ((mkRat (407) 4000))⟩,
    ⟨134, true, ((mkRat (83479) 500000))⟩,
    ⟨379, true, ((mkRat (185697) 1000000))⟩,
    ⟨156, true, ((mkRat (20583) 200000))⟩,
    ⟨456, true, ((mkRat (64069) 500000))⟩,
    ⟨568, true, ((mkRat (27691) 250000))⟩,
    ⟨579, true, ((mkRat (15617) 100000))⟩,
    ⟨49, true, ((mkRat (108127) 500000))⟩,
    ⟨578, true, ((mkRat (95679) 500000))⟩,
    ⟨389, true, ((mkRat (17163) 100000))⟩,
    ⟨16, true, ((mkRat (20609) 62500))⟩,
    ⟨37, true, ((mkRat (85889) 250000))⟩,
    ⟨78, true, ((mkRat (188679) 500000))⟩,
    ⟨79, true, ((mkRat (34217) 100000))⟩,
    ⟨135, true, ((mkRat (57783) 200000))⟩,
    ⟨138, true, ((mkRat (446357) 1000000))⟩,
    ⟨347, true, ((mkRat (371697) 1000000))⟩,
    ⟨348, true, ((mkRat (35763) 100000))⟩,
    ⟨357, true, ((mkRat (1151) 4000))⟩,
    ⟨459, true, ((mkRat (128609) 1000000))⟩,
    ⟨346, true, ((mkRat (102783) 1000000))⟩,
    ⟨368, true, ((mkRat (65481) 500000))⟩,
    ⟨678, true, ((mkRat (15563) 125000))⟩,
    ⟨49, false, ((mkRat (51801) 100000))⟩,
    ⟨35, true, ((mkRat (76691) 500000))⟩,
    ⟨345, false, ((mkRat (39347) 62500))⟩,
    ⟨457, false, ((mkRat (140929) 200000))⟩,
    ⟨36, true, ((mkRat (74421) 500000))⟩,
    ⟨367, true, ((mkRat (101887) 1000000))⟩,
    ⟨19, true, ((mkRat (56579) 250000))⟩,
    ⟨467, false, ((mkRat (607459) 1000000))⟩,
    ⟨679, true, ((mkRat (26751) 200000))⟩,
    ⟨79, false, ((mkRat (629099) 1000000))⟩,
    ⟨18, true, ((mkRat (103079) 250000))⟩,
    ⟨37, true, ((mkRat (343729) 1000000))⟩,
    ⟨345, true, ((mkRat (323921) 1000000))⟩,
    ⟨357, true, ((mkRat (287887) 1000000))⟩,
    ⟨467, true, ((mkRat (331217) 1000000))⟩,
    ⟨17, true, ((mkRat (518083) 1000000))⟩,
    ⟨15, true, ((mkRat (133851) 1000000))⟩,
    ⟨35, true, ((mkRat (153407) 1000000))⟩,
    ⟨346, true, ((mkRat (102789) 1000000))⟩,
    ⟨36, true, ((mkRat (9303) 62500))⟩,
    ⟨367, true, ((mkRat (12739) 125000))⟩,
    ⟨134, true, ((mkRat (33431) 200000))⟩,
    ⟨379, true, ((mkRat (93013) 500000))⟩,
    ⟨156, true, ((mkRat (51459) 500000))⟩,
    ⟨456, true, ((mkRat (128157) 1000000))⟩,
    ⟨579, true, ((mkRat (4889) 31250))⟩,
    ⟨578, true, ((mkRat (191719) 1000000))⟩,
    ⟨389, true, ((mkRat (17169) 100000))⟩,
    ⟨16, true, ((mkRat (329769) 1000000))⟩,
    ⟨37, true, ((mkRat (4297) 12500))⟩,
    ⟨78, true, ((mkRat (377719) 1000000))⟩,
    ⟨79, true, ((mkRat (21403) 62500))⟩,
    ⟨135, true, ((mkRat (144459) 500000))⟩,
    ⟨347, true, ((mkRat (186013) 500000))⟩,
    ⟨348, true, ((mkRat (35769) 100000))⟩,
    ⟨357, true, ((mkRat (35989) 125000))⟩,
    ⟨459, true, ((mkRat (12861) 100000))⟩,
    ⟨346, true, ((mkRat (5141) 50000))⟩,
    ⟨678, true, ((mkRat (1946) 15625))⟩,
    ⟨49, false, ((mkRat (129433) 250000))⟩,
    ⟨35, true, ((mkRat (38353) 250000))⟩,
    ⟨345, false, ((mkRat (629503) 1000000))⟩,
    ⟨457, false, ((mkRat (176161) 250000))⟩,
    ⟨36, true, ((mkRat (37217) 250000))⟩,
    ⟨367, true, ((mkRat (101987) 1000000))⟩,
    ⟨19, true, ((mkRat (226319) 1000000))⟩,
    ⟨689, true, ((mkRat (52177) 500000))⟩,
    ⟨679, true, ((mkRat (133767) 1000000))⟩,
    ⟨18, true, ((mkRat (412319) 1000000))⟩,
    ⟨37, true, ((mkRat (68771) 200000))⟩,
    ⟨345, true, ((mkRat (323977) 1000000))⟩,
    ⟨357, true, ((mkRat (287987) 1000000))⟩,
    ⟨458, true, ((mkRat (31461) 100000))⟩,
    ⟨467, true, ((mkRat (331229) 1000000))⟩,
    ⟨468, true, ((mkRat (37727) 125000))⟩,
    ⟨17, true, ((mkRat (103619) 200000))⟩,
    ⟨15, true, ((mkRat (16733) 125000))⟩,
    ⟨35, true, ((mkRat (76713) 500000))⟩,
    ⟨346, true, ((mkRat (102823) 1000000))⟩,
    ⟨139, true, ((mkRat (91061) 500000))⟩,
    ⟨36, true, ((mkRat (148871) 1000000))⟩,
    ⟨367, true, ((mkRat (102001) 1000000))⟩,
    ⟨134, true, ((mkRat (33449) 200000))⟩,
    ⟨379, true, ((mkRat (2909) 15625))⟩,
    ⟨156, true, ((mkRat (2573) 25000))⟩,
    ⟨456, true, ((mkRat (16021) 125000))⟩,
    ⟨568, true, ((mkRat (110933) 1000000))⟩,
    ⟨579, true, ((mkRat (78289) 500000))⟩,
    ⟨49, true, ((mkRat (43251) 200000))⟩,
    ⟨578, true, ((mkRat (38379) 200000))⟩,
    ⟨389, true, ((mkRat (85861) 500000))⟩,
    ⟨16, true, ((mkRat (41223) 125000))⟩,
    ⟨37, true, ((mkRat (5373) 15625))⟩,
    ⟨48, true, ((mkRat (80451) 200000))⟩,
    ⟨78, true, ((mkRat (75579) 200000))⟩,
    ⟨79, true, ((mkRat (171289) 500000))⟩,
    ⟨135, true, ((mkRat (7223) 25000))⟩,
    ⟨138, true, ((mkRat (111711) 250000))⟩,
    ⟨347, true, ((mkRat (23261) 62500))⟩,
    ⟨348, true, ((mkRat (178861) 500000))⟩,
    ⟨357, true, ((mkRat (288001) 1000000))⟩,
    ⟨346, true, ((mkRat (102837) 1000000))⟩,
    ⟨368, true, ((mkRat (16383) 125000))⟩,
    ⟨678, true, ((mkRat (31141) 250000))⟩,
    ⟨49, false, ((mkRat (258801) 500000))⟩,
    ⟨35, true, ((mkRat (153429) 1000000))⟩,
    ⟨345, false, ((mkRat (629481) 1000000))⟩,
    ⟨36, true, ((mkRat (1861) 12500))⟩,
    ⟨367, true, ((mkRat (20407) 200000))⟩,
    ⟨19, true, ((mkRat (2829) 12500))⟩,
    ⟨467, false, ((mkRat (607457) 1000000))⟩,
    ⟨679, true, ((mkRat (133773) 1000000))⟩,
    ⟨79, false, ((mkRat (314549) 500000))⟩,
    ⟨18, true, ((mkRat (2577) 6250))⟩,
    ⟨37, true, ((mkRat (68783) 200000))⟩,
    ⟨345, true, ((mkRat (64801) 200000))⟩,
    ⟨357, true, ((mkRat (57607) 200000))⟩,
    ⟨467, true, ((mkRat (66247) 200000))⟩,
    ⟨17, true, ((mkRat (518101) 1000000))⟩,
    ⟨15, true, ((mkRat (8367) 62500))⟩,
    ⟨35, true, ((mkRat (30687) 200000))⟩,
    ⟨346, true, ((mkRat (51419) 500000))⟩,
    ⟨139, true, ((mkRat (36437) 200000))⟩,
    ⟨36, true, ((mkRat (148881) 1000000))⟩,
    ⟨367, true, ((mkRat (102041) 1000000))⟩,
    ⟨134, true, ((mkRat (167287) 1000000))⟩,
    ⟨379, true, ((mkRat (93123) 500000))⟩,
    ⟨156, true, ((mkRat (102921) 1000000))⟩,
    ⟨456, true, ((mkRat (32043) 250000))⟩,
    ⟨579, true, ((mkRat (156641) 1000000))⟩,
    ⟨578, true, ((mkRat (9599) 50000))⟩,
    ⟨389, true, ((mkRat (171737) 1000000))⟩,
    ⟨16, true, ((mkRat (329793) 1000000))⟩,
    ⟨37, true, ((mkRat (171961) 500000))⟩,
    ⟨78, true, ((mkRat (18899) 50000))⟩,
    ⟨79, true, ((mkRat (342641) 1000000))⟩,
    ⟨135, true, ((mkRat (288921) 1000000))⟩,
    ⟨138, true, ((mkRat (223461) 500000))⟩,
    ⟨347, true, ((mkRat (186123) 500000))⟩,
    ⟨348, true, ((mkRat (357737) 1000000))⟩,
    ⟨357, true, ((mkRat (288041) 1000000))⟩,
    ⟨346, true, ((mkRat (20569) 200000))⟩,
    ⟨678, true, ((mkRat (124573) 1000000))⟩,
    ⟨49, false, ((mkRat (517539) 1000000))⟩,
    ⟨35, true, ((mkRat (38359) 250000))⟩,
    ⟨345, false, ((mkRat (62947) 100000))⟩,
    ⟨36, true, ((mkRat (74443) 500000))⟩,
    ⟨367, true, ((mkRat (51029) 500000))⟩,
    ⟨19, true, ((mkRat (226321) 1000000))⟩,
    ⟨689, true, ((mkRat (104361) 1000000))⟩,
    ⟨679, true, ((mkRat (8361) 62500))⟩,
    ⟨137, true, ((mkRat (16043) 50000))⟩,
    ⟨18, true, ((mkRat (412321) 1000000))⟩,
    ⟨37, true, ((mkRat (42993) 125000))⟩,
    ⟨345, true, ((mkRat (324017) 1000000))⟩,
    ⟨357, true, ((mkRat (144029) 500000))⟩,
    ⟨467, true, ((mkRat (165619) 500000))⟩,
    ⟨468, true, ((mkRat (301823) 1000000))⟩,
    ⟨15, true, ((mkRat (1071) 8000))⟩,
    ⟨35, true, ((mkRat (153439) 1000000))⟩,
    ⟨346, true, ((mkRat (51423) 500000))⟩,
    ⟨139, true, ((mkRat (36443) 200000))⟩,
    ⟨368, true, ((mkRat (65541) 500000))⟩,
    ⟨36, true, ((mkRat (148887) 1000000))⟩,
    ⟨367, true, ((mkRat (102061) 1000000))⟩,
    ⟨134, true, ((mkRat (167307) 1000000))⟩,
    ⟨379, true, ((mkRat (4657) 25000))⟩,
    ⟨456, true, ((mkRat (5127) 40000))⟩,
    ⟨568, true, ((mkRat (110971) 1000000))⟩,
    ⟨579, true, ((mkRat (156671) 1000000))⟩,
    ⟨578, true, ((mkRat (192021) 1000000))⟩,
    ⟨16, true, ((mkRat (82449) 250000))⟩,
    ⟨37, true, ((mkRat (85987) 250000))⟩,
    ⟨78, true, ((mkRat (378021) 1000000))⟩,
    ⟨79, true, ((mkRat (342671) 1000000))⟩,
    ⟨347, true, ((mkRat (9307) 25000))⟩,
    ⟨357, true, ((mkRat (288061) 1000000))⟩,
    ⟨358, true, ((mkRat (335053) 1000000))⟩,
    ⟨457, true, ((mkRat (378281) 1000000))⟩,
    ⟨46, false, ((mkRat (73771) 100000))⟩,
    ⟨346, true, ((mkRat (102849) 1000000))⟩,
    ⟨15, true, ((mkRat (33469) 250000))⟩,
    ⟨45, true, ((mkRat (36573) 250000))⟩,
    ⟨145, true, ((mkRat (6327) 62500))⟩,
    ⟨678, true, ((mkRat (62289) 500000))⟩,
    ⟨157, false, ((mkRat (739881) 1000000))⟩,
    ⟨139, false, ((mkRat (557701) 1000000))⟩,
    ⟨35, true, ((mkRat (959) 6250))⟩,
    ⟨135, false, ((mkRat (629969) 1000000))⟩,
    ⟨345, false, ((mkRat (125893) 200000))⟩,
    ⟨156, false, ((mkRat (443969) 1000000))⟩,
    ⟨456, false, ((mkRat (42867) 100000))⟩,
    ⟨36, true, ((mkRat (148889) 1000000))⟩,
    ⟨67, false, ((mkRat (442499) 1000000))⟩,
    ⟨359, false, ((mkRat (8689) 15625))⟩,
    ⟨679, true, ((mkRat (133777) 1000000))⟩,
    ⟨69, false, ((mkRat (574003) 1000000))⟩]
theorem bittt_node_rmmppppmmppppmEndRecords_eq : bittt_node_rmmppppmmppppmEndRecords = bittt_node_rmmppppmmppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmppppmEndArea0_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea1_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea2_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea3_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea4_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea5_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea6_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea7_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea8_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea9_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea10_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea11_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea12_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea13_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea14_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea15_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea16_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea17_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea18_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea19_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea20_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea21_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea22_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea23_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea24_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea25_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea26_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea27_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea28_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea29_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea30_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea31_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea32_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea33_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea34_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea35_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea36_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea37_checked :
    bittt_node_rmmppppmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 bittt_node_rmmppppmmppppmEndRecords (444,7) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmppppmEndArea_checked :
    bittt_node_rmmppppmmppppmEnd.area.check .bittt bittt_node_rmmppppmmppppmEndInput bittt_node_rmmppppmmppppmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmppppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 7)] bittt_node_rmmppppmmppppmEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmppppmEndArea0_checked, bittt_node_rmmppppmmppppmEndArea1_checked, bittt_node_rmmppppmmppppmEndArea2_checked, bittt_node_rmmppppmmppppmEndArea3_checked, bittt_node_rmmppppmmppppmEndArea4_checked, bittt_node_rmmppppmmppppmEndArea5_checked, bittt_node_rmmppppmmppppmEndArea6_checked, bittt_node_rmmppppmmppppmEndArea7_checked, bittt_node_rmmppppmmppppmEndArea8_checked, bittt_node_rmmppppmmppppmEndArea9_checked, bittt_node_rmmppppmmppppmEndArea10_checked, bittt_node_rmmppppmmppppmEndArea11_checked, bittt_node_rmmppppmmppppmEndArea12_checked, bittt_node_rmmppppmmppppmEndArea13_checked, bittt_node_rmmppppmmppppmEndArea14_checked, bittt_node_rmmppppmmppppmEndArea15_checked, bittt_node_rmmppppmmppppmEndArea16_checked, bittt_node_rmmppppmmppppmEndArea17_checked, bittt_node_rmmppppmmppppmEndArea18_checked, bittt_node_rmmppppmmppppmEndArea19_checked, bittt_node_rmmppppmmppppmEndArea20_checked, bittt_node_rmmppppmmppppmEndArea21_checked, bittt_node_rmmppppmmppppmEndArea22_checked, bittt_node_rmmppppmmppppmEndArea23_checked, bittt_node_rmmppppmmppppmEndArea24_checked, bittt_node_rmmppppmmppppmEndArea25_checked, bittt_node_rmmppppmmppppmEndArea26_checked, bittt_node_rmmppppmmppppmEndArea27_checked, bittt_node_rmmppppmmppppmEndArea28_checked, bittt_node_rmmppppmmppppmEndArea29_checked, bittt_node_rmmppppmmppppmEndArea30_checked, bittt_node_rmmppppmmppppmEndArea31_checked, bittt_node_rmmppppmmppppmEndArea32_checked, bittt_node_rmmppppmmppppmEndArea33_checked, bittt_node_rmmppppmmppppmEndArea34_checked, bittt_node_rmmppppmmppppmEndArea35_checked, bittt_node_rmmppppmmppppmEndArea36_checked, bittt_node_rmmppppmmppppmEndArea37_checked]

theorem bittt_node_rmmppppmmppppmEnd_checked : bittt_node_rmmppppmmppppmEnd.check .bittt bittt_node_rmmppppmmppppmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmppppmEndSigns_checked bittt_node_rmmppppmmppppmEndArea_checked
  rw [← bittt_node_rmmppppmmppppmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmppppm : Branch :=
  .refine bittt_node_rmmppppmmppppmStage0 (.refine bittt_node_rmmppppmmppppmStage1 (.weighted bittt_node_rmmppppmmppppmEnd))

theorem bittt_node_rmmppppmmppppm_checked : bittt_node_rmmppppmmppppm.check .bittt [((mkRat (170583) 500000), 1), ((mkRat (33863) 100000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (40273) 62500)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmmppppmmppppmStage0.check .bittt bittt_node_rmmppppmmppppmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmmppppmmppppmStage1.check .bittt bittt_node_rmmppppmmppppmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmmppppmmppppmEnd.check .bittt bittt_node_rmmppppmmppppmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rmmppppmmppppmStage0_checked, bittt_node_rmmppppmmppppmStage1_checked, bittt_node_rmmppppmmppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
