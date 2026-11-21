module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmppppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmpppppStage0 : Stage :=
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
    .support ⟨(0, 1, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (170583) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5], ((mkRat (279) 1000))),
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
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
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
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (225631) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813278341) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47734427) 50000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953336227) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813398077) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (37776600279) 50000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (362455067149) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (86017754417) 113375000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (805870463) 1250000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (64328282887) 100000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [58, 43, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (581337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 9, 13, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (124827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 14, 11, 13, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (14971) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [30, 0, 24, 6, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (72273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 10, 43, 6, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 20, 43, 9, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (19457) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [23, 16, 30, 3, 24, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (2237) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [29, 16, 34, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (121899) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [35, 21, 71, 14, 36, 19, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (123877) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [40, 21, 43, 17, 41, 19, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (47849) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 32, 19, 29, 14, 31, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 31, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (162619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [37, 69, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (165273) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [73, 68, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (334667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [43, 58, 70], ⟨areaIndex (0, 7, 9), false, ((mkRat (661277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [44, 70, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (19253) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 76], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 74], ⟨areaIndex (0, 7, 9), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [30, 24, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (20573) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 71, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (42707) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 77, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (348619) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [43, 41, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (140849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 69, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (97793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [53, 26, 12, 2, 70, 25, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (12991) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 79, 69, 8, 86], ⟨areaIndex (3, 6, 8), true, ((mkRat (3623) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [57, 36, 15, 67, 82, 39, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [57, 38, 18, 69, 1, 84, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (34049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [57, 38, 18, 69, 82, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 83, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (27523) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [60, 91, 14, 13, 56, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (177053) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [60, 91, 14, 13, 58, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (707193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [80, 74, 15, 13, 78, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (144089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [80, 74, 15, 13, 54, 85, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (325691) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [62, 30, 92, 24, 51, 52], ⟨areaIndex (0, 1, 6), false, ((mkRat (804173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [62, 30, 92, 24, 1, 54], ⟨areaIndex (0, 4, 6), false, ((mkRat (184229) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [98, 73, 88, 30, 6, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (14639) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [63, 43, 71, 33, 54, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (52463) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 37, 88, 77, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (51521) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 46, 90, 88, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (602687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [65, 48, 44, 89, 85, 35, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (77919) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 89, 87, 45, 93], ⟨areaIndex (6, 7, 9), true, ((mkRat (124223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [104, 106, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (644769) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [37, 101, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (33239) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (71249) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 88, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (78173) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 105, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (170919) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [88, 37, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (283793) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [88, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (283793) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [44, 89, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (36241) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (310223) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 103], ⟨areaIndex (4, 6, 8), true, ((mkRat (144521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 97, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (69877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [108, 15, 9, 13, 107], ⟨areaIndex (0, 3, 5), true, ((mkRat (37011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 119, 88, 6, 98], ⟨areaIndex (0, 3, 6), true, ((mkRat (29391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 83, 43, 9, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (42401) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [111, 16, 88, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (64921) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [122, 109, 117, 13, 115, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (104451) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [113, 21, 121, 14, 114, 109, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (148869) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 86, 109, 111, 14, 112, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (17587) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 112, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (168749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [37, 120, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (66591) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [122, 118, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (90649) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 125], ⟨areaIndex (0, 7, 8), true, ((mkRat (36187) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 124], ⟨areaIndex (0, 7, 9), true, ((mkRat (334869) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 121, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (88901) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 126, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (354749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 120, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (98017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [99, 26, 12, 2, 70, 25, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (21053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 128, 120, 8, 132], ⟨areaIndex (3, 6, 8), true, ((mkRat (29423) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [102, 114, 15, 119, 129, 39, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (183901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 120, 1, 110, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (11281) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 120, 129, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (30697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 130, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (131367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [107, 124, 15, 13, 127, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (237) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [107, 124, 15, 13, 54, 131, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (320333) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [141, 122, 133, 30, 6, 140], ⟨areaIndex (0, 3, 6), true, ((mkRat (74859) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [141, 122, 133, 30, 131, 113], ⟨areaIndex (3, 6, 7), true, ((mkRat (239) 2500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 143, 133, 126, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (103927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 123, 135, 133, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (60241) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 116, 45, 138], ⟨areaIndex (6, 7, 9), true, ((mkRat (64639) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [145, 146, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (644627) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [143, 142, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (169159) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 136], ⟨areaIndex (0, 7, 8), true, ((mkRat (369901) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 137], ⟨areaIndex (1, 3, 4), true, ((mkRat (11453) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 133, 122], ⟨areaIndex (3, 4, 5), true, ((mkRat (320859) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [133, 143, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (286617) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [133, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (284017) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [44, 134, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (58253) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 146], ⟨areaIndex (4, 6, 7), true, ((mkRat (157639) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 144], ⟨areaIndex (4, 6, 8), true, ((mkRat (289927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 140, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (70691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [148, 15, 9, 13, 147], ⟨areaIndex (0, 3, 5), true, ((mkRat (148931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 158, 133, 6, 141], ⟨areaIndex (0, 3, 6), true, ((mkRat (29967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [131, 133, 30, 152, 141], ⟨areaIndex (3, 6, 7), true, ((mkRat (9601) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 130, 43, 9, 139], ⟨areaIndex (3, 7, 9), true, ((mkRat (91047) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [151, 16, 133, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (130967) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [162, 149, 156, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (13439) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [152, 21, 161, 14, 153, 149, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (155703) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 132, 149, 151, 14, 131, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (4659) 25000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 131, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (42523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [160, 159, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (67769) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [162, 157, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (365349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 165], ⟨areaIndex (0, 7, 8), true, ((mkRat (9309) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 164], ⟨areaIndex (0, 7, 9), true, ((mkRat (341703) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 161, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (184047) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 166, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (89023) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [133, 160, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (287027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 159, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (19657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 168, 159, 8, 172], ⟨areaIndex (3, 6, 8), true, ((mkRat (4757) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [102, 153, 15, 158, 169, 39, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (93761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 159, 1, 150, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (183903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 159, 169, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (2479) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 170, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (259317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [147, 164, 15, 13, 167, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (9313) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [147, 164, 15, 13, 54, 171, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (319393) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [181, 162, 174, 30, 6, 180], ⟨areaIndex (0, 3, 6), true, ((mkRat (150639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [181, 162, 174, 30, 171, 173], ⟨areaIndex (3, 6, 7), true, ((mkRat (98423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 183, 174, 166, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (2603) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 163, 175, 174, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (602089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 155, 45, 178], ⟨areaIndex (6, 7, 9), true, ((mkRat (130199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [185, 186, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (644463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [183, 182, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (171031) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 176], ⟨areaIndex (0, 7, 8), true, ((mkRat (186761) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 177], ⟨areaIndex (1, 3, 4), true, ((mkRat (369903) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 174, 162], ⟨areaIndex (3, 4, 5), true, ((mkRat (80563) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [174, 183, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (72427) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [174, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (56857) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 186], ⟨areaIndex (4, 6, 7), true, ((mkRat (316199) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (7253) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 180, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (70869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [188, 15, 9, 13, 187], ⟨areaIndex (0, 3, 5), true, ((mkRat (14951) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 197, 174, 6, 181], ⟨areaIndex (0, 3, 6), true, ((mkRat (18839) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [171, 174, 30, 192, 181], ⟨areaIndex (3, 6, 7), true, ((mkRat (98813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 170, 43, 9, 179], ⟨areaIndex (3, 7, 9), true, ((mkRat (185719) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [191, 16, 174, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (26271) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [201, 189, 195, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (5409) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [192, 21, 200, 14, 193, 189, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (157539) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 172, 189, 191, 14, 171, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (37871) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 171, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (17131) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [199, 198, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (13701) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [201, 196, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (366093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 204], ⟨areaIndex (0, 7, 8), true, ((mkRat (75071) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 203], ⟨areaIndex (0, 7, 9), true, ((mkRat (343539) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 200, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (371719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 205, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (35731) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [174, 199, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (145049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 198, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (98367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 207, 198, 8, 211], ⟨areaIndex (3, 6, 8), true, ((mkRat (4777) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 198, 1, 190, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (46259) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 198, 208, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (62141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 209, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (258399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [187, 203, 15, 13, 206, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (18697) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [187, 203, 15, 13, 54, 210, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (319087) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [219, 201, 213, 30, 6, 218], ⟨areaIndex (0, 3, 6), true, ((mkRat (75487) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [219, 201, 213, 30, 210, 212], ⟨areaIndex (3, 6, 7), true, ((mkRat (99571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 221, 213, 205, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (13037) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 202, 214, 213, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (601989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 194, 45, 216], ⟨areaIndex (6, 7, 9), true, ((mkRat (65193) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [223, 224, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (161103) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [221, 220, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (68709) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 215], ⟨areaIndex (1, 3, 4), true, ((mkRat (92759) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 213, 201], ⟨areaIndex (3, 4, 5), true, ((mkRat (161361) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [213, 221, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (145469) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [213, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (284367) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 224], ⟨areaIndex (4, 6, 7), true, ((mkRat (158193) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 222], ⟨areaIndex (4, 6, 8), true, ((mkRat (36287) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 218, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (141967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [226, 15, 9, 13, 225], ⟨areaIndex (0, 3, 5), true, ((mkRat (18717) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 234, 213, 6, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (150997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [210, 213, 30, 229, 219], ⟨areaIndex (3, 6, 7), true, ((mkRat (99693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 209, 43, 9, 217], ⟨areaIndex (3, 7, 9), true, ((mkRat (186709) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [228, 16, 213, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (65739) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [238, 208, 232, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (108499) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [229, 21, 237, 14, 230, 208, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (79167) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 211, 208, 228, 14, 210, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (190583) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 210, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (10729) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [236, 235, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (34369) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [238, 233, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (73289) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 241], ⟨areaIndex (0, 7, 8), true, ((mkRat (376583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 240], ⟨areaIndex (0, 7, 9), true, ((mkRat (172167) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 237, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (372709) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 242, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (11177) 31250))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [213, 236, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (14553) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 235, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (98393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 244, 235, 8, 248], ⟨areaIndex (3, 6, 8), true, ((mkRat (59791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 235, 1, 227, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (46353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 235, 245, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (62209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 246, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (516003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [225, 240, 15, 13, 243, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (37439) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [225, 240, 15, 13, 54, 247, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (638003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [256, 238, 250, 30, 6, 255], ⟨areaIndex (0, 3, 6), true, ((mkRat (75537) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [256, 238, 250, 30, 247, 249], ⟨areaIndex (3, 6, 7), true, ((mkRat (49953) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 258, 250, 242, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 239, 251, 250, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (601957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 231, 45, 253], ⟨areaIndex (6, 7, 9), true, ((mkRat (32609) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [260, 261, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (128879) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [258, 257, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (17199) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 252], ⟨areaIndex (1, 3, 4), true, ((mkRat (92853) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 250, 238], ⟨areaIndex (3, 4, 5), true, ((mkRat (322871) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [250, 258, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (291299) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [250, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (284393) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 261], ⟨areaIndex (4, 6, 7), true, ((mkRat (79109) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 259], ⟨areaIndex (4, 6, 8), true, ((mkRat (290347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 255, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (3551) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [263, 15, 9, 13, 262], ⟨areaIndex (0, 3, 5), true, ((mkRat (74901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 271, 250, 6, 256], ⟨areaIndex (0, 3, 6), true, ((mkRat (151081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [247, 250, 30, 266, 256], ⟨areaIndex (3, 6, 7), true, ((mkRat (99941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 246, 43, 9, 254], ⟨areaIndex (3, 7, 9), true, ((mkRat (9357) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [265, 16, 250, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (65759) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [275, 245, 269, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (108689) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [266, 21, 274, 14, 267, 245, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (158787) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 248, 245, 265, 14, 247, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (38233) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 247, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (2147) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [273, 272, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [275, 270, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (183279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 278], ⟨areaIndex (0, 7, 8), true, ((mkRat (75433) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 277], ⟨areaIndex (0, 7, 9), true, ((mkRat (344787) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 274, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (18657) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 279, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (1118) 3125))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [250, 273, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (145667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 272, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (98401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 281, 272, 8, 285], ⟨areaIndex (3, 6, 8), true, ((mkRat (119627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 272, 1, 264, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 272, 282, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 283, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (10311) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [262, 277, 15, 13, 280, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (9363) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [262, 277, 15, 13, 54, 284, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (637931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [293, 275, 287, 30, 6, 292], ⟨areaIndex (0, 3, 6), true, ((mkRat (15111) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [293, 275, 287, 30, 284, 286], ⟨areaIndex (3, 6, 7), true, ((mkRat (25007) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 295, 287, 279, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 276, 288, 287, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (150487) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 268, 45, 290], ⟨areaIndex (6, 7, 9), true, ((mkRat (65227) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [297, 298, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (644391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [295, 294, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172069) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 289], ⟨areaIndex (1, 3, 4), true, ((mkRat (371537) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 287, 275], ⟨areaIndex (3, 4, 5), true, ((mkRat (322919) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [287, 295, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (291429) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [287, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (284401) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 298], ⟨areaIndex (4, 6, 7), true, ((mkRat (158227) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 296], ⟨areaIndex (4, 6, 8), true, ((mkRat (290361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 292, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (142061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [300, 15, 9, 13, 299], ⟨areaIndex (0, 3, 5), true, ((mkRat (74913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 308, 287, 6, 293], ⟨areaIndex (0, 3, 6), true, ((mkRat (18889) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [284, 287, 30, 303, 293], ⟨areaIndex (3, 6, 7), true, ((mkRat (50021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 283, 43, 9, 291], ⟨areaIndex (3, 7, 9), true, ((mkRat (93693) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [302, 16, 287, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (13153) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [312, 282, 306, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (4351) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [303, 21, 311, 14, 304, 282, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (159) 1000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 285, 282, 302, 14, 284, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (191423) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 284, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (85901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [310, 309, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [312, 307, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (366591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 315], ⟨areaIndex (0, 7, 8), true, ((mkRat (377423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 314], ⟨areaIndex (0, 7, 9), true, ((mkRat (69) 200))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 311, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (186693) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 316, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (178901) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [287, 310, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (291443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 309, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (24601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 318, 309, 8, 322], ⟨areaIndex (3, 6, 8), true, ((mkRat (29911) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 309, 1, 301, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 309, 319, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 320, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (515337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [299, 314, 15, 13, 317, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (37457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [299, 314, 15, 13, 54, 321, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (637893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [330, 312, 324, 30, 6, 329], ⟨areaIndex (0, 3, 6), true, ((mkRat (1209) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [330, 312, 324, 30, 321, 323], ⟨areaIndex (3, 6, 7), true, ((mkRat (10009) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 332, 324, 316, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 313, 325, 324, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (75243) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 305, 45, 327], ⟨areaIndex (6, 7, 9), true, ((mkRat (130461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [334, 335, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (161097) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [332, 331, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (68843) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 326], ⟨areaIndex (1, 3, 4), true, ((mkRat (371579) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 324, 312], ⟨areaIndex (3, 4, 5), true, ((mkRat (161467) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [324, 332, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (145747) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [324, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (71101) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 335], ⟨areaIndex (4, 6, 7), true, ((mkRat (316461) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 333], ⟨areaIndex (4, 6, 8), true, ((mkRat (290367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [337, 15, 9, 13, 336], ⟨areaIndex (0, 3, 5), true, ((mkRat (74919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 344, 324, 6, 330], ⟨areaIndex (0, 3, 6), true, ((mkRat (151127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [322, 345, 30, 8, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (2393) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [321, 324, 30, 340, 330], ⟨areaIndex (3, 6, 7), true, ((mkRat (100097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 320, 43, 9, 328], ⟨areaIndex (3, 7, 9), true, ((mkRat (93751) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [339, 16, 324, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (65767) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [349, 319, 343, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (108813) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [340, 21, 348, 14, 341, 319, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (19887) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 322, 319, 339, 14, 321, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (191539) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 321, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (85913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [347, 345, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (10757) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 352], ⟨areaIndex (0, 7, 8), true, ((mkRat (377539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 351], ⟨areaIndex (0, 7, 9), true, ((mkRat (43137) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 348, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (186751) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 353, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (178913) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [324, 347, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (291501) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [324, 346, 350], ⟨areaIndex (3, 5, 8), true, ((mkRat (326867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 345, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (19681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [56, 360, 14, 344, 6, 81], ⟨areaIndex (0, 4, 5), true, ((mkRat (142073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 345, 1, 338, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 345, 355, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (31131) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 356, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (515241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [336, 351, 15, 13, 354, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (149839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [336, 351, 15, 13, 54, 357, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (5103) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [367, 349, 361, 30, 6, 366], ⟨areaIndex (0, 3, 6), true, ((mkRat (151133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [367, 349, 361, 30, 357, 359], ⟨areaIndex (3, 6, 7), true, ((mkRat (2503) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 369, 361, 353, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (10437) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 342, 45, 364], ⟨areaIndex (6, 7, 9), true, ((mkRat (4077) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [369, 368, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (344253) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 363], ⟨areaIndex (1, 3, 4), true, ((mkRat (371593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 361, 349], ⟨areaIndex (3, 4, 5), true, ((mkRat (322939) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [361, 369, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (11661) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [361, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (56881) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 371], ⟨areaIndex (4, 6, 7), true, ((mkRat (19779) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 370], ⟨areaIndex (4, 6, 8), true, ((mkRat (29037) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [372, 15, 9, 13, 336], ⟨areaIndex (0, 3, 5), true, ((mkRat (149843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 6, 357, 4, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (8659) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [358, 368, 30, 8, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (14957) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [357, 361, 30, 375, 367], ⟨areaIndex (3, 6, 7), true, ((mkRat (100123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 356, 43, 9, 365], ⟨areaIndex (3, 7, 9), true, ((mkRat (93777) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [374, 16, 361, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (8221) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [384, 355, 378, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (10883) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [375, 21, 383, 14, 376, 355, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (159139) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 358, 355, 374, 14, 357, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (23949) 125000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 357, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (85919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [384, 362, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (366609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 387], ⟨areaIndex (0, 7, 8), true, ((mkRat (47199) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 386], ⟨areaIndex (0, 7, 9), true, ((mkRat (345139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 383, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (186777) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 388, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (178919) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [361, 382, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (36441) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [361, 381, 385], ⟨areaIndex (3, 5, 8), true, ((mkRat (326891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 368, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (49203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 389, 368, 8, 393], ⟨areaIndex (3, 6, 8), true, ((mkRat (59829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [56, 395, 14, 379, 6, 81], ⟨areaIndex (0, 4, 5), true, ((mkRat (5683) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [102, 38, 18, 368, 1, 373, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [102, 38, 18, 368, 390, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (12453) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [100, 384, 12, 398, 4, 380, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (98747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 391, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (257599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [336, 386, 15, 13, 54, 392, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (159467) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [403, 384, 396, 30, 392, 394], ⟨areaIndex (3, 6, 7), true, ((mkRat (100133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 404, 396, 388, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (26093) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 385, 397, 396, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (300971) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 134, 377, 45, 400], ⟨areaIndex (6, 7, 9), true, ((mkRat (26093) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [406, 407, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (644387) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 399], ⟨areaIndex (1, 3, 4), true, ((mkRat (371597) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 396, 384], ⟨areaIndex (3, 4, 5), true, ((mkRat (161471) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [396, 404, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (291539) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [396, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (142203) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 407], ⟨areaIndex (4, 6, 7), true, ((mkRat (63293) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 405], ⟨areaIndex (4, 6, 8), true, ((mkRat (72593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [392, 396, 30, 411, 403], ⟨areaIndex (3, 6, 7), true, ((mkRat (20027) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 391, 43, 9, 402], ⟨areaIndex (3, 7, 9), true, ((mkRat (93789) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [410, 16, 396, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (131537) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [417, 390, 414, 13, 154, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (54419) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [411, 21, 416, 14, 412, 390, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (159159) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [409, 5, 6, 22, 1, 401, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (121681) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [393, 5, 81, 401, 8, 420, 54], ⟨areaIndex (2, 5, 8), true, ((mkRat (157107) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 392, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (171843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [420, 5, 398], ⟨areaIndex (0, 2, 4), true, ((mkRat (89189) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [421, 5, 14], ⟨areaIndex (0, 2, 8), true, ((mkRat (343107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [14, 12, 418], ⟨areaIndex (0, 6, 8), true, ((mkRat (147419) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 416, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (186789) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 422, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (357843) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [396, 415, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (291541) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [43, 134, 419], ⟨areaIndex (4, 5, 7), true, ((mkRat (22339) 62500))⟩⟩,
    ⟨.relation (.contact 0), [423], ⟨areaIndex (0, 1, 3), true, ((mkRat (89189) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [408, 419, 15, 13, 54, 426, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (79733) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [431, 417, 396, 30, 426, 428], ⟨areaIndex (3, 6, 7), true, ((mkRat (100139) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 424 (0, 2, 8) true, [((mkRat (-343107) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 423 (0, 2, 4) true, [((mkRat (-89189) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 430 (0, 1, 3) false, [((mkRat (-89189) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 426 (3, 4, 7) false, [((mkRat (-686789) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 427 (3, 4, 8) false, [((mkRat (-1357843) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 409 (1, 3, 4) true, [((mkRat (628403) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 428 (3, 5, 7) false, [((mkRat (-291541) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 432 (3, 6, 7) false, [((mkRat (-100139) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 422 (3, 8, 9) true, [((mkRat (-171843) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 396 (3, 5, 6) false, [((mkRat (-49203) 500000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 429 (4, 5, 7) true, [((mkRat (-22339) 62500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 413 (4, 6, 7) true, [((mkRat (-63293) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 425 (0, 6, 8) true, [((mkRat (-147419) 500000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 44 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (343107) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (89189) 250000))⟩,
    ⟨2, 0, true, ((mkRat (89189) 250000))⟩,
    ⟨3, 9, true, ((mkRat (504883) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (243767) 500000))⟩,
    ⟨5, 0, false, ((mkRat (494477) 500000))⟩,
    ⟨6, 4, false, ((mkRat (78821) 125000))⟩,
    ⟨7, 6, false, ((mkRat (891071) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (728663) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (225703) 1000000))⟩,
    ⟨10, 5, true, ((mkRat (185423) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (917) 5000))⟩,
    ⟨12, 5, false, ((mkRat (594183) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (19109) 31250))⟩,
    ⟨14, 6, true, ((mkRat (3239) 8000))⟩,
    ⟨15, 1, false, ((mkRat (494477) 500000))⟩,
    ⟨16, 2, true, ((mkRat (47019) 500000))⟩,
    ⟨17, 11, true, ((mkRat (369923) 500000))⟩,
    ⟨18, 8, true, ((mkRat (370477) 500000))⟩,
    ⟨19, 3, true, ((mkRat (47019) 500000))⟩,
    ⟨20, 10, false, ((mkRat (440999) 500000))⟩,
    ⟨3, 9, true, ((mkRat (506393) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (7641) 15625))⟩,
    ⟨5, 0, false, ((mkRat (197651) 200000))⟩,
    ⟨21, 9, false, ((mkRat (440987) 500000))⟩,
    ⟨6, 4, false, ((mkRat (125999) 200000))⟩,
    ⟨7, 6, false, ((mkRat (886643) 1000000))⟩,
    ⟨22, 13, false, ((mkRat (440987) 500000))⟩,
    ⟨23, 12, true, ((mkRat (314717) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (728379) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (22723) 100000))⟩,
    ⟨10, 5, true, ((mkRat (11617) 62500))⟩,
    ⟨11, 4, true, ((mkRat (36779) 200000))⟩,
    ⟨24, 13, true, ((mkRat (144719) 200000))⟩,
    ⟨12, 5, false, ((mkRat (59377) 100000))⟩,
    ⟨13, 7, false, ((mkRat (38137) 62500))⟩,
    ⟨14, 6, true, ((mkRat (202979) 500000))⟩,
    ⟨15, 1, false, ((mkRat (197651) 200000))⟩,
    ⟨25, 2, false, ((mkRat (401737) 1000000))⟩,
    ⟨25, 3, false, ((mkRat (401737) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (881971) 1000000))⟩,
    ⟨16, 2, true, ((mkRat (18821) 200000))⟩,
    ⟨17, 11, true, ((mkRat (740019) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (37081) 50000))⟩,
    ⟨19, 3, true, ((mkRat (18821) 200000))⟩,
    ⟨20, 10, false, ((mkRat (881961) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (50649) 100000))⟩,
    ⟨4, 10, true, ((mkRat (3057) 6250))⟩,
    ⟨5, 0, false, ((mkRat (246797) 250000))⟩,
    ⟨21, 9, false, ((mkRat (881959) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (157489) 250000))⟩,
    ⟨7, 6, false, ((mkRat (442683) 500000))⟩,
    ⟨22, 13, false, ((mkRat (881959) 1000000))⟩,
    ⟨23, 12, true, ((mkRat (157403) 500000))⟩,
    ⟨8, 12, false, ((mkRat (728283) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (9103) 40000))⟩,
    ⟨10, 5, true, ((mkRat (9307) 50000))⟩,
    ⟨11, 4, true, ((mkRat (46011) 250000))⟩,
    ⟨24, 13, true, ((mkRat (90453) 125000))⟩,
    ⟨12, 5, false, ((mkRat (9277) 15625))⟩,
    ⟨13, 7, false, ((mkRat (24401) 40000))⟩,
    ⟨14, 6, true, ((mkRat (406149) 1000000))⟩,
    ⟨15, 1, false, ((mkRat (246797) 250000))⟩,
    ⟨25, 2, false, ((mkRat (401693) 1000000))⟩,
    ⟨25, 3, false, ((mkRat (401693) 1000000))⟩],
    [((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (18821) 200000), (mkRat (401693) 1000000)), ((mkRat (18821) 200000), (mkRat (401693) 1000000)), ((mkRat (46011) 250000), (mkRat (157489) 250000)), ((mkRat (9307) 50000), (mkRat (9277) 15625)), ((mkRat (406149) 1000000), (mkRat (442683) 500000)), ((mkRat (9103) 40000), (mkRat (24401) 40000)), ((mkRat (37081) 50000), 1), ((mkRat (50649) 100000), (mkRat (881959) 1000000)), ((mkRat (3057) 6250), (mkRat (881961) 1000000)), ((mkRat (740019) 1000000), 1), ((mkRat (157403) 500000), (mkRat (728283) 1000000)), ((mkRat (90453) 125000), (mkRat (881959) 1000000))]⟩⟩

def bittt_node_rmmppppmmpppppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (16727228877) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-431077816881) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-6444249107) 40000000000)),
    .box (0, 4, 9) false ((mkRat (39470756587) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-6323185937) 125000000000)),
    .box (1, 3, 9) true ((mkRat (7924666103) 100000000000)),
    .box (1, 6, 8) true ((mkRat (33855748161) 500000000000)),
    .box (2, 7, 9) true ((mkRat (42724057131) 500000000000)),
    .box (3, 5, 8) false ((mkRat (2028849753) 125000000000)),
    .box (4, 5, 7) true ((mkRat (138061293) 100000000000)),
    .box (5, 7, 9) true ((mkRat (84439659113) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (89189) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (838642733751) 1000000000000))),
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
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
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
    (.cap (0, 1, 2) false .box, ((mkRat (60908759209) 62500000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (246797) 250000))),
    (.cap (0, 1, 4) false .box, ((mkRat (99136627321) 250000000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (109252836351) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (39645769959) 40000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (8121688499) 10000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (1192464203) 1250000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (85233418137) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (19046735171) 20000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (162464302401) 200000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (470166007) 625000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (36125645453) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (748749068143) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (71371299933) 100000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (80356774803) 125000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (2003764013) 3125000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [58, 43, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (580337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 9, 13, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (62621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 14, 11, 13, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (3759) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [30, 0, 24, 6, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (148477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 10, 43, 6, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (19971) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 20, 43, 9, 66], ⟨areaIndex (3, 7, 9), true, ((mkRat (38981) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [23, 16, 30, 3, 24, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (35841) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [29, 16, 34, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (24413) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [35, 21, 71, 14, 36, 19, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (30999) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [40, 21, 43, 17, 41, 19, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (3833) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 32, 19, 29, 14, 31, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (65447) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 31, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (16279) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [37, 69, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (334477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [73, 68, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (335353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [43, 58, 70], ⟨areaIndex (0, 7, 9), false, ((mkRat (659627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [44, 70, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (38571) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 76], ⟨areaIndex (0, 7, 8), true, ((mkRat (158447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 74], ⟨areaIndex (0, 7, 9), true, ((mkRat (77499) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [30, 24, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (82341) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 71, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (85481) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 77, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (34879) 100000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [43, 41, 75], ⟨areaIndex (4, 6, 7), true, ((mkRat (11273) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 69, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (49147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [53, 26, 12, 2, 70, 25, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (52177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 79, 69, 8, 86], ⟨areaIndex (3, 6, 8), true, ((mkRat (14671) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [57, 36, 15, 67, 82, 39, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (10393) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [57, 38, 18, 69, 1, 84, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (17037) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [57, 38, 18, 69, 82, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (117429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 83, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (549341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [60, 91, 14, 13, 56, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (353301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [60, 91, 14, 13, 58, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (176343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [80, 74, 15, 13, 78, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (145003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [62, 30, 92, 24, 51, 52], ⟨areaIndex (0, 1, 6), false, ((mkRat (791211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [62, 30, 92, 24, 1, 54], ⟨areaIndex (0, 4, 6), false, ((mkRat (733379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [63, 43, 71, 33, 54, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (838673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 37, 88, 77, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (12887) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 46, 90, 88, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (150027) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [65, 48, 44, 89, 85, 35, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (156081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 89, 87, 45, 93], ⟨areaIndex (6, 7, 9), true, ((mkRat (62181) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [102, 104, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (321377) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (11009) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (35637) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 88, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (313359) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 103, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (342081) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [88, 37, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (142147) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [88, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (142147) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [44, 89, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (145177) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 104], ⟨areaIndex (4, 6, 7), true, ((mkRat (155181) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 101], ⟨areaIndex (4, 6, 8), true, ((mkRat (36137) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 97, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (4387) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [78, 15, 9, 13, 105], ⟨areaIndex (0, 3, 5), true, ((mkRat (14881) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 83, 43, 9, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (16997) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [108, 16, 88, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (130523) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [118, 106, 114, 13, 112, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (26217) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [110, 21, 117, 14, 111, 106, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (14927) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 86, 106, 108, 14, 109, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (44051) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 109, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (3379) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [118, 115, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (363907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 121], ⟨areaIndex (0, 7, 8), true, ((mkRat (90551) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 120], ⟨areaIndex (0, 7, 9), true, ((mkRat (33527) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [30, 88, 118], ⟨areaIndex (3, 4, 5), true, ((mkRat (321817) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 117, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (35597) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 122, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (7099) 20000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [88, 90, 119], ⟨areaIndex (3, 5, 8), true, ((mkRat (32053) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [98, 26, 12, 2, 70, 25, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (52771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 123, 69, 8, 128], ⟨areaIndex (3, 6, 8), true, ((mkRat (118291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [56, 129, 14, 116, 6, 81], ⟨areaIndex (0, 4, 5), true, ((mkRat (141923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 111, 15, 116, 124, 39, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (92127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 69, 1, 107, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (90307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 69, 124, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (122851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 125, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (524067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [105, 120, 15, 13, 54, 127, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (319683) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [137, 118, 88, 30, 6, 116], ⟨areaIndex (0, 3, 6), true, ((mkRat (6023) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [137, 118, 88, 30, 127, 110], ⟨areaIndex (3, 6, 7), true, ((mkRat (48039) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 139, 88, 122, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (103987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 119, 131, 88, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (600097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 113, 45, 135], ⟨areaIndex (6, 7, 9), true, ((mkRat (129439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [141, 142, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (160687) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [139, 138, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (339653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (185127) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 134], ⟨areaIndex (1, 3, 4), true, ((mkRat (183307) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [88, 139, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (71843) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [44, 130, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (145771) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 142], ⟨areaIndex (4, 6, 7), true, ((mkRat (315439) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 140], ⟨areaIndex (4, 6, 8), true, ((mkRat (289987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [144, 15, 9, 13, 143], ⟨areaIndex (0, 3, 5), true, ((mkRat (3739) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 151, 88, 6, 137], ⟨areaIndex (0, 3, 6), true, ((mkRat (37671) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [127, 88, 30, 147, 137], ⟨areaIndex (3, 6, 7), true, ((mkRat (3861) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 125, 43, 9, 136], ⟨areaIndex (3, 7, 9), true, ((mkRat (45663) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [126, 16, 88, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (32873) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [155, 145, 150, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (107911) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [147, 21, 154, 14, 111, 145, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (156161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 128, 145, 126, 14, 127, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (46731) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 127, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (85153) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [153, 152, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (340209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [155, 132, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (73283) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 158], ⟨areaIndex (0, 7, 8), true, ((mkRat (93231) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (342161) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 154, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (92163) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 159, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (178153) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [88, 153, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (287819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 152, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (12313) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 161, 152, 8, 165], ⟨areaIndex (3, 6, 8), true, ((mkRat (119287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [100, 111, 15, 151, 162, 39, 49], ⟨areaIndex (5, 7, 8), true, ((mkRat (11743) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 152, 1, 146, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (92011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 152, 162, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (3101) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 163, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (64647) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [143, 157, 15, 13, 160, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (3741) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [143, 157, 15, 13, 54, 164, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (79691) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [174, 155, 167, 30, 6, 173], ⟨areaIndex (0, 3, 6), true, ((mkRat (75703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [174, 155, 167, 30, 164, 166], ⟨areaIndex (3, 6, 7), true, ((mkRat (49473) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 176, 167, 159, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (104183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 156, 168, 167, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (119969) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 149, 45, 171], ⟨areaIndex (6, 7, 9), true, ((mkRat (130371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [178, 179, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (321309) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [176, 175, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (42919) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [13, 14, 169], ⟨areaIndex (0, 7, 8), true, ((mkRat (5842) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 170], ⟨areaIndex (1, 3, 4), true, ((mkRat (185011) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 167, 155], ⟨areaIndex (3, 4, 5), true, ((mkRat (80749) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [167, 176, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (5809) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [167, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (35563) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 179], ⟨areaIndex (4, 6, 7), true, ((mkRat (316371) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 177], ⟨areaIndex (4, 6, 8), true, ((mkRat (290183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 173, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (142259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [181, 15, 9, 13, 180], ⟨areaIndex (0, 3, 5), true, ((mkRat (75063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 190, 167, 6, 174], ⟨areaIndex (0, 3, 6), true, ((mkRat (151477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [164, 167, 30, 185, 174], ⟨areaIndex (3, 6, 7), true, ((mkRat (99329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 163, 43, 9, 172], ⟨areaIndex (3, 7, 9), true, ((mkRat (7453) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [184, 16, 167, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (65903) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [194, 182, 188, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (21711) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [185, 21, 193, 14, 186, 182, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (4937) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 165, 182, 184, 14, 164, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (94933) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 164, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (34309) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [192, 191, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (171903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [194, 189, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (73413) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 197], ⟨areaIndex (0, 7, 8), true, ((mkRat (187933) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 196], ⟨areaIndex (0, 7, 9), true, ((mkRat (21499) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 193, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (14893) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 198, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (71509) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [167, 192, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (290833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 191, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (4929) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 200, 191, 8, 204], ⟨areaIndex (3, 6, 8), true, ((mkRat (59881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 191, 1, 183, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (46289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 191, 201, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (62183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 202, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (515353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [180, 196, 15, 13, 199, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (150191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [180, 196, 15, 13, 54, 203, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (25477) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [212, 194, 206, 30, 6, 211], ⟨areaIndex (0, 3, 6), true, ((mkRat (15173) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [212, 194, 206, 30, 203, 205], ⟨areaIndex (3, 6, 7), true, ((mkRat (25023) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 214, 206, 198, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (52181) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 195, 207, 206, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (599753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 187, 45, 209], ⟨areaIndex (6, 7, 9), true, ((mkRat (408) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [216, 217, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (64257) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [214, 213, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172411) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 208], ⟨areaIndex (1, 3, 4), true, ((mkRat (92789) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 206, 194], ⟨areaIndex (3, 4, 5), true, ((mkRat (161693) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [206, 214, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (36459) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [206, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (14229) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 217], ⟨areaIndex (4, 6, 7), true, ((mkRat (3957) 12500))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 215], ⟨areaIndex (4, 6, 8), true, ((mkRat (145181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 211, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (71241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [219, 15, 9, 13, 218], ⟨areaIndex (0, 3, 5), true, ((mkRat (3007) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 227, 206, 6, 212], ⟨areaIndex (0, 3, 6), true, ((mkRat (75877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [203, 206, 30, 222, 212], ⟨areaIndex (3, 6, 7), true, ((mkRat (50107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 202, 43, 9, 210], ⟨areaIndex (3, 7, 9), true, ((mkRat (187313) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [221, 16, 206, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (32979) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [231, 201, 225, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (108889) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [222, 21, 230, 14, 223, 201, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (158819) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 204, 201, 221, 14, 203, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (2389) 12500))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 203, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (171903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [229, 228, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (43121) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [231, 226, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (183699) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 234], ⟨areaIndex (0, 7, 8), true, ((mkRat (2357) 6250))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 233], ⟨areaIndex (0, 7, 9), true, ((mkRat (344819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 230, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (373313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 235, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (357903) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [206, 229, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (145897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 228, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (49303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 237, 228, 8, 241], ⟨areaIndex (3, 6, 8), true, ((mkRat (119917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 228, 1, 220, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 228, 238, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (24901) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 239, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (257259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [218, 233, 15, 13, 236, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (150371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [218, 233, 15, 13, 54, 240, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (127351) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [249, 231, 243, 30, 6, 248], ⟨areaIndex (0, 3, 6), true, ((mkRat (151831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [249, 231, 243, 30, 240, 242], ⟨areaIndex (3, 6, 7), true, ((mkRat (100427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 251, 243, 235, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (52207) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 232, 244, 243, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (299861) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 224, 45, 246], ⟨areaIndex (6, 7, 9), true, ((mkRat (13061) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [253, 254, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (321277) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [251, 250, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172629) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 245], ⟨areaIndex (1, 3, 4), true, ((mkRat (371533) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 243, 231], ⟨areaIndex (3, 4, 5), true, ((mkRat (161761) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [243, 251, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (292033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [243, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (142303) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 254], ⟨areaIndex (4, 6, 7), true, ((mkRat (31661) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 252], ⟨areaIndex (4, 6, 8), true, ((mkRat (145207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 248, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (71277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [256, 15, 9, 13, 255], ⟨areaIndex (0, 3, 5), true, ((mkRat (9401) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 264, 243, 6, 249], ⟨areaIndex (0, 3, 6), true, ((mkRat (75919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [240, 243, 30, 259, 249], ⟨areaIndex (3, 6, 7), true, ((mkRat (50231) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 239, 43, 9, 247], ⟨areaIndex (3, 7, 9), true, ((mkRat (23471) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [258, 16, 243, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (65977) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [268, 238, 262, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (109083) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [259, 21, 267, 14, 260, 238, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (159283) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 241, 238, 258, 14, 240, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (191707) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 240, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (43) 250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [266, 265, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (3453) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [268, 263, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (91877) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 271], ⟨areaIndex (0, 7, 8), true, ((mkRat (377707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 270], ⟨areaIndex (0, 7, 9), true, ((mkRat (345283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 267, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (46721) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 272, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (179) 500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [243, 266, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (73017) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 265, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (49307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 274, 265, 8, 278], ⟨areaIndex (3, 6, 8), true, ((mkRat (59981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 265, 1, 257, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 265, 275, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 276, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (257027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [255, 270, 15, 13, 273, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (75211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [255, 270, 15, 13, 54, 277, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (636681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [286, 268, 280, 30, 6, 285], ⟨areaIndex (0, 3, 6), true, ((mkRat (151867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [286, 268, 280, 30, 277, 279], ⟨areaIndex (3, 6, 7), true, ((mkRat (50277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 288, 280, 272, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (26107) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 269, 281, 280, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (18741) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 261, 45, 283], ⟨areaIndex (6, 7, 9), true, ((mkRat (32657) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [290, 291, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (642549) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [288, 287, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345421) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 282], ⟨areaIndex (1, 3, 4), true, ((mkRat (371659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 280, 268], ⟨areaIndex (3, 4, 5), true, ((mkRat (20223) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [280, 288, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (36521) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [280, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (142307) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 291], ⟨areaIndex (4, 6, 7), true, ((mkRat (79157) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 289], ⟨areaIndex (4, 6, 8), true, ((mkRat (72607) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 285, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (5703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [293, 15, 9, 13, 292], ⟨areaIndex (0, 3, 5), true, ((mkRat (150441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 301, 280, 6, 286], ⟨areaIndex (0, 3, 6), true, ((mkRat (15187) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [277, 280, 30, 296, 286], ⟨areaIndex (3, 6, 7), true, ((mkRat (100569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 276, 43, 9, 284], ⟨areaIndex (3, 7, 9), true, ((mkRat (188021) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [295, 16, 280, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (65983) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [305, 275, 299, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (109171) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [296, 21, 304, 14, 297, 275, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (159499) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 278, 275, 295, 14, 277, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (5999) 31250))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 277, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (43011) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [303, 302, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [305, 300, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (367541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 308], ⟨areaIndex (0, 7, 8), true, ((mkRat (23623) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 307], ⟨areaIndex (0, 7, 9), true, ((mkRat (345499) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 304, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (374021) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 309, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (89511) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [280, 303, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (292183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 302, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (98617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 311, 302, 8, 315], ⟨areaIndex (3, 6, 8), true, ((mkRat (5999) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 302, 1, 294, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 302, 312, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 313, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (256919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [292, 307, 15, 13, 310, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (37611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [292, 307, 15, 13, 54, 314, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (636641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [323, 305, 317, 30, 6, 322], ⟨areaIndex (0, 3, 6), true, ((mkRat (37971) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [323, 305, 317, 30, 314, 316], ⟨areaIndex (3, 6, 7), true, ((mkRat (50309) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 325, 317, 309, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (20887) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 306, 318, 317, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (149927) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 298, 45, 320], ⟨areaIndex (6, 7, 9), true, ((mkRat (32659) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [327, 328, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (642547) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [325, 324, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172751) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 319], ⟨areaIndex (1, 3, 4), true, ((mkRat (371701) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 317, 305], ⟨areaIndex (3, 4, 5), true, ((mkRat (323583) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [317, 325, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (58447) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [317, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (284617) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 328], ⟨areaIndex (4, 6, 7), true, ((mkRat (79159) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 326], ⟨areaIndex (4, 6, 8), true, ((mkRat (58087) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 14, 322, 81, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (17823) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [330, 15, 9, 13, 329], ⟨areaIndex (0, 3, 5), true, ((mkRat (150453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 6, 314, 4, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (138859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 338, 317, 6, 323], ⟨areaIndex (0, 3, 6), true, ((mkRat (30377) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [315, 340, 30, 8, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (59993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [314, 317, 30, 333, 323], ⟨areaIndex (3, 6, 7), true, ((mkRat (50313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 313, 43, 9, 321], ⟨areaIndex (3, 7, 9), true, ((mkRat (188139) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [332, 16, 317, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (13197) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [344, 312, 336, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (109209) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [333, 21, 343, 14, 334, 312, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (39899) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 315, 312, 332, 14, 314, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (192087) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 314, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (172069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [342, 340, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [344, 337, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (183777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 347], ⟨areaIndex (0, 7, 8), true, ((mkRat (378087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 346], ⟨areaIndex (0, 7, 9), true, ((mkRat (86399) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 343, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (374139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 348, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (358069) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [317, 342, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (292243) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [317, 341, 345], ⟨areaIndex (3, 5, 8), true, ((mkRat (81953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 340, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (98619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [54, 30, 350, 340, 8, 354], ⟨areaIndex (3, 6, 8), true, ((mkRat (119989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [56, 356, 14, 338, 6, 81], ⟨areaIndex (0, 4, 5), true, ((mkRat (35647) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 340, 1, 331, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (37143) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 340, 351, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [99, 344, 12, 359, 4, 339, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (19763) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 352, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (513741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [329, 346, 15, 13, 349, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (30091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [329, 346, 15, 13, 54, 353, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (636623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [365, 344, 357, 30, 6, 364], ⟨areaIndex (0, 3, 6), true, ((mkRat (37973) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [365, 344, 357, 30, 353, 355], ⟨areaIndex (3, 6, 7), true, ((mkRat (100649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 367, 357, 348, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (52219) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [95, 345, 358, 357, 63, 96, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (299853) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 335, 45, 361], ⟨areaIndex (6, 7, 9), true, ((mkRat (130639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [369, 370, 43, 41, 58, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (321273) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [367, 366, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345541) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 360], ⟨areaIndex (1, 3, 4), true, ((mkRat (74343) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 357, 344], ⟨areaIndex (3, 4, 5), true, ((mkRat (323589) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [357, 367, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (73067) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [357, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (284619) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 370], ⟨areaIndex (4, 6, 7), true, ((mkRat (316639) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 368], ⟨areaIndex (4, 6, 8), true, ((mkRat (145219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [372, 15, 9, 13, 371], ⟨areaIndex (0, 3, 5), true, ((mkRat (150459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [30, 379, 357, 6, 365], ⟨areaIndex (0, 3, 6), true, ((mkRat (151893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [354, 380, 30, 8, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (14999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [353, 357, 30, 375, 365], ⟨areaIndex (3, 6, 7), true, ((mkRat (100653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 352, 43, 9, 363], ⟨areaIndex (3, 7, 9), true, ((mkRat (5881) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [374, 16, 357, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (131973) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [384, 351, 378, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (109227) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [375, 21, 383, 14, 376, 351, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (159641) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [373, 5, 6, 22, 1, 362, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (123333) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 354, 351, 374, 14, 353, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (192141) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 353, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (2151) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 388], ⟨areaIndex (0, 7, 8), true, ((mkRat (378141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 386], ⟨areaIndex (0, 7, 9), true, ((mkRat (345641) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 383, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (23387) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [357, 382, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (18267) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [357, 381, 385], ⟨areaIndex (3, 5, 8), true, ((mkRat (163919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 22, 5, 2, 380, 24, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (4931) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [56, 394, 14, 379, 6, 81], ⟨areaIndex (0, 4, 5), true, ((mkRat (14259) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [100, 38, 18, 380, 1, 373, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (185719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [100, 38, 18, 380, 390, 39, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (124619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [58, 43, 391, 70, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (16053) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [371, 386, 15, 13, 54, 392, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (127323) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [400, 384, 395, 30, 392, 393], ⟨areaIndex (3, 6, 7), true, ((mkRat (100663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [64, 45, 401, 395, 389, 48, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (2611) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [65, 48, 44, 130, 377, 45, 398], ⟨areaIndex (6, 7, 9), true, ((mkRat (1633) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [387, 5, 396], ⟨areaIndex (0, 2, 4), true, ((mkRat (358923) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [30, 24, 397], ⟨areaIndex (1, 3, 4), true, ((mkRat (371719) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [30, 395, 384], ⟨areaIndex (3, 4, 5), true, ((mkRat (323593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [395, 401, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (292283) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [395, 38, 47], ⟨areaIndex (3, 5, 9), true, ((mkRat (14231) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 403], ⟨areaIndex (4, 6, 7), true, ((mkRat (1979) 6250))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [44, 41, 402], ⟨areaIndex (4, 6, 8), true, ((mkRat (7261) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [392, 395, 30, 407, 400], ⟨areaIndex (3, 6, 7), true, ((mkRat (20133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 391, 43, 9, 399], ⟨areaIndex (3, 7, 9), true, ((mkRat (188217) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [406, 16, 395, 10, 30, 13, 55], ⟨areaIndex (4, 5, 6), true, ((mkRat (65987) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [413, 390, 410, 13, 148, 16, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (21847) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [407, 21, 412, 14, 408, 390, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (79831) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [8, 43, 21, 392, 9, 42, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (86043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [14, 12, 414], ⟨areaIndex (0, 6, 8), true, ((mkRat (59047) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 412, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (374217) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 416, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (179043) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [395, 411, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (58457) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [43, 130, 415], ⟨areaIndex (4, 5, 7), true, ((mkRat (89551) 250000))⟩⟩,
    ⟨.relation (.contact 0), [404], ⟨areaIndex (0, 1, 3), true, ((mkRat (358923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [371, 415, 15, 13, 54, 418, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (636611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [423, 413, 395, 30, 418, 420], ⟨areaIndex (3, 6, 7), true, ((mkRat (10067) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 404 (0, 2, 4) true, [((mkRat (-358923) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 422 (0, 1, 3) false, [((mkRat (-358923) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 418 (3, 4, 7) false, [((mkRat (-1374217) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 419 (3, 4, 8) false, [((mkRat (-679043) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 405 (1, 3, 4) true, [((mkRat (628281) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 420 (3, 5, 7) false, [((mkRat (-58457) 200000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 424 (3, 6, 7) false, [((mkRat (-10067) 100000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 44 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 416 (3, 8, 9) true, [((mkRat (-86043) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 395 (3, 5, 6) false, [((mkRat (-4931) 50000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 9 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 421 (4, 5, 7) true, [((mkRat (-89551) 250000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 409 (4, 6, 7) true, [((mkRat (-1979) 6250), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 417 (0, 6, 8) true, [((mkRat (-59047) 200000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 2, true, ((mkRat (47103) 500000))⟩,
    ⟨1, 1, true, ((mkRat (358923) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (370039) 500000))⟩,
    ⟨3, 0, true, ((mkRat (358923) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (741663) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (47103) 500000))⟩,
    ⟨6, 10, false, ((mkRat (881943) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (253671) 500000))⟩,
    ⟨8, 10, true, ((mkRat (244767) 500000))⟩,
    ⟨9, 0, false, ((mkRat (19737) 20000))⟩,
    ⟨10, 9, false, ((mkRat (881941) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (157239) 250000))⟩,
    ⟨12, 6, false, ((mkRat (442021) 500000))⟩,
    ⟨13, 13, false, ((mkRat (881941) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (314937) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (727981) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (45627) 200000))⟩,
    ⟨17, 5, true, ((mkRat (186373) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (36847) 200000))⟩,
    ⟨19, 13, true, ((mkRat (180917) 250000))⟩,
    ⟨20, 5, false, ((mkRat (74101) 125000))⟩,
    ⟨21, 7, false, ((mkRat (609771) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (203457) 500000))⟩,
    ⟨23, 1, false, ((mkRat (19737) 20000))⟩,
    ⟨24, 2, false, ((mkRat (200813) 500000))⟩,
    ⟨24, 3, false, ((mkRat (200813) 500000))⟩,
    ⟨0, 2, true, ((mkRat (94239) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (740133) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (370897) 500000))⟩,
    ⟨5, 3, true, ((mkRat (94239) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (507391) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (489581) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (123341) 125000))⟩,
    ⟨11, 4, false, ((mkRat (31447) 50000))⟩,
    ⟨12, 6, false, ((mkRat (441837) 500000))⟩,
    ⟨14, 12, true, ((mkRat (157487) 500000))⟩,
    ⟨15, 12, false, ((mkRat (72797) 100000))⟩,
    ⟨16, 7, true, ((mkRat (228269) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (186479) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (23037) 125000))⟩,
    ⟨19, 13, true, ((mkRat (361841) 500000))⟩,
    ⟨20, 5, false, ((mkRat (592789) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (609661) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (406991) 1000000))⟩,
    ⟨23, 1, false, ((mkRat (123341) 125000))⟩,
    ⟨24, 2, false, ((mkRat (100401) 250000))⟩,
    ⟨24, 3, false, ((mkRat (100401) 250000))⟩,
    ⟨0, 2, true, ((mkRat (377) 4000))⟩,
    ⟨2, 11, true, ((mkRat (740143) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (92727) 125000))⟩,
    ⟨5, 3, true, ((mkRat (377) 4000))⟩,
    ⟨7, 9, true, ((mkRat (507407) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (489597) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (15417) 15625))⟩,
    ⟨12, 6, false, ((mkRat (883587) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (157493) 500000))⟩,
    ⟨16, 7, true, ((mkRat (114157) 500000))⟩,
    ⟨17, 5, true, ((mkRat (186513) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (46079) 250000))⟩,
    ⟨21, 7, false, ((mkRat (38103) 62500))⟩,
    ⟨22, 6, true, ((mkRat (50877) 125000))⟩,
    ⟨23, 1, false, ((mkRat (15417) 15625))⟩],
    [((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (46079) 250000), (mkRat (31447) 50000)), ((mkRat (186513) 1000000), (mkRat (592789) 1000000)), ((mkRat (50877) 125000), (mkRat (883587) 1000000)), ((mkRat (114157) 500000), (mkRat (38103) 62500)), ((mkRat (92727) 125000), 1), ((mkRat (507407) 1000000), (mkRat (881941) 1000000)), ((mkRat (489597) 1000000), (mkRat (881943) 1000000)), ((mkRat (740143) 1000000), 1), ((mkRat (157493) 500000), (mkRat (72797) 100000)), ((mkRat (361841) 500000), (mkRat (881941) 1000000))]⟩⟩

def bittt_node_rmmppppmmpppppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (825897747) 12500000000)),
    .box (0, 3, 9) true ((mkRat (-10783158403) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-2534045697) 15625000000)),
    .box (0, 4, 9) false ((mkRat (9801258341) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-40068783) 781250000)),
    .box (1, 3, 9) true ((mkRat (9839091397) 125000000000)),
    .box (1, 6, 8) true ((mkRat (13192503831) 200000000000)),
    .box (2, 7, 9) true ((mkRat (42343666163) 500000000000)),
    .box (3, 5, 8) false ((mkRat (14790744637) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-38930907) 125000000000)),
    .box (5, 7, 9) true ((mkRat (21056448477) 250000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)], ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (358923) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (358923) 1000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (52419639199) 62500000000))),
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
    (.floor (1, 2, 3) true, ((mkRat (763854117) 7812500000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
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
    (.cap (0, 1, 2) false .box, ((mkRat (237683889) 244140625))),
    (.cap (0, 1, 3) false .box, ((mkRat (15417) 15625))),
    (.cap (0, 1, 4) false .box, ((mkRat (1547882217) 3906250000))),
    (.cap (0, 1, 6) false .box, ((mkRat (13622260779) 15625000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (15417) 15625))),
    (.cap (0, 1, 8) false .box, ((mkRat (13596915231) 15625000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (1547882217) 3906250000))),
    (.cap (0, 2, 4) true .box, ((mkRat (15417) 15625))),
    (.cap (0, 2, 6) true .box, ((mkRat (587433951) 976562500))),
    (.cap (0, 2, 7) true .box, ((mkRat (13596884397) 15625000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (15417) 15625))),
    (.cap (0, 3, 4) true .box, ((mkRat (15857871) 16000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406012421) 500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (3815421931) 4000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (1704507139) 2000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (3808707561) 4000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (3248738089) 4000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (751575055021) 1000000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (361057449349) 500000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (194171973867) 250000000000))),
    (.cap (1, 2, 5) false .box, ((mkRat (9494698203) 15625000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (949091892519) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (186842683873) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (787691) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (874503499639) 1000000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (627082383) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (186842683873) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (450146263381) 1000000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (529304425207) 1000000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (116607473081) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (874502970293) 1000000000000))),
    (.cap (2, 5, 6) false .box, ((mkRat (469934808243) 1000000000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (302070966087) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (2853804493) 4000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (2853811739) 4000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (160626736411) 250000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (640778015491) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (388012057949) 1000000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (56053789269) 250000000000))),
    (.cap (4, 8, 9) false .box, ((mkRat (108826877187) 500000000000))),
    (.cap (7, 8, 9) true .box, ((mkRat (311900323627) 1000000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [76, 54, 23], ⟨areaIndex (0, 4, 9), false, ((mkRat (580177) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [78, 16, 17], ⟨areaIndex (5, 7, 8), false, ((mkRat (70697) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [83, 40, 29], ⟨areaIndex (1, 4, 6), false, ((mkRat (561371) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [94, 43, 54], ⟨areaIndex (3, 7, 9), false, ((mkRat (131863) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 18, 12, 16, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (125311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 17, 14, 16, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (120399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [40, 1, 29, 9, 83], ⟨areaIndex (0, 3, 6), true, ((mkRat (149029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 41, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (12801) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [42, 108, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (1673) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [43, 13, 54, 9, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (12487) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 23, 54, 12, 102], ⟨areaIndex (3, 7, 9), true, ((mkRat (155967) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [37, 12, 60, 6, 38, 10, 74], ⟨areaIndex (2, 7, 9), true, ((mkRat (103933) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [28, 19, 40, 5, 29, 13, 73], ⟨areaIndex (1, 4, 6), true, ((mkRat (143389) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [39, 19, 44, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (122087) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [45, 24, 112, 17, 46, 22, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (24803) 200000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [51, 24, 54, 20, 52, 22, 77], ⟨areaIndex (6, 7, 9), true, ((mkRat (95841) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 42, 22, 39, 17, 41, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (130897) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 41, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (162817) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [6, 50, 109, 16, 7, 45, 72], ⟨areaIndex (2, 5, 7), true, ((mkRat (34807) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 51, 28, 19, 2, 47, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (135943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [40, 72, 108], ⟨areaIndex (0, 4, 6), false, ((mkRat (23409) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [47, 108, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (335029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [115, 107, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (167743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [54, 76, 111], ⟨areaIndex (0, 7, 9), false, ((mkRat (131877) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [55, 111, 24], ⟨areaIndex (0, 4, 8), true, ((mkRat (6028) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 118], ⟨areaIndex (0, 7, 8), true, ((mkRat (316897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 116], ⟨areaIndex (0, 7, 9), true, ((mkRat (62003) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [40, 29, 114], ⟨areaIndex (1, 3, 4), true, ((mkRat (329389) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [36, 113, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (289933) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 112, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (341967) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 119, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (348817) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [44, 110, 57], ⟨areaIndex (3, 5, 8), true, ((mkRat (18317) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [54, 52, 117], ⟨areaIndex (4, 6, 7), true, ((mkRat (281841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 108, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (6147) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 32, 15, 3, 111, 31, 52], ⟨areaIndex (4, 5, 9), true, ((mkRat (104391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 124, 108, 11, 132], ⟨areaIndex (3, 6, 8), true, ((mkRat (11757) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 133, 17, 106, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (16557) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [75, 46, 18, 106, 2, 129, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (23759) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [75, 46, 18, 106, 127, 49, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (20787) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [75, 48, 21, 108, 2, 129, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (85193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [75, 48, 21, 108, 127, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (14679) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [122, 115, 15, 138, 6, 109, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (48673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [76, 54, 128, 111, 68, 70], ⟨areaIndex (0, 2, 9), false, ((mkRat (216469) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 128, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (274581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 1, 7, false⟩, [78, 140, 17, 16, 65, 33], ⟨areaIndex (1, 5, 7), false, ((mkRat (146199) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [78, 140, 17, 16, 74, 49], ⟨areaIndex (3, 5, 8), false, ((mkRat (44143) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [78, 140, 17, 16, 76, 53], ⟨areaIndex (4, 5, 7), false, ((mkRat (28201) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [125, 116, 18, 16, 123, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (72567) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [83, 40, 141, 29, 62, 63], ⟨areaIndex (0, 1, 6), false, ((mkRat (395219) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [83, 40, 141, 29, 2, 72], ⟨areaIndex (0, 4, 6), false, ((mkRat (732883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 8, false⟩, [83, 40, 141, 29, 85, 30], ⟨areaIndex (1, 6, 8), false, ((mkRat (161323) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [84, 47, 121, 29, 26, 143, 120], ⟨areaIndex (2, 5, 6), true, ((mkRat (12401) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [94, 54, 112, 43, 72, 73], ⟨areaIndex (0, 3, 9), false, ((mkRat (419289) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [94, 54, 112, 43, 95, 49], ⟨areaIndex (3, 8, 9), false, ((mkRat (51533) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 47, 135, 119, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (20621) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 57, 137, 135, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (599749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [97, 59, 55, 136, 130, 120, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (128291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [97, 59, 55, 136, 131, 45, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (156129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 136, 134, 56, 142], ⟨areaIndex (6, 7, 9), true, ((mkRat (124387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [157, 160, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (321229) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 6, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 6, 7) true .box), ((mkRat (89467536881) 125000000000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (123780080007) 200000000000))⟩⟩) ⟨areaIndex (4, 6, 7), areaIndex (1, 4, 7), areaIndex (1, 6, 7), (mkRat (20164) 15625)⟩, [134, 86], ⟨areaIndex (1, 6, 7), true, ((mkRat (144887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 140], ⟨areaIndex (0, 7, 8), true, ((mkRat (44037) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 141], ⟨areaIndex (1, 3, 4), true, ((mkRat (178193) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [47, 29, 162], ⟨areaIndex (1, 3, 7), true, ((mkRat (330887) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 158, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (314291) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [40, 135, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (313439) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [43, 159, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (342129) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [135, 47, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (4443) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [135, 48, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (4443) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [55, 136, 59], ⟨areaIndex (4, 5, 8), true, ((mkRat (290391) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 160], ⟨areaIndex (4, 6, 7), true, ((mkRat (310387) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 156], ⟨areaIndex (4, 6, 8), true, ((mkRat (57821) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [11, 2, 126, 1, 72], ⟨areaIndex (0, 1, 8), true, ((mkRat (204831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 149, 126, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (70237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [123, 18, 12, 16, 161], ⟨areaIndex (0, 3, 5), true, ((mkRat (74479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 168, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (3381) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 128, 54, 12, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (42507) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [25, 175, 143, 2, 26, 9, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (25537) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [179, 13, 169, 2, 165, 175, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (29021) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [167, 19, 135, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (26121) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [181, 163, 173, 16, 171, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (52461) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [169, 24, 178, 17, 170, 163, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (149323) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 139, 177, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (25749) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [164, 8, 9, 26, 2, 143, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (121819) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [132, 8, 126, 143, 11, 185, 72], ⟨areaIndex (2, 5, 8), true, ((mkRat (77961) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 7), [172, 8, 19, 185, 13, 153, 151], ⟨areaIndex (2, 5, 7), true, ((mkRat (148789) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [4, 132, 20, 164, 174, 40, 72], ⟨areaIndex (1, 6, 8), true, ((mkRat (43547) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 132, 163, 167, 17, 168, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (88123) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 168, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (168983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [180, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (66221) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [181, 175, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (364079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 15, 182], ⟨areaIndex (0, 6, 8), true, ((mkRat (145461) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 189], ⟨areaIndex (0, 7, 8), true, ((mkRat (181123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 183], ⟨areaIndex (0, 7, 9), true, ((mkRat (335323) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [40, 135, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (321957) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 178, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (89007) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 190, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (354983) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [135, 137, 182], ⟨areaIndex (3, 5, 8), true, ((mkRat (80211) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [150, 32, 15, 3, 111, 31, 52], ⟨areaIndex (4, 5, 9), true, ((mkRat (26391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 192, 108, 11, 198], ⟨areaIndex (3, 6, 8), true, ((mkRat (118497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 199, 17, 176, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (7101) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 170, 18, 176, 2, 164, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (12221) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [154, 170, 18, 176, 194, 49, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (92149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 108, 2, 164, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (18063) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 2, 3, true⟩, [154, 48, 21, 108, 67, 90], ⟨areaIndex (2, 3, 6), false, ((mkRat (46043) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 108, 194, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (122859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 181, 15, 202, 6, 177, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (2459) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 195, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (261927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [161, 183, 18, 16, 72, 197, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (79897) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [85, 201, 188, 29, 26, 208, 186], ⟨areaIndex (2, 5, 6), true, ((mkRat (50513) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [210, 181, 135, 40, 9, 176], ⟨areaIndex (0, 3, 6), true, ((mkRat (18841) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [210, 181, 135, 40, 197, 169], ⟨areaIndex (3, 6, 7), true, ((mkRat (24039) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 213, 135, 190, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (51999) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 182, 201, 135, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (299869) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [97, 59, 55, 200, 166, 187, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (66607) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 172, 56, 207], ⟨areaIndex (6, 7, 9), true, ((mkRat (129469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [215, 217, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (160613) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 6, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 6, 7) true .box), ((mkRat (89467536881) 125000000000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (123780080007) 200000000000))⟩⟩) ⟨areaIndex (4, 6, 7), areaIndex (1, 4, 7), areaIndex (1, 6, 7), (mkRat (20164) 15625)⟩, [172, 86], ⟨areaIndex (1, 6, 7), true, ((mkRat (79781) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [213, 212, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (84971) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 204], ⟨areaIndex (0, 7, 8), true, ((mkRat (185149) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 205], ⟨areaIndex (1, 3, 4), true, ((mkRat (36663) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [213, 29, 219], ⟨areaIndex (1, 3, 7), true, ((mkRat (174359) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 216, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (159607) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [135, 213, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (71877) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [55, 200, 59], ⟨areaIndex (4, 5, 8), true, ((mkRat (72891) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 217], ⟨areaIndex (4, 6, 7), true, ((mkRat (315469) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 214], ⟨areaIndex (4, 6, 8), true, ((mkRat (144999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [220, 18, 12, 16, 218], ⟨areaIndex (0, 3, 5), true, ((mkRat (74831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 197, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (2138) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 229, 135, 9, 210], ⟨areaIndex (0, 3, 6), true, ((mkRat (150831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [198, 231, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (59571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [197, 135, 40, 225, 210], ⟨areaIndex (3, 6, 7), true, ((mkRat (19323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 195, 54, 12, 209], ⟨areaIndex (3, 7, 9), true, ((mkRat (11421) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [184, 13, 225, 2, 223, 202, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (74533) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [196, 19, 135, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (131581) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [236, 221, 228, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (107973) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [225, 24, 234, 17, 170, 221, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (156237) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 203, 230, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (25867) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [222, 8, 9, 26, 2, 208, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (384) 3125))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [198, 8, 126, 208, 11, 240, 72], ⟨areaIndex (2, 5, 8), true, ((mkRat (78819) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 7), [227, 8, 19, 240, 13, 211, 151], ⟨areaIndex (2, 5, 7), true, ((mkRat (15129) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 197, 19, 222, 191, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (165693) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [4, 198, 193, 222, 174, 40, 72], ⟨areaIndex (1, 6, 8), true, ((mkRat (56691) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 198, 221, 196, 17, 197, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (37401) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 197, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (8517) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [235, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (167533) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [233, 231, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (170223) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [236, 202, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (366601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 245], ⟨areaIndex (0, 7, 8), true, ((mkRat (74601) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 238], ⟨areaIndex (0, 7, 9), true, ((mkRat (342237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 234, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (11523) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 246, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (17817) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [135, 233, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (287967) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [135, 232, 237], ⟨areaIndex (3, 5, 8), true, ((mkRat (325467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 231, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (24631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 249, 231, 11, 253], ⟨areaIndex (3, 6, 8), true, ((mkRat (119349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 255, 17, 229, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (28461) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 170, 18, 229, 2, 222, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (61673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [154, 170, 18, 229, 250, 49, 60], ⟨areaIndex (5, 7, 8), true, ((mkRat (93973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 231, 2, 222, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (92019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 231, 250, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (124053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 236, 15, 258, 6, 230, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (49281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 251, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (25847) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [218, 238, 18, 16, 248, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (9359) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [218, 238, 18, 16, 72, 252, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (637333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [85, 257, 244, 29, 26, 263, 241], ⟨areaIndex (2, 5, 6), true, ((mkRat (25329) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [266, 236, 256, 40, 9, 265], ⟨areaIndex (0, 3, 6), true, ((mkRat (30301) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [266, 236, 256, 40, 252, 254], ⟨areaIndex (3, 6, 7), true, ((mkRat (49511) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 269, 256, 246, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (52097) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 237, 257, 256, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (599531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [97, 59, 55, 200, 224, 242, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (134291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 227, 56, 262], ⟨areaIndex (6, 7, 9), true, ((mkRat (32601) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [271, 273, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (128469) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [269, 268, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (343527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [16, 17, 260], ⟨areaIndex (0, 7, 8), true, ((mkRat (186973) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 261], ⟨areaIndex (1, 3, 4), true, ((mkRat (185019) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [269, 29, 243], ⟨areaIndex (1, 3, 7), true, ((mkRat (71543) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 272, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (320291) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [40, 256, 236], ⟨areaIndex (3, 4, 5), true, ((mkRat (64621) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [256, 269, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (145273) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [256, 48, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (71131) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 273], ⟨areaIndex (4, 6, 7), true, ((mkRat (79101) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 270], ⟨areaIndex (4, 6, 8), true, ((mkRat (145097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 265, 126, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (71169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [275, 18, 12, 16, 274], ⟨areaIndex (0, 3, 5), true, ((mkRat (30043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 252, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (138287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 286, 256, 9, 266], ⟨areaIndex (0, 3, 6), true, ((mkRat (75787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [253, 288, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (1869) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [252, 256, 40, 281, 266], ⟨areaIndex (3, 6, 7), true, ((mkRat (49699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 251, 54, 12, 264], ⟨areaIndex (3, 7, 9), true, ((mkRat (23303) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [239, 13, 281, 2, 278, 285, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (75543) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [280, 19, 256, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (131859) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [293, 276, 284, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (21721) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [281, 24, 291, 17, 282, 276, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (158047) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 259, 287, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (3241) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [277, 8, 9, 26, 2, 263, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (6161) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 4 6 7), [283, 8, 19, 297, 13, 267, 151], ⟨areaIndex (2, 5, 7), true, ((mkRat (151727) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 252, 19, 277, 247, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (169961) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 253, 276, 280, 17, 252, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (189943) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 252, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (85791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [292, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (168543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [290, 288, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (85993) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [293, 285, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (367197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 300], ⟨areaIndex (0, 7, 8), true, ((mkRat (375943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 295], ⟨areaIndex (0, 7, 9), true, ((mkRat (344047) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 291, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (46553) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 301, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (178791) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [256, 290, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (145461) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [256, 289, 294], ⟨areaIndex (3, 5, 8), true, ((mkRat (65349) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 288, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (19719) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 304, 288, 11, 308], ⟨areaIndex (3, 6, 8), true, ((mkRat (59903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 310, 17, 286, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (142529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 282, 18, 286, 2, 277, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (30931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 288, 2, 277, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (46293) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 288, 305, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (62189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 293, 15, 313, 6, 287, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (49373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 306, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (51513) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [274, 295, 18, 16, 303, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (150279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [274, 295, 18, 16, 72, 307, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (636741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [320, 293, 311, 40, 9, 319], ⟨areaIndex (0, 3, 6), true, ((mkRat (75909) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [320, 293, 311, 40, 307, 309], ⟨areaIndex (3, 6, 7), true, ((mkRat (50079) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 322, 311, 301, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (52187) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 294, 312, 311, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (119889) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 2, 7, false⟩, [97, 59, 55, 200, 279, 298, 37], ⟨areaIndex (2, 7, 9), true, ((mkRat (134511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 283, 56, 316], ⟨areaIndex (6, 7, 9), true, ((mkRat (130593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [324, 326, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (642301) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [322, 321, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (21561) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 315], ⟨areaIndex (1, 3, 4), true, ((mkRat (92793) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [322, 29, 299], ⟨areaIndex (1, 3, 7), true, ((mkRat (363119) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 325, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (320511) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [40, 311, 293], ⟨areaIndex (3, 4, 5), true, ((mkRat (161727) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [311, 322, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (291753) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [311, 48, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (56919) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 326], ⟨areaIndex (4, 6, 7), true, ((mkRat (316593) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 323], ⟨areaIndex (4, 6, 8), true, ((mkRat (145187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 13, 7, 328, 72], ⟨areaIndex (0, 2, 7), true, ((mkRat (3801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 319, 126, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (71277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [328, 18, 12, 16, 327], ⟨areaIndex (0, 3, 5), true, ((mkRat (30087) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 307, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (138709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 339, 311, 9, 320], ⟨areaIndex (0, 3, 6), true, ((mkRat (151841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [308, 341, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (59951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [307, 311, 40, 333, 320], ⟨areaIndex (3, 6, 7), true, ((mkRat (100279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 306, 54, 12, 318], ⟨areaIndex (3, 7, 9), true, ((mkRat (37481) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [296, 13, 333, 2, 330, 338, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (6089) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [332, 19, 311, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (3299) 25000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [346, 305, 336, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (108939) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [333, 24, 344, 17, 334, 305, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (39721) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 314, 340, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (25947) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [329, 8, 9, 26, 2, 317, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (7709) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 307, 19, 329, 302, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (34259) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 308, 305, 332, 17, 307, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (191189) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 307, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (85971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [345, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (13529) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [343, 341, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (2157) 6250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [346, 338, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (183757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 352], ⟨areaIndex (0, 7, 8), true, ((mkRat (377189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 348], ⟨areaIndex (0, 7, 9), true, ((mkRat (86221) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 344, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (74681) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 353, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (178971) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [311, 343, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (145937) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [311, 342, 347], ⟨areaIndex (3, 5, 8), true, ((mkRat (81859) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 341, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (4931) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 356, 341, 11, 360], ⟨areaIndex (3, 6, 8), true, ((mkRat (119957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 362, 17, 339, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (71309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 334, 18, 339, 2, 329, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (123849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 341, 2, 329, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (185549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 341, 357, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (124517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 346, 15, 365, 6, 340, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (247) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 358, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (514293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [76, 54, 358, 111, 337, 331], ⟨areaIndex (2, 7, 9), true, ((mkRat (134653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [327, 348, 18, 16, 355, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (18807) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [327, 348, 18, 16, 72, 359, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (318287) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [373, 346, 363, 40, 9, 372], ⟨areaIndex (0, 3, 6), true, ((mkRat (37979) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [373, 346, 363, 40, 359, 361], ⟨areaIndex (3, 6, 7), true, ((mkRat (10049) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 375, 363, 353, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (52213) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 347, 364, 363, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (119883) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 335, 56, 368], ⟨areaIndex (6, 7, 9), true, ((mkRat (130643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [377, 378, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (128457) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [350, 8, 365], ⟨areaIndex (0, 2, 4), true, ((mkRat (179481) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [375, 374, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172703) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 367], ⟨areaIndex (1, 3, 4), true, ((mkRat (371549) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [375, 29, 351], ⟨areaIndex (1, 3, 7), true, ((mkRat (72957) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 371, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (320653) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [40, 363, 346], ⟨areaIndex (3, 4, 5), true, ((mkRat (16179) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [363, 375, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (29211) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [363, 48, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (14231) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 378], ⟨areaIndex (4, 6, 7), true, ((mkRat (316643) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 376], ⟨areaIndex (4, 6, 8), true, ((mkRat (145213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 13, 380, 381, 72], ⟨areaIndex (0, 2, 7), true, ((mkRat (190219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 372, 126, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (71313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [381, 18, 12, 16, 379], ⟨areaIndex (0, 3, 5), true, ((mkRat (150501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 359, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (69411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 392, 363, 9, 373], ⟨areaIndex (0, 3, 6), true, ((mkRat (151923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [360, 394, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (119987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [359, 363, 40, 386, 373], ⟨areaIndex (3, 6, 7), true, ((mkRat (25131) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [384, 358, 54, 390, 76], ⟨areaIndex (2, 7, 9), true, ((mkRat (134721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 358, 54, 12, 370], ⟨areaIndex (3, 7, 9), true, ((mkRat (93931) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [349, 13, 386, 2, 383, 391, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (76289) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [385, 19, 363, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (32999) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [400, 357, 389, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (109131) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [386, 24, 398, 17, 387, 357, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (31869) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 366, 393, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (10381) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [382, 8, 9, 26, 2, 369, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (24677) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 359, 19, 382, 354, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (85857) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 360, 357, 385, 17, 359, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (191769) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 359, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (86019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [399, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (169289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [396, 394, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [400, 391, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (183811) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 406], ⟨areaIndex (0, 7, 8), true, ((mkRat (377769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 402], ⟨areaIndex (0, 7, 9), true, ((mkRat (69069) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [36, 397, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (320721) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 398, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (186931) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 407, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (179019) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [363, 396, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (18259) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [363, 395, 401], ⟨areaIndex (3, 5, 8), true, ((mkRat (163869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 394, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (24657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 410, 394, 11, 415], ⟨areaIndex (3, 6, 8), true, ((mkRat (60001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 417, 17, 392, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (35661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 387, 18, 392, 2, 382, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (123891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 394, 2, 382, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (92837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 394, 411, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (124581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 400, 15, 420, 6, 393, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (49407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 412, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (64229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [76, 54, 412, 111, 390, 413], ⟨areaIndex (2, 7, 9), true, ((mkRat (134901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [379, 402, 18, 16, 409, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (150507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [379, 402, 18, 16, 72, 414, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (636499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [428, 400, 418, 40, 9, 427], ⟨areaIndex (0, 3, 6), true, ((mkRat (9497) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [428, 400, 418, 40, 414, 416], ⟨areaIndex (3, 6, 7), true, ((mkRat (100617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 430, 418, 407, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (2611) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 401, 419, 418, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (119881) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 388, 56, 423], ⟨areaIndex (6, 7, 9), true, ((mkRat (130661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [432, 433, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (16057) 25000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [404, 8, 420], ⟨areaIndex (0, 2, 4), true, ((mkRat (359029) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [430, 429, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345569) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 422], ⟨areaIndex (1, 3, 4), true, ((mkRat (185837) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [430, 29, 405], ⟨areaIndex (1, 3, 7), true, ((mkRat (365331) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 426, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (320901) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [40, 418, 400], ⟨areaIndex (3, 4, 5), true, ((mkRat (40453) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [418, 430, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (58449) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [418, 48, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (71157) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 433], ⟨areaIndex (4, 6, 7), true, ((mkRat (316661) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 431], ⟨areaIndex (4, 6, 8), true, ((mkRat (7261) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 13, 435, 436, 72], ⟨areaIndex (0, 2, 7), true, ((mkRat (190301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 427, 126, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (142647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [436, 18, 12, 16, 434], ⟨areaIndex (0, 3, 5), true, ((mkRat (75263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 414, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (69437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 447, 418, 9, 428], ⟨areaIndex (0, 3, 6), true, ((mkRat (30391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [415, 449, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (120013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [414, 418, 40, 441, 428], ⟨areaIndex (3, 6, 7), true, ((mkRat (100631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [439, 412, 54, 445, 76], ⟨areaIndex (2, 7, 9), true, ((mkRat (67487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 412, 54, 12, 425], ⟨areaIndex (3, 7, 9), true, ((mkRat (94057) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [403, 13, 441, 2, 438, 446, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (38173) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [440, 19, 418, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (16501) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [455, 411, 444, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (54609) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [441, 24, 453, 17, 442, 411, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (159559) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 421, 448, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (103819) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [437, 8, 9, 26, 2, 424, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (61699) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 414, 19, 437, 408, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (171887) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 415, 411, 440, 17, 414, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (192027) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 414, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (86041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [454, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (84673) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [451, 449, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172793) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [455, 446, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (73531) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 461], ⟨areaIndex (0, 7, 8), true, ((mkRat (378027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 457], ⟨areaIndex (0, 7, 9), true, ((mkRat (345559) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [36, 452, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (160487) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 453, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (187057) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 462, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (179041) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [418, 451, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (292259) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [418, 450, 456], ⟨areaIndex (3, 5, 8), true, ((mkRat (327859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 449, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (98631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 465, 449, 11, 470], ⟨areaIndex (3, 6, 8), true, ((mkRat (6001) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 472, 17, 447, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (71327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 442, 18, 447, 2, 437, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (24781) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 449, 2, 437, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (46429) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 449, 466, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (12461) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 455, 15, 475, 6, 448, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (98821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 467, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (256809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [76, 54, 467, 111, 445, 468], ⟨areaIndex (2, 7, 9), true, ((mkRat (135073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [434, 457, 18, 16, 464, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (2352) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [434, 457, 18, 16, 72, 469, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (31823) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [483, 455, 473, 40, 9, 482], ⟨areaIndex (0, 3, 6), true, ((mkRat (151969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [483, 455, 473, 40, 469, 471], ⟨areaIndex (3, 6, 7), true, ((mkRat (2517) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 485, 473, 462, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (52223) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 456, 474, 473, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (599401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 443, 56, 478], ⟨areaIndex (6, 7, 9), true, ((mkRat (32667) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [487, 488, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (321139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [459, 8, 475], ⟨areaIndex (0, 2, 4), true, ((mkRat (89763) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [485, 484, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345649) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 477], ⟨areaIndex (1, 3, 4), true, ((mkRat (92929) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [485, 29, 460], ⟨areaIndex (1, 3, 7), true, ((mkRat (365567) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 481, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (321073) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [40, 473, 455], ⟨areaIndex (3, 4, 5), true, ((mkRat (323639) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [473, 485, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (292311) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [473, 48, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (284631) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 488], ⟨areaIndex (4, 6, 7), true, ((mkRat (79167) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 486], ⟨areaIndex (4, 6, 8), true, ((mkRat (145223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 13, 490, 491, 72], ⟨areaIndex (0, 2, 7), true, ((mkRat (95169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 482, 126, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (28531) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [491, 18, 12, 16, 489], ⟨areaIndex (0, 3, 5), true, ((mkRat (75269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 469, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (138903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 502, 473, 9, 483], ⟨areaIndex (0, 3, 6), true, ((mkRat (15197) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [470, 504, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (4801) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [469, 473, 40, 496, 483], ⟨areaIndex (3, 6, 7), true, ((mkRat (6293) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [494, 467, 54, 500, 76], ⟨areaIndex (2, 7, 9), true, ((mkRat (16889) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 467, 54, 12, 480], ⟨areaIndex (3, 7, 9), true, ((mkRat (188231) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [458, 13, 496, 2, 493, 501, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (76371) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [495, 19, 473, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (33003) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [510, 466, 499, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (21851) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [496, 24, 508, 17, 497, 466, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (31931) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 476, 503, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (103823) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [492, 8, 9, 26, 2, 479, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (123403) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 469, 19, 492, 463, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (171973) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 470, 466, 495, 17, 469, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (38429) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 469, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (172107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [509, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (169371) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [514, 8, 501], ⟨areaIndex (0, 2, 4), true, ((mkRat (179529) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [506, 504, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [510, 501, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (367667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 516], ⟨areaIndex (0, 7, 8), true, ((mkRat (75629) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 512], ⟨areaIndex (0, 7, 9), true, ((mkRat (69131) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [36, 507, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (40139) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 508, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (374231) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 517, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (358107) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [473, 506, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (292319) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [473, 505, 511], ⟨areaIndex (3, 5, 8), true, ((mkRat (327911) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [519], ⟨areaIndex (0, 1, 3), true, ((mkRat (179529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 504, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (98633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 521, 504, 11, 526], ⟨areaIndex (3, 6, 8), true, ((mkRat (120029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 528, 17, 502, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (142659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 497, 18, 502, 2, 492, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (12391) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 504, 2, 492, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (18573) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 504, 522, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (124623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 510, 15, 532, 6, 503, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (12353) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 523, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (256761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [76, 54, 523, 111, 500, 524], ⟨areaIndex (2, 7, 9), true, ((mkRat (135159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [489, 512, 18, 16, 520, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (150539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [489, 512, 18, 16, 72, 525, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (318221) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [540, 510, 530, 40, 9, 539], ⟨areaIndex (0, 3, 6), true, ((mkRat (151977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [540, 510, 530, 40, 525, 527], ⟨areaIndex (3, 6, 7), true, ((mkRat (100711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 542, 530, 517, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (2089) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 511, 531, 530, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (599399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 498, 56, 535], ⟨areaIndex (6, 7, 9), true, ((mkRat (130671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [544, 545, 54, 52, 76, 19], ⟨areaIndex (0, 7, 9), false, ((mkRat (642277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 6, 7, true⟩, [544, 545, 54, 52, 544], ⟨areaIndex (6, 7, 9), false, ((mkRat (413399) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [514, 8, 532], ⟨areaIndex (0, 2, 4), true, ((mkRat (179531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [542, 541, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (43211) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [546, 16, 18], ⟨areaIndex (5, 7, 9), false, ((mkRat (456277) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 534], ⟨areaIndex (1, 3, 4), true, ((mkRat (37173) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [542, 29, 515], ⟨areaIndex (1, 3, 7), true, ((mkRat (91421) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 538, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (321159) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [40, 530, 510], ⟨areaIndex (3, 4, 5), true, ((mkRat (64729) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [530, 542, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (36543) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [530, 48, 58], ⟨areaIndex (3, 5, 9), true, ((mkRat (284633) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 545], ⟨areaIndex (4, 6, 7), true, ((mkRat (316671) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 543], ⟨areaIndex (4, 6, 8), true, ((mkRat (5809) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [11, 2, 126, 529, 72], ⟨areaIndex (0, 1, 8), true, ((mkRat (204883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 13, 548, 549, 72], ⟨areaIndex (0, 2, 7), true, ((mkRat (47589) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 539, 126, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (7133) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [549, 18, 12, 16, 546], ⟨areaIndex (0, 3, 5), true, ((mkRat (9409) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 525, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (34729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [40, 562, 530, 9, 540], ⟨areaIndex (0, 3, 6), true, ((mkRat (75989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [526, 564, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (3751) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [525, 530, 40, 555, 540], ⟨areaIndex (3, 6, 7), true, ((mkRat (20143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [553, 523, 54, 560, 76], ⟨areaIndex (2, 7, 9), true, ((mkRat (135177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 523, 54, 12, 537], ⟨areaIndex (3, 7, 9), true, ((mkRat (188283) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [513, 13, 555, 2, 552, 561, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (76383) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [554, 19, 530, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (66007) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [570, 522, 558, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (109273) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [555, 24, 568, 17, 556, 522, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (1597) 10000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 533, 563, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (4153) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [551, 8, 9, 26, 2, 536, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (30851) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 525, 19, 551, 518, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (43003) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 526, 522, 554, 17, 525, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (192199) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 525, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (86059) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [569, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (169383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [574, 8, 561], ⟨areaIndex (0, 2, 4), true, ((mkRat (44883) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [556, 154, 18], ⟨areaIndex (0, 3, 5), false, ((mkRat (92189) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [570, 561, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (183837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 15, 571], ⟨areaIndex (0, 6, 8), true, ((mkRat (295273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 576], ⟨areaIndex (0, 7, 8), true, ((mkRat (378199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 572], ⟨areaIndex (0, 7, 9), true, ((mkRat (3457) 10000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [36, 567, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (321177) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [40, 530, 570], ⟨areaIndex (3, 4, 5), true, ((mkRat (323647) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 568, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (374283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 577, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (179059) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [530, 566, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (73087) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [530, 565, 571], ⟨areaIndex (3, 5, 8), true, ((mkRat (163969) 500000))⟩⟩,
    ⟨.relation (.contact 0), [579], ⟨areaIndex (0, 1, 3), true, ((mkRat (44883) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [72, 40, 581, 564, 11, 588], ⟨areaIndex (3, 6, 8), true, ((mkRat (60017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [74, 590, 17, 562, 9, 126], ⟨areaIndex (0, 4, 5), true, ((mkRat (71331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 2, true⟩, [154, 556, 18, 562, 67, 144], ⟨areaIndex (0, 2, 5), false, ((mkRat (64987) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 556, 18, 562, 2, 551, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (123911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 564, 2, 551, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (37147) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 564, 583, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (124629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 570, 15, 593, 6, 563, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (49413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 584, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (513477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [76, 54, 584, 111, 560, 585], ⟨areaIndex (2, 7, 9), true, ((mkRat (135199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [546, 572, 18, 16, 72, 587, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (318217) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [83, 40, 596, 29, 0, 6, 579], ⟨areaIndex (0, 2, 6), true, ((mkRat (149253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 8, false⟩, [83, 40, 596, 29, 559, 74, 126], ⟨areaIndex (0, 6, 8), false, ((mkRat (321483) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [601, 570, 530, 40, 9, 562], ⟨areaIndex (0, 3, 6), true, ((mkRat (7599) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, false⟩, [601, 570, 530, 40, 73, 13, 16], ⟨areaIndex (0, 6, 7), false, ((mkRat (446377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [601, 570, 530, 40, 587, 589], ⟨areaIndex (3, 6, 7), true, ((mkRat (4029) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 606, 530, 577, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (104451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 1, 3, true⟩, [148, 572, 54, 200, 83, 573, 84], ⟨areaIndex (1, 3, 9), false, ((mkRat (330479) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [148, 572, 54, 200, 601, 96], ⟨areaIndex (3, 5, 9), false, ((mkRat (556379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 557, 56, 597], ⟨areaIndex (6, 7, 9), true, ((mkRat (130673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 6, true⟩, [544, 610, 54, 52, 151, 605], ⟨areaIndex (0, 6, 9), false, ((mkRat (1796) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [544, 610, 54, 52, 77, 582, 583], ⟨areaIndex (0, 8, 9), false, ((mkRat (455663) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [574, 8, 593], ⟨areaIndex (0, 2, 4), true, ((mkRat (179533) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [606, 604, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (69141) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [40, 29, 596], ⟨areaIndex (1, 3, 4), true, ((mkRat (74347) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [606, 29, 575], ⟨areaIndex (1, 3, 7), true, ((mkRat (365737) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [608, 48, 29], ⟨areaIndex (1, 6, 9), false, ((mkRat (237479) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [36, 600, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (321199) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [530, 606, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (146179) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [530, 592, 571], ⟨areaIndex (3, 5, 8), true, ((mkRat (16397) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [54, 52, 610], ⟨areaIndex (4, 6, 7), true, ((mkRat (316673) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [55, 52, 607], ⟨areaIndex (4, 6, 8), true, ((mkRat (290451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [11, 2, 126, 591, 72], ⟨areaIndex (0, 1, 8), true, ((mkRat (102443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 13, 613, 614, 72], ⟨areaIndex (0, 2, 7), true, ((mkRat (190363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [614, 18, 12, 16, 546], ⟨areaIndex (0, 3, 5), true, ((mkRat (75273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [35, 9, 587, 6, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (69461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [588, 604, 40, 11, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (24007) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [587, 530, 40, 619, 601], ⟨areaIndex (3, 6, 7), true, ((mkRat (50363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [587, 30, 53, 615, 95], ⟨areaIndex (1, 4, 7), true, ((mkRat (24311) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [618, 584, 54, 624, 76], ⟨areaIndex (2, 7, 9), true, ((mkRat (16901) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [43, 584, 54, 12, 599], ⟨areaIndex (3, 7, 9), true, ((mkRat (47077) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [573, 13, 619, 2, 616, 593, 72], ⟨areaIndex (1, 5, 7), true, ((mkRat (152777) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [586, 19, 530, 13, 40, 16, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (26403) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 6 8), [633, 583, 622, 16, 226, 19, 76], ⟨areaIndex (5, 6, 8), true, ((mkRat (109281) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 7 9), [619, 24, 631, 17, 556, 583, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (3993) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 595, 626, 3, 9, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (51913) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [615, 8, 9, 26, 2, 598, 62], ⟨areaIndex (2, 4, 5), true, ((mkRat (24681) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [588, 8, 126, 598, 11, 637, 72], ⟨areaIndex (2, 5, 8), true, ((mkRat (79241) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [43, 8, 111, 598, 12, 637, 72], ⟨areaIndex (2, 5, 9), true, ((mkRat (57529) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [4, 587, 19, 615, 578, 40, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (172029) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [4, 588, 582, 615, 623, 40, 72], ⟨areaIndex (1, 6, 8), true, ((mkRat (115391) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [16, 588, 583, 586, 17, 587, 72], ⟨areaIndex (5, 7, 8), true, ((mkRat (192223) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [11, 54, 24, 587, 12, 53, 76], ⟨areaIndex (3, 8, 9), true, ((mkRat (172123) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [591, 226, 615, 17, 2, 620, 72], ⟨areaIndex (1, 5, 8), true, ((mkRat (171281) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [591, 52, 615, 21, 2, 48, 72], ⟨areaIndex (1, 6, 9), true, ((mkRat (73531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [632, 3, 16], ⟨areaIndex (0, 1, 7), true, ((mkRat (338777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [637, 8, 593], ⟨areaIndex (0, 2, 4), true, ((mkRat (359067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [638, 8, 17], ⟨areaIndex (0, 2, 8), true, ((mkRat (172241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [639, 8, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (150529) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [628, 604, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [633, 593, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (367677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 15, 634], ⟨areaIndex (0, 6, 8), true, ((mkRat (295281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [16, 17, 642], ⟨areaIndex (0, 7, 8), true, ((mkRat (378223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [16, 18, 635], ⟨areaIndex (0, 7, 9), true, ((mkRat (8643) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [628, 29, 640], ⟨areaIndex (1, 3, 7), true, ((mkRat (73151) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [48, 29, 645], ⟨areaIndex (1, 3, 9), true, ((mkRat (166531) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [36, 630, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (40151) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [40, 530, 633], ⟨areaIndex (3, 4, 5), true, ((mkRat (5057) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 631, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (93577) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 643, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (358123) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [530, 628, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (292359) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [530, 627, 634], ⟨areaIndex (3, 5, 8), true, ((mkRat (327949) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [54, 200, 635], ⟨areaIndex (4, 5, 7), true, ((mkRat (89571) 250000))⟩⟩,
    ⟨.relation (.contact 0), [647], ⟨areaIndex (0, 1, 3), true, ((mkRat (359067) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad false), [615], ⟨areaIndex (1, 2, 3), false, ((mkRat (125653) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [61, 26, 8, 3, 604, 29, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (49317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [154, 556, 18, 625, 650, 546], ⟨areaIndex (0, 5, 7), false, ((mkRat (19669) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [154, 556, 18, 625, 2, 615, 31], ⟨areaIndex (1, 4, 5), true, ((mkRat (15489) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 3, true⟩, [154, 48, 21, 604, 664, 608], ⟨areaIndex (1, 3, 6), false, ((mkRat (327931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [154, 48, 21, 604, 2, 615, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (23217) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 5, false⟩, [154, 48, 21, 604, 625, 609], ⟨areaIndex (3, 5, 6), false, ((mkRat (292869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [154, 48, 21, 604, 653, 49, 60], ⟨areaIndex (6, 7, 8), true, ((mkRat (124631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [151, 633, 15, 593, 6, 626, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (98827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, false⟩, [76, 663, 16, 593, 63, 65], ⟨areaIndex (0, 1, 5), false, ((mkRat (557751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 4, false⟩, [76, 663, 16, 593, 76], ⟨areaIndex (0, 4, 5), false, ((mkRat (500893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 8, false⟩, [76, 663, 16, 593, 126, 78], ⟨areaIndex (0, 5, 8), false, ((mkRat (178843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [76, 54, 654, 111, 63, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (337971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [76, 54, 654, 111, 76], ⟨areaIndex (0, 4, 9), false, ((mkRat (513457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 2, true⟩, [76, 54, 654, 111, 0, 80, 82], ⟨areaIndex (1, 2, 9), false, ((mkRat (383273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [76, 54, 654, 111, 6, 626, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (109673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [76, 54, 654, 111, 647, 91], ⟨areaIndex (2, 4, 9), false, ((mkRat (218251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [76, 54, 654, 111, 624, 657], ⟨areaIndex (2, 7, 9), true, ((mkRat (67609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [76, 54, 654, 111, 9, 94], ⟨areaIndex (3, 4, 9), false, ((mkRat (37851) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 9), 5, 1, 3, false⟩, [611, 58, 18, 15, 62, 29, 656], ⟨areaIndex (1, 3, 5), false, ((mkRat (37401) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 9), 5, 1, 9, false⟩, [611, 58, 18, 15, 677, 617], ⟨areaIndex (1, 5, 9), false, ((mkRat (13351) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 9), 5, 6, 7, true⟩, [611, 58, 18, 15, 605, 547], ⟨areaIndex (5, 6, 7), false, ((mkRat (368809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 2, 4, true⟩, [546, 635, 18, 16, 68, 657, 36], ⟨areaIndex (2, 4, 5), false, ((mkRat (640973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [546, 635, 18, 16, 72, 659, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (63643) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 9, false⟩, [546, 635, 18, 16, 678, 54], ⟨areaIndex (4, 5, 9), false, ((mkRat (351297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 8, 9, true⟩, [546, 635, 18, 16, 612, 101], ⟨areaIndex (5, 8, 9), false, ((mkRat (92217) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [85, 627, 641, 29, 26, 673, 638], ⟨areaIndex (2, 5, 6), true, ((mkRat (101501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 7, false⟩, [688, 633, 666, 40, 73, 13, 16], ⟨areaIndex (0, 6, 7), false, ((mkRat (111593) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [688, 633, 666, 40, 659, 661], ⟨areaIndex (3, 6, 7), true, ((mkRat (25183) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [688, 633, 666, 40, 688], ⟨areaIndex (4, 5, 6), false, ((mkRat (111199) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [688, 633, 666, 40, 95, 97], ⟨areaIndex (4, 6, 8), false, ((mkRat (592263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [95, 55, 643, 43, 636, 668, 644], ⟨areaIndex (1, 5, 9), true, ((mkRat (14683) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 4, true⟩, [96, 56, 693, 666, 688, 659], ⟨areaIndex (3, 4, 6), false, ((mkRat (389147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 9, true⟩, [96, 56, 693, 666, 609, 631], ⟨areaIndex (3, 6, 9), false, ((mkRat (180763) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 9, false⟩, [96, 56, 693, 666, 683, 689, 54], ⟨areaIndex (4, 6, 9), false, ((mkRat (276073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 8, 9, false⟩, [96, 56, 693, 666, 643, 59, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (26113) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [147, 634, 627, 666, 94, 148, 53], ⟨areaIndex (4, 6, 7), false, ((mkRat (299699) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 0, 5, false⟩, [609, 58, 48, 666, 580, 18], ⟨areaIndex (0, 5, 6), false, ((mkRat (57139) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 1, 2, true⟩, [609, 58, 48, 666, 665, 26, 679], ⟨areaIndex (1, 2, 6), false, ((mkRat (599757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 5, 8, false⟩, [609, 58, 48, 666, 147, 59], ⟨areaIndex (5, 6, 8), false, ((mkRat (223267) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 3, 5, false⟩, [148, 635, 54, 200, 688, 96], ⟨areaIndex (3, 5, 9), false, ((mkRat (278189) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [97, 59, 55, 200, 621, 56, 672], ⟨areaIndex (6, 7, 9), true, ((mkRat (65337) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [701, 706, 54, 52, 2, 4, 646], ⟨areaIndex (0, 1, 9), true, ((mkRat (19999) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 5, true⟩, [701, 706, 54, 52, 675, 15, 16], ⟨areaIndex (0, 5, 9), false, ((mkRat (158301) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 6, true⟩, [701, 706, 54, 52, 151, 692], ⟨areaIndex (0, 6, 9), false, ((mkRat (574719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [701, 706, 54, 52, 77, 652, 653], ⟨areaIndex (0, 8, 9), false, ((mkRat (455657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 5, 6, true⟩, [701, 706, 54, 52, 694, 686], ⟨areaIndex (5, 6, 9), false, ((mkRat (181997) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 6, 8, true⟩, [701, 706, 54, 52, 695, 672], ⟨areaIndex (6, 8, 9), false, ((mkRat (19457) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 1, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 2, 4) true .box), ((mkRat (194171973867) 250000000000))⟩, ⟨.seed (.cost (2, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (194171973867) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 4), areaIndex (2, 3, 4), areaIndex (1, 2, 4), (mkRat (20164) 15625)⟩, [615, 87], ⟨areaIndex (1, 2, 4), true, ((mkRat (3129) 20000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 1, 0, 2, 3), true, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 7) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 2, 7) true .box), ((mkRat (949091892519) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (194171973867) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (2, 3, 7), areaIndex (1, 2, 7), (mkRat (1156) 625)⟩, [655, 89], ⟨areaIndex (1, 2, 7), true, ((mkRat (130543) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(9, 1, 0, 2, 3), true, ((mkRat (42) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 1, 9) false), ((mkRat (56527860039) 500000000000))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 2, 9) true .box), ((mkRat (388670380347) 500000000000))⟩, ⟨.seed (.cost (2, 3, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (194171973867) 250000000000))⟩⟩) ⟨areaIndex (1, 3, 9), areaIndex (2, 3, 9), areaIndex (1, 2, 9), (mkRat (21316) 15625)⟩, [656, 90], ⟨areaIndex (1, 2, 9), true, ((mkRat (190719) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 false true,
    .rectangle 2 10 true true,
    .rectangle 3 11 false false,
    .rectangle 0 3 false true,
    .rectangle 0 8 true false,
    .physical ⟨.width, [(1, [1]), (-1, [3])]⟩ (some (11, false)),
    .physical ⟨.order, [(1, [0]), (-1, [1])]⟩ (none),
    .rectangle 29 93 true false,
    .rectangle 31 73 true true,
    .rectangle 33 71 true true,
    .rectangle 361 53 true true,
    .rectangle 363 51 true false,
    .rectangle 393 48 true false,
    .rectangle 248 383 false true,
    .rectangle 253 360 true true,
    .rectangle 250 363 true true,
    .rectangle 359 383 false true,
    .rectangle 363 370 true true,
    .rectangle 360 373 true true,
    .rectangle 138 48 true false,
    .rectangle 248 28 true true,
    .rectangle 148 38 true true,
    .rectangle 148 61 true false,
    .rectangle 361 28 true true,
    .rectangle 161 48 false false,
    .rectangle 483 48 true true,
    .rectangle 363 60 true false,
    .rectangle 360 63 true false,
    .rectangle 359 483 true true,
    .rectangle 363 470 true false,
    .rectangle 360 473 true false,
    .rectangle 29 593 true false,
    .rectangle 171 73 true true,
    .rectangle 173 71 true true,
    .rectangle 73 582 true false,
    .rectangle 72 583 true true,
    .rectangle 52 603 true true,
    .rectangle 403 72 false true,
    .rectangle 372 103 false true,
    .rectangle 393 503 false true,
    .rectangle 363 803 true true,
    .rectangle 403 493 true true,
    .rectangle 259 27 true false,
    .rectangle 249 28 true true,
    .rectangle 249 32 true true,
    .rectangle 593 26 false true,
    .rectangle 360 32 true true,
    .rectangle 362 30 true true,
    .rectangle 483 27 true true,
    .rectangle 383 28 true true,
    .rectangle 148 39 true true,
    .rectangle 160 37 true true,
    .rectangle 150 38 true true,
    .rectangle 149 42 true false,
    .rectangle 359 40 false true,
    .rectangle 360 39 true true,
    .rectangle 361 43 true true,
    .rectangle 139 48 true true,
    .rectangle 139 52 true true,
    .rectangle 160 52 true false,
    .rectangle 182 48 true false,
    .rectangle 183 48 true false,
    .rectangle 293 48 true false,
    .rectangle 263 51 true false,
    .rectangle 581 48 true false,
    .rectangle 582 48 true false,
    .rectangle 592 48 true false,
    .rectangle 492 53 true true,
    .rectangle 493 52 true true,
    .rectangle 140 48 true false,
    .rectangle 150 62 true true,
    .rectangle 270 48 false false,
    .rectangle 253 61 false false,
    .rectangle 403 61 true false,
    .rectangle 703 61 true false,
    .rectangle 137 72 true true,
    .rectangle 361 70 true true,
    .rectangle 360 72 false true,
    .rectangle 362 70 true true,
    .rectangle 361 72 true true,
    .rectangle 362 71 true true,
    .rectangle 248 30 true true,
    .rectangle 148 82 true true,
    .rectangle 148 83 true true,
    .rectangle 248 70 false true,
    .rectangle 359 81 true true,
    .rectangle 359 82 true true,
    .rectangle 492 83 true true,
    .rectangle 493 82 true true,
    .rectangle 139 93 true true,
    .rectangle 143 71 true true,
    .rectangle 359 92 true true,
    .rectangle 361 103 true true,
    .rectangle 481 103 true true,
    .rectangle 141 73 true true,
    .relation (.contact 0),
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (-1, [.coordinate 2, .coordinate 10]), (-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 10]), (1, [.coordinate 11]), (-1, [.area (3, 4, 8) false])],
    .identity [(1, [.coordinate 2, .coordinate 8]), (-1, [.coordinate 2, .coordinate 10]), (-1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9]), (1, [.coordinate 9, .coordinate 10]), (1, [.coordinate 11]), (1, [.area (3, 7, 8) true])],
    .identity [(-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 8]), (-1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9, .coordinate 10]), (-1, [.coordinate 10]), (1, [.area (4, 7, 8) true])],
    .identity [(1, []), (-1, [.coordinate 0]), (1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 2, .coordinate 3]), (-1, [.area (1, 3, 4) true])],
    .identity [(-1, [.coordinate 0]), (1, [.coordinate 0, .coordinate 8]), (-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 9]), (-1, [.area (1, 3, 7) true])],
    .identity [(-1, [.coordinate 0]), (1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 11]), (-1, [.area (1, 3, 8) true])],
    .identity [(-1, [.coordinate 0, .coordinate 3]), (1, [.coordinate 0, .coordinate 8]), (1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 8]), (1, [.area (1, 4, 7) false])],
    .identity [(1, [.coordinate 0, .coordinate 8]), (-1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9, .coordinate 10]), (1, [.area (1, 7, 8) true])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(1, [.coordinate 1, .coordinate 11]), (-1, [.area (0, 2, 8) true])],
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (1, [.area (0, 3, 4) true])],
    .identity [(1, [.coordinate 2, .coordinate 8]), (-1, [.coordinate 9]), (1, [.area (0, 3, 7) true])],
    .identity [(-1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 11]), (-1, [.area (0, 3, 8) true])],
    .identity [(-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 8]), (-1, [.area (0, 4, 7) false])],
    .identity [(1, [.coordinate 0, .coordinate 8]), (-1, [.area (0, 1, 7) false])],
    .identity [(-1, [.coordinate 0, .coordinate 10]), (1, [.area (0, 1, 8) false])],
    .identity [(1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.area (0, 7, 8) true])],
    .identity [(-1, [.area (0, 3, 8) true]), (1, [.area (3, 6, 8) false]), (1, [.area (0, 3, 6) true]), (1, [.area (0, 6, 8) true])],
    .identity [(-1, [.area (3, 5, 8) false]), (1, [.area (3, 5, 6) false]), (1, [.area (3, 6, 8) false]), (1, [.area (5, 6, 8) true])],
    .identity [(-1, [.area (3, 4, 7) false, .area (0, 3, 9) true]), (1, [.area (3, 4, 9) false, .area (0, 3, 7) true]), (1, [.area (3, 7, 9) true, .area (0, 3, 4) true])],
    .identity [(1, [.area (2, 3, 4) true, .area (3, 6, 9) false]), (-1, [.area (2, 3, 9) true, .area (3, 4, 6) true]), (-1, [.area (2, 3, 6) true, .area (3, 4, 9) false])],
    .identity [(1, [.area (1, 2, 4) true, .area (0, 3, 4) true]), (-1, [.area (2, 3, 4) true, .area (0, 1, 4) false]), (-1, [.area (1, 3, 4) true, .area (0, 2, 4) true])],
    .identity [(1, [.area (1, 3, 4) true, .area (0, 4, 7) false]), (-1, [.area (3, 4, 7) false, .area (0, 1, 4) false]), (-1, [.area (1, 4, 7) false, .area (0, 3, 4) true])],
    .identity [(-1, [.area (4, 6, 9) true, .area (0, 3, 4) true]), (1, [.area (3, 4, 9) false, .area (0, 4, 6) false]), (1, [.area (3, 4, 6) true, .area (0, 4, 9) false])],
    .identity [(-1, [.area (3, 4, 5) true, .area (4, 6, 9) true]), (1, [.area (3, 4, 9) false, .area (4, 5, 6) true]), (1, [.area (3, 4, 6) true, .area (4, 5, 9) true])],
    .identity [(1, [.area (0, 1, 5) false, .area (5, 7, 9) true]), (-1, [.area (1, 5, 7) true, .area (0, 5, 9) true]), (-1, [.area (1, 5, 9) true, .area (0, 5, 7) false])],
    .identity [(-1, [.area (0, 3, 8) true, .area (5, 8, 9) true]), (1, [.area (3, 8, 9) true, .area (0, 5, 8) true]), (1, [.area (3, 5, 8) false, .area (0, 8, 9) true])],
    .identity [(-1, [.area (1, 2, 3) true, .area (0, 5, 8) true]), (-1, [.area (2, 3, 5) true, .area (0, 1, 8) false]), (1, [.area (1, 3, 5) false, .area (0, 2, 8) true]), (-1, [.area (1, 2, 5) false, .area (0, 3, 8) true])],
    .identity [(-1, [.area (1, 3, 4) true, .area (0, 6, 8) true]), (-1, [.area (3, 4, 6) true, .area (0, 1, 8) false]), (1, [.area (1, 4, 6) false, .area (0, 3, 8) true]), (-1, [.area (1, 3, 6) true, .area (0, 4, 8) false])],
    .identity [(-1, [.area (0, 5, 7) false, .area (1, 2, 9) true]), (1, [.area (5, 7, 9) true, .area (0, 1, 2) false]), (-1, [.area (0, 7, 9) true, .area (1, 2, 5) false]), (-1, [.area (0, 5, 9) true, .area (1, 2, 7) true])],
    .identity [(-1, [.area (0, 2, 3) true, .area (1, 4, 6) false]), (-1, [.area (2, 3, 4) true, .area (0, 1, 6) false]), (1, [.area (0, 3, 4) true, .area (1, 2, 6) true]), (-1, [.area (0, 2, 4) true, .area (1, 3, 6) true])],
    .identity [(1, [.area (0, 1, 3) false, .area (2, 4, 5) true]), (-1, [.area (1, 3, 4) true, .area (0, 2, 5) true]), (-1, [.area (0, 3, 4) true, .area (1, 2, 5) false]), (-1, [.area (0, 1, 4) false, .area (2, 3, 5) true])],
    .identity [(1, [.area (0, 3, 4) true, .area (2, 7, 9) true]), (-1, [.area (3, 4, 7) false, .area (0, 2, 9) true]), (-1, [.area (0, 4, 7) false, .area (2, 3, 9) true]), (1, [.area (0, 3, 7) true, .area (2, 4, 9) false])],
    .identity [(-1, [.area (0, 1, 6) false, .area (3, 4, 8) false]), (1, [.area (1, 6, 8) true, .area (0, 3, 4) true]), (-1, [.area (0, 6, 8) true, .area (1, 3, 4) true]), (-1, [.area (0, 1, 8) false, .area (3, 4, 6) true])],
    .identity [(-1, [.area (0, 2, 5) true, .area (3, 4, 6) true]), (-1, [.area (2, 5, 6) false, .area (0, 3, 4) true]), (1, [.area (0, 5, 6) false, .area (2, 3, 4) true]), (1, [.area (0, 2, 6) true, .area (3, 4, 5) true])],
    .identity [(-1, [.area (0, 5, 6) false, .area (3, 4, 7) false]), (1, [.area (5, 6, 7) true, .area (0, 3, 4) true]), (-1, [.area (0, 6, 7) true, .area (3, 4, 5) true]), (-1, [.area (0, 5, 7) false, .area (3, 4, 6) true])],
    .identity [(-1, [.area (0, 5, 6) false, .area (3, 4, 8) false]), (1, [.area (5, 6, 8) true, .area (0, 3, 4) true]), (-1, [.area (0, 6, 8) true, .area (3, 4, 5) true]), (1, [.area (0, 5, 8) true, .area (3, 4, 6) true])],
    .identity [(-1, [.area (0, 5, 7) false, .area (3, 4, 8) false]), (1, [.area (5, 7, 8) true, .area (0, 3, 4) true]), (-1, [.area (0, 7, 8) true, .area (3, 4, 5) true]), (-1, [.area (0, 5, 8) true, .area (3, 4, 7) false])],
    .identity [(-1, [.area (0, 3, 8) true, .area (4, 7, 9) false]), (1, [.area (3, 8, 9) true, .area (0, 4, 7) false]), (-1, [.area (0, 8, 9) true, .area (3, 4, 7) false]), (-1, [.area (0, 3, 9) true, .area (4, 7, 8) true])],
    .identity [(-1, [.area (0, 6, 8) true, .area (4, 7, 9) false]), (1, [.area (6, 8, 9) true, .area (0, 4, 7) false]), (-1, [.area (0, 8, 9) true, .area (4, 6, 7) true]), (-1, [.area (0, 6, 9) true, .area (4, 7, 8) true])],
    .identity [(-1, [.area (0, 1, 3) false, .area (4, 6, 9) true]), (-1, [.area (1, 3, 4) true, .area (0, 6, 9) true]), (1, [.area (0, 3, 4) true, .area (1, 6, 9) true]), (-1, [.area (0, 1, 4) false, .area (3, 6, 9) false])],
    .identity [(1, [.area (0, 1, 2) false]), (-1, [.area (0, 2, 3) true]), (-1, [.area (0, 1, 3) false]), (1, [.area (1, 2, 3) true])],
    .identity [(-1, [.area (0, 1, 2) false]), (1, [.area (0, 2, 4) true]), (1, [.area (0, 1, 4) false]), (-1, [.area (1, 2, 4) true])],
    .identity [(-1, [.area (0, 1, 3) false]), (1, [.area (0, 3, 4) true]), (1, [.area (0, 1, 4) false]), (-1, [.area (1, 3, 4) true])],
    .identity [(-1, [.area (0, 1, 3) false]), (1, [.area (0, 3, 9) true]), (1, [.area (0, 1, 9) false]), (-1, [.area (1, 3, 9) true])],
    .identity [(1, [.area (0, 1, 4) false]), (1, [.area (0, 4, 5) false]), (-1, [.area (0, 1, 5) false]), (-1, [.area (1, 4, 5) false])],
    .identity [(-1, [.area (0, 1, 4) false]), (-1, [.area (0, 4, 8) false]), (1, [.area (0, 1, 8) false]), (1, [.area (1, 4, 8) false])],
    .identity [(-1, [.area (0, 1, 5) false]), (-1, [.area (0, 5, 6) false]), (1, [.area (0, 1, 6) false]), (-1, [.area (1, 5, 6) true])],
    .identity [(-1, [.area (0, 1, 5) false]), (-1, [.area (0, 5, 7) false]), (1, [.area (0, 1, 7) false]), (-1, [.area (1, 5, 7) true])],
    .identity [(-1, [.area (0, 1, 6) false]), (1, [.area (0, 6, 7) true]), (1, [.area (0, 1, 7) false]), (-1, [.area (1, 6, 7) true])],
    .identity [(-1, [.area (0, 1, 6) false]), (1, [.area (0, 6, 8) true]), (1, [.area (0, 1, 8) false]), (-1, [.area (1, 6, 8) true])],
    .identity [(-1, [.area (0, 2, 3) true]), (-1, [.area (0, 3, 4) true]), (1, [.area (0, 2, 4) true]), (1, [.area (2, 3, 4) true])],
    .identity [(-1, [.area (0, 2, 3) true]), (-1, [.area (0, 3, 9) true]), (1, [.area (0, 2, 9) true]), (1, [.area (2, 3, 9) true])],
    .identity [(1, [.area (0, 2, 4) true]), (-1, [.area (0, 4, 5) false]), (-1, [.area (0, 2, 5) true]), (-1, [.area (2, 4, 5) true])],
    .identity [(1, [.area (0, 2, 4) true]), (-1, [.area (0, 4, 9) false]), (-1, [.area (0, 2, 9) true]), (1, [.area (2, 4, 9) false])],
    .identity [(1, [.area (0, 2, 5) true]), (-1, [.area (0, 5, 6) false]), (-1, [.area (0, 2, 6) true]), (1, [.area (2, 5, 6) false])],
    .identity [(1, [.area (0, 3, 4) true]), (-1, [.area (0, 4, 6) false]), (-1, [.area (0, 3, 6) true]), (-1, [.area (3, 4, 6) true])],
    .identity [(-1, [.area (0, 3, 7) true]), (-1, [.area (0, 7, 9) true]), (1, [.area (0, 3, 9) true]), (1, [.area (3, 7, 9) true])],
    .identity [(-1, [.area (0, 4, 6) false]), (1, [.area (0, 6, 8) true]), (1, [.area (0, 4, 8) false]), (-1, [.area (4, 6, 8) true])],
    .identity [(-1, [.area (0, 4, 6) false]), (1, [.area (0, 6, 9) true]), (1, [.area (0, 4, 9) false]), (-1, [.area (4, 6, 9) true])],
    .identity [(1, [.area (0, 4, 7) false]), (-1, [.area (0, 7, 9) true]), (-1, [.area (0, 4, 9) false]), (-1, [.area (4, 7, 9) false])],
    .identity [(1, [.area (0, 4, 8) false]), (-1, [.area (0, 8, 9) true]), (-1, [.area (0, 4, 9) false]), (-1, [.area (4, 8, 9) false])],
    .identity [(-1, [.area (0, 5, 6) false]), (1, [.area (0, 6, 8) true]), (-1, [.area (0, 5, 8) true]), (-1, [.area (5, 6, 8) true])],
    .identity [(-1, [.area (0, 5, 7) false]), (1, [.area (0, 7, 8) true]), (-1, [.area (0, 5, 8) true]), (-1, [.area (5, 7, 8) true])],
    .identity [(-1, [.area (0, 5, 7) false]), (1, [.area (0, 7, 9) true]), (-1, [.area (0, 5, 9) true]), (-1, [.area (5, 7, 9) true])],
    .identity [(-1, [.area (0, 7, 8) true]), (-1, [.area (0, 8, 9) true]), (1, [.area (0, 7, 9) true]), (1, [.area (7, 8, 9) true])],
    .identity [(-1, [.area (1, 2, 3) true]), (-1, [.area (1, 3, 9) true]), (1, [.area (1, 2, 9) true]), (1, [.area (2, 3, 9) true])],
    .identity [(-1, [.area (1, 2, 4) true]), (1, [.area (1, 4, 7) false]), (1, [.area (1, 2, 7) true]), (-1, [.area (2, 4, 7) false])],
    .identity [(-1, [.area (1, 2, 5) false]), (1, [.area (1, 5, 6) true]), (-1, [.area (1, 2, 6) true]), (1, [.area (2, 5, 6) false])],
    .identity [(-1, [.area (1, 3, 4) true]), (1, [.area (1, 4, 5) false]), (-1, [.area (1, 3, 5) false]), (1, [.area (3, 4, 5) true])],
    .identity [(1, [.area (1, 3, 4) true]), (-1, [.area (1, 4, 6) false]), (-1, [.area (1, 3, 6) true]), (-1, [.area (3, 4, 6) true])],
    .identity [(-1, [.area (1, 3, 4) true]), (1, [.area (1, 4, 7) false]), (1, [.area (1, 3, 7) true]), (-1, [.area (3, 4, 7) false])],
    .identity [(-1, [.area (1, 3, 6) true]), (-1, [.area (1, 6, 8) true]), (1, [.area (1, 3, 8) true]), (-1, [.area (3, 6, 8) false])],
    .identity [(-1, [.area (1, 3, 6) true]), (-1, [.area (1, 6, 9) true]), (1, [.area (1, 3, 9) true]), (-1, [.area (3, 6, 9) false])],
    .identity [(-1, [.area (1, 4, 5) false]), (1, [.area (1, 5, 7) true]), (1, [.area (1, 4, 7) false]), (-1, [.area (4, 5, 7) true])],
    .identity [(-1, [.area (1, 4, 6) false]), (1, [.area (1, 6, 7) true]), (1, [.area (1, 4, 7) false]), (-1, [.area (4, 6, 7) true])],
    .identity [(1, [.area (1, 4, 7) false]), (-1, [.area (1, 7, 8) true]), (-1, [.area (1, 4, 8) false]), (1, [.area (4, 7, 8) true])],
    .identity [(-1, [.area (1, 5, 6) true]), (-1, [.area (1, 6, 9) true]), (1, [.area (1, 5, 9) true]), (1, [.area (5, 6, 9) true])],
    .identity [(-1, [.area (2, 3, 4) true]), (-1, [.area (2, 4, 5) true]), (1, [.area (2, 3, 5) true]), (1, [.area (3, 4, 5) true])],
    .identity [(-1, [.area (2, 3, 5) true]), (1, [.area (2, 5, 6) false]), (1, [.area (2, 3, 6) true]), (-1, [.area (3, 5, 6) false])],
    .identity [(1, [.area (2, 4, 7) false]), (-1, [.area (2, 7, 9) true]), (-1, [.area (2, 4, 9) false]), (-1, [.area (4, 7, 9) false])],
    .identity [(1, [.area (3, 4, 5) true]), (-1, [.area (3, 5, 8) false]), (1, [.area (3, 4, 8) false]), (-1, [.area (4, 5, 8) true])],
    .identity [(1, [.area (3, 4, 7) false]), (-1, [.area (3, 7, 9) true]), (-1, [.area (3, 4, 9) false]), (-1, [.area (4, 7, 9) false])],
    .identity [(1, [.area (3, 4, 8) false]), (-1, [.area (3, 8, 9) true]), (-1, [.area (3, 4, 9) false]), (-1, [.area (4, 8, 9) false])],
    .identity [(-1, [.area (3, 5, 8) false]), (1, [.area (3, 8, 9) true]), (1, [.area (3, 5, 9) false]), (-1, [.area (5, 8, 9) true])],
    .identity [(-1, [.area (3, 7, 8) true]), (-1, [.area (3, 8, 9) true]), (1, [.area (3, 7, 9) true]), (1, [.area (7, 8, 9) true])],
    .identity [(-1, [.area (4, 5, 6) true]), (-1, [.area (4, 6, 9) true]), (1, [.area (4, 5, 9) true]), (1, [.area (5, 6, 9) true])],
    .identity [(1, [.area (4, 5, 7) true]), (1, [.area (4, 7, 8) true]), (-1, [.area (4, 5, 8) true]), (-1, [.area (5, 7, 8) true])],
    .identity [(1, [.area (4, 5, 8) true]), (-1, [.area (4, 8, 9) false]), (-1, [.area (4, 5, 9) true]), (-1, [.area (5, 8, 9) true])],
    .identity [(1, [.area (4, 6, 7) true]), (-1, [.area (4, 7, 9) false]), (-1, [.area (4, 6, 9) true]), (-1, [.area (6, 7, 9) true])],
    .identity [(1, [.area (4, 6, 8) true]), (-1, [.area (4, 8, 9) false]), (-1, [.area (4, 6, 9) true]), (-1, [.area (6, 8, 9) true])],
    .identity [(-1, [.area (5, 6, 7) true]), (-1, [.area (5, 7, 9) true]), (1, [.area (5, 6, 9) true]), (1, [.area (6, 7, 9) true])],
    .identity [(-1, [.area (5, 7, 8) true]), (-1, [.area (5, 8, 9) true]), (1, [.area (5, 7, 9) true]), (1, [.area (7, 8, 9) true])],
    .identity [(1, [.area (0, 5, 9) true, .area (5, 6, 8) true]), (-1, [.area (5, 6, 9) true, .area (0, 5, 8) true]), (-1, [.area (5, 8, 9) true, .area (0, 5, 6) false])],
    .identity [(1, [.area (0, 1, 5) false, .area (0, 7, 9) true]), (-1, [.area (0, 1, 7) false, .area (0, 5, 9) true]), (-1, [.area (0, 1, 9) false, .area (0, 5, 7) false])],
    .identity [(1, [.area (3, 7, 9) true, .area (4, 8, 9) false]), (-1, [.area (4, 7, 9) false, .area (3, 8, 9) true]), (-1, [.area (7, 8, 9) true, .area (3, 4, 9) false])],
    .identity [(-1, [.area (3, 4, 6) true, .area (3, 5, 9) false]), (1, [.area (3, 4, 5) true, .area (3, 6, 9) false]), (-1, [.area (3, 4, 9) false, .area (3, 5, 6) false])]], [173, 348, 14, 33, 811, 19, 35, 441, 441, 441, 234, 234, 234, 43, 43, 43, 32, 32, 32, 64, 64, 64, 871, 871, 871, 730, 730, 730, 395, 395, 395, 50, 50, 50, 500, 500, 402, 402, 402, 1000, 1000, 1000, 199, 199, 185, 72, 790, 93, 53, 53, 199, 134, 134, 185, 387, 387, 7, 199, 185, 698, 93, 53, 7, 7, 5, 186, 631, 458, 458, 134, 698, 387, 7, 458, 37, 185, 5, 186, 186, 631, 631, 134, 790, 53, 387, 5, 186, 37, 37, 72, 72, 631, 458, 37, 72, 221, 305, 3, 273, 759, 74, 17, 726, 9, 173, 19, 454, 70, 23, 453, 2, 7, 285, 10, 7, 234, 43, 64, 871, 730, 395, 50, 402, 185, 698, 72, 134, 199, 7, 93, 387, 5, 186, 631, 458, 37, 53, 24, 57, 176, 41, 136, 9, 128, 41, 2, 75, 64, 4, 136, 1, 246, 10, 93, 35, 23, 51, 39, 237, 551, 48, 61, 7, 7, 133, 182, 651, 74, 17, 48, 46, 2, 9, 5, 60, 4, 7, 27, 421, 380, 3, 3, 37, 46, 73, 5, 35, 5, 28, 500, 441, 1000, 32], [((mkRat (-29358484371223130856363) 800000000000000000000), []), ((mkRat (-3559) 4000), [0]), (1, [0, 10]), ((mkRat (1221) 4000), [1]), ((mkRat (79317) 250000), [2]), (-1, [2, 8]), ((mkRat (-6864) 15625), [3]), (1, [3, 11]), ((mkRat (291086553) 1000000), [8]), (1, [9]), ((mkRat (-799) 1000), [10]), ((mkRat (42797193) 125000), [11]), ((mkRat (-18507) 125000), [26]), ((mkRat (-74281) 200000), [27]), ((mkRat (491151) 1000000), [28]), ((mkRat (1058007) 1000000), [29]), ((mkRat (-920987) 1000000), [30]), ((mkRat (-13) 1000), [31]), ((mkRat (-150599) 200000), [32]), (-1, [32, 360]), ((mkRat (-13) 1000), [33]), ((mkRat (-18118039) 62500), [37]), ((mkRat (9337) 12500), [38]), ((mkRat (6747) 200000), [39]), ((mkRat (29841) 100000), [40]), ((mkRat (20781) 100000), [42]), ((mkRat (94961) 250000), [43]), ((mkRat (375862616959) 1000000000000), [48]), ((mkRat (-587) 1000), [51]), ((mkRat (-67659) 125000), [52]), ((mkRat (-22759) 125000), [53]), ((mkRat (-11) 100), [60]), ((mkRat (79396288433) 200000000000), [61]), ((mkRat (43) 500), [62]), ((mkRat (-11) 100), [63]), ((mkRat (-97562485841149) 250000000000), [70]), (-500, [70, 603]), ((mkRat (-956137053) 1000000), [71]), (-5, [71, 360]), ((mkRat (-632212821477) 781250000), [72]), ((mkRat (-570699) 1000000), [73]), ((mkRat (1193) 3125), [81]), ((mkRat (-155089) 500000), [82]), (-1, [82, 148]), ((mkRat (-28591) 200000), [83]), ((mkRat (12158) 15625), [92]), ((mkRat (-683) 1000), [93]), ((mkRat (777811) 1000000), [103]), ((mkRat (-41) 200), [137]), ((mkRat (-142129) 250000), [138]), ((mkRat (-28324123200601) 62500000000), [139]), ((mkRat (-1522643) 8000000), [140]), ((mkRat (38) 125), [141]), ((mkRat (38) 125), [143]), ((mkRat (-800826369) 4000000000), [148]), ((mkRat (1679) 3125), [149]), ((mkRat (-516698897) 500000), [150]), ((mkRat (658253919) 2000000000), [160]), ((mkRat (11794359) 16000000), [161]), ((mkRat (7) 20), [171]), ((mkRat (7) 20), [173]), ((mkRat (2782003) 16000000), [182]), ((mkRat (-7532837) 16000000), [183]), ((mkRat (163) 250), [248]), ((mkRat (-41091) 100000), [249]), ((mkRat (1) 1000), [250]), ((mkRat (1343047073) 4000000000), [253]), ((mkRat (5483) 15625), [259]), ((mkRat (-157913053) 500000000), [263]), ((mkRat (-8996077) 16000000), [270]), ((mkRat (-994903) 16000000), [293]), ((mkRat (-261017) 250000), [359]), ((mkRat (-34179121) 100000), [360]), ((mkRat (-124203) 500000), [361]), ((mkRat (9) 125), [362]), ((mkRat (-110616243) 250000000), [363]), ((mkRat (3) 125), [370]), ((mkRat (193) 500), [372]), ((mkRat (3) 125), [373]), ((mkRat (-106574593461) 250000000000), [383]), ((mkRat (-629093) 8000000), [393]), ((mkRat (966031469) 2000000000), [403]), ((mkRat (-53) 200), [470]), ((mkRat (147) 200), [473]), ((mkRat (-441) 1000), [481]), ((mkRat (-5369580605277) 6250000000), [483]), ((mkRat (-7) 40), [492]), ((mkRat (-984900397) 1000000), [493]), ((mkRat (113) 250), [503]), ((mkRat (-142129) 3200000), [581]), ((mkRat (6782003) 8000000), [582]), ((mkRat (1) 2), [583]), ((mkRat (6316601) 16000000), [592]), ((mkRat (-131) 500), [593]), ((mkRat (-95747) 250), [603]), ((mkRat (922179757) 4000000000), [703]), (-1, [803])], [0, 2, 3, 4, 6, 8, 9, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 26, 27, 29, 34, 36, 40, 43, 48, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 78, 80, 81, 82, 83, 86, 87, 88, 90, 92, 93, 94, 95, 98, 99, 100, 101, 103, 104, 105, 111, 126, 144, 146, 147, 150, 151, 152, 154, 155, 200, 206, 546, 550, 556, 594, 602, 603, 615, 617, 621, 623, 626, 629, 631, 632, 633, 634, 635, 636, 637, 641, 642, 643, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 658, 659, 660, 662, 664, 665, 666, 667, 669, 670, 671, 673, 674, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 694, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 707, 708, 709, 710, 711, 712, 713, 714, 715]⟩⟩

def bittt_node_rmmppppmmpppppStage0Input : Box := [((mkRat (170583) 500000), 1), ((mkRat (33863) 100000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (40273) 62500)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmpppppStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmpppppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmpppppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmpppppStage0Facts1 : List SFact := bittt_node_rmmppppmmpppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage0Facts0
theorem bittt_node_rmmppppmmpppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts0 bittt_node_rmmppppmmpppppStage0SignData1 = some bittt_node_rmmppppmmpppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmpppppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmpppppStage0Facts2 : List SFact := bittt_node_rmmppppmmpppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage0Facts1
theorem bittt_node_rmmppppmmpppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts1 bittt_node_rmmppppmmpppppStage0SignData2 = some bittt_node_rmmppppmmpppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmpppppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmpppppStage0Facts3 : List SFact := bittt_node_rmmppppmmpppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage0Facts2
theorem bittt_node_rmmppppmmpppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts2 bittt_node_rmmppppmmpppppStage0SignData3 = some bittt_node_rmmppppmmpppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmpppppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmpppppStage0Facts4 : List SFact := bittt_node_rmmppppmmpppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage0Facts3
theorem bittt_node_rmmppppmmpppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts3 bittt_node_rmmppppmmpppppStage0SignData4 = some bittt_node_rmmppppmmpppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmpppppStage0.signs.drop 32).take 7
def bittt_node_rmmppppmmpppppStage0Facts5 : List SFact := bittt_node_rmmppppmmpppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage0Facts4
theorem bittt_node_rmmppppmmpppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts4 bittt_node_rmmppppmmpppppStage0SignData5 = some bittt_node_rmmppppmmpppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts0 bittt_node_rmmppppmmpppppStage0.signs = some bittt_node_rmmppppmmpppppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmpppppStage0SignData1 ++ (bittt_node_rmmppppmmpppppStage0SignData2 ++ (bittt_node_rmmppppmmpppppStage0SignData3 ++ (bittt_node_rmmppppmmpppppStage0SignData4 ++ (bittt_node_rmmppppmmpppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts0 steps = some bittt_node_rmmppppmmpppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpppppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmpppppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmpppppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmpppppStage0Signs4_checked (bittt_node_rmmppppmmpppppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmpppppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Seeds_checked : bittt_node_rmmppppmmpppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppStage0Seeds0_checked, bittt_node_rmmppppmmpppppStage0Seeds1_checked, bittt_node_rmmppppmmpppppStage0Seeds2_checked, bittt_node_rmmppppmmpppppStage0Seeds3_checked, bittt_node_rmmppppmmpppppStage0Seeds4_checked, bittt_node_rmmppppmmpppppStage0Seeds5_checked, bittt_node_rmmppppmmpppppStage0Seeds6_checked, bittt_node_rmmppppmmpppppStage0Seeds7_checked, bittt_node_rmmppppmmpppppStage0Seeds8_checked]

def bittt_node_rmmppppmmpppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (170583) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (279) 1000))⟩,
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
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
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
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (225631) 250000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813278341) 1000000000))⟩,
    ⟨38, false, ((mkRat (47734427) 50000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (953336227) 1000000000))⟩,
    ⟨48, false, ((mkRat (813398077) 1000000000))⟩,
    ⟨78, false, ((mkRat (37776600279) 50000000000))⟩,
    ⟨79, false, ((mkRat (362455067149) 500000000000))⟩,
    ⟨134, false, ((mkRat (86017754417) 113375000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (805870463) 1250000000))⟩,
    ⟨458, false, ((mkRat (64328282887) 100000000000))⟩,
    ⟨49, false, ((mkRat (581337) 1000000))⟩,
    ⟨35, true, ((mkRat (124827) 1000000))⟩,
    ⟨45, true, ((mkRat (14971) 125000))⟩,
    ⟨36, true, ((mkRat (72273) 500000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (19457) 125000))⟩,
    ⟨146, true, ((mkRat (2237) 15625))⟩,
    ⟨456, true, ((mkRat (121899) 1000000))⟩,
    ⟨579, true, ((mkRat (123877) 1000000))⟩,
    ⟨679, true, ((mkRat (47849) 500000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨389, true, ((mkRat (162619) 1000000))⟩,
    ⟨37, true, ((mkRat (165273) 500000))⟩,
    ⟨46, true, ((mkRat (334667) 1000000))⟩,
    ⟨79, false, ((mkRat (661277) 1000000))⟩,
    ⟨48, true, ((mkRat (19253) 50000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (309877) 1000000))⟩,
    ⟨134, true, ((mkRat (20573) 62500))⟩,
    ⟨347, true, ((mkRat (42707) 125000))⟩,
    ⟨348, true, ((mkRat (348619) 1000000))⟩,
    ⟨467, true, ((mkRat (140849) 500000))⟩,
    ⟨356, true, ((mkRat (97793) 1000000))⟩,
    ⟨459, true, ((mkRat (12991) 125000))⟩,
    ⟨368, true, ((mkRat (3623) 31250))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨146, true, ((mkRat (34049) 200000))⟩,
    ⟨678, true, ((mkRat (117407) 1000000))⟩,
    ⟨49, false, ((mkRat (27523) 50000))⟩,
    ⟨358, false, ((mkRat (177053) 250000))⟩,
    ⟨457, false, ((mkRat (707193) 1000000))⟩,
    ⟨35, true, ((mkRat (144089) 1000000))⟩,
    ⟨345, false, ((mkRat (325691) 500000))⟩,
    ⟨16, false, ((mkRat (804173) 1000000))⟩,
    ⟨46, false, ((mkRat (184229) 250000))⟩,
    ⟨36, true, ((mkRat (14639) 100000))⟩,
    ⟨39, false, ((mkRat (52463) 62500))⟩,
    ⟨689, true, ((mkRat (51521) 500000))⟩,
    ⟨467, false, ((mkRat (602687) 1000000))⟩,
    ⟨379, true, ((mkRat (77919) 500000))⟩,
    ⟨679, true, ((mkRat (124223) 1000000))⟩,
    ⟨79, false, ((mkRat (644769) 1000000))⟩,
    ⟨37, true, ((mkRat (33239) 100000))⟩,
    ⟨78, true, ((mkRat (352221) 1000000))⟩,
    ⟨134, true, ((mkRat (71249) 200000))⟩,
    ⟨345, true, ((mkRat (78173) 250000))⟩,
    ⟨347, true, ((mkRat (170919) 500000))⟩,
    ⟨357, true, ((mkRat (283793) 1000000))⟩,
    ⟨359, true, ((mkRat (283793) 1000000))⟩,
    ⟨458, true, ((mkRat (36241) 125000))⟩,
    ⟨467, true, ((mkRat (310223) 1000000))⟩,
    ⟨468, true, ((mkRat (144521) 500000))⟩,
    ⟨45, true, ((mkRat (69877) 500000))⟩,
    ⟨35, true, ((mkRat (37011) 250000))⟩,
    ⟨36, true, ((mkRat (29391) 200000))⟩,
    ⟨379, true, ((mkRat (42401) 250000))⟩,
    ⟨456, true, ((mkRat (64921) 500000))⟩,
    ⟨568, true, ((mkRat (104451) 1000000))⟩,
    ⟨579, true, ((mkRat (148869) 1000000))⟩,
    ⟨578, true, ((mkRat (17587) 100000))⟩,
    ⟨389, true, ((mkRat (168749) 1000000))⟩,
    ⟨37, true, ((mkRat (66591) 200000))⟩,
    ⟨46, true, ((mkRat (90649) 250000))⟩,
    ⟨78, true, ((mkRat (36187) 100000))⟩,
    ⟨79, true, ((mkRat (334869) 1000000))⟩,
    ⟨347, true, ((mkRat (88901) 250000))⟩,
    ⟨348, true, ((mkRat (354749) 1000000))⟩,
    ⟨356, true, ((mkRat (98017) 1000000))⟩,
    ⟨459, true, ((mkRat (21053) 200000))⟩,
    ⟨368, true, ((mkRat (29423) 250000))⟩,
    ⟨578, true, ((mkRat (183901) 1000000))⟩,
    ⟨146, true, ((mkRat (11281) 62500))⟩,
    ⟨678, true, ((mkRat (30697) 250000))⟩,
    ⟨49, false, ((mkRat (131367) 250000))⟩,
    ⟨35, true, ((mkRat (237) 1600))⟩,
    ⟨345, false, ((mkRat (320333) 500000))⟩,
    ⟨36, true, ((mkRat (74859) 500000))⟩,
    ⟨367, true, ((mkRat (239) 2500))⟩,
    ⟨689, true, ((mkRat (103927) 1000000))⟩,
    ⟨467, false, ((mkRat (60241) 100000))⟩,
    ⟨679, true, ((mkRat (64639) 500000))⟩,
    ⟨79, false, ((mkRat (644627) 1000000))⟩,
    ⟨37, true, ((mkRat (169159) 500000))⟩,
    ⟨78, true, ((mkRat (369901) 1000000))⟩,
    ⟨134, true, ((mkRat (11453) 31250))⟩,
    ⟨345, true, ((mkRat (320859) 1000000))⟩,
    ⟨357, true, ((mkRat (286617) 1000000))⟩,
    ⟨359, true, ((mkRat (284017) 1000000))⟩,
    ⟨458, true, ((mkRat (58253) 200000))⟩,
    ⟨467, true, ((mkRat (157639) 500000))⟩,
    ⟨468, true, ((mkRat (289927) 1000000))⟩,
    ⟨45, true, ((mkRat (70691) 500000))⟩,
    ⟨35, true, ((mkRat (148931) 1000000))⟩,
    ⟨36, true, ((mkRat (29967) 200000))⟩,
    ⟨367, true, ((mkRat (9601) 100000))⟩,
    ⟨379, true, ((mkRat (91047) 500000))⟩,
    ⟨456, true, ((mkRat (130967) 1000000))⟩,
    ⟨568, true, ((mkRat (13439) 125000))⟩,
    ⟨579, true, ((mkRat (155703) 1000000))⟩,
    ⟨578, true, ((mkRat (4659) 25000))⟩,
    ⟨389, true, ((mkRat (42523) 250000))⟩,
    ⟨37, true, ((mkRat (67769) 200000))⟩,
    ⟨46, true, ((mkRat (365349) 1000000))⟩,
    ⟨78, true, ((mkRat (9309) 25000))⟩,
    ⟨79, true, ((mkRat (341703) 1000000))⟩,
    ⟨347, true, ((mkRat (184047) 500000))⟩,
    ⟨348, true, ((mkRat (89023) 250000))⟩,
    ⟨357, true, ((mkRat (287027) 1000000))⟩,
    ⟨356, true, ((mkRat (19657) 200000))⟩,
    ⟨368, true, ((mkRat (4757) 40000))⟩,
    ⟨578, true, ((mkRat (93761) 500000))⟩,
    ⟨146, true, ((mkRat (183903) 1000000))⟩,
    ⟨678, true, ((mkRat (2479) 20000))⟩,
    ⟨49, false, ((mkRat (259317) 500000))⟩,
    ⟨35, true, ((mkRat (9313) 62500))⟩,
    ⟨345, false, ((mkRat (319393) 500000))⟩,
    ⟨36, true, ((mkRat (150639) 1000000))⟩,
    ⟨367, true, ((mkRat (98423) 1000000))⟩,
    ⟨689, true, ((mkRat (2603) 25000))⟩,
    ⟨467, false, ((mkRat (602089) 1000000))⟩,
    ⟨679, true, ((mkRat (130199) 1000000))⟩,
    ⟨79, false, ((mkRat (644463) 1000000))⟩,
    ⟨37, true, ((mkRat (171031) 500000))⟩,
    ⟨78, true, ((mkRat (186761) 500000))⟩,
    ⟨134, true, ((mkRat (369903) 1000000))⟩,
    ⟨345, true, ((mkRat (80563) 250000))⟩,
    ⟨357, true, ((mkRat (72427) 250000))⟩,
    ⟨359, true, ((mkRat (56857) 200000))⟩,
    ⟨467, true, ((mkRat (316199) 1000000))⟩,
    ⟨468, true, ((mkRat (7253) 25000))⟩,
    ⟨45, true, ((mkRat (70869) 500000))⟩,
    ⟨35, true, ((mkRat (14951) 100000))⟩,
    ⟨36, true, ((mkRat (18839) 125000))⟩,
    ⟨367, true, ((mkRat (98813) 1000000))⟩,
    ⟨379, true, ((mkRat (185719) 1000000))⟩,
    ⟨456, true, ((mkRat (26271) 200000))⟩,
    ⟨568, true, ((mkRat (5409) 50000))⟩,
    ⟨579, true, ((mkRat (157539) 1000000))⟩,
    ⟨578, true, ((mkRat (37871) 200000))⟩,
    ⟨389, true, ((mkRat (17131) 100000))⟩,
    ⟨37, true, ((mkRat (13701) 40000))⟩,
    ⟨46, true, ((mkRat (366093) 1000000))⟩,
    ⟨78, true, ((mkRat (75071) 200000))⟩,
    ⟨79, true, ((mkRat (343539) 1000000))⟩,
    ⟨347, true, ((mkRat (371719) 1000000))⟩,
    ⟨348, true, ((mkRat (35731) 100000))⟩,
    ⟨357, true, ((mkRat (145049) 500000))⟩,
    ⟨356, true, ((mkRat (98367) 1000000))⟩,
    ⟨368, true, ((mkRat (4777) 40000))⟩,
    ⟨146, true, ((mkRat (46259) 250000))⟩,
    ⟨678, true, ((mkRat (62141) 500000))⟩,
    ⟨49, false, ((mkRat (258399) 500000))⟩,
    ⟨35, true, ((mkRat (18697) 125000))⟩,
    ⟨345, false, ((mkRat (319087) 500000))⟩,
    ⟨36, true, ((mkRat (75487) 500000))⟩,
    ⟨367, true, ((mkRat (99571) 1000000))⟩,
    ⟨689, true, ((mkRat (13037) 125000))⟩,
    ⟨467, false, ((mkRat (601989) 1000000))⟩,
    ⟨679, true, ((mkRat (65193) 500000))⟩,
    ⟨79, false, ((mkRat (161103) 250000))⟩,
    ⟨37, true, ((mkRat (68709) 200000))⟩,
    ⟨134, true, ((mkRat (92759) 250000))⟩,
    ⟨345, true, ((mkRat (161361) 500000))⟩,
    ⟨357, true, ((mkRat (145469) 500000))⟩,
    ⟨359, true, ((mkRat (284367) 1000000))⟩,
    ⟨467, true, ((mkRat (158193) 500000))⟩,
    ⟨468, true, ((mkRat (36287) 125000))⟩,
    ⟨45, true, ((mkRat (141967) 1000000))⟩,
    ⟨35, true, ((mkRat (18717) 125000))⟩,
    ⟨36, true, ((mkRat (150997) 1000000))⟩,
    ⟨367, true, ((mkRat (99693) 1000000))⟩,
    ⟨379, true, ((mkRat (186709) 1000000))⟩,
    ⟨456, true, ((mkRat (65739) 500000))⟩,
    ⟨568, true, ((mkRat (108499) 1000000))⟩,
    ⟨579, true, ((mkRat (79167) 500000))⟩,
    ⟨578, true, ((mkRat (190583) 1000000))⟩,
    ⟨389, true, ((mkRat (10729) 62500))⟩,
    ⟨37, true, ((mkRat (34369) 100000))⟩,
    ⟨46, true, ((mkRat (73289) 200000))⟩,
    ⟨78, true, ((mkRat (376583) 1000000))⟩,
    ⟨79, true, ((mkRat (172167) 500000))⟩,
    ⟨347, true, ((mkRat (372709) 1000000))⟩,
    ⟨348, true, ((mkRat (11177) 31250))⟩,
    ⟨357, true, ((mkRat (14553) 50000))⟩,
    ⟨356, true, ((mkRat (98393) 1000000))⟩,
    ⟨368, true, ((mkRat (59791) 500000))⟩,
    ⟨146, true, ((mkRat (46353) 250000))⟩,
    ⟨678, true, ((mkRat (62209) 500000))⟩,
    ⟨49, false, ((mkRat (516003) 1000000))⟩,
    ⟨35, true, ((mkRat (37439) 250000))⟩,
    ⟨345, false, ((mkRat (638003) 1000000))⟩,
    ⟨36, true, ((mkRat (75537) 500000))⟩,
    ⟨367, true, ((mkRat (49953) 500000))⟩,
    ⟨689, true, ((mkRat (104347) 1000000))⟩,
    ⟨467, false, ((mkRat (601957) 1000000))⟩,
    ⟨679, true, ((mkRat (32609) 250000))⟩,
    ⟨79, false, ((mkRat (128879) 200000))⟩,
    ⟨37, true, ((mkRat (17199) 50000))⟩,
    ⟨134, true, ((mkRat (92853) 250000))⟩,
    ⟨345, true, ((mkRat (322871) 1000000))⟩,
    ⟨357, true, ((mkRat (291299) 1000000))⟩,
    ⟨359, true, ((mkRat (284393) 1000000))⟩,
    ⟨467, true, ((mkRat (79109) 250000))⟩,
    ⟨468, true, ((mkRat (290347) 1000000))⟩,
    ⟨45, true, ((mkRat (3551) 25000))⟩,
    ⟨35, true, ((mkRat (74901) 500000))⟩,
    ⟨36, true, ((mkRat (151081) 1000000))⟩,
    ⟨367, true, ((mkRat (99941) 1000000))⟩,
    ⟨379, true, ((mkRat (9357) 50000))⟩,
    ⟨456, true, ((mkRat (65759) 500000))⟩,
    ⟨568, true, ((mkRat (108689) 1000000))⟩,
    ⟨579, true, ((mkRat (158787) 1000000))⟩,
    ⟨578, true, ((mkRat (38233) 200000))⟩,
    ⟨389, true, ((mkRat (2147) 12500))⟩,
    ⟨37, true, ((mkRat (172011) 500000))⟩,
    ⟨46, true, ((mkRat (183279) 500000))⟩,
    ⟨78, true, ((mkRat (75433) 200000))⟩,
    ⟨79, true, ((mkRat (344787) 1000000))⟩,
    ⟨347, true, ((mkRat (18657) 50000))⟩,
    ⟨348, true, ((mkRat (1118) 3125))⟩,
    ⟨357, true, ((mkRat (145667) 500000))⟩,
    ⟨356, true, ((mkRat (98401) 1000000))⟩,
    ⟨368, true, ((mkRat (119627) 1000000))⟩,
    ⟨146, true, ((mkRat (185537) 1000000))⟩,
    ⟨678, true, ((mkRat (124483) 1000000))⟩,
    ⟨49, false, ((mkRat (10311) 20000))⟩,
    ⟨35, true, ((mkRat (9363) 62500))⟩,
    ⟨345, false, ((mkRat (637931) 1000000))⟩,
    ⟨36, true, ((mkRat (15111) 100000))⟩,
    ⟨367, true, ((mkRat (25007) 250000))⟩,
    ⟨689, true, ((mkRat (104361) 1000000))⟩,
    ⟨467, false, ((mkRat (150487) 250000))⟩,
    ⟨679, true, ((mkRat (65227) 500000))⟩,
    ⟨79, false, ((mkRat (644391) 1000000))⟩,
    ⟨37, true, ((mkRat (172069) 500000))⟩,
    ⟨134, true, ((mkRat (371537) 1000000))⟩,
    ⟨345, true, ((mkRat (322919) 1000000))⟩,
    ⟨357, true, ((mkRat (291429) 1000000))⟩,
    ⟨359, true, ((mkRat (284401) 1000000))⟩,
    ⟨467, true, ((mkRat (158227) 500000))⟩,
    ⟨468, true, ((mkRat (290361) 1000000))⟩,
    ⟨45, true, ((mkRat (142061) 1000000))⟩,
    ⟨35, true, ((mkRat (74913) 500000))⟩,
    ⟨36, true, ((mkRat (18889) 125000))⟩,
    ⟨367, true, ((mkRat (50021) 500000))⟩,
    ⟨379, true, ((mkRat (93693) 500000))⟩,
    ⟨456, true, ((mkRat (13153) 100000))⟩,
    ⟨568, true, ((mkRat (4351) 40000))⟩,
    ⟨579, true, ((mkRat (159) 1000))⟩,
    ⟨578, true, ((mkRat (191423) 1000000))⟩,
    ⟨389, true, ((mkRat (85901) 500000))⟩,
    ⟨37, true, ((mkRat (172077) 500000))⟩,
    ⟨46, true, ((mkRat (366591) 1000000))⟩,
    ⟨78, true, ((mkRat (377423) 1000000))⟩,
    ⟨79, true, ((mkRat (69) 200))⟩,
    ⟨347, true, ((mkRat (186693) 500000))⟩,
    ⟨348, true, ((mkRat (178901) 500000))⟩,
    ⟨357, true, ((mkRat (291443) 1000000))⟩,
    ⟨356, true, ((mkRat (24601) 250000))⟩,
    ⟨368, true, ((mkRat (29911) 250000))⟩,
    ⟨146, true, ((mkRat (185579) 1000000))⟩,
    ⟨678, true, ((mkRat (124511) 1000000))⟩,
    ⟨49, false, ((mkRat (515337) 1000000))⟩,
    ⟨35, true, ((mkRat (37457) 250000))⟩,
    ⟨345, false, ((mkRat (637893) 1000000))⟩,
    ⟨36, true, ((mkRat (1209) 8000))⟩,
    ⟨367, true, ((mkRat (10009) 100000))⟩,
    ⟨689, true, ((mkRat (104367) 1000000))⟩,
    ⟨467, false, ((mkRat (75243) 125000))⟩,
    ⟨679, true, ((mkRat (130461) 1000000))⟩,
    ⟨79, false, ((mkRat (161097) 250000))⟩,
    ⟨37, true, ((mkRat (68843) 200000))⟩,
    ⟨134, true, ((mkRat (371579) 1000000))⟩,
    ⟨345, true, ((mkRat (161467) 500000))⟩,
    ⟨357, true, ((mkRat (145747) 500000))⟩,
    ⟨359, true, ((mkRat (71101) 250000))⟩,
    ⟨467, true, ((mkRat (316461) 1000000))⟩,
    ⟨468, true, ((mkRat (290367) 1000000))⟩,
    ⟨35, true, ((mkRat (74919) 500000))⟩,
    ⟨36, true, ((mkRat (151127) 1000000))⟩,
    ⟨368, true, ((mkRat (2393) 20000))⟩,
    ⟨367, true, ((mkRat (100097) 1000000))⟩,
    ⟨379, true, ((mkRat (93751) 500000))⟩,
    ⟨456, true, ((mkRat (65767) 500000))⟩,
    ⟨568, true, ((mkRat (108813) 1000000))⟩,
    ⟨579, true, ((mkRat (19887) 125000))⟩,
    ⟨578, true, ((mkRat (191539) 1000000))⟩,
    ⟨389, true, ((mkRat (85913) 500000))⟩,
    ⟨37, true, ((mkRat (10757) 31250))⟩,
    ⟨78, true, ((mkRat (377539) 1000000))⟩,
    ⟨79, true, ((mkRat (43137) 125000))⟩,
    ⟨347, true, ((mkRat (186751) 500000))⟩,
    ⟨348, true, ((mkRat (178913) 500000))⟩,
    ⟨357, true, ((mkRat (291501) 1000000))⟩,
    ⟨358, true, ((mkRat (326867) 1000000))⟩,
    ⟨356, true, ((mkRat (19681) 200000))⟩,
    ⟨45, true, ((mkRat (142073) 1000000))⟩,
    ⟨146, true, ((mkRat (185593) 1000000))⟩,
    ⟨678, true, ((mkRat (31131) 250000))⟩,
    ⟨49, false, ((mkRat (515241) 1000000))⟩,
    ⟨35, true, ((mkRat (149839) 1000000))⟩,
    ⟨345, false, ((mkRat (5103) 8000))⟩,
    ⟨36, true, ((mkRat (151133) 1000000))⟩,
    ⟨367, true, ((mkRat (2503) 25000))⟩,
    ⟨689, true, ((mkRat (10437) 100000))⟩,
    ⟨679, true, ((mkRat (4077) 31250))⟩,
    ⟨37, true, ((mkRat (344253) 1000000))⟩,
    ⟨134, true, ((mkRat (371593) 1000000))⟩,
    ⟨345, true, ((mkRat (322939) 1000000))⟩,
    ⟨357, true, ((mkRat (11661) 40000))⟩,
    ⟨359, true, ((mkRat (56881) 200000))⟩,
    ⟨467, true, ((mkRat (19779) 62500))⟩,
    ⟨468, true, ((mkRat (29037) 100000))⟩,
    ⟨35, true, ((mkRat (149843) 1000000))⟩,
    ⟨234, true, ((mkRat (8659) 62500))⟩,
    ⟨368, true, ((mkRat (14957) 125000))⟩,
    ⟨367, true, ((mkRat (100123) 1000000))⟩,
    ⟨379, true, ((mkRat (93777) 500000))⟩,
    ⟨456, true, ((mkRat (8221) 62500))⟩,
    ⟨568, true, ((mkRat (10883) 100000))⟩,
    ⟨579, true, ((mkRat (159139) 1000000))⟩,
    ⟨578, true, ((mkRat (23949) 125000))⟩,
    ⟨389, true, ((mkRat (85919) 500000))⟩,
    ⟨46, true, ((mkRat (366609) 1000000))⟩,
    ⟨78, true, ((mkRat (47199) 125000))⟩,
    ⟨79, true, ((mkRat (345139) 1000000))⟩,
    ⟨347, true, ((mkRat (186777) 500000))⟩,
    ⟨348, true, ((mkRat (178919) 500000))⟩,
    ⟨357, true, ((mkRat (36441) 125000))⟩,
    ⟨358, true, ((mkRat (326891) 1000000))⟩,
    ⟨356, true, ((mkRat (49203) 500000))⟩,
    ⟨368, true, ((mkRat (59829) 500000))⟩,
    ⟨45, true, ((mkRat (5683) 40000))⟩,
    ⟨146, true, ((mkRat (185597) 1000000))⟩,
    ⟨678, true, ((mkRat (12453) 100000))⟩,
    ⟨235, true, ((mkRat (98747) 1000000))⟩,
    ⟨49, false, ((mkRat (257599) 500000))⟩,
    ⟨345, false, ((mkRat (159467) 250000))⟩,
    ⟨367, true, ((mkRat (100133) 1000000))⟩,
    ⟨689, true, ((mkRat (26093) 250000))⟩,
    ⟨467, false, ((mkRat (300971) 500000))⟩,
    ⟨679, true, ((mkRat (26093) 200000))⟩,
    ⟨79, false, ((mkRat (644387) 1000000))⟩,
    ⟨134, true, ((mkRat (371597) 1000000))⟩,
    ⟨345, true, ((mkRat (161471) 500000))⟩,
    ⟨357, true, ((mkRat (291539) 1000000))⟩,
    ⟨359, true, ((mkRat (142203) 500000))⟩,
    ⟨467, true, ((mkRat (63293) 200000))⟩,
    ⟨468, true, ((mkRat (72593) 250000))⟩,
    ⟨367, true, ((mkRat (20027) 200000))⟩,
    ⟨379, true, ((mkRat (93789) 500000))⟩,
    ⟨456, true, ((mkRat (131537) 1000000))⟩,
    ⟨568, true, ((mkRat (54419) 500000))⟩,
    ⟨579, true, ((mkRat (159159) 1000000))⟩,
    ⟨245, true, ((mkRat (121681) 1000000))⟩,
    ⟨258, true, ((mkRat (157107) 1000000))⟩,
    ⟨389, true, ((mkRat (171843) 1000000))⟩,
    ⟨24, true, ((mkRat (89189) 250000))⟩,
    ⟨28, true, ((mkRat (343107) 1000000))⟩,
    ⟨68, true, ((mkRat (147419) 500000))⟩,
    ⟨347, true, ((mkRat (186789) 500000))⟩,
    ⟨348, true, ((mkRat (357843) 1000000))⟩,
    ⟨357, true, ((mkRat (291541) 1000000))⟩,
    ⟨457, true, ((mkRat (22339) 62500))⟩,
    ⟨13, true, ((mkRat (89189) 250000))⟩,
    ⟨345, false, ((mkRat (79733) 125000))⟩,
    ⟨367, true, ((mkRat (100139) 1000000))⟩]
theorem bittt_node_rmmppppmmpppppStage0Records_eq : bittt_node_rmmppppmmpppppStage0Records = bittt_node_rmmppppmmpppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmpppppStage0Area0_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area1_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area2_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area3_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area4_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area5_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area6_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area7_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area8_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area9_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area10_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area11_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area12_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area13_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area14_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area15_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area16_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area17_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area18_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area19_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area20_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area21_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area22_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area23_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area24_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area25_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area26_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area27_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area28_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area29_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area30_checked :
    bittt_node_rmmppppmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records (360,7) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Area_checked :
    bittt_node_rmmppppmmpppppStage0.area.check .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmpppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 7)] bittt_node_rmmppppmmpppppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmpppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppStage0Area0_checked, bittt_node_rmmppppmmpppppStage0Area1_checked, bittt_node_rmmppppmmpppppStage0Area2_checked, bittt_node_rmmppppmmpppppStage0Area3_checked, bittt_node_rmmppppmmpppppStage0Area4_checked, bittt_node_rmmppppmmpppppStage0Area5_checked, bittt_node_rmmppppmmpppppStage0Area6_checked, bittt_node_rmmppppmmpppppStage0Area7_checked, bittt_node_rmmppppmmpppppStage0Area8_checked, bittt_node_rmmppppmmpppppStage0Area9_checked, bittt_node_rmmppppmmpppppStage0Area10_checked, bittt_node_rmmppppmmpppppStage0Area11_checked, bittt_node_rmmppppmmpppppStage0Area12_checked, bittt_node_rmmppppmmpppppStage0Area13_checked, bittt_node_rmmppppmmpppppStage0Area14_checked, bittt_node_rmmppppmmpppppStage0Area15_checked, bittt_node_rmmppppmmpppppStage0Area16_checked, bittt_node_rmmppppmmpppppStage0Area17_checked, bittt_node_rmmppppmmpppppStage0Area18_checked, bittt_node_rmmppppmmpppppStage0Area19_checked, bittt_node_rmmppppmmpppppStage0Area20_checked, bittt_node_rmmppppmmpppppStage0Area21_checked, bittt_node_rmmppppmmpppppStage0Area22_checked, bittt_node_rmmppppmmpppppStage0Area23_checked, bittt_node_rmmppppmmpppppStage0Area24_checked, bittt_node_rmmppppmmpppppStage0Area25_checked, bittt_node_rmmppppmmpppppStage0Area26_checked, bittt_node_rmmppppmmpppppStage0Area27_checked, bittt_node_rmmppppmmpppppStage0Area28_checked, bittt_node_rmmppppmmpppppStage0Area29_checked, bittt_node_rmmppppmmpppppStage0Area30_checked]

theorem bittt_node_rmmppppmmpppppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmpppppStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Factors_checked : bittt_node_rmmppppmmpppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppStage0Factors0_checked, bittt_node_rmmppppmmpppppStage0Factors1_checked, bittt_node_rmmppppmmpppppStage0Factors2_checked, bittt_node_rmmppppmmpppppStage0Factors3_checked]

def bittt_node_rmmppppmmpppppStage0CutData1 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmpppppStage0CutBox1 : Box := [((mkRat (89189) 250000), 1), ((mkRat (89189) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (40273) 62500)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (504883) 1000000), (mkRat (11027) 12500)), ((mkRat (243767) 500000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0CutData1 = some bittt_node_rmmppppmmpppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData2 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmpppppStage0CutBox2 : Box := [((mkRat (89189) 250000), (mkRat (494477) 500000)), ((mkRat (89189) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (78821) 125000)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (891071) 1000000)), ((mkRat (225703) 1000000), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (504883) 1000000), (mkRat (11027) 12500)), ((mkRat (243767) 500000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728663) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox1 bittt_node_rmmppppmmpppppStage0CutData2 = some bittt_node_rmmppppmmpppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData3 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmpppppStage0CutBox3 : Box := [((mkRat (89189) 250000), (mkRat (494477) 500000)), ((mkRat (89189) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (917) 5000), (mkRat (78821) 125000)), ((mkRat (185423) 1000000), (mkRat (594183) 1000000)), ((mkRat (3239) 8000), (mkRat (891071) 1000000)), ((mkRat (225703) 1000000), (mkRat (19109) 31250)), ((mkRat (740663) 1000000), 1), ((mkRat (504883) 1000000), (mkRat (11027) 12500)), ((mkRat (243767) 500000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728663) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox2 bittt_node_rmmppppmmpppppStage0CutData3 = some bittt_node_rmmppppmmpppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData4 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmpppppStage0CutBox4 : Box := [((mkRat (89189) 250000), (mkRat (494477) 500000)), ((mkRat (89189) 250000), (mkRat (494477) 500000)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (917) 5000), (mkRat (78821) 125000)), ((mkRat (185423) 1000000), (mkRat (594183) 1000000)), ((mkRat (3239) 8000), (mkRat (891071) 1000000)), ((mkRat (225703) 1000000), (mkRat (19109) 31250)), ((mkRat (370477) 500000), 1), ((mkRat (504883) 1000000), (mkRat (11027) 12500)), ((mkRat (243767) 500000), (mkRat (441077) 500000)), ((mkRat (369923) 500000), 1), ((mkRat (156691) 500000), (mkRat (728663) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox3 bittt_node_rmmppppmmpppppStage0CutData4 = some bittt_node_rmmppppmmpppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData5 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmpppppStage0CutBox5 : Box := [((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (89189) 250000), (mkRat (494477) 500000)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (917) 5000), (mkRat (78821) 125000)), ((mkRat (185423) 1000000), (mkRat (594183) 1000000)), ((mkRat (3239) 8000), (mkRat (891071) 1000000)), ((mkRat (225703) 1000000), (mkRat (19109) 31250)), ((mkRat (370477) 500000), 1), ((mkRat (506393) 1000000), (mkRat (440987) 500000)), ((mkRat (7641) 15625), (mkRat (440999) 500000)), ((mkRat (369923) 500000), 1), ((mkRat (156691) 500000), (mkRat (728663) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox4 bittt_node_rmmppppmmpppppStage0CutData5 = some bittt_node_rmmppppmmpppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData6 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmpppppStage0CutBox6 : Box := [((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (89189) 250000), (mkRat (494477) 500000)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (917) 5000), (mkRat (125999) 200000)), ((mkRat (185423) 1000000), (mkRat (594183) 1000000)), ((mkRat (3239) 8000), (mkRat (886643) 1000000)), ((mkRat (225703) 1000000), (mkRat (19109) 31250)), ((mkRat (370477) 500000), 1), ((mkRat (506393) 1000000), (mkRat (440987) 500000)), ((mkRat (7641) 15625), (mkRat (440999) 500000)), ((mkRat (369923) 500000), 1), ((mkRat (314717) 1000000), (mkRat (728379) 1000000)), ((mkRat (90393) 125000), (mkRat (440987) 500000))]
theorem bittt_node_rmmppppmmpppppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox5 bittt_node_rmmppppmmpppppStage0CutData6 = some bittt_node_rmmppppmmpppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData7 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmpppppStage0CutBox7 : Box := [((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (89189) 250000), (mkRat (494477) 500000)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (47019) 500000), (mkRat (91249) 226750)), ((mkRat (36779) 200000), (mkRat (125999) 200000)), ((mkRat (11617) 62500), (mkRat (59377) 100000)), ((mkRat (3239) 8000), (mkRat (886643) 1000000)), ((mkRat (22723) 100000), (mkRat (19109) 31250)), ((mkRat (370477) 500000), 1), ((mkRat (506393) 1000000), (mkRat (440987) 500000)), ((mkRat (7641) 15625), (mkRat (440999) 500000)), ((mkRat (369923) 500000), 1), ((mkRat (314717) 1000000), (mkRat (728379) 1000000)), ((mkRat (144719) 200000), (mkRat (440987) 500000))]
theorem bittt_node_rmmppppmmpppppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox6 bittt_node_rmmppppmmpppppStage0CutData7 = some bittt_node_rmmppppmmpppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData8 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmpppppStage0CutBox8 : Box := [((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (47019) 500000), (mkRat (401737) 1000000)), ((mkRat (47019) 500000), (mkRat (401737) 1000000)), ((mkRat (36779) 200000), (mkRat (125999) 200000)), ((mkRat (11617) 62500), (mkRat (59377) 100000)), ((mkRat (202979) 500000), (mkRat (886643) 1000000)), ((mkRat (22723) 100000), (mkRat (38137) 62500)), ((mkRat (370477) 500000), 1), ((mkRat (506393) 1000000), (mkRat (440987) 500000)), ((mkRat (7641) 15625), (mkRat (440999) 500000)), ((mkRat (369923) 500000), 1), ((mkRat (314717) 1000000), (mkRat (728379) 1000000)), ((mkRat (144719) 200000), (mkRat (440987) 500000))]
theorem bittt_node_rmmppppmmpppppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox7 bittt_node_rmmppppmmpppppStage0CutData8 = some bittt_node_rmmppppmmpppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData9 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmpppppStage0CutBox9 : Box := [((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (36779) 200000), (mkRat (125999) 200000)), ((mkRat (11617) 62500), (mkRat (59377) 100000)), ((mkRat (202979) 500000), (mkRat (886643) 1000000)), ((mkRat (22723) 100000), (mkRat (38137) 62500)), ((mkRat (37081) 50000), 1), ((mkRat (506393) 1000000), (mkRat (440987) 500000)), ((mkRat (7641) 15625), (mkRat (881971) 1000000)), ((mkRat (740019) 1000000), 1), ((mkRat (314717) 1000000), (mkRat (728379) 1000000)), ((mkRat (144719) 200000), (mkRat (440987) 500000))]
theorem bittt_node_rmmppppmmpppppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox8 bittt_node_rmmppppmmpppppStage0CutData9 = some bittt_node_rmmppppmmpppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData10 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmpppppStage0CutBox10 : Box := [((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (36779) 200000), (mkRat (125999) 200000)), ((mkRat (11617) 62500), (mkRat (59377) 100000)), ((mkRat (202979) 500000), (mkRat (886643) 1000000)), ((mkRat (22723) 100000), (mkRat (38137) 62500)), ((mkRat (37081) 50000), 1), ((mkRat (50649) 100000), (mkRat (881959) 1000000)), ((mkRat (3057) 6250), (mkRat (881961) 1000000)), ((mkRat (740019) 1000000), 1), ((mkRat (314717) 1000000), (mkRat (728379) 1000000)), ((mkRat (144719) 200000), (mkRat (440987) 500000))]
theorem bittt_node_rmmppppmmpppppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox9 bittt_node_rmmppppmmpppppStage0CutData10 = some bittt_node_rmmppppmmpppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData11 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmpppppStage0CutBox11 : Box := [((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (36779) 200000), (mkRat (157489) 250000)), ((mkRat (11617) 62500), (mkRat (59377) 100000)), ((mkRat (202979) 500000), (mkRat (442683) 500000)), ((mkRat (22723) 100000), (mkRat (38137) 62500)), ((mkRat (37081) 50000), 1), ((mkRat (50649) 100000), (mkRat (881959) 1000000)), ((mkRat (3057) 6250), (mkRat (881961) 1000000)), ((mkRat (740019) 1000000), 1), ((mkRat (157403) 500000), (mkRat (728283) 1000000)), ((mkRat (144719) 200000), (mkRat (881959) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox10 bittt_node_rmmppppmmpppppStage0CutData11 = some bittt_node_rmmppppmmpppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData12 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmpppppStage0CutBox12 : Box := [((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (89189) 250000), (mkRat (197651) 200000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (18821) 200000), (mkRat (401737) 1000000)), ((mkRat (46011) 250000), (mkRat (157489) 250000)), ((mkRat (9307) 50000), (mkRat (9277) 15625)), ((mkRat (202979) 500000), (mkRat (442683) 500000)), ((mkRat (9103) 40000), (mkRat (38137) 62500)), ((mkRat (37081) 50000), 1), ((mkRat (50649) 100000), (mkRat (881959) 1000000)), ((mkRat (3057) 6250), (mkRat (881961) 1000000)), ((mkRat (740019) 1000000), 1), ((mkRat (157403) 500000), (mkRat (728283) 1000000)), ((mkRat (90453) 125000), (mkRat (881959) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox11 bittt_node_rmmppppmmpppppStage0CutData12 = some bittt_node_rmmppppmmpppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage0CutData13 : List Cut := (bittt_node_rmmppppmmpppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmpppppStage0CutBox13 : Box := [((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (18821) 200000), (mkRat (401693) 1000000)), ((mkRat (18821) 200000), (mkRat (401693) 1000000)), ((mkRat (46011) 250000), (mkRat (157489) 250000)), ((mkRat (9307) 50000), (mkRat (9277) 15625)), ((mkRat (406149) 1000000), (mkRat (442683) 500000)), ((mkRat (9103) 40000), (mkRat (24401) 40000)), ((mkRat (37081) 50000), 1), ((mkRat (50649) 100000), (mkRat (881959) 1000000)), ((mkRat (3057) 6250), (mkRat (881961) 1000000)), ((mkRat (740019) 1000000), 1), ((mkRat (157403) 500000), (mkRat (728283) 1000000)), ((mkRat (90453) 125000), (mkRat (881959) 1000000))]
theorem bittt_node_rmmppppmmpppppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0CutBox12 bittt_node_rmmppppmmpppppStage0CutData13 = some bittt_node_rmmppppmmpppppStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0.coordinate.updates = some bittt_node_rmmppppmmpppppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmpppppStage0CutData1 ++ (bittt_node_rmmppppmmpppppStage0CutData2 ++ (bittt_node_rmmppppmmpppppStage0CutData3 ++ (bittt_node_rmmppppmmpppppStage0CutData4 ++ (bittt_node_rmmppppmmpppppStage0CutData5 ++ (bittt_node_rmmppppmmpppppStage0CutData6 ++ (bittt_node_rmmppppmmpppppStage0CutData7 ++ (bittt_node_rmmppppmmpppppStage0CutData8 ++ (bittt_node_rmmppppmmpppppStage0CutData9 ++ (bittt_node_rmmppppmmpppppStage0CutData10 ++ (bittt_node_rmmppppmmpppppStage0CutData11 ++ (bittt_node_rmmppppmmpppppStage0CutData12 ++ (bittt_node_rmmppppmmpppppStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmpppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmpppppStage0CutBox13 = bittt_node_rmmppppmmpppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0Input updates = some bittt_node_rmmppppmmpppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage0Cut12_checked (bittt_node_rmmppppmmpppppStage0Cut13_checked))))))))))))))

theorem bittt_node_rmmppppmmpppppStage0Coordinate_checked :
    bittt_node_rmmppppmmpppppStage0.coordinate.check .bittt bittt_node_rmmppppmmpppppStage0Input bittt_node_rmmppppmmpppppStage0Facts5 bittt_node_rmmppppmmpppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmpppppStage0Factors_checked bittt_node_rmmppppmmpppppStage0Cuts_checked

theorem bittt_node_rmmppppmmpppppStage0_checked : bittt_node_rmmppppmmpppppStage0.check .bittt bittt_node_rmmppppmmpppppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmpppppStage0Signs_checked bittt_node_rmmppppmmpppppStage0Area_checked (bittt_node_rmmppppmmpppppStage0Records_eq ▸ bittt_node_rmmppppmmpppppStage0Coordinate_checked)

def bittt_node_rmmppppmmpppppStage1Input : Box := [((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (89189) 250000), (mkRat (246797) 250000)), ((mkRat (18821) 200000), (mkRat (401693) 1000000)), ((mkRat (18821) 200000), (mkRat (401693) 1000000)), ((mkRat (46011) 250000), (mkRat (157489) 250000)), ((mkRat (9307) 50000), (mkRat (9277) 15625)), ((mkRat (406149) 1000000), (mkRat (442683) 500000)), ((mkRat (9103) 40000), (mkRat (24401) 40000)), ((mkRat (37081) 50000), 1), ((mkRat (50649) 100000), (mkRat (881959) 1000000)), ((mkRat (3057) 6250), (mkRat (881961) 1000000)), ((mkRat (740019) 1000000), 1), ((mkRat (157403) 500000), (mkRat (728283) 1000000)), ((mkRat (90453) 125000), (mkRat (881959) 1000000))]

def bittt_node_rmmppppmmpppppStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmpppppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmpppppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmpppppStage1Facts1 : List SFact := bittt_node_rmmppppmmpppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage1Facts0
theorem bittt_node_rmmppppmmpppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts0 bittt_node_rmmppppmmpppppStage1SignData1 = some bittt_node_rmmppppmmpppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmpppppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmpppppStage1Facts2 : List SFact := bittt_node_rmmppppmmpppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage1Facts1
theorem bittt_node_rmmppppmmpppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts1 bittt_node_rmmppppmmpppppStage1SignData2 = some bittt_node_rmmppppmmpppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmpppppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmpppppStage1Facts3 : List SFact := bittt_node_rmmppppmmpppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage1Facts2
theorem bittt_node_rmmppppmmpppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts2 bittt_node_rmmppppmmpppppStage1SignData3 = some bittt_node_rmmppppmmpppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmpppppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmpppppStage1Facts4 : List SFact := bittt_node_rmmppppmmpppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage1Facts3
theorem bittt_node_rmmppppmmpppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts3 bittt_node_rmmppppmmpppppStage1SignData4 = some bittt_node_rmmppppmmpppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmpppppStage1.signs.drop 32).take 7
def bittt_node_rmmppppmmpppppStage1Facts5 : List SFact := bittt_node_rmmppppmmpppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppStage1Facts4
theorem bittt_node_rmmppppmmpppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts4 bittt_node_rmmppppmmpppppStage1SignData5 = some bittt_node_rmmppppmmpppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts0 bittt_node_rmmppppmmpppppStage1.signs = some bittt_node_rmmppppmmpppppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmpppppStage1SignData1 ++ (bittt_node_rmmppppmmpppppStage1SignData2 ++ (bittt_node_rmmppppmmpppppStage1SignData3 ++ (bittt_node_rmmppppmmpppppStage1SignData4 ++ (bittt_node_rmmppppmmpppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts0 steps = some bittt_node_rmmppppmmpppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpppppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmpppppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmpppppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmpppppStage1Signs4_checked (bittt_node_rmmppppmmpppppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmpppppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Seeds_checked : bittt_node_rmmppppmmpppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppStage1Seeds0_checked, bittt_node_rmmppppmmpppppStage1Seeds1_checked, bittt_node_rmmppppmmpppppStage1Seeds2_checked, bittt_node_rmmppppmmpppppStage1Seeds3_checked, bittt_node_rmmppppmmpppppStage1Seeds4_checked, bittt_node_rmmppppmmpppppStage1Seeds5_checked, bittt_node_rmmppppmmpppppStage1Seeds6_checked, bittt_node_rmmppppmmpppppStage1Seeds7_checked, bittt_node_rmmppppmmpppppStage1Seeds8_checked]

def bittt_node_rmmppppmmpppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (89189) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (838642733751) 1000000000000))⟩,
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
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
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
    ⟨12, false, ((mkRat (60908759209) 62500000000))⟩,
    ⟨13, false, ((mkRat (246797) 250000))⟩,
    ⟨14, false, ((mkRat (99136627321) 250000000000))⟩,
    ⟨16, false, ((mkRat (109252836351) 125000000000))⟩,
    ⟨34, false, ((mkRat (39645769959) 40000000000))⟩,
    ⟨37, false, ((mkRat (8121688499) 10000000000))⟩,
    ⟨38, false, ((mkRat (1192464203) 1250000000))⟩,
    ⟨39, false, ((mkRat (85233418137) 100000000000))⟩,
    ⟨47, false, ((mkRat (19046735171) 20000000000))⟩,
    ⟨48, false, ((mkRat (162464302401) 200000000000))⟩,
    ⟨78, false, ((mkRat (470166007) 625000000))⟩,
    ⟨79, false, ((mkRat (36125645453) 50000000000))⟩,
    ⟨134, false, ((mkRat (748749068143) 1000000000000))⟩,
    ⟨347, false, ((mkRat (71371299933) 100000000000))⟩,
    ⟨357, false, ((mkRat (80356774803) 125000000000))⟩,
    ⟨458, false, ((mkRat (2003764013) 3125000000))⟩,
    ⟨49, false, ((mkRat (580337) 1000000))⟩,
    ⟨35, true, ((mkRat (62621) 500000))⟩,
    ⟨45, true, ((mkRat (3759) 31250))⟩,
    ⟨36, true, ((mkRat (148477) 1000000))⟩,
    ⟨49, true, ((mkRat (19971) 100000))⟩,
    ⟨379, true, ((mkRat (38981) 250000))⟩,
    ⟨146, true, ((mkRat (35841) 250000))⟩,
    ⟨456, true, ((mkRat (24413) 200000))⟩,
    ⟨579, true, ((mkRat (30999) 250000))⟩,
    ⟨679, true, ((mkRat (3833) 40000))⟩,
    ⟨578, true, ((mkRat (65447) 500000))⟩,
    ⟨389, true, ((mkRat (16279) 100000))⟩,
    ⟨37, true, ((mkRat (334477) 1000000))⟩,
    ⟨46, true, ((mkRat (335353) 1000000))⟩,
    ⟨79, false, ((mkRat (659627) 1000000))⟩,
    ⟨48, true, ((mkRat (38571) 100000))⟩,
    ⟨78, true, ((mkRat (158447) 500000))⟩,
    ⟨79, true, ((mkRat (77499) 250000))⟩,
    ⟨134, true, ((mkRat (82341) 250000))⟩,
    ⟨347, true, ((mkRat (85481) 250000))⟩,
    ⟨348, true, ((mkRat (34879) 100000))⟩,
    ⟨467, true, ((mkRat (11273) 40000))⟩,
    ⟨356, true, ((mkRat (49147) 500000))⟩,
    ⟨459, true, ((mkRat (52177) 500000))⟩,
    ⟨368, true, ((mkRat (14671) 125000))⟩,
    ⟨578, true, ((mkRat (10393) 62500))⟩,
    ⟨146, true, ((mkRat (17037) 100000))⟩,
    ⟨678, true, ((mkRat (117429) 1000000))⟩,
    ⟨49, false, ((mkRat (549341) 1000000))⟩,
    ⟨358, false, ((mkRat (353301) 500000))⟩,
    ⟨457, false, ((mkRat (176343) 250000))⟩,
    ⟨35, true, ((mkRat (145003) 1000000))⟩,
    ⟨16, false, ((mkRat (791211) 1000000))⟩,
    ⟨46, false, ((mkRat (733379) 1000000))⟩,
    ⟨39, false, ((mkRat (838673) 1000000))⟩,
    ⟨689, true, ((mkRat (12887) 125000))⟩,
    ⟨467, false, ((mkRat (150027) 250000))⟩,
    ⟨379, true, ((mkRat (156081) 1000000))⟩,
    ⟨679, true, ((mkRat (62181) 500000))⟩,
    ⟨79, false, ((mkRat (321377) 500000))⟩,
    ⟨78, true, ((mkRat (11009) 31250))⟩,
    ⟨134, true, ((mkRat (35637) 100000))⟩,
    ⟨345, true, ((mkRat (313359) 1000000))⟩,
    ⟨347, true, ((mkRat (342081) 1000000))⟩,
    ⟨357, true, ((mkRat (142147) 500000))⟩,
    ⟨359, true, ((mkRat (142147) 500000))⟩,
    ⟨458, true, ((mkRat (145177) 500000))⟩,
    ⟨467, true, ((mkRat (155181) 500000))⟩,
    ⟨468, true, ((mkRat (36137) 125000))⟩,
    ⟨45, true, ((mkRat (4387) 31250))⟩,
    ⟨35, true, ((mkRat (14881) 100000))⟩,
    ⟨379, true, ((mkRat (16997) 100000))⟩,
    ⟨456, true, ((mkRat (130523) 1000000))⟩,
    ⟨568, true, ((mkRat (26217) 250000))⟩,
    ⟨579, true, ((mkRat (14927) 100000))⟩,
    ⟨578, true, ((mkRat (44051) 250000))⟩,
    ⟨389, true, ((mkRat (3379) 20000))⟩,
    ⟨46, true, ((mkRat (363907) 1000000))⟩,
    ⟨78, true, ((mkRat (90551) 250000))⟩,
    ⟨79, true, ((mkRat (33527) 100000))⟩,
    ⟨345, true, ((mkRat (321817) 1000000))⟩,
    ⟨347, true, ((mkRat (35597) 100000))⟩,
    ⟨348, true, ((mkRat (7099) 20000))⟩,
    ⟨358, true, ((mkRat (32053) 100000))⟩,
    ⟨459, true, ((mkRat (52771) 500000))⟩,
    ⟨368, true, ((mkRat (118291) 1000000))⟩,
    ⟨45, true, ((mkRat (141923) 1000000))⟩,
    ⟨578, true, ((mkRat (92127) 500000))⟩,
    ⟨146, true, ((mkRat (90307) 500000))⟩,
    ⟨678, true, ((mkRat (122851) 1000000))⟩,
    ⟨49, false, ((mkRat (524067) 1000000))⟩,
    ⟨345, false, ((mkRat (319683) 500000))⟩,
    ⟨36, true, ((mkRat (6023) 40000))⟩,
    ⟨367, true, ((mkRat (48039) 500000))⟩,
    ⟨689, true, ((mkRat (103987) 1000000))⟩,
    ⟨467, false, ((mkRat (600097) 1000000))⟩,
    ⟨679, true, ((mkRat (129439) 1000000))⟩,
    ⟨79, false, ((mkRat (160687) 250000))⟩,
    ⟨37, true, ((mkRat (339653) 1000000))⟩,
    ⟨78, true, ((mkRat (185127) 500000))⟩,
    ⟨134, true, ((mkRat (183307) 500000))⟩,
    ⟨357, true, ((mkRat (71843) 250000))⟩,
    ⟨458, true, ((mkRat (145771) 500000))⟩,
    ⟨467, true, ((mkRat (315439) 1000000))⟩,
    ⟨468, true, ((mkRat (289987) 1000000))⟩,
    ⟨35, true, ((mkRat (3739) 25000))⟩,
    ⟨36, true, ((mkRat (37671) 250000))⟩,
    ⟨367, true, ((mkRat (3861) 40000))⟩,
    ⟨379, true, ((mkRat (45663) 250000))⟩,
    ⟨456, true, ((mkRat (32873) 250000))⟩,
    ⟨568, true, ((mkRat (107911) 1000000))⟩,
    ⟨579, true, ((mkRat (156161) 1000000))⟩,
    ⟨578, true, ((mkRat (46731) 250000))⟩,
    ⟨389, true, ((mkRat (85153) 500000))⟩,
    ⟨37, true, ((mkRat (340209) 1000000))⟩,
    ⟨46, true, ((mkRat (73283) 200000))⟩,
    ⟨78, true, ((mkRat (93231) 250000))⟩,
    ⟨79, true, ((mkRat (342161) 1000000))⟩,
    ⟨347, true, ((mkRat (92163) 250000))⟩,
    ⟨348, true, ((mkRat (178153) 500000))⟩,
    ⟨357, true, ((mkRat (287819) 1000000))⟩,
    ⟨356, true, ((mkRat (12313) 125000))⟩,
    ⟨368, true, ((mkRat (119287) 1000000))⟩,
    ⟨578, true, ((mkRat (11743) 62500))⟩,
    ⟨146, true, ((mkRat (92011) 500000))⟩,
    ⟨678, true, ((mkRat (3101) 25000))⟩,
    ⟨49, false, ((mkRat (64647) 125000))⟩,
    ⟨35, true, ((mkRat (3741) 25000))⟩,
    ⟨345, false, ((mkRat (79691) 125000))⟩,
    ⟨36, true, ((mkRat (75703) 500000))⟩,
    ⟨367, true, ((mkRat (49473) 500000))⟩,
    ⟨689, true, ((mkRat (104183) 1000000))⟩,
    ⟨467, false, ((mkRat (119969) 200000))⟩,
    ⟨679, true, ((mkRat (130371) 1000000))⟩,
    ⟨79, false, ((mkRat (321309) 500000))⟩,
    ⟨37, true, ((mkRat (42919) 125000))⟩,
    ⟨78, true, ((mkRat (5842) 15625))⟩,
    ⟨134, true, ((mkRat (185011) 500000))⟩,
    ⟨345, true, ((mkRat (80749) 250000))⟩,
    ⟨357, true, ((mkRat (5809) 20000))⟩,
    ⟨359, true, ((mkRat (35563) 125000))⟩,
    ⟨467, true, ((mkRat (316371) 1000000))⟩,
    ⟨468, true, ((mkRat (290183) 1000000))⟩,
    ⟨45, true, ((mkRat (142259) 1000000))⟩,
    ⟨35, true, ((mkRat (75063) 500000))⟩,
    ⟨36, true, ((mkRat (151477) 1000000))⟩,
    ⟨367, true, ((mkRat (99329) 1000000))⟩,
    ⟨379, true, ((mkRat (7453) 40000))⟩,
    ⟨456, true, ((mkRat (65903) 500000))⟩,
    ⟨568, true, ((mkRat (21711) 200000))⟩,
    ⟨579, true, ((mkRat (4937) 31250))⟩,
    ⟨578, true, ((mkRat (94933) 500000))⟩,
    ⟨389, true, ((mkRat (34309) 200000))⟩,
    ⟨37, true, ((mkRat (171903) 500000))⟩,
    ⟨46, true, ((mkRat (73413) 200000))⟩,
    ⟨78, true, ((mkRat (187933) 500000))⟩,
    ⟨79, true, ((mkRat (21499) 62500))⟩,
    ⟨347, true, ((mkRat (14893) 40000))⟩,
    ⟨348, true, ((mkRat (71509) 200000))⟩,
    ⟨357, true, ((mkRat (290833) 1000000))⟩,
    ⟨356, true, ((mkRat (4929) 50000))⟩,
    ⟨368, true, ((mkRat (59881) 500000))⟩,
    ⟨146, true, ((mkRat (46289) 250000))⟩,
    ⟨678, true, ((mkRat (62183) 500000))⟩,
    ⟨49, false, ((mkRat (515353) 1000000))⟩,
    ⟨35, true, ((mkRat (150191) 1000000))⟩,
    ⟨345, false, ((mkRat (25477) 40000))⟩,
    ⟨36, true, ((mkRat (15173) 100000))⟩,
    ⟨367, true, ((mkRat (25023) 250000))⟩,
    ⟨689, true, ((mkRat (52181) 500000))⟩,
    ⟨467, false, ((mkRat (599753) 1000000))⟩,
    ⟨679, true, ((mkRat (408) 3125))⟩,
    ⟨79, false, ((mkRat (64257) 100000))⟩,
    ⟨37, true, ((mkRat (172411) 500000))⟩,
    ⟨134, true, ((mkRat (92789) 250000))⟩,
    ⟨345, true, ((mkRat (161693) 500000))⟩,
    ⟨357, true, ((mkRat (36459) 125000))⟩,
    ⟨359, true, ((mkRat (14229) 50000))⟩,
    ⟨467, true, ((mkRat (3957) 12500))⟩,
    ⟨468, true, ((mkRat (145181) 500000))⟩,
    ⟨45, true, ((mkRat (71241) 500000))⟩,
    ⟨35, true, ((mkRat (3007) 20000))⟩,
    ⟨36, true, ((mkRat (75877) 500000))⟩,
    ⟨367, true, ((mkRat (50107) 500000))⟩,
    ⟨379, true, ((mkRat (187313) 1000000))⟩,
    ⟨456, true, ((mkRat (32979) 250000))⟩,
    ⟨568, true, ((mkRat (108889) 1000000))⟩,
    ⟨579, true, ((mkRat (158819) 1000000))⟩,
    ⟨578, true, ((mkRat (2389) 12500))⟩,
    ⟨389, true, ((mkRat (171903) 1000000))⟩,
    ⟨37, true, ((mkRat (43121) 125000))⟩,
    ⟨46, true, ((mkRat (183699) 500000))⟩,
    ⟨78, true, ((mkRat (2357) 6250))⟩,
    ⟨79, true, ((mkRat (344819) 1000000))⟩,
    ⟨347, true, ((mkRat (373313) 1000000))⟩,
    ⟨348, true, ((mkRat (357903) 1000000))⟩,
    ⟨357, true, ((mkRat (145897) 500000))⟩,
    ⟨356, true, ((mkRat (49303) 500000))⟩,
    ⟨368, true, ((mkRat (119917) 1000000))⟩,
    ⟨146, true, ((mkRat (185533) 1000000))⟩,
    ⟨678, true, ((mkRat (24901) 200000))⟩,
    ⟨49, false, ((mkRat (257259) 500000))⟩,
    ⟨35, true, ((mkRat (150371) 1000000))⟩,
    ⟨345, false, ((mkRat (127351) 200000))⟩,
    ⟨36, true, ((mkRat (151831) 1000000))⟩,
    ⟨367, true, ((mkRat (100427) 1000000))⟩,
    ⟨689, true, ((mkRat (52207) 500000))⟩,
    ⟨467, false, ((mkRat (299861) 500000))⟩,
    ⟨679, true, ((mkRat (13061) 100000))⟩,
    ⟨79, false, ((mkRat (321277) 500000))⟩,
    ⟨37, true, ((mkRat (172629) 500000))⟩,
    ⟨134, true, ((mkRat (371533) 1000000))⟩,
    ⟨345, true, ((mkRat (161761) 500000))⟩,
    ⟨357, true, ((mkRat (292033) 1000000))⟩,
    ⟨359, true, ((mkRat (142303) 500000))⟩,
    ⟨467, true, ((mkRat (31661) 100000))⟩,
    ⟨468, true, ((mkRat (145207) 500000))⟩,
    ⟨45, true, ((mkRat (71277) 500000))⟩,
    ⟨35, true, ((mkRat (9401) 62500))⟩,
    ⟨36, true, ((mkRat (75919) 500000))⟩,
    ⟨367, true, ((mkRat (50231) 500000))⟩,
    ⟨379, true, ((mkRat (23471) 125000))⟩,
    ⟨456, true, ((mkRat (65977) 500000))⟩,
    ⟨568, true, ((mkRat (109083) 1000000))⟩,
    ⟨579, true, ((mkRat (159283) 1000000))⟩,
    ⟨578, true, ((mkRat (191707) 1000000))⟩,
    ⟨389, true, ((mkRat (43) 250))⟩,
    ⟨37, true, ((mkRat (3453) 10000))⟩,
    ⟨46, true, ((mkRat (91877) 250000))⟩,
    ⟨78, true, ((mkRat (377707) 1000000))⟩,
    ⟨79, true, ((mkRat (345283) 1000000))⟩,
    ⟨347, true, ((mkRat (46721) 125000))⟩,
    ⟨348, true, ((mkRat (179) 500))⟩,
    ⟨357, true, ((mkRat (73017) 250000))⟩,
    ⟨356, true, ((mkRat (49307) 500000))⟩,
    ⟨368, true, ((mkRat (59981) 500000))⟩,
    ⟨146, true, ((mkRat (185659) 1000000))⟩,
    ⟨678, true, ((mkRat (124571) 1000000))⟩,
    ⟨49, false, ((mkRat (257027) 500000))⟩,
    ⟨35, true, ((mkRat (75211) 500000))⟩,
    ⟨345, false, ((mkRat (636681) 1000000))⟩,
    ⟨36, true, ((mkRat (151867) 1000000))⟩,
    ⟨367, true, ((mkRat (50277) 500000))⟩,
    ⟨689, true, ((mkRat (26107) 250000))⟩,
    ⟨467, false, ((mkRat (18741) 31250))⟩,
    ⟨679, true, ((mkRat (32657) 250000))⟩,
    ⟨79, false, ((mkRat (642549) 1000000))⟩,
    ⟨37, true, ((mkRat (345421) 1000000))⟩,
    ⟨134, true, ((mkRat (371659) 1000000))⟩,
    ⟨345, true, ((mkRat (20223) 62500))⟩,
    ⟨357, true, ((mkRat (36521) 125000))⟩,
    ⟨359, true, ((mkRat (142307) 500000))⟩,
    ⟨467, true, ((mkRat (79157) 250000))⟩,
    ⟨468, true, ((mkRat (72607) 250000))⟩,
    ⟨45, true, ((mkRat (5703) 40000))⟩,
    ⟨35, true, ((mkRat (150441) 1000000))⟩,
    ⟨36, true, ((mkRat (15187) 100000))⟩,
    ⟨367, true, ((mkRat (100569) 1000000))⟩,
    ⟨379, true, ((mkRat (188021) 1000000))⟩,
    ⟨456, true, ((mkRat (65983) 500000))⟩,
    ⟨568, true, ((mkRat (109171) 1000000))⟩,
    ⟨579, true, ((mkRat (159499) 1000000))⟩,
    ⟨578, true, ((mkRat (5999) 31250))⟩,
    ⟨389, true, ((mkRat (43011) 250000))⟩,
    ⟨37, true, ((mkRat (345439) 1000000))⟩,
    ⟨46, true, ((mkRat (367541) 1000000))⟩,
    ⟨78, true, ((mkRat (23623) 62500))⟩,
    ⟨79, true, ((mkRat (345499) 1000000))⟩,
    ⟨347, true, ((mkRat (374021) 1000000))⟩,
    ⟨348, true, ((mkRat (89511) 250000))⟩,
    ⟨357, true, ((mkRat (292183) 1000000))⟩,
    ⟨356, true, ((mkRat (98617) 1000000))⟩,
    ⟨368, true, ((mkRat (5999) 50000))⟩,
    ⟨146, true, ((mkRat (185701) 1000000))⟩,
    ⟨678, true, ((mkRat (124599) 1000000))⟩,
    ⟨49, false, ((mkRat (256919) 500000))⟩,
    ⟨35, true, ((mkRat (37611) 250000))⟩,
    ⟨345, false, ((mkRat (636641) 1000000))⟩,
    ⟨36, true, ((mkRat (37971) 250000))⟩,
    ⟨367, true, ((mkRat (50309) 500000))⟩,
    ⟨689, true, ((mkRat (20887) 200000))⟩,
    ⟨467, false, ((mkRat (149927) 250000))⟩,
    ⟨679, true, ((mkRat (32659) 250000))⟩,
    ⟨79, false, ((mkRat (642547) 1000000))⟩,
    ⟨37, true, ((mkRat (172751) 500000))⟩,
    ⟨134, true, ((mkRat (371701) 1000000))⟩,
    ⟨345, true, ((mkRat (323583) 1000000))⟩,
    ⟨357, true, ((mkRat (58447) 200000))⟩,
    ⟨359, true, ((mkRat (284617) 1000000))⟩,
    ⟨467, true, ((mkRat (79159) 250000))⟩,
    ⟨468, true, ((mkRat (58087) 200000))⟩,
    ⟨45, true, ((mkRat (17823) 125000))⟩,
    ⟨35, true, ((mkRat (150453) 1000000))⟩,
    ⟨234, true, ((mkRat (138859) 1000000))⟩,
    ⟨36, true, ((mkRat (30377) 200000))⟩,
    ⟨368, true, ((mkRat (59993) 500000))⟩,
    ⟨367, true, ((mkRat (50313) 500000))⟩,
    ⟨379, true, ((mkRat (188139) 1000000))⟩,
    ⟨456, true, ((mkRat (13197) 100000))⟩,
    ⟨568, true, ((mkRat (109209) 1000000))⟩,
    ⟨579, true, ((mkRat (39899) 250000))⟩,
    ⟨578, true, ((mkRat (192087) 1000000))⟩,
    ⟨389, true, ((mkRat (172069) 1000000))⟩,
    ⟨37, true, ((mkRat (345511) 1000000))⟩,
    ⟨46, true, ((mkRat (183777) 500000))⟩,
    ⟨78, true, ((mkRat (378087) 1000000))⟩,
    ⟨79, true, ((mkRat (86399) 250000))⟩,
    ⟨347, true, ((mkRat (374139) 1000000))⟩,
    ⟨348, true, ((mkRat (358069) 1000000))⟩,
    ⟨357, true, ((mkRat (292243) 1000000))⟩,
    ⟨358, true, ((mkRat (81953) 250000))⟩,
    ⟨356, true, ((mkRat (98619) 1000000))⟩,
    ⟨368, true, ((mkRat (119989) 1000000))⟩,
    ⟨45, true, ((mkRat (35647) 250000))⟩,
    ⟨146, true, ((mkRat (37143) 200000))⟩,
    ⟨678, true, ((mkRat (124613) 1000000))⟩,
    ⟨235, true, ((mkRat (19763) 200000))⟩,
    ⟨49, false, ((mkRat (513741) 1000000))⟩,
    ⟨35, true, ((mkRat (30091) 200000))⟩,
    ⟨345, false, ((mkRat (636623) 1000000))⟩,
    ⟨36, true, ((mkRat (37973) 250000))⟩,
    ⟨367, true, ((mkRat (100649) 1000000))⟩,
    ⟨689, true, ((mkRat (52219) 500000))⟩,
    ⟨467, false, ((mkRat (299853) 500000))⟩,
    ⟨679, true, ((mkRat (130639) 1000000))⟩,
    ⟨79, false, ((mkRat (321273) 500000))⟩,
    ⟨37, true, ((mkRat (345541) 1000000))⟩,
    ⟨134, true, ((mkRat (74343) 200000))⟩,
    ⟨345, true, ((mkRat (323589) 1000000))⟩,
    ⟨357, true, ((mkRat (73067) 250000))⟩,
    ⟨359, true, ((mkRat (284619) 1000000))⟩,
    ⟨467, true, ((mkRat (316639) 1000000))⟩,
    ⟨468, true, ((mkRat (145219) 500000))⟩,
    ⟨35, true, ((mkRat (150459) 1000000))⟩,
    ⟨36, true, ((mkRat (151893) 1000000))⟩,
    ⟨368, true, ((mkRat (14999) 125000))⟩,
    ⟨367, true, ((mkRat (100653) 1000000))⟩,
    ⟨379, true, ((mkRat (5881) 31250))⟩,
    ⟨456, true, ((mkRat (131973) 1000000))⟩,
    ⟨568, true, ((mkRat (109227) 1000000))⟩,
    ⟨579, true, ((mkRat (159641) 1000000))⟩,
    ⟨245, true, ((mkRat (123333) 1000000))⟩,
    ⟨578, true, ((mkRat (192141) 1000000))⟩,
    ⟨389, true, ((mkRat (2151) 12500))⟩,
    ⟨78, true, ((mkRat (378141) 1000000))⟩,
    ⟨79, true, ((mkRat (345641) 1000000))⟩,
    ⟨347, true, ((mkRat (23387) 62500))⟩,
    ⟨357, true, ((mkRat (18267) 62500))⟩,
    ⟨358, true, ((mkRat (163919) 500000))⟩,
    ⟨356, true, ((mkRat (4931) 50000))⟩,
    ⟨45, true, ((mkRat (14259) 100000))⟩,
    ⟨146, true, ((mkRat (185719) 1000000))⟩,
    ⟨678, true, ((mkRat (124619) 1000000))⟩,
    ⟨49, false, ((mkRat (16053) 31250))⟩,
    ⟨345, false, ((mkRat (127323) 200000))⟩,
    ⟨367, true, ((mkRat (100663) 1000000))⟩,
    ⟨689, true, ((mkRat (2611) 25000))⟩,
    ⟨679, true, ((mkRat (1633) 12500))⟩,
    ⟨24, true, ((mkRat (358923) 1000000))⟩,
    ⟨134, true, ((mkRat (371719) 1000000))⟩,
    ⟨345, true, ((mkRat (323593) 1000000))⟩,
    ⟨357, true, ((mkRat (292283) 1000000))⟩,
    ⟨359, true, ((mkRat (14231) 50000))⟩,
    ⟨467, true, ((mkRat (1979) 6250))⟩,
    ⟨468, true, ((mkRat (7261) 25000))⟩,
    ⟨367, true, ((mkRat (20133) 200000))⟩,
    ⟨379, true, ((mkRat (188217) 1000000))⟩,
    ⟨456, true, ((mkRat (65987) 500000))⟩,
    ⟨568, true, ((mkRat (21847) 200000))⟩,
    ⟨579, true, ((mkRat (79831) 500000))⟩,
    ⟨389, true, ((mkRat (86043) 500000))⟩,
    ⟨68, true, ((mkRat (59047) 200000))⟩,
    ⟨347, true, ((mkRat (374217) 1000000))⟩,
    ⟨348, true, ((mkRat (179043) 500000))⟩,
    ⟨357, true, ((mkRat (58457) 200000))⟩,
    ⟨457, true, ((mkRat (89551) 250000))⟩,
    ⟨13, true, ((mkRat (358923) 1000000))⟩,
    ⟨345, false, ((mkRat (636611) 1000000))⟩,
    ⟨367, true, ((mkRat (10067) 100000))⟩]
theorem bittt_node_rmmppppmmpppppStage1Records_eq : bittt_node_rmmppppmmpppppStage1Records = bittt_node_rmmppppmmpppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmpppppStage1Area0_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area1_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area2_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area3_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area4_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area5_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area6_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area7_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area8_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area9_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area10_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area11_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area12_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area13_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area14_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area15_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area16_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area17_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area18_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area19_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area20_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area21_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area22_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area23_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area24_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area25_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area26_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area27_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area28_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area29_checked :
    bittt_node_rmmppppmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records (348,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Area_checked :
    bittt_node_rmmppppmmpppppStage1.area.check .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmpppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 11)] bittt_node_rmmppppmmpppppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmpppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppStage1Area0_checked, bittt_node_rmmppppmmpppppStage1Area1_checked, bittt_node_rmmppppmmpppppStage1Area2_checked, bittt_node_rmmppppmmpppppStage1Area3_checked, bittt_node_rmmppppmmpppppStage1Area4_checked, bittt_node_rmmppppmmpppppStage1Area5_checked, bittt_node_rmmppppmmpppppStage1Area6_checked, bittt_node_rmmppppmmpppppStage1Area7_checked, bittt_node_rmmppppmmpppppStage1Area8_checked, bittt_node_rmmppppmmpppppStage1Area9_checked, bittt_node_rmmppppmmpppppStage1Area10_checked, bittt_node_rmmppppmmpppppStage1Area11_checked, bittt_node_rmmppppmmpppppStage1Area12_checked, bittt_node_rmmppppmmpppppStage1Area13_checked, bittt_node_rmmppppmmpppppStage1Area14_checked, bittt_node_rmmppppmmpppppStage1Area15_checked, bittt_node_rmmppppmmpppppStage1Area16_checked, bittt_node_rmmppppmmpppppStage1Area17_checked, bittt_node_rmmppppmmpppppStage1Area18_checked, bittt_node_rmmppppmmpppppStage1Area19_checked, bittt_node_rmmppppmmpppppStage1Area20_checked, bittt_node_rmmppppmmpppppStage1Area21_checked, bittt_node_rmmppppmmpppppStage1Area22_checked, bittt_node_rmmppppmmpppppStage1Area23_checked, bittt_node_rmmppppmmpppppStage1Area24_checked, bittt_node_rmmppppmmpppppStage1Area25_checked, bittt_node_rmmppppmmpppppStage1Area26_checked, bittt_node_rmmppppmmpppppStage1Area27_checked, bittt_node_rmmppppmmpppppStage1Area28_checked, bittt_node_rmmppppmmpppppStage1Area29_checked]

theorem bittt_node_rmmppppmmpppppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmpppppStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Factors_checked : bittt_node_rmmppppmmpppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppStage1Factors0_checked, bittt_node_rmmppppmmpppppStage1Factors1_checked, bittt_node_rmmppppmmpppppStage1Factors2_checked, bittt_node_rmmppppmmpppppStage1Factors3_checked]

def bittt_node_rmmppppmmpppppStage1CutData1 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmpppppStage1CutBox1 : Box := [((mkRat (358923) 1000000), (mkRat (246797) 250000)), ((mkRat (358923) 1000000), (mkRat (246797) 250000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (18821) 200000), (mkRat (401693) 1000000)), ((mkRat (46011) 250000), (mkRat (157489) 250000)), ((mkRat (9307) 50000), (mkRat (9277) 15625)), ((mkRat (406149) 1000000), (mkRat (442683) 500000)), ((mkRat (9103) 40000), (mkRat (24401) 40000)), ((mkRat (741663) 1000000), 1), ((mkRat (50649) 100000), (mkRat (881959) 1000000)), ((mkRat (3057) 6250), (mkRat (881961) 1000000)), ((mkRat (370039) 500000), 1), ((mkRat (157403) 500000), (mkRat (728283) 1000000)), ((mkRat (90453) 125000), (mkRat (881959) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1CutData1 = some bittt_node_rmmppppmmpppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData2 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmpppppStage1CutBox2 : Box := [((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (358923) 1000000), (mkRat (246797) 250000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (46011) 250000), (mkRat (157489) 250000)), ((mkRat (9307) 50000), (mkRat (9277) 15625)), ((mkRat (406149) 1000000), (mkRat (442683) 500000)), ((mkRat (9103) 40000), (mkRat (24401) 40000)), ((mkRat (741663) 1000000), 1), ((mkRat (253671) 500000), (mkRat (881959) 1000000)), ((mkRat (244767) 500000), (mkRat (881943) 1000000)), ((mkRat (370039) 500000), 1), ((mkRat (157403) 500000), (mkRat (728283) 1000000)), ((mkRat (90453) 125000), (mkRat (881959) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox1 bittt_node_rmmppppmmpppppStage1CutData2 = some bittt_node_rmmppppmmpppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData3 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmpppppStage1CutBox3 : Box := [((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (358923) 1000000), (mkRat (246797) 250000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (46011) 250000), (mkRat (157239) 250000)), ((mkRat (9307) 50000), (mkRat (9277) 15625)), ((mkRat (406149) 1000000), (mkRat (442021) 500000)), ((mkRat (9103) 40000), (mkRat (24401) 40000)), ((mkRat (741663) 1000000), 1), ((mkRat (253671) 500000), (mkRat (881941) 1000000)), ((mkRat (244767) 500000), (mkRat (881943) 1000000)), ((mkRat (370039) 500000), 1), ((mkRat (314937) 1000000), (mkRat (728283) 1000000)), ((mkRat (90453) 125000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox2 bittt_node_rmmppppmmpppppStage1CutData3 = some bittt_node_rmmppppmmpppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData4 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmpppppStage1CutBox4 : Box := [((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (358923) 1000000), (mkRat (246797) 250000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (36847) 200000), (mkRat (157239) 250000)), ((mkRat (186373) 1000000), (mkRat (9277) 15625)), ((mkRat (406149) 1000000), (mkRat (442021) 500000)), ((mkRat (45627) 200000), (mkRat (24401) 40000)), ((mkRat (741663) 1000000), 1), ((mkRat (253671) 500000), (mkRat (881941) 1000000)), ((mkRat (244767) 500000), (mkRat (881943) 1000000)), ((mkRat (370039) 500000), 1), ((mkRat (314937) 1000000), (mkRat (727981) 1000000)), ((mkRat (180917) 250000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox3 bittt_node_rmmppppmmpppppStage1CutData4 = some bittt_node_rmmppppmmpppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData5 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmpppppStage1CutBox5 : Box := [((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (47103) 500000), (mkRat (200813) 500000)), ((mkRat (47103) 500000), (mkRat (401693) 1000000)), ((mkRat (36847) 200000), (mkRat (157239) 250000)), ((mkRat (186373) 1000000), (mkRat (74101) 125000)), ((mkRat (203457) 500000), (mkRat (442021) 500000)), ((mkRat (45627) 200000), (mkRat (609771) 1000000)), ((mkRat (741663) 1000000), 1), ((mkRat (253671) 500000), (mkRat (881941) 1000000)), ((mkRat (244767) 500000), (mkRat (881943) 1000000)), ((mkRat (370039) 500000), 1), ((mkRat (314937) 1000000), (mkRat (727981) 1000000)), ((mkRat (180917) 250000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox4 bittt_node_rmmppppmmpppppStage1CutData5 = some bittt_node_rmmppppmmpppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData6 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmpppppStage1CutBox6 : Box := [((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (36847) 200000), (mkRat (157239) 250000)), ((mkRat (186373) 1000000), (mkRat (74101) 125000)), ((mkRat (203457) 500000), (mkRat (442021) 500000)), ((mkRat (45627) 200000), (mkRat (609771) 1000000)), ((mkRat (370897) 500000), 1), ((mkRat (253671) 500000), (mkRat (881941) 1000000)), ((mkRat (244767) 500000), (mkRat (881943) 1000000)), ((mkRat (740133) 1000000), 1), ((mkRat (314937) 1000000), (mkRat (727981) 1000000)), ((mkRat (180917) 250000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox5 bittt_node_rmmppppmmpppppStage1CutData6 = some bittt_node_rmmppppmmpppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData7 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmpppppStage1CutBox7 : Box := [((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (36847) 200000), (mkRat (31447) 50000)), ((mkRat (186373) 1000000), (mkRat (74101) 125000)), ((mkRat (203457) 500000), (mkRat (441837) 500000)), ((mkRat (45627) 200000), (mkRat (609771) 1000000)), ((mkRat (370897) 500000), 1), ((mkRat (507391) 1000000), (mkRat (881941) 1000000)), ((mkRat (489581) 1000000), (mkRat (881943) 1000000)), ((mkRat (740133) 1000000), 1), ((mkRat (314937) 1000000), (mkRat (727981) 1000000)), ((mkRat (180917) 250000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox6 bittt_node_rmmppppmmpppppStage1CutData7 = some bittt_node_rmmppppmmpppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData8 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmpppppStage1CutBox8 : Box := [((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (358923) 1000000), (mkRat (19737) 20000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (23037) 125000), (mkRat (31447) 50000)), ((mkRat (186479) 1000000), (mkRat (74101) 125000)), ((mkRat (203457) 500000), (mkRat (441837) 500000)), ((mkRat (228269) 1000000), (mkRat (609771) 1000000)), ((mkRat (370897) 500000), 1), ((mkRat (507391) 1000000), (mkRat (881941) 1000000)), ((mkRat (489581) 1000000), (mkRat (881943) 1000000)), ((mkRat (740133) 1000000), 1), ((mkRat (157487) 500000), (mkRat (72797) 100000)), ((mkRat (180917) 250000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox7 bittt_node_rmmppppmmpppppStage1CutData8 = some bittt_node_rmmppppmmpppppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData9 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmpppppStage1CutBox9 : Box := [((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (94239) 1000000), (mkRat (200813) 500000)), ((mkRat (23037) 125000), (mkRat (31447) 50000)), ((mkRat (186479) 1000000), (mkRat (592789) 1000000)), ((mkRat (406991) 1000000), (mkRat (441837) 500000)), ((mkRat (228269) 1000000), (mkRat (609661) 1000000)), ((mkRat (370897) 500000), 1), ((mkRat (507391) 1000000), (mkRat (881941) 1000000)), ((mkRat (489581) 1000000), (mkRat (881943) 1000000)), ((mkRat (740133) 1000000), 1), ((mkRat (157487) 500000), (mkRat (72797) 100000)), ((mkRat (361841) 500000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox8 bittt_node_rmmppppmmpppppStage1CutData9 = some bittt_node_rmmppppmmpppppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData10 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmpppppStage1CutBox10 : Box := [((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (94239) 1000000), (mkRat (100401) 250000)), ((mkRat (23037) 125000), (mkRat (31447) 50000)), ((mkRat (186479) 1000000), (mkRat (592789) 1000000)), ((mkRat (406991) 1000000), (mkRat (441837) 500000)), ((mkRat (228269) 1000000), (mkRat (609661) 1000000)), ((mkRat (92727) 125000), 1), ((mkRat (507391) 1000000), (mkRat (881941) 1000000)), ((mkRat (489581) 1000000), (mkRat (881943) 1000000)), ((mkRat (740143) 1000000), 1), ((mkRat (157487) 500000), (mkRat (72797) 100000)), ((mkRat (361841) 500000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox9 bittt_node_rmmppppmmpppppStage1CutData10 = some bittt_node_rmmppppmmpppppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData11 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmpppppStage1CutBox11 : Box := [((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (23037) 125000), (mkRat (31447) 50000)), ((mkRat (186479) 1000000), (mkRat (592789) 1000000)), ((mkRat (406991) 1000000), (mkRat (883587) 1000000)), ((mkRat (228269) 1000000), (mkRat (609661) 1000000)), ((mkRat (92727) 125000), 1), ((mkRat (507407) 1000000), (mkRat (881941) 1000000)), ((mkRat (489597) 1000000), (mkRat (881943) 1000000)), ((mkRat (740143) 1000000), 1), ((mkRat (157487) 500000), (mkRat (72797) 100000)), ((mkRat (361841) 500000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox10 bittt_node_rmmppppmmpppppStage1CutData11 = some bittt_node_rmmppppmmpppppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData12 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmpppppStage1CutBox12 : Box := [((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (358923) 1000000), (mkRat (123341) 125000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (46079) 250000), (mkRat (31447) 50000)), ((mkRat (186513) 1000000), (mkRat (592789) 1000000)), ((mkRat (406991) 1000000), (mkRat (883587) 1000000)), ((mkRat (114157) 500000), (mkRat (38103) 62500)), ((mkRat (92727) 125000), 1), ((mkRat (507407) 1000000), (mkRat (881941) 1000000)), ((mkRat (489597) 1000000), (mkRat (881943) 1000000)), ((mkRat (740143) 1000000), 1), ((mkRat (157493) 500000), (mkRat (72797) 100000)), ((mkRat (361841) 500000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox11 bittt_node_rmmppppmmpppppStage1CutData12 = some bittt_node_rmmppppmmpppppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmpppppStage1CutData13 : List Cut := (bittt_node_rmmppppmmpppppStage1.coordinate.updates.drop 60).take 2
def bittt_node_rmmppppmmpppppStage1CutBox13 : Box := [((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (46079) 250000), (mkRat (31447) 50000)), ((mkRat (186513) 1000000), (mkRat (592789) 1000000)), ((mkRat (50877) 125000), (mkRat (883587) 1000000)), ((mkRat (114157) 500000), (mkRat (38103) 62500)), ((mkRat (92727) 125000), 1), ((mkRat (507407) 1000000), (mkRat (881941) 1000000)), ((mkRat (489597) 1000000), (mkRat (881943) 1000000)), ((mkRat (740143) 1000000), 1), ((mkRat (157493) 500000), (mkRat (72797) 100000)), ((mkRat (361841) 500000), (mkRat (881941) 1000000))]
theorem bittt_node_rmmppppmmpppppStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1CutBox12 bittt_node_rmmppppmmpppppStage1CutData13 = some bittt_node_rmmppppmmpppppStage1CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1.coordinate.updates = some bittt_node_rmmppppmmpppppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmpppppStage1CutData1 ++ (bittt_node_rmmppppmmpppppStage1CutData2 ++ (bittt_node_rmmppppmmpppppStage1CutData3 ++ (bittt_node_rmmppppmmpppppStage1CutData4 ++ (bittt_node_rmmppppmmpppppStage1CutData5 ++ (bittt_node_rmmppppmmpppppStage1CutData6 ++ (bittt_node_rmmppppmmpppppStage1CutData7 ++ (bittt_node_rmmppppmmpppppStage1CutData8 ++ (bittt_node_rmmppppmmpppppStage1CutData9 ++ (bittt_node_rmmppppmmpppppStage1CutData10 ++ (bittt_node_rmmppppmmpppppStage1CutData11 ++ (bittt_node_rmmppppmmpppppStage1CutData12 ++ (bittt_node_rmmppppmmpppppStage1CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmpppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmpppppStage1CutBox13 = bittt_node_rmmppppmmpppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1Input updates = some bittt_node_rmmppppmmpppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmpppppStage1Cut12_checked (bittt_node_rmmppppmmpppppStage1Cut13_checked))))))))))))))

theorem bittt_node_rmmppppmmpppppStage1Coordinate_checked :
    bittt_node_rmmppppmmpppppStage1.coordinate.check .bittt bittt_node_rmmppppmmpppppStage1Input bittt_node_rmmppppmmpppppStage1Facts5 bittt_node_rmmppppmmpppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmpppppStage1Factors_checked bittt_node_rmmppppmmpppppStage1Cuts_checked

theorem bittt_node_rmmppppmmpppppStage1_checked : bittt_node_rmmppppmmpppppStage1.check .bittt bittt_node_rmmppppmmpppppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmpppppStage1Signs_checked bittt_node_rmmppppmmpppppStage1Area_checked (bittt_node_rmmppppmmpppppStage1Records_eq ▸ bittt_node_rmmppppmmpppppStage1Coordinate_checked)

def bittt_node_rmmppppmmpppppEndInput : Box := [((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (358923) 1000000), (mkRat (15417) 15625)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (377) 4000), (mkRat (100401) 250000)), ((mkRat (46079) 250000), (mkRat (31447) 50000)), ((mkRat (186513) 1000000), (mkRat (592789) 1000000)), ((mkRat (50877) 125000), (mkRat (883587) 1000000)), ((mkRat (114157) 500000), (mkRat (38103) 62500)), ((mkRat (92727) 125000), 1), ((mkRat (507407) 1000000), (mkRat (881941) 1000000)), ((mkRat (489597) 1000000), (mkRat (881943) 1000000)), ((mkRat (740143) 1000000), 1), ((mkRat (157493) 500000), (mkRat (72797) 100000)), ((mkRat (361841) 500000), (mkRat (881941) 1000000))]

def bittt_node_rmmppppmmpppppEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmmppppmmpppppEndSignData1 : List SignStep := (bittt_node_rmmppppmmpppppEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmpppppEndFacts1 : List SFact := bittt_node_rmmppppmmpppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppEndFacts0
theorem bittt_node_rmmppppmmpppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts0 bittt_node_rmmppppmmpppppEndSignData1 = some bittt_node_rmmppppmmpppppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmpppppEndSignData2 : List SignStep := (bittt_node_rmmppppmmpppppEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmpppppEndFacts2 : List SFact := bittt_node_rmmppppmmpppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppEndFacts1
theorem bittt_node_rmmppppmmpppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts1 bittt_node_rmmppppmmpppppEndSignData2 = some bittt_node_rmmppppmmpppppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmpppppEndSignData3 : List SignStep := (bittt_node_rmmppppmmpppppEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmpppppEndFacts3 : List SFact := bittt_node_rmmppppmmpppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppEndFacts2
theorem bittt_node_rmmppppmmpppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts2 bittt_node_rmmppppmmpppppEndSignData3 = some bittt_node_rmmppppmmpppppEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmpppppEndSignData4 : List SignStep := (bittt_node_rmmppppmmpppppEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmpppppEndFacts4 : List SFact := bittt_node_rmmppppmmpppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppEndFacts3
theorem bittt_node_rmmppppmmpppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts3 bittt_node_rmmppppmmpppppEndSignData4 = some bittt_node_rmmppppmmpppppEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmpppppEndSignData5 : List SignStep := (bittt_node_rmmppppmmpppppEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmpppppEndFacts5 : List SFact := bittt_node_rmmppppmmpppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppppEndFacts4
theorem bittt_node_rmmppppmmpppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts4 bittt_node_rmmppppmmpppppEndSignData5 = some bittt_node_rmmppppmmpppppEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts0 bittt_node_rmmppppmmpppppEnd.signs = some bittt_node_rmmppppmmpppppEndFacts5 := by
  let chunks := bittt_node_rmmppppmmpppppEndSignData1 ++ (bittt_node_rmmppppmmpppppEndSignData2 ++ (bittt_node_rmmppppmmpppppEndSignData3 ++ (bittt_node_rmmppppmmpppppEndSignData4 ++ (bittt_node_rmmppppmmpppppEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts0 steps = some bittt_node_rmmppppmmpppppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpppppEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmpppppEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmpppppEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmpppppEndSigns4_checked (bittt_node_rmmppppmmpppppEndSigns5_checked)))))

theorem bittt_node_rmmppppmmpppppEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds9_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds10_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds11_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (88,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds12_checked :
    (listSlice bittt_node_rmmppppmmpppppEnd.area.seeds (96,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndSeeds_checked : bittt_node_rmmppppmmpppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 8), (96, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppEndSeeds0_checked, bittt_node_rmmppppmmpppppEndSeeds1_checked, bittt_node_rmmppppmmpppppEndSeeds2_checked, bittt_node_rmmppppmmpppppEndSeeds3_checked, bittt_node_rmmppppmmpppppEndSeeds4_checked, bittt_node_rmmppppmmpppppEndSeeds5_checked, bittt_node_rmmppppmmpppppEndSeeds6_checked, bittt_node_rmmppppmmpppppEndSeeds7_checked, bittt_node_rmmppppmmpppppEndSeeds8_checked, bittt_node_rmmppppmmpppppEndSeeds9_checked, bittt_node_rmmppppmmpppppEndSeeds10_checked, bittt_node_rmmppppmmpppppEndSeeds11_checked, bittt_node_rmmppppmmpppppEndSeeds12_checked]

def bittt_node_rmmppppmmpppppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (358923) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (358923) 1000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (52419639199) 62500000000))⟩,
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
    ⟨123, true, ((mkRat (763854117) 7812500000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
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
    ⟨457, true, ((mkRat (279) 1000))⟩,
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
    ⟨12, false, ((mkRat (237683889) 244140625))⟩,
    ⟨13, false, ((mkRat (15417) 15625))⟩,
    ⟨14, false, ((mkRat (1547882217) 3906250000))⟩,
    ⟨16, false, ((mkRat (13622260779) 15625000000))⟩,
    ⟨17, false, ((mkRat (15417) 15625))⟩,
    ⟨18, false, ((mkRat (13596915231) 15625000000))⟩,
    ⟨23, false, ((mkRat (1547882217) 3906250000))⟩,
    ⟨24, false, ((mkRat (15417) 15625))⟩,
    ⟨26, false, ((mkRat (587433951) 976562500))⟩,
    ⟨27, false, ((mkRat (13596884397) 15625000000))⟩,
    ⟨28, false, ((mkRat (15417) 15625))⟩,
    ⟨34, false, ((mkRat (15857871) 16000000))⟩,
    ⟨37, false, ((mkRat (406012421) 500000000))⟩,
    ⟨38, false, ((mkRat (3815421931) 4000000000))⟩,
    ⟨39, false, ((mkRat (1704507139) 2000000000))⟩,
    ⟨47, false, ((mkRat (3808707561) 4000000000))⟩,
    ⟨48, false, ((mkRat (3248738089) 4000000000))⟩,
    ⟨78, false, ((mkRat (751575055021) 1000000000000))⟩,
    ⟨79, false, ((mkRat (361057449349) 500000000000))⟩,
    ⟨124, false, ((mkRat (194171973867) 250000000000))⟩,
    ⟨125, false, ((mkRat (9494698203) 15625000000))⟩,
    ⟨127, false, ((mkRat (949091892519) 1000000000000))⟩,
    ⟨134, false, ((mkRat (186842683873) 250000000000))⟩,
    ⟨137, false, ((mkRat (787691) 1000000))⟩,
    ⟨138, false, ((mkRat (874503499639) 1000000000000))⟩,
    ⟨147, false, ((mkRat (627082383) 1000000000))⟩,
    ⟨234, false, ((mkRat (186842683873) 250000000000))⟩,
    ⟨235, false, ((mkRat (450146263381) 1000000000000))⟩,
    ⟨237, false, ((mkRat (529304425207) 1000000000000))⟩,
    ⟨239, false, ((mkRat (116607473081) 200000000000))⟩,
    ⟨247, false, ((mkRat (874502970293) 1000000000000))⟩,
    ⟨256, false, ((mkRat (469934808243) 1000000000000))⟩,
    ⟨279, false, ((mkRat (302070966087) 500000000000))⟩,
    ⟨347, false, ((mkRat (2853804493) 4000000000))⟩,
    ⟨348, false, ((mkRat (2853811739) 4000000000))⟩,
    ⟨357, false, ((mkRat (160626736411) 250000000000))⟩,
    ⟨458, false, ((mkRat (640778015491) 1000000000000))⟩,
    ⟨478, false, ((mkRat (388012057949) 1000000000000))⟩,
    ⟨479, false, ((mkRat (56053789269) 250000000000))⟩,
    ⟨489, false, ((mkRat (108826877187) 500000000000))⟩,
    ⟨789, false, ((mkRat (311900323627) 1000000000000))⟩,
    ⟨49, false, ((mkRat (580177) 1000000))⟩,
    ⟨578, false, ((mkRat (70697) 125000))⟩,
    ⟨146, false, ((mkRat (561371) 1000000))⟩,
    ⟨379, false, ((mkRat (131863) 250000))⟩,
    ⟨35, true, ((mkRat (125311) 1000000))⟩,
    ⟨45, true, ((mkRat (120399) 1000000))⟩,
    ⟨36, true, ((mkRat (149029) 1000000))⟩,
    ⟨234, true, ((mkRat (12801) 100000))⟩,
    ⟨368, true, ((mkRat (1673) 15625))⟩,
    ⟨49, true, ((mkRat (12487) 62500))⟩,
    ⟨379, true, ((mkRat (155967) 1000000))⟩,
    ⟨279, true, ((mkRat (103933) 1000000))⟩,
    ⟨146, true, ((mkRat (143389) 1000000))⟩,
    ⟨456, true, ((mkRat (122087) 1000000))⟩,
    ⟨579, true, ((mkRat (24803) 200000))⟩,
    ⟨679, true, ((mkRat (95841) 1000000))⟩,
    ⟨578, true, ((mkRat (130897) 1000000))⟩,
    ⟨389, true, ((mkRat (162817) 1000000))⟩,
    ⟨257, true, ((mkRat (34807) 250000))⟩,
    ⟨167, true, ((mkRat (135943) 1000000))⟩,
    ⟨46, false, ((mkRat (23409) 31250))⟩,
    ⟨37, true, ((mkRat (335029) 1000000))⟩,
    ⟨46, true, ((mkRat (167743) 500000))⟩,
    ⟨79, false, ((mkRat (131877) 200000))⟩,
    ⟨48, true, ((mkRat (6028) 15625))⟩,
    ⟨78, true, ((mkRat (316897) 1000000))⟩,
    ⟨79, true, ((mkRat (62003) 200000))⟩,
    ⟨134, true, ((mkRat (329389) 1000000))⟩,
    ⟨247, true, ((mkRat (289933) 1000000))⟩,
    ⟨347, true, ((mkRat (341967) 1000000))⟩,
    ⟨348, true, ((mkRat (348817) 1000000))⟩,
    ⟨358, true, ((mkRat (18317) 62500))⟩,
    ⟨467, true, ((mkRat (281841) 1000000))⟩,
    ⟨356, true, ((mkRat (6147) 62500))⟩,
    ⟨459, true, ((mkRat (104391) 1000000))⟩,
    ⟨368, true, ((mkRat (11757) 100000))⟩,
    ⟨45, true, ((mkRat (16557) 125000))⟩,
    ⟨145, true, ((mkRat (23759) 200000))⟩,
    ⟨578, true, ((mkRat (20787) 125000))⟩,
    ⟨146, true, ((mkRat (85193) 500000))⟩,
    ⟨678, true, ((mkRat (14679) 125000))⟩,
    ⟨235, true, ((mkRat (48673) 500000))⟩,
    ⟨29, false, ((mkRat (216469) 250000))⟩,
    ⟨49, false, ((mkRat (274581) 500000))⟩,
    ⟨157, false, ((mkRat (146199) 200000))⟩,
    ⟨358, false, ((mkRat (44143) 62500))⟩,
    ⟨457, false, ((mkRat (28201) 40000))⟩,
    ⟨35, true, ((mkRat (72567) 500000))⟩,
    ⟨16, false, ((mkRat (395219) 500000))⟩,
    ⟨46, false, ((mkRat (732883) 1000000))⟩,
    ⟨168, false, ((mkRat (161323) 250000))⟩,
    ⟨256, true, ((mkRat (12401) 125000))⟩,
    ⟨39, false, ((mkRat (419289) 500000))⟩,
    ⟨389, false, ((mkRat (51533) 100000))⟩,
    ⟨689, true, ((mkRat (20621) 200000))⟩,
    ⟨467, false, ((mkRat (599749) 1000000))⟩,
    ⟨279, true, ((mkRat (128291) 1000000))⟩,
    ⟨379, true, ((mkRat (156129) 1000000))⟩,
    ⟨679, true, ((mkRat (124387) 1000000))⟩,
    ⟨79, false, ((mkRat (321229) 500000))⟩,
    ⟨167, true, ((mkRat (144887) 1000000))⟩,
    ⟨78, true, ((mkRat (44037) 125000))⟩,
    ⟨134, true, ((mkRat (178193) 500000))⟩,
    ⟨137, true, ((mkRat (330887) 1000000))⟩,
    ⟨247, true, ((mkRat (314291) 1000000))⟩,
    ⟨345, true, ((mkRat (313439) 1000000))⟩,
    ⟨347, true, ((mkRat (342129) 1000000))⟩,
    ⟨357, true, ((mkRat (4443) 15625))⟩,
    ⟨359, true, ((mkRat (4443) 15625))⟩,
    ⟨458, true, ((mkRat (290391) 1000000))⟩,
    ⟨467, true, ((mkRat (310387) 1000000))⟩,
    ⟨468, true, ((mkRat (57821) 200000))⟩,
    ⟨18, true, ((mkRat (204831) 1000000))⟩,
    ⟨45, true, ((mkRat (70237) 500000))⟩,
    ⟨35, true, ((mkRat (74479) 500000))⟩,
    ⟨234, true, ((mkRat (3381) 25000))⟩,
    ⟨379, true, ((mkRat (42507) 250000))⟩,
    ⟨135, true, ((mkRat (25537) 250000))⟩,
    ⟨157, true, ((mkRat (29021) 200000))⟩,
    ⟨456, true, ((mkRat (26121) 200000))⟩,
    ⟨568, true, ((mkRat (52461) 500000))⟩,
    ⟨579, true, ((mkRat (149323) 1000000))⟩,
    ⟨135, true, ((mkRat (25749) 250000))⟩,
    ⟨245, true, ((mkRat (121819) 1000000))⟩,
    ⟨258, true, ((mkRat (77961) 500000))⟩,
    ⟨257, true, ((mkRat (148789) 1000000))⟩,
    ⟨168, true, ((mkRat (43547) 200000))⟩,
    ⟨578, true, ((mkRat (88123) 500000))⟩,
    ⟨389, true, ((mkRat (168983) 1000000))⟩,
    ⟨17, true, ((mkRat (66221) 200000))⟩,
    ⟨46, true, ((mkRat (364079) 1000000))⟩,
    ⟨68, true, ((mkRat (145461) 500000))⟩,
    ⟨78, true, ((mkRat (181123) 500000))⟩,
    ⟨79, true, ((mkRat (335323) 1000000))⟩,
    ⟨345, true, ((mkRat (321957) 1000000))⟩,
    ⟨347, true, ((mkRat (89007) 250000))⟩,
    ⟨348, true, ((mkRat (354983) 1000000))⟩,
    ⟨358, true, ((mkRat (80211) 250000))⟩,
    ⟨459, true, ((mkRat (26391) 250000))⟩,
    ⟨368, true, ((mkRat (118497) 1000000))⟩,
    ⟨45, true, ((mkRat (7101) 50000))⟩,
    ⟨145, true, ((mkRat (12221) 100000))⟩,
    ⟨578, true, ((mkRat (92149) 500000))⟩,
    ⟨146, true, ((mkRat (18063) 100000))⟩,
    ⟨236, false, ((mkRat (46043) 125000))⟩,
    ⟨678, true, ((mkRat (122859) 1000000))⟩,
    ⟨235, true, ((mkRat (2459) 25000))⟩,
    ⟨49, false, ((mkRat (261927) 500000))⟩,
    ⟨345, false, ((mkRat (79897) 125000))⟩,
    ⟨256, true, ((mkRat (50513) 500000))⟩,
    ⟨36, true, ((mkRat (18841) 125000))⟩,
    ⟨367, true, ((mkRat (24039) 250000))⟩,
    ⟨689, true, ((mkRat (51999) 500000))⟩,
    ⟨467, false, ((mkRat (299869) 500000))⟩,
    ⟨279, true, ((mkRat (66607) 500000))⟩,
    ⟨679, true, ((mkRat (129469) 1000000))⟩,
    ⟨79, false, ((mkRat (160613) 250000))⟩,
    ⟨167, true, ((mkRat (79781) 500000))⟩,
    ⟨37, true, ((mkRat (84971) 250000))⟩,
    ⟨78, true, ((mkRat (185149) 500000))⟩,
    ⟨134, true, ((mkRat (36663) 100000))⟩,
    ⟨137, true, ((mkRat (174359) 500000))⟩,
    ⟨247, true, ((mkRat (159607) 500000))⟩,
    ⟨357, true, ((mkRat (71877) 250000))⟩,
    ⟨458, true, ((mkRat (72891) 250000))⟩,
    ⟨467, true, ((mkRat (315469) 1000000))⟩,
    ⟨468, true, ((mkRat (144999) 500000))⟩,
    ⟨35, true, ((mkRat (74831) 500000))⟩,
    ⟨234, true, ((mkRat (2138) 15625))⟩,
    ⟨36, true, ((mkRat (150831) 1000000))⟩,
    ⟨368, true, ((mkRat (59571) 500000))⟩,
    ⟨367, true, ((mkRat (19323) 200000))⟩,
    ⟨379, true, ((mkRat (11421) 62500))⟩,
    ⟨157, true, ((mkRat (74533) 500000))⟩,
    ⟨456, true, ((mkRat (131581) 1000000))⟩,
    ⟨568, true, ((mkRat (107973) 1000000))⟩,
    ⟨579, true, ((mkRat (156237) 1000000))⟩,
    ⟨135, true, ((mkRat (25867) 250000))⟩,
    ⟨245, true, ((mkRat (384) 3125))⟩,
    ⟨258, true, ((mkRat (78819) 500000))⟩,
    ⟨257, true, ((mkRat (15129) 100000))⟩,
    ⟨167, true, ((mkRat (165693) 1000000))⟩,
    ⟨168, true, ((mkRat (56691) 250000))⟩,
    ⟨578, true, ((mkRat (37401) 200000))⟩,
    ⟨389, true, ((mkRat (8517) 50000))⟩,
    ⟨17, true, ((mkRat (167533) 500000))⟩,
    ⟨37, true, ((mkRat (170223) 500000))⟩,
    ⟨46, true, ((mkRat (366601) 1000000))⟩,
    ⟨78, true, ((mkRat (74601) 200000))⟩,
    ⟨79, true, ((mkRat (342237) 1000000))⟩,
    ⟨347, true, ((mkRat (11523) 31250))⟩,
    ⟨348, true, ((mkRat (17817) 50000))⟩,
    ⟨357, true, ((mkRat (287967) 1000000))⟩,
    ⟨358, true, ((mkRat (325467) 1000000))⟩,
    ⟨356, true, ((mkRat (24631) 250000))⟩,
    ⟨368, true, ((mkRat (119349) 1000000))⟩,
    ⟨45, true, ((mkRat (28461) 200000))⟩,
    ⟨145, true, ((mkRat (61673) 500000))⟩,
    ⟨578, true, ((mkRat (93973) 500000))⟩,
    ⟨146, true, ((mkRat (92019) 500000))⟩,
    ⟨678, true, ((mkRat (124053) 1000000))⟩,
    ⟨235, true, ((mkRat (49281) 500000))⟩,
    ⟨49, false, ((mkRat (25847) 50000))⟩,
    ⟨35, true, ((mkRat (9359) 62500))⟩,
    ⟨345, false, ((mkRat (637333) 1000000))⟩,
    ⟨256, true, ((mkRat (25329) 250000))⟩,
    ⟨36, true, ((mkRat (30301) 200000))⟩,
    ⟨367, true, ((mkRat (49511) 500000))⟩,
    ⟨689, true, ((mkRat (52097) 500000))⟩,
    ⟨467, false, ((mkRat (599531) 1000000))⟩,
    ⟨279, true, ((mkRat (134291) 1000000))⟩,
    ⟨679, true, ((mkRat (32601) 250000))⟩,
    ⟨79, false, ((mkRat (128469) 200000))⟩,
    ⟨37, true, ((mkRat (343527) 1000000))⟩,
    ⟨78, true, ((mkRat (186973) 500000))⟩,
    ⟨134, true, ((mkRat (185019) 500000))⟩,
    ⟨137, true, ((mkRat (71543) 200000))⟩,
    ⟨247, true, ((mkRat (320291) 1000000))⟩,
    ⟨345, true, ((mkRat (64621) 200000))⟩,
    ⟨357, true, ((mkRat (145273) 500000))⟩,
    ⟨359, true, ((mkRat (71131) 250000))⟩,
    ⟨467, true, ((mkRat (79101) 250000))⟩,
    ⟨468, true, ((mkRat (145097) 500000))⟩,
    ⟨45, true, ((mkRat (71169) 500000))⟩,
    ⟨35, true, ((mkRat (30043) 200000))⟩,
    ⟨234, true, ((mkRat (138287) 1000000))⟩,
    ⟨36, true, ((mkRat (75787) 500000))⟩,
    ⟨368, true, ((mkRat (1869) 15625))⟩,
    ⟨367, true, ((mkRat (49699) 500000))⟩,
    ⟨379, true, ((mkRat (23303) 125000))⟩,
    ⟨157, true, ((mkRat (75543) 500000))⟩,
    ⟨456, true, ((mkRat (131859) 1000000))⟩,
    ⟨568, true, ((mkRat (21721) 200000))⟩,
    ⟨579, true, ((mkRat (158047) 1000000))⟩,
    ⟨135, true, ((mkRat (3241) 31250))⟩,
    ⟨245, true, ((mkRat (6161) 50000))⟩,
    ⟨257, true, ((mkRat (151727) 1000000))⟩,
    ⟨167, true, ((mkRat (169961) 1000000))⟩,
    ⟨578, true, ((mkRat (189943) 1000000))⟩,
    ⟨389, true, ((mkRat (85791) 500000))⟩,
    ⟨17, true, ((mkRat (168543) 500000))⟩,
    ⟨37, true, ((mkRat (85993) 250000))⟩,
    ⟨46, true, ((mkRat (367197) 1000000))⟩,
    ⟨78, true, ((mkRat (375943) 1000000))⟩,
    ⟨79, true, ((mkRat (344047) 1000000))⟩,
    ⟨347, true, ((mkRat (46553) 125000))⟩,
    ⟨348, true, ((mkRat (178791) 500000))⟩,
    ⟨357, true, ((mkRat (145461) 500000))⟩,
    ⟨358, true, ((mkRat (65349) 200000))⟩,
    ⟨356, true, ((mkRat (19719) 200000))⟩,
    ⟨368, true, ((mkRat (59903) 500000))⟩,
    ⟨45, true, ((mkRat (142529) 1000000))⟩,
    ⟨145, true, ((mkRat (30931) 250000))⟩,
    ⟨146, true, ((mkRat (46293) 250000))⟩,
    ⟨678, true, ((mkRat (62189) 500000))⟩,
    ⟨235, true, ((mkRat (49373) 500000))⟩,
    ⟨49, false, ((mkRat (51513) 100000))⟩,
    ⟨35, true, ((mkRat (150279) 1000000))⟩,
    ⟨345, false, ((mkRat (636741) 1000000))⟩,
    ⟨36, true, ((mkRat (75909) 500000))⟩,
    ⟨367, true, ((mkRat (50079) 500000))⟩,
    ⟨689, true, ((mkRat (52187) 500000))⟩,
    ⟨467, false, ((mkRat (119889) 200000))⟩,
    ⟨279, true, ((mkRat (134511) 1000000))⟩,
    ⟨679, true, ((mkRat (130593) 1000000))⟩,
    ⟨79, false, ((mkRat (642301) 1000000))⟩,
    ⟨37, true, ((mkRat (21561) 62500))⟩,
    ⟨134, true, ((mkRat (92793) 250000))⟩,
    ⟨137, true, ((mkRat (363119) 1000000))⟩,
    ⟨247, true, ((mkRat (320511) 1000000))⟩,
    ⟨345, true, ((mkRat (161727) 500000))⟩,
    ⟨357, true, ((mkRat (291753) 1000000))⟩,
    ⟨359, true, ((mkRat (56919) 200000))⟩,
    ⟨467, true, ((mkRat (316593) 1000000))⟩,
    ⟨468, true, ((mkRat (145187) 500000))⟩,
    ⟨27, true, ((mkRat (3801) 20000))⟩,
    ⟨45, true, ((mkRat (71277) 500000))⟩,
    ⟨35, true, ((mkRat (30087) 200000))⟩,
    ⟨234, true, ((mkRat (138709) 1000000))⟩,
    ⟨36, true, ((mkRat (151841) 1000000))⟩,
    ⟨368, true, ((mkRat (59951) 500000))⟩,
    ⟨367, true, ((mkRat (100279) 1000000))⟩,
    ⟨379, true, ((mkRat (37481) 200000))⟩,
    ⟨157, true, ((mkRat (6089) 40000))⟩,
    ⟨456, true, ((mkRat (3299) 25000))⟩,
    ⟨568, true, ((mkRat (108939) 1000000))⟩,
    ⟨579, true, ((mkRat (39721) 250000))⟩,
    ⟨135, true, ((mkRat (25947) 250000))⟩,
    ⟨245, true, ((mkRat (7709) 62500))⟩,
    ⟨167, true, ((mkRat (34259) 200000))⟩,
    ⟨578, true, ((mkRat (191189) 1000000))⟩,
    ⟨389, true, ((mkRat (85971) 500000))⟩,
    ⟨17, true, ((mkRat (13529) 40000))⟩,
    ⟨37, true, ((mkRat (2157) 6250))⟩,
    ⟨46, true, ((mkRat (183757) 500000))⟩,
    ⟨78, true, ((mkRat (377189) 1000000))⟩,
    ⟨79, true, ((mkRat (86221) 250000))⟩,
    ⟨347, true, ((mkRat (74681) 200000))⟩,
    ⟨348, true, ((mkRat (178971) 500000))⟩,
    ⟨357, true, ((mkRat (145937) 500000))⟩,
    ⟨358, true, ((mkRat (81859) 250000))⟩,
    ⟨356, true, ((mkRat (4931) 50000))⟩,
    ⟨368, true, ((mkRat (119957) 1000000))⟩,
    ⟨45, true, ((mkRat (71309) 500000))⟩,
    ⟨145, true, ((mkRat (123849) 1000000))⟩,
    ⟨146, true, ((mkRat (185549) 1000000))⟩,
    ⟨678, true, ((mkRat (124517) 1000000))⟩,
    ⟨235, true, ((mkRat (247) 2500))⟩,
    ⟨49, false, ((mkRat (514293) 1000000))⟩,
    ⟨279, true, ((mkRat (134653) 1000000))⟩,
    ⟨35, true, ((mkRat (18807) 125000))⟩,
    ⟨345, false, ((mkRat (318287) 500000))⟩,
    ⟨36, true, ((mkRat (37979) 250000))⟩,
    ⟨367, true, ((mkRat (10049) 100000))⟩,
    ⟨689, true, ((mkRat (52213) 500000))⟩,
    ⟨467, false, ((mkRat (119883) 200000))⟩,
    ⟨679, true, ((mkRat (130643) 1000000))⟩,
    ⟨79, false, ((mkRat (128457) 200000))⟩,
    ⟨24, true, ((mkRat (179481) 500000))⟩,
    ⟨37, true, ((mkRat (172703) 500000))⟩,
    ⟨134, true, ((mkRat (371549) 1000000))⟩,
    ⟨137, true, ((mkRat (72957) 200000))⟩,
    ⟨247, true, ((mkRat (320653) 1000000))⟩,
    ⟨345, true, ((mkRat (16179) 50000))⟩,
    ⟨357, true, ((mkRat (29211) 100000))⟩,
    ⟨359, true, ((mkRat (14231) 50000))⟩,
    ⟨467, true, ((mkRat (316643) 1000000))⟩,
    ⟨468, true, ((mkRat (145213) 500000))⟩,
    ⟨27, true, ((mkRat (190219) 1000000))⟩,
    ⟨45, true, ((mkRat (71313) 500000))⟩,
    ⟨35, true, ((mkRat (150501) 1000000))⟩,
    ⟨234, true, ((mkRat (69411) 500000))⟩,
    ⟨36, true, ((mkRat (151923) 1000000))⟩,
    ⟨368, true, ((mkRat (119987) 1000000))⟩,
    ⟨367, true, ((mkRat (25131) 250000))⟩,
    ⟨279, true, ((mkRat (134721) 1000000))⟩,
    ⟨379, true, ((mkRat (93931) 500000))⟩,
    ⟨157, true, ((mkRat (76289) 500000))⟩,
    ⟨456, true, ((mkRat (32999) 250000))⟩,
    ⟨568, true, ((mkRat (109131) 1000000))⟩,
    ⟨579, true, ((mkRat (31869) 200000))⟩,
    ⟨135, true, ((mkRat (10381) 100000))⟩,
    ⟨245, true, ((mkRat (24677) 200000))⟩,
    ⟨167, true, ((mkRat (85857) 500000))⟩,
    ⟨578, true, ((mkRat (191769) 1000000))⟩,
    ⟨389, true, ((mkRat (86019) 500000))⟩,
    ⟨17, true, ((mkRat (169289) 500000))⟩,
    ⟨37, true, ((mkRat (345447) 1000000))⟩,
    ⟨46, true, ((mkRat (183811) 500000))⟩,
    ⟨78, true, ((mkRat (377769) 1000000))⟩,
    ⟨79, true, ((mkRat (69069) 200000))⟩,
    ⟨247, true, ((mkRat (320721) 1000000))⟩,
    ⟨347, true, ((mkRat (186931) 500000))⟩,
    ⟨348, true, ((mkRat (179019) 500000))⟩,
    ⟨357, true, ((mkRat (18259) 62500))⟩,
    ⟨358, true, ((mkRat (163869) 500000))⟩,
    ⟨356, true, ((mkRat (24657) 250000))⟩,
    ⟨368, true, ((mkRat (60001) 500000))⟩,
    ⟨45, true, ((mkRat (35661) 250000))⟩,
    ⟨145, true, ((mkRat (123891) 1000000))⟩,
    ⟨146, true, ((mkRat (92837) 500000))⟩,
    ⟨678, true, ((mkRat (124581) 1000000))⟩,
    ⟨235, true, ((mkRat (49407) 500000))⟩,
    ⟨49, false, ((mkRat (64229) 125000))⟩,
    ⟨279, true, ((mkRat (134901) 1000000))⟩,
    ⟨35, true, ((mkRat (150507) 1000000))⟩,
    ⟨345, false, ((mkRat (636499) 1000000))⟩,
    ⟨36, true, ((mkRat (9497) 62500))⟩,
    ⟨367, true, ((mkRat (100617) 1000000))⟩,
    ⟨689, true, ((mkRat (2611) 25000))⟩,
    ⟨467, false, ((mkRat (119881) 200000))⟩,
    ⟨679, true, ((mkRat (130661) 1000000))⟩,
    ⟨79, false, ((mkRat (16057) 25000))⟩,
    ⟨24, true, ((mkRat (359029) 1000000))⟩,
    ⟨37, true, ((mkRat (345569) 1000000))⟩,
    ⟨134, true, ((mkRat (185837) 500000))⟩,
    ⟨137, true, ((mkRat (365331) 1000000))⟩,
    ⟨247, true, ((mkRat (320901) 1000000))⟩,
    ⟨345, true, ((mkRat (40453) 125000))⟩,
    ⟨357, true, ((mkRat (58449) 200000))⟩,
    ⟨359, true, ((mkRat (71157) 250000))⟩,
    ⟨467, true, ((mkRat (316661) 1000000))⟩,
    ⟨468, true, ((mkRat (7261) 25000))⟩,
    ⟨27, true, ((mkRat (190301) 1000000))⟩,
    ⟨45, true, ((mkRat (142647) 1000000))⟩,
    ⟨35, true, ((mkRat (75263) 500000))⟩,
    ⟨234, true, ((mkRat (69437) 500000))⟩,
    ⟨36, true, ((mkRat (30391) 200000))⟩,
    ⟨368, true, ((mkRat (120013) 1000000))⟩,
    ⟨367, true, ((mkRat (100631) 1000000))⟩,
    ⟨279, true, ((mkRat (67487) 500000))⟩,
    ⟨379, true, ((mkRat (94057) 500000))⟩,
    ⟨157, true, ((mkRat (38173) 250000))⟩,
    ⟨456, true, ((mkRat (16501) 125000))⟩,
    ⟨568, true, ((mkRat (54609) 500000))⟩,
    ⟨579, true, ((mkRat (159559) 1000000))⟩,
    ⟨135, true, ((mkRat (103819) 1000000))⟩,
    ⟨245, true, ((mkRat (61699) 500000))⟩,
    ⟨167, true, ((mkRat (171887) 1000000))⟩,
    ⟨578, true, ((mkRat (192027) 1000000))⟩,
    ⟨389, true, ((mkRat (86041) 500000))⟩,
    ⟨17, true, ((mkRat (84673) 250000))⟩,
    ⟨37, true, ((mkRat (172793) 500000))⟩,
    ⟨46, true, ((mkRat (73531) 200000))⟩,
    ⟨78, true, ((mkRat (378027) 1000000))⟩,
    ⟨79, true, ((mkRat (345559) 1000000))⟩,
    ⟨247, true, ((mkRat (160487) 500000))⟩,
    ⟨347, true, ((mkRat (187057) 500000))⟩,
    ⟨348, true, ((mkRat (179041) 500000))⟩,
    ⟨357, true, ((mkRat (292259) 1000000))⟩,
    ⟨358, true, ((mkRat (327859) 1000000))⟩,
    ⟨356, true, ((mkRat (98631) 1000000))⟩,
    ⟨368, true, ((mkRat (6001) 50000))⟩,
    ⟨45, true, ((mkRat (71327) 500000))⟩,
    ⟨145, true, ((mkRat (24781) 200000))⟩,
    ⟨146, true, ((mkRat (46429) 250000))⟩,
    ⟨678, true, ((mkRat (12461) 100000))⟩,
    ⟨235, true, ((mkRat (98821) 1000000))⟩,
    ⟨49, false, ((mkRat (256809) 500000))⟩,
    ⟨279, true, ((mkRat (135073) 1000000))⟩,
    ⟨35, true, ((mkRat (2352) 15625))⟩,
    ⟨345, false, ((mkRat (31823) 50000))⟩,
    ⟨36, true, ((mkRat (151969) 1000000))⟩,
    ⟨367, true, ((mkRat (2517) 25000))⟩,
    ⟨689, true, ((mkRat (52223) 500000))⟩,
    ⟨467, false, ((mkRat (599401) 1000000))⟩,
    ⟨679, true, ((mkRat (32667) 250000))⟩,
    ⟨79, false, ((mkRat (321139) 500000))⟩,
    ⟨24, true, ((mkRat (89763) 250000))⟩,
    ⟨37, true, ((mkRat (345649) 1000000))⟩,
    ⟨134, true, ((mkRat (92929) 250000))⟩,
    ⟨137, true, ((mkRat (365567) 1000000))⟩,
    ⟨247, true, ((mkRat (321073) 1000000))⟩,
    ⟨345, true, ((mkRat (323639) 1000000))⟩,
    ⟨357, true, ((mkRat (292311) 1000000))⟩,
    ⟨359, true, ((mkRat (284631) 1000000))⟩,
    ⟨467, true, ((mkRat (79167) 250000))⟩,
    ⟨468, true, ((mkRat (145223) 500000))⟩,
    ⟨27, true, ((mkRat (95169) 500000))⟩,
    ⟨45, true, ((mkRat (28531) 200000))⟩,
    ⟨35, true, ((mkRat (75269) 500000))⟩,
    ⟨234, true, ((mkRat (138903) 1000000))⟩,
    ⟨36, true, ((mkRat (15197) 100000))⟩,
    ⟨368, true, ((mkRat (4801) 40000))⟩,
    ⟨367, true, ((mkRat (6293) 62500))⟩,
    ⟨279, true, ((mkRat (16889) 125000))⟩,
    ⟨379, true, ((mkRat (188231) 1000000))⟩,
    ⟨157, true, ((mkRat (76371) 500000))⟩,
    ⟨456, true, ((mkRat (33003) 250000))⟩,
    ⟨568, true, ((mkRat (21851) 200000))⟩,
    ⟨579, true, ((mkRat (31931) 200000))⟩,
    ⟨135, true, ((mkRat (103823) 1000000))⟩,
    ⟨245, true, ((mkRat (123403) 1000000))⟩,
    ⟨167, true, ((mkRat (171973) 1000000))⟩,
    ⟨578, true, ((mkRat (38429) 200000))⟩,
    ⟨389, true, ((mkRat (172107) 1000000))⟩,
    ⟨17, true, ((mkRat (169371) 500000))⟩,
    ⟨24, true, ((mkRat (179529) 500000))⟩,
    ⟨37, true, ((mkRat (172829) 500000))⟩,
    ⟨46, true, ((mkRat (367667) 1000000))⟩,
    ⟨78, true, ((mkRat (75629) 200000))⟩,
    ⟨79, true, ((mkRat (69131) 200000))⟩,
    ⟨247, true, ((mkRat (40139) 125000))⟩,
    ⟨347, true, ((mkRat (374231) 1000000))⟩,
    ⟨348, true, ((mkRat (358107) 1000000))⟩,
    ⟨357, true, ((mkRat (292319) 1000000))⟩,
    ⟨358, true, ((mkRat (327911) 1000000))⟩,
    ⟨13, true, ((mkRat (179529) 500000))⟩,
    ⟨356, true, ((mkRat (98633) 1000000))⟩,
    ⟨368, true, ((mkRat (120029) 1000000))⟩,
    ⟨45, true, ((mkRat (142659) 1000000))⟩,
    ⟨145, true, ((mkRat (12391) 100000))⟩,
    ⟨146, true, ((mkRat (18573) 100000))⟩,
    ⟨678, true, ((mkRat (124623) 1000000))⟩,
    ⟨235, true, ((mkRat (12353) 125000))⟩,
    ⟨49, false, ((mkRat (256761) 500000))⟩,
    ⟨279, true, ((mkRat (135159) 1000000))⟩,
    ⟨35, true, ((mkRat (150539) 1000000))⟩,
    ⟨345, false, ((mkRat (318221) 500000))⟩,
    ⟨36, true, ((mkRat (151977) 1000000))⟩,
    ⟨367, true, ((mkRat (100711) 1000000))⟩,
    ⟨689, true, ((mkRat (2089) 20000))⟩,
    ⟨467, false, ((mkRat (599399) 1000000))⟩,
    ⟨679, true, ((mkRat (130671) 1000000))⟩,
    ⟨79, false, ((mkRat (642277) 1000000))⟩,
    ⟨679, false, ((mkRat (413399) 1000000))⟩,
    ⟨24, true, ((mkRat (179531) 500000))⟩,
    ⟨37, true, ((mkRat (43211) 125000))⟩,
    ⟨579, false, ((mkRat (456277) 1000000))⟩,
    ⟨134, true, ((mkRat (37173) 100000))⟩,
    ⟨137, true, ((mkRat (91421) 250000))⟩,
    ⟨247, true, ((mkRat (321159) 1000000))⟩,
    ⟨345, true, ((mkRat (64729) 200000))⟩,
    ⟨357, true, ((mkRat (36543) 125000))⟩,
    ⟨359, true, ((mkRat (284633) 1000000))⟩,
    ⟨467, true, ((mkRat (316671) 1000000))⟩,
    ⟨468, true, ((mkRat (5809) 20000))⟩,
    ⟨18, true, ((mkRat (204883) 1000000))⟩,
    ⟨27, true, ((mkRat (47589) 250000))⟩,
    ⟨45, true, ((mkRat (7133) 50000))⟩,
    ⟨35, true, ((mkRat (9409) 62500))⟩,
    ⟨234, true, ((mkRat (34729) 250000))⟩,
    ⟨36, true, ((mkRat (75989) 500000))⟩,
    ⟨368, true, ((mkRat (3751) 31250))⟩,
    ⟨367, true, ((mkRat (20143) 200000))⟩,
    ⟨279, true, ((mkRat (135177) 1000000))⟩,
    ⟨379, true, ((mkRat (188283) 1000000))⟩,
    ⟨157, true, ((mkRat (76383) 500000))⟩,
    ⟨456, true, ((mkRat (66007) 500000))⟩,
    ⟨568, true, ((mkRat (109273) 1000000))⟩,
    ⟨579, true, ((mkRat (1597) 10000))⟩,
    ⟨135, true, ((mkRat (4153) 40000))⟩,
    ⟨245, true, ((mkRat (30851) 250000))⟩,
    ⟨167, true, ((mkRat (43003) 250000))⟩,
    ⟨578, true, ((mkRat (192199) 1000000))⟩,
    ⟨389, true, ((mkRat (86059) 500000))⟩,
    ⟨17, true, ((mkRat (169383) 500000))⟩,
    ⟨24, true, ((mkRat (44883) 125000))⟩,
    ⟨35, false, ((mkRat (92189) 200000))⟩,
    ⟨46, true, ((mkRat (183837) 500000))⟩,
    ⟨68, true, ((mkRat (295273) 1000000))⟩,
    ⟨78, true, ((mkRat (378199) 1000000))⟩,
    ⟨79, true, ((mkRat (3457) 10000))⟩,
    ⟨247, true, ((mkRat (321177) 1000000))⟩,
    ⟨345, true, ((mkRat (323647) 1000000))⟩,
    ⟨347, true, ((mkRat (374283) 1000000))⟩,
    ⟨348, true, ((mkRat (179059) 500000))⟩,
    ⟨357, true, ((mkRat (73087) 250000))⟩,
    ⟨358, true, ((mkRat (163969) 500000))⟩,
    ⟨13, true, ((mkRat (44883) 125000))⟩,
    ⟨368, true, ((mkRat (60017) 500000))⟩,
    ⟨45, true, ((mkRat (71331) 500000))⟩,
    ⟨25, false, ((mkRat (64987) 125000))⟩,
    ⟨145, true, ((mkRat (123911) 1000000))⟩,
    ⟨146, true, ((mkRat (37147) 200000))⟩,
    ⟨678, true, ((mkRat (124629) 1000000))⟩,
    ⟨235, true, ((mkRat (49413) 500000))⟩,
    ⟨49, false, ((mkRat (513477) 1000000))⟩,
    ⟨279, true, ((mkRat (135199) 1000000))⟩,
    ⟨345, false, ((mkRat (318217) 500000))⟩,
    ⟨26, true, ((mkRat (149253) 1000000))⟩,
    ⟨68, false, ((mkRat (321483) 500000))⟩,
    ⟨36, true, ((mkRat (7599) 50000))⟩,
    ⟨67, false, ((mkRat (446377) 1000000))⟩,
    ⟨367, true, ((mkRat (4029) 40000))⟩,
    ⟨689, true, ((mkRat (104451) 1000000))⟩,
    ⟨139, false, ((mkRat (330479) 500000))⟩,
    ⟨359, false, ((mkRat (556379) 1000000))⟩,
    ⟨679, true, ((mkRat (130673) 1000000))⟩,
    ⟨69, false, ((mkRat (1796) 3125))⟩,
    ⟨89, false, ((mkRat (455663) 1000000))⟩,
    ⟨24, true, ((mkRat (179533) 500000))⟩,
    ⟨37, true, ((mkRat (69141) 200000))⟩,
    ⟨134, true, ((mkRat (74347) 200000))⟩,
    ⟨137, true, ((mkRat (365737) 1000000))⟩,
    ⟨169, false, ((mkRat (237479) 500000))⟩,
    ⟨247, true, ((mkRat (321199) 1000000))⟩,
    ⟨357, true, ((mkRat (146179) 500000))⟩,
    ⟨358, true, ((mkRat (16397) 50000))⟩,
    ⟨467, true, ((mkRat (316673) 1000000))⟩,
    ⟨468, true, ((mkRat (290451) 1000000))⟩,
    ⟨18, true, ((mkRat (102443) 500000))⟩,
    ⟨27, true, ((mkRat (190363) 1000000))⟩,
    ⟨35, true, ((mkRat (75273) 500000))⟩,
    ⟨234, true, ((mkRat (69461) 500000))⟩,
    ⟨368, true, ((mkRat (24007) 200000))⟩,
    ⟨367, true, ((mkRat (50363) 500000))⟩,
    ⟨147, true, ((mkRat (24311) 250000))⟩,
    ⟨279, true, ((mkRat (16901) 125000))⟩,
    ⟨379, true, ((mkRat (47077) 250000))⟩,
    ⟨157, true, ((mkRat (152777) 1000000))⟩,
    ⟨456, true, ((mkRat (26403) 200000))⟩,
    ⟨568, true, ((mkRat (109281) 1000000))⟩,
    ⟨579, true, ((mkRat (3993) 25000))⟩,
    ⟨135, true, ((mkRat (51913) 500000))⟩,
    ⟨245, true, ((mkRat (24681) 200000))⟩,
    ⟨258, true, ((mkRat (79241) 500000))⟩,
    ⟨259, true, ((mkRat (57529) 500000))⟩,
    ⟨167, true, ((mkRat (172029) 1000000))⟩,
    ⟨168, true, ((mkRat (115391) 500000))⟩,
    ⟨578, true, ((mkRat (192223) 1000000))⟩,
    ⟨389, true, ((mkRat (172123) 1000000))⟩,
    ⟨158, true, ((mkRat (171281) 1000000))⟩,
    ⟨169, true, ((mkRat (73531) 500000))⟩,
    ⟨17, true, ((mkRat (338777) 1000000))⟩,
    ⟨24, true, ((mkRat (359067) 1000000))⟩,
    ⟨28, true, ((mkRat (172241) 500000))⟩,
    ⟨29, true, ((mkRat (150529) 500000))⟩,
    ⟨37, true, ((mkRat (172853) 500000))⟩,
    ⟨46, true, ((mkRat (367677) 1000000))⟩,
    ⟨68, true, ((mkRat (295281) 1000000))⟩,
    ⟨78, true, ((mkRat (378223) 1000000))⟩,
    ⟨79, true, ((mkRat (8643) 25000))⟩,
    ⟨137, true, ((mkRat (73151) 200000))⟩,
    ⟨139, true, ((mkRat (166531) 500000))⟩,
    ⟨247, true, ((mkRat (40151) 125000))⟩,
    ⟨345, true, ((mkRat (5057) 15625))⟩,
    ⟨347, true, ((mkRat (93577) 250000))⟩,
    ⟨348, true, ((mkRat (358123) 1000000))⟩,
    ⟨357, true, ((mkRat (292359) 1000000))⟩,
    ⟨358, true, ((mkRat (327949) 1000000))⟩,
    ⟨457, true, ((mkRat (89571) 250000))⟩,
    ⟨13, true, ((mkRat (359067) 1000000))⟩,
    ⟨123, false, ((mkRat (125653) 200000))⟩,
    ⟨356, true, ((mkRat (49317) 500000))⟩,
    ⟨57, false, ((mkRat (19669) 62500))⟩,
    ⟨145, true, ((mkRat (15489) 125000))⟩,
    ⟨136, false, ((mkRat (327931) 1000000))⟩,
    ⟨146, true, ((mkRat (23217) 125000))⟩,
    ⟨356, false, ((mkRat (292869) 1000000))⟩,
    ⟨678, true, ((mkRat (124631) 1000000))⟩,
    ⟨235, true, ((mkRat (98827) 1000000))⟩,
    ⟨15, false, ((mkRat (557751) 1000000))⟩,
    ⟨45, false, ((mkRat (500893) 1000000))⟩,
    ⟨58, false, ((mkRat (178843) 500000))⟩,
    ⟨19, false, ((mkRat (337971) 500000))⟩,
    ⟨49, false, ((mkRat (513457) 1000000))⟩,
    ⟨129, false, ((mkRat (383273) 500000))⟩,
    ⟨239, true, ((mkRat (109673) 1000000))⟩,
    ⟨249, false, ((mkRat (218251) 500000))⟩,
    ⟨279, true, ((mkRat (67609) 500000))⟩,
    ⟨349, false, ((mkRat (37851) 125000))⟩,
    ⟨135, false, ((mkRat (37401) 62500))⟩,
    ⟨159, false, ((mkRat (13351) 25000))⟩,
    ⟨567, false, ((mkRat (368809) 1000000))⟩,
    ⟨245, false, ((mkRat (640973) 1000000))⟩,
    ⟨345, false, ((mkRat (63643) 100000))⟩,
    ⟨459, false, ((mkRat (351297) 1000000))⟩,
    ⟨589, false, ((mkRat (92217) 250000))⟩,
    ⟨256, true, ((mkRat (101501) 1000000))⟩,
    ⟨67, false, ((mkRat (111593) 250000))⟩,
    ⟨367, true, ((mkRat (25183) 250000))⟩,
    ⟨456, false, ((mkRat (111199) 250000))⟩,
    ⟨468, false, ((mkRat (592263) 1000000))⟩,
    ⟨159, true, ((mkRat (14683) 125000))⟩,
    ⟨346, false, ((mkRat (389147) 1000000))⟩,
    ⟨369, false, ((mkRat (180763) 500000))⟩,
    ⟨469, false, ((mkRat (276073) 1000000))⟩,
    ⟨689, true, ((mkRat (26113) 250000))⟩,
    ⟨467, false, ((mkRat (299699) 500000))⟩,
    ⟨56, false, ((mkRat (57139) 200000))⟩,
    ⟨126, false, ((mkRat (599757) 1000000))⟩,
    ⟨568, false, ((mkRat (223267) 500000))⟩,
    ⟨359, false, ((mkRat (278189) 500000))⟩,
    ⟨679, true, ((mkRat (65337) 500000))⟩,
    ⟨19, true, ((mkRat (19999) 125000))⟩,
    ⟨59, false, ((mkRat (158301) 500000))⟩,
    ⟨69, false, ((mkRat (574719) 1000000))⟩,
    ⟨89, false, ((mkRat (455657) 1000000))⟩,
    ⟨569, false, ((mkRat (181997) 500000))⟩,
    ⟨689, false, ((mkRat (19457) 50000))⟩,
    ⟨124, true, ((mkRat (3129) 20000))⟩,
    ⟨127, true, ((mkRat (130543) 500000))⟩,
    ⟨129, true, ((mkRat (190719) 1000000))⟩]
theorem bittt_node_rmmppppmmpppppEndRecords_eq : bittt_node_rmmppppmmpppppEndRecords = bittt_node_rmmppppmmpppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmpppppEndArea0_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea1_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea2_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea3_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea4_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea5_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea6_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea7_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea8_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea9_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea10_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea11_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea12_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea13_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea14_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea15_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea16_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea17_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea18_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea19_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea20_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea21_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea22_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea23_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea24_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea25_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea26_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea27_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea28_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea29_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea30_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea31_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea32_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea33_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea34_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea35_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea36_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea37_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea38_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea39_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea40_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea41_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea42_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea43_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea44_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea45_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (540,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea46_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (552,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea47_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (564,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea48_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (576,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea49_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (588,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea50_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (600,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea51_checked :
    bittt_node_rmmppppmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 bittt_node_rmmppppmmpppppEndRecords (612,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppppEndArea_checked :
    bittt_node_rmmppppmmpppppEnd.area.check .bittt bittt_node_rmmppppmmpppppEndInput bittt_node_rmmppppmmpppppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmpppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 2)] bittt_node_rmmppppmmpppppEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmpppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppppEndArea0_checked, bittt_node_rmmppppmmpppppEndArea1_checked, bittt_node_rmmppppmmpppppEndArea2_checked, bittt_node_rmmppppmmpppppEndArea3_checked, bittt_node_rmmppppmmpppppEndArea4_checked, bittt_node_rmmppppmmpppppEndArea5_checked, bittt_node_rmmppppmmpppppEndArea6_checked, bittt_node_rmmppppmmpppppEndArea7_checked, bittt_node_rmmppppmmpppppEndArea8_checked, bittt_node_rmmppppmmpppppEndArea9_checked, bittt_node_rmmppppmmpppppEndArea10_checked, bittt_node_rmmppppmmpppppEndArea11_checked, bittt_node_rmmppppmmpppppEndArea12_checked, bittt_node_rmmppppmmpppppEndArea13_checked, bittt_node_rmmppppmmpppppEndArea14_checked, bittt_node_rmmppppmmpppppEndArea15_checked, bittt_node_rmmppppmmpppppEndArea16_checked, bittt_node_rmmppppmmpppppEndArea17_checked, bittt_node_rmmppppmmpppppEndArea18_checked, bittt_node_rmmppppmmpppppEndArea19_checked, bittt_node_rmmppppmmpppppEndArea20_checked, bittt_node_rmmppppmmpppppEndArea21_checked, bittt_node_rmmppppmmpppppEndArea22_checked, bittt_node_rmmppppmmpppppEndArea23_checked, bittt_node_rmmppppmmpppppEndArea24_checked, bittt_node_rmmppppmmpppppEndArea25_checked, bittt_node_rmmppppmmpppppEndArea26_checked, bittt_node_rmmppppmmpppppEndArea27_checked, bittt_node_rmmppppmmpppppEndArea28_checked, bittt_node_rmmppppmmpppppEndArea29_checked, bittt_node_rmmppppmmpppppEndArea30_checked, bittt_node_rmmppppmmpppppEndArea31_checked, bittt_node_rmmppppmmpppppEndArea32_checked, bittt_node_rmmppppmmpppppEndArea33_checked, bittt_node_rmmppppmmpppppEndArea34_checked, bittt_node_rmmppppmmpppppEndArea35_checked, bittt_node_rmmppppmmpppppEndArea36_checked, bittt_node_rmmppppmmpppppEndArea37_checked, bittt_node_rmmppppmmpppppEndArea38_checked, bittt_node_rmmppppmmpppppEndArea39_checked, bittt_node_rmmppppmmpppppEndArea40_checked, bittt_node_rmmppppmmpppppEndArea41_checked, bittt_node_rmmppppmmpppppEndArea42_checked, bittt_node_rmmppppmmpppppEndArea43_checked, bittt_node_rmmppppmmpppppEndArea44_checked, bittt_node_rmmppppmmpppppEndArea45_checked, bittt_node_rmmppppmmpppppEndArea46_checked, bittt_node_rmmppppmmpppppEndArea47_checked, bittt_node_rmmppppmmpppppEndArea48_checked, bittt_node_rmmppppmmpppppEndArea49_checked, bittt_node_rmmppppmmpppppEndArea50_checked, bittt_node_rmmppppmmpppppEndArea51_checked]

theorem bittt_node_rmmppppmmpppppEnd_checked : bittt_node_rmmppppmmpppppEnd.check .bittt bittt_node_rmmppppmmpppppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmpppppEndSigns_checked bittt_node_rmmppppmmpppppEndArea_checked
  rw [← bittt_node_rmmppppmmpppppEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmppppp : Branch :=
  .refine bittt_node_rmmppppmmpppppStage0 (.refine bittt_node_rmmppppmmpppppStage1 (.weighted bittt_node_rmmppppmmpppppEnd))

theorem bittt_node_rmmppppmmppppp_checked : bittt_node_rmmppppmmppppp.check .bittt [((mkRat (170583) 500000), 1), ((mkRat (33863) 100000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (9153) 50000), (mkRat (40273) 62500)), ((mkRat (36969) 200000), (mkRat (600259) 1000000)), ((mkRat (198893) 500000), (mkRat (225631) 250000)), ((mkRat (3403) 15625), (mkRat (122337) 200000)), ((mkRat (740663) 1000000), 1), ((mkRat (501761) 1000000), (mkRat (11027) 12500)), ((mkRat (24361) 50000), (mkRat (441077) 500000)), ((mkRat (739311) 1000000), 1), ((mkRat (156691) 500000), (mkRat (728977) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmmppppmmpppppStage0.check .bittt bittt_node_rmmppppmmpppppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmmppppmmpppppStage1.check .bittt bittt_node_rmmppppmmpppppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmmppppmmpppppEnd.check .bittt bittt_node_rmmppppmmpppppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rmmppppmmpppppStage0_checked, bittt_node_rmmppppmmpppppStage1_checked, bittt_node_rmmppppmmpppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
