module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (120408769) 1417187500)),
    .box (0, 3, 9) true ((mkRat (-92729424009) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-1209139091) 9070000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (3, 5, 8) false ((mkRat (45312340933) 500000000000)),
    .box (4, 5, 7) true ((mkRat (55643518961) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (16411785669) 25000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (5139) 15625))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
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
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813390127) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (954538903) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (395167199147) 500000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (364481395161) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (127956895809) 181400000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (1407116107) 6250000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [48, 28, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [52, 40, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (582539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 15, 10, 13, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (124133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 29, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (3193) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 60, 32, 6, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (126857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 62, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (50403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (148639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [31, 11, 40, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 19, 40, 10, 59], ⟨areaIndex (3, 7, 9), true, ((mkRat (31067) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [27, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (60941) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 6 7), [37, 1, 16, 22, 11, 24, 58], ⟨areaIndex (1, 5, 7), true, ((mkRat (123099) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 30, 18, 27, 14, 29, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 19, 27, 15, 29, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [68, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (309099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 62], ⟨areaIndex (0, 4, 6), false, ((mkRat (385747) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 62, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (312857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 52, 65], ⟨areaIndex (0, 7, 9), false, ((mkRat (662479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 69], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 70], ⟨areaIndex (0, 7, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 67], ⟨areaIndex (3, 4, 5), true, ((mkRat (153941) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 66, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (68267) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [51, 34, 15, 60, 6, 65], ⟨areaIndex (0, 4, 5), true, ((mkRat (120337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [51, 34, 15, 60, 0, 64, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (49533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [51, 34, 15, 60, 75, 36, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [51, 34, 15, 60, 76, 66], ⟨areaIndex (5, 7, 9), true, ((mkRat (28717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [72, 67, 12, 79, 3, 61, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (19437) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [52, 40, 76, 65, 46, 47], ⟨areaIndex (0, 2, 9), false, ((mkRat (877997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 76, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (281061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 76, 65, 16, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (1509) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [53, 81, 14, 13, 50, 36], ⟨areaIndex (3, 5, 8), false, ((mkRat (180803) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [74, 82, 15, 13, 73, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (4417) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [74, 82, 15, 13, 48, 78, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (652043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [74, 82, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (143629) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [89, 67, 32, 28, 6, 88], ⟨areaIndex (0, 3, 6), true, ((mkRat (13969) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [56, 40, 66, 31, 48, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (419711) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [87, 42, 63, 32, 56, 90, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (153383) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [93, 86, 40, 38, 0, 2, 71], ⟨areaIndex (0, 1, 9), true, ((mkRat (3079) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [93, 86, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (325531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 91, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (32569) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [13, 15, 82], ⟨areaIndex (0, 7, 9), true, ((mkRat (75217) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 86], ⟨areaIndex (4, 6, 7), true, ((mkRat (17661) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [96, 15, 10, 13, 95], ⟨areaIndex (0, 3, 5), true, ((mkRat (18207) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 95], ⟨areaIndex (0, 4, 5), true, ((mkRat (127567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 78, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (134847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 99, 32, 6, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (28061) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 102, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (104591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 85], ⟨areaIndex (1, 3, 4), true, ((mkRat (77019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 98, 97, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (6133) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 97, 40, 10, 85], ⟨areaIndex (3, 7, 9), true, ((mkRat (32919) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [77, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (1956) 15625))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 83, 94, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100401) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [78, 1, 11, 108, 96, 80, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (134853) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 97, 77, 15, 78, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (26837) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [109, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (320853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (379023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 99, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (144291) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 102, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (65261) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 110], ⟨areaIndex (0, 7, 9), true, ((mkRat (64037) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 107], ⟨areaIndex (3, 4, 5), true, ((mkRat (19449) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 106, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (70119) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 105], ⟨areaIndex (4, 6, 7), true, ((mkRat (8879) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 99, 0, 104, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (49881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [112, 107, 12, 100, 3, 101, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 115, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (270677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 115, 65, 16, 118], ⟨areaIndex (6, 7, 9), true, ((mkRat (104367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [95, 110, 15, 13, 114, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (145743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [95, 110, 15, 13, 48, 117, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (644771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [95, 110, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (357) 500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 107, 32, 28, 6, 123], ⟨areaIndex (0, 3, 6), true, ((mkRat (1419) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [113, 42, 103, 32, 56, 125, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (611257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [127, 122, 40, 38, 0, 2, 111], ⟨areaIndex (0, 1, 9), true, ((mkRat (31193) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [127, 122, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (162483) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 126, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (3279) 10000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 122], ⟨areaIndex (4, 6, 7), true, ((mkRat (290367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [130, 15, 10, 13, 129], ⟨areaIndex (0, 3, 5), true, ((mkRat (5849) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 129], ⟨areaIndex (0, 4, 5), true, ((mkRat (127789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 117, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (67953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 132, 32, 6, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (14197) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 135, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (5253) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 121], ⟨areaIndex (1, 3, 4), true, ((mkRat (159947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 131, 115, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (106459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 115, 40, 10, 121], ⟨areaIndex (3, 7, 9), true, ((mkRat (43557) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [116, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (62781) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 120, 128, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100793) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [117, 1, 11, 141, 130, 119, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (136447) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 115, 116, 15, 117, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (142119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [142, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (322447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 135], ⟨areaIndex (0, 4, 6), false, ((mkRat (756381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 132, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (360443) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 135, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (32797) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 143], ⟨areaIndex (0, 7, 9), true, ((mkRat (328119) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (155781) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 139, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (90057) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 138], ⟨areaIndex (4, 6, 7), true, ((mkRat (292459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 132, 0, 137, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (100417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [145, 140, 12, 133, 3, 134, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (3931) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 148, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (26671) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 148, 65, 16, 151], ⟨areaIndex (6, 7, 9), true, ((mkRat (13699) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [129, 143, 15, 13, 147, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (29247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [129, 143, 15, 13, 48, 150, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (64279) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [129, 143, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (713581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [157, 140, 32, 28, 6, 156], ⟨areaIndex (0, 3, 6), true, ((mkRat (142409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [146, 42, 136, 32, 56, 158, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (76389) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [160, 155, 40, 38, 0, 2, 144], ⟨areaIndex (0, 1, 9), true, ((mkRat (156223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [160, 155, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (32493) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 159, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (328409) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 155], ⟨areaIndex (4, 6, 7), true, ((mkRat (36949) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [163, 15, 10, 13, 162], ⟨areaIndex (0, 3, 5), true, ((mkRat (73157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (127803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 150, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (137007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 165, 32, 6, 157], ⟨areaIndex (0, 3, 6), true, ((mkRat (7121) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 168, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (52593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 154], ⟨areaIndex (1, 3, 4), true, ((mkRat (81163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 164, 148, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (110669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 148, 40, 10, 154], ⟨areaIndex (3, 7, 9), true, ((mkRat (178203) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [149, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (25121) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 153, 161, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100847) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [150, 1, 11, 174, 163, 152, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (137657) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 148, 149, 15, 150, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (145639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [175, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (323657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 168], ⟨areaIndex (0, 4, 6), false, ((mkRat (755931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 165, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (720797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 168, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (16421) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 176], ⟨areaIndex (0, 7, 9), true, ((mkRat (331639) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 173], ⟨areaIndex (3, 4, 5), true, ((mkRat (62321) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 172, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (364203) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 171], ⟨areaIndex (4, 6, 7), true, ((mkRat (296669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 165, 0, 170, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (2517) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [178, 173, 12, 166, 3, 167, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (49207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 181, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (5299) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 181, 65, 16, 184], ⟨areaIndex (6, 7, 9), true, ((mkRat (112133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [162, 176, 15, 13, 180, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (36579) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [162, 176, 15, 13, 48, 183, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (321091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [162, 176, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (142711) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [190, 173, 32, 28, 6, 189], ⟨areaIndex (0, 3, 6), true, ((mkRat (28511) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [190, 173, 32, 28, 183, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (93147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [179, 42, 169, 32, 56, 191, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (122219) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [194, 188, 40, 38, 0, 2, 177], ⟨areaIndex (0, 1, 9), true, ((mkRat (156409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [194, 188, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (162463) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [193, 192, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (164351) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 193, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279147) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 188], ⟨areaIndex (4, 6, 7), true, ((mkRat (298133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [197, 15, 10, 13, 196], ⟨areaIndex (0, 3, 5), true, ((mkRat (73179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 196], ⟨areaIndex (0, 4, 5), true, ((mkRat (25561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 183, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (137461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 200, 32, 6, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (142561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 203, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (52613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [183, 32, 28, 198, 190], ⟨areaIndex (3, 6, 7), true, ((mkRat (93169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 187], ⟨areaIndex (1, 3, 4), true, ((mkRat (32681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 199, 181, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (56321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 181, 40, 10, 187], ⟨areaIndex (3, 7, 9), true, ((mkRat (45001) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [182, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (12561) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 186, 195, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100893) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [183, 1, 11, 210, 197, 185, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (138179) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 181, 182, 15, 183, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (36783) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [211, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (324179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 203], ⟨areaIndex (0, 4, 6), false, ((mkRat (75579) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 200, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (720753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [205, 203, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (32873) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [209, 201, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (69283) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 212], ⟨areaIndex (0, 7, 9), true, ((mkRat (83283) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 209], ⟨areaIndex (3, 4, 5), true, ((mkRat (31161) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 208, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (91501) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 205, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279169) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 207], ⟨areaIndex (4, 6, 7), true, ((mkRat (149321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [48, 28, 217, 203, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (410127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 200, 0, 206, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (63) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [214, 209, 12, 201, 3, 202, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (9847) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 218, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (528407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 218, 65, 16, 222], ⟨areaIndex (6, 7, 9), true, ((mkRat (56643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [196, 212, 15, 13, 216, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (73181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [196, 212, 15, 13, 48, 220, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (2006) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [196, 212, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (44597) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [229, 209, 32, 28, 6, 228], ⟨areaIndex (0, 3, 6), true, ((mkRat (7131) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [229, 209, 32, 28, 220, 221], ⟨areaIndex (3, 6, 7), true, ((mkRat (93471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [215, 42, 204, 32, 56, 230, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (38193) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [233, 227, 40, 38, 0, 2, 213], ⟨areaIndex (0, 1, 9), true, ((mkRat (156489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [233, 227, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (81231) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [232, 231, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (329091) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 232, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279471) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 227], ⟨areaIndex (4, 6, 7), true, ((mkRat (149643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [236, 15, 10, 13, 235], ⟨areaIndex (0, 3, 5), true, ((mkRat (73207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 235], ⟨areaIndex (0, 4, 5), true, ((mkRat (63903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 220, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (137667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 239, 32, 6, 229], ⟨areaIndex (0, 3, 6), true, ((mkRat (35657) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 242, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (21049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [220, 32, 28, 237, 229], ⟨areaIndex (3, 6, 7), true, ((mkRat (18703) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 226], ⟨areaIndex (1, 3, 4), true, ((mkRat (81933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 238, 218, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (113511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 218, 40, 10, 226], ⟨areaIndex (3, 7, 9), true, ((mkRat (7231) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 225, 234, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (6307) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [220, 1, 11, 248, 236, 224, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (138441) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 218, 219, 15, 220, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (36943) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [249, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (324441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 242], ⟨areaIndex (0, 4, 6), false, ((mkRat (755723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 239, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (720697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [244, 242, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (329143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 250], ⟨areaIndex (0, 7, 9), true, ((mkRat (83443) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 247, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (14671) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 244, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (55903) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 246], ⟨areaIndex (4, 6, 7), true, ((mkRat (299511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [223, 24, 12, 1, 65, 23, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (4201) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 239, 0, 245, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (100851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [252, 209, 12, 240, 3, 241, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (1539) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 255, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (527767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 255, 65, 16, 258], ⟨areaIndex (6, 7, 9), true, ((mkRat (11379) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [235, 250, 15, 13, 254, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (73211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [235, 250, 15, 13, 48, 256, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (40113) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [235, 250, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (14271) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [265, 209, 32, 28, 6, 264], ⟨areaIndex (0, 3, 6), true, ((mkRat (71327) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [265, 209, 32, 28, 256, 257], ⟨areaIndex (3, 6, 7), true, ((mkRat (93649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [253, 42, 243, 32, 56, 266, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (15277) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [269, 263, 40, 38, 0, 2, 251], ⟨areaIndex (0, 1, 9), true, ((mkRat (15653) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [269, 263, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (162461) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [268, 267, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (329303) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 268, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279649) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 263], ⟨areaIndex (4, 6, 7), true, ((mkRat (29979) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [272, 15, 10, 13, 271], ⟨areaIndex (0, 3, 5), true, ((mkRat (73223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 256, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (34439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 275, 32, 6, 265], ⟨areaIndex (0, 3, 6), true, ((mkRat (142657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 277, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (105253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [256, 32, 28, 273, 265], ⟨areaIndex (3, 6, 7), true, ((mkRat (23417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 262], ⟨areaIndex (1, 3, 4), true, ((mkRat (32813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 274, 255, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (113887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 255, 40, 10, 262], ⟨areaIndex (3, 7, 9), true, ((mkRat (181107) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 261, 270, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100921) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [256, 1, 11, 283, 272, 260, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (69279) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 255, 219, 15, 256, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (74023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [284, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (162279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 277], ⟨areaIndex (0, 4, 6), false, ((mkRat (377847) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 275, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (144133) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [279, 277, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (13173) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 285], ⟨areaIndex (0, 7, 9), true, ((mkRat (167023) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 282, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (367107) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 279, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (69917) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 281], ⟨areaIndex (4, 6, 7), true, ((mkRat (299887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 275, 0, 280, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (100873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [287, 209, 12, 240, 3, 276, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 290, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (527493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 290, 65, 16, 293], ⟨areaIndex (6, 7, 9), true, ((mkRat (114007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [271, 285, 15, 13, 289, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (146449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [271, 285, 15, 13, 48, 291, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (320879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [271, 285, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (713549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [299, 209, 32, 28, 6, 298], ⟨areaIndex (0, 3, 6), true, ((mkRat (142669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [299, 209, 32, 28, 291, 292], ⟨areaIndex (3, 6, 7), true, ((mkRat (93727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [288, 42, 278, 32, 56, 300, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (24443) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [303, 297, 40, 38, 0, 2, 286], ⟨areaIndex (0, 1, 9), true, ((mkRat (39137) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [303, 297, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (324921) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [302, 301, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (82349) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 302, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279727) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 297], ⟨areaIndex (4, 6, 7), true, ((mkRat (300007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [306, 15, 10, 13, 305], ⟨areaIndex (0, 3, 5), true, ((mkRat (146459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 305], ⟨areaIndex (0, 4, 5), true, ((mkRat (127807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 291, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (137793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 309, 32, 6, 299], ⟨areaIndex (0, 3, 6), true, ((mkRat (14267) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 312, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (105257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [291, 32, 28, 307, 299], ⟨areaIndex (3, 6, 7), true, ((mkRat (18747) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 308, 290, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (114049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 290, 40, 10, 296], ⟨areaIndex (3, 7, 9), true, ((mkRat (29) 160))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 295, 304, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (4037) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [291, 1, 11, 317, 306, 294, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (8663) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 290, 219, 15, 291, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (148163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [318, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (5072) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 312], ⟨areaIndex (0, 4, 6), false, ((mkRat (755681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 309, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (180163) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [314, 312, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (65881) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 319], ⟨areaIndex (0, 7, 9), true, ((mkRat (334163) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 316, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (1469) 4000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 314, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (55947) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [40, 259, 319], ⟨areaIndex (4, 5, 7), true, ((mkRat (86547) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 315], ⟨areaIndex (4, 6, 7), true, ((mkRat (300049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [321, 209, 12, 310, 3, 311, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (6157) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 324, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (32961) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 324, 65, 16, 328], ⟨areaIndex (6, 7, 9), true, ((mkRat (114101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [305, 319, 15, 13, 323, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (146461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [305, 319, 15, 13, 48, 325, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (80217) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [305, 319, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (178387) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [333, 209, 32, 28, 6, 332], ⟨areaIndex (0, 3, 6), true, ((mkRat (5707) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [333, 209, 32, 28, 325, 326], ⟨areaIndex (3, 6, 7), true, ((mkRat (293) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [322, 42, 313, 32, 56, 334, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (611073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [337, 331, 40, 38, 0, 2, 320], ⟨areaIndex (0, 1, 9), true, ((mkRat (39139) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [337, 331, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (649841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [336, 335, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (65887) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 336, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (3497) 12500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 331], ⟨areaIndex (4, 6, 7), true, ((mkRat (300101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [340, 15, 10, 13, 339], ⟨areaIndex (0, 3, 5), true, ((mkRat (29293) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 325, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (13781) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 343, 32, 6, 333], ⟨areaIndex (0, 3, 6), true, ((mkRat (35669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 345, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (52629) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [325, 32, 28, 341, 333], ⟨areaIndex (3, 6, 7), true, ((mkRat (23441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 330], ⟨areaIndex (1, 3, 4), true, ((mkRat (164187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 342, 324, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (114119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 324, 40, 10, 330], ⟨areaIndex (3, 7, 9), true, ((mkRat (181311) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 329, 338, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100927) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [348, 5, 6, 21, 0, 329, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (10237) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 324, 219, 15, 325, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (148213) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 327, 344, 13, 4, 341, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (138219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 345], ⟨areaIndex (0, 4, 6), false, ((mkRat (30227) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 343, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (360323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [347, 345, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (2059) 6250))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 353], ⟨areaIndex (0, 7, 9), true, ((mkRat (334213) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 350, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (367311) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 347, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (69941) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 349], ⟨areaIndex (4, 6, 7), true, ((mkRat (300119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [355, 209, 12, 310, 3, 344, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (49257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 358, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (263663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 358, 65, 16, 361], ⟨areaIndex (6, 7, 9), true, ((mkRat (114141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [339, 353, 15, 13, 357, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (73233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [339, 353, 15, 13, 48, 359, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (641727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [366, 209, 32, 28, 6, 365], ⟨areaIndex (0, 3, 6), true, ((mkRat (71339) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [366, 209, 32, 28, 359, 360], ⟨areaIndex (3, 6, 7), true, ((mkRat (3751) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 40, 350, 31, 362, 352, 354], ⟨areaIndex (2, 5, 9), true, ((mkRat (104649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [356, 42, 346, 32, 56, 334, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (9548) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [370, 364, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (8123) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [369, 5, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (290649) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [368, 367, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (329453) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 368, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (11191) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 364], ⟨areaIndex (4, 6, 7), true, ((mkRat (300141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [373, 15, 10, 13, 371], ⟨areaIndex (0, 3, 5), true, ((mkRat (36617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [359, 32, 28, 374, 366], ⟨areaIndex (3, 6, 7), true, ((mkRat (5861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 375, 358, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (114149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 358, 40, 10, 363], ⟨areaIndex (3, 7, 9), true, ((mkRat (181337) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 358, 219, 15, 359, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (29647) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [351, 376, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (68079) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 379, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (367337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 377, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (8743) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [40, 259, 380], ⟨areaIndex (4, 5, 7), true, ((mkRat (17313) 50000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 378], ⟨areaIndex (4, 6, 7), true, ((mkRat (300149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [371, 380, 15, 13, 48, 382, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (641723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [386, 209, 32, 28, 382, 383], ⟨areaIndex (3, 6, 7), true, ((mkRat (93781) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 381 (0, 1, 3) false, [((mkRat (-68079) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 382 (3, 4, 7) false, [((mkRat (-1367337) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 383 (3, 5, 7) false, [((mkRat (-8743) 31250), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 387 (3, 6, 7) false, [((mkRat (-93781) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 379 (3, 7, 9) true, [((mkRat (-181337) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 372 (0, 2, 9) true, [((mkRat (-290649) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 32 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 384 (4, 5, 7) true, [((mkRat (-17313) 50000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 385 (4, 6, 7) true, [((mkRat (-300149) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 17 (0, 6, 9) true, [((mkRat (-279) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 11 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 0, true, ((mkRat (68079) 200000))⟩,
    ⟨1, 9, true, ((mkRat (249001) 500000))⟩,
    ⟨2, 4, false, ((mkRat (645477) 1000000))⟩,
    ⟨3, 6, false, ((mkRat (113357) 125000))⟩,
    ⟨4, 12, false, ((mkRat (96277) 125000))⟩,
    ⟨5, 1, true, ((mkRat (82369) 250000))⟩,
    ⟨6, 7, true, ((mkRat (213999) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (176733) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (168803) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (308407) 500000))⟩,
    ⟨10, 7, false, ((mkRat (39387) 62500))⟩,
    ⟨11, 6, true, ((mkRat (196147) 500000))⟩,
    ⟨12, 8, true, ((mkRat (370157) 500000))⟩,
    ⟨3, 6, false, ((mkRat (906511) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (6697) 31250))⟩,
    ⟨7, 5, true, ((mkRat (22133) 125000))⟩,
    ⟨8, 4, true, ((mkRat (33789) 200000))⟩,
    ⟨9, 5, false, ((mkRat (123339) 200000))⟩,
    ⟨11, 6, true, ((mkRat (196201) 500000))⟩,
    ⟨3, 6, false, ((mkRat (453173) 500000))⟩,
    ⟨6, 7, true, ((mkRat (214379) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (88567) 500000))⟩,
    ⟨8, 4, true, ((mkRat (6759) 40000))⟩,
    ⟨9, 5, false, ((mkRat (61667) 100000))⟩,
    ⟨10, 7, false, ((mkRat (19693) 31250))⟩,
    ⟨11, 6, true, ((mkRat (392429) 1000000))⟩],
    [((mkRat (68079) 200000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6759) 40000), (mkRat (645477) 1000000)), ((mkRat (88567) 500000), (mkRat (61667) 100000)), ((mkRat (392429) 1000000), (mkRat (453173) 500000)), ((mkRat (214379) 1000000), (mkRat (19693) 31250)), ((mkRat (370157) 500000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (18733996273) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-11711432777) 28343750000)),
    .box (0, 4, 6) false ((mkRat (-15740172963) 113375000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (3, 5, 8) false ((mkRat (71850714673) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (14603736713) 500000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (655811689) 1000000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (82369) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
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
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406655399) 500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (476842907) 500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (196599992543) 250000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (181522034309) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (638040920689) 907000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (1407116107) 6250000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [48, 28, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [52, 40, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (290843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 15, 10, 13, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (997) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 29, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (31933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 60, 32, 6, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (127269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 62, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (50461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (148857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [31, 11, 40, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (9953) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 19, 40, 10, 59], ⟨areaIndex (3, 7, 9), true, ((mkRat (155563) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [27, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (60947) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 6 7), [37, 1, 16, 22, 11, 24, 58], ⟨areaIndex (1, 5, 7), true, ((mkRat (123099) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [13, 30, 18, 27, 14, 29, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 19, 27, 15, 29, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (113417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [68, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (309099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 62], ⟨areaIndex (0, 4, 6), false, ((mkRat (385541) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 62, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (313269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 52, 65], ⟨areaIndex (0, 7, 9), false, ((mkRat (330813) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [13, 14, 69], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 70], ⟨areaIndex (0, 7, 9), true, ((mkRat (299417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 67], ⟨areaIndex (3, 4, 5), true, ((mkRat (153947) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 66, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (341563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [51, 34, 15, 60, 6, 65], ⟨areaIndex (0, 4, 5), true, ((mkRat (30113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [51, 34, 15, 60, 0, 64, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (99089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [51, 34, 15, 60, 75, 36, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [51, 34, 15, 60, 76, 66], ⟨areaIndex (5, 7, 9), true, ((mkRat (28723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [72, 67, 12, 79, 3, 61, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (97189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [52, 40, 76, 65, 46, 47], ⟨areaIndex (0, 2, 9), false, ((mkRat (13717) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 76, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (561269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 76, 65, 16, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (96663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [53, 81, 14, 13, 50, 36], ⟨areaIndex (3, 5, 8), false, ((mkRat (722027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [53, 81, 14, 13, 52, 39], ⟨areaIndex (4, 5, 7), false, ((mkRat (358561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [74, 82, 15, 13, 73, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (8849) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [74, 82, 15, 13, 48, 78, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (325787) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [90, 67, 32, 28, 6, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (5593) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [56, 40, 66, 31, 48, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (209853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [87, 42, 63, 32, 56, 88, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (612601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [93, 86, 40, 38, 0, 2, 71], ⟨areaIndex (0, 1, 9), true, ((mkRat (154043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [93, 86, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (325003) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 91, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (13033) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [13, 15, 82], ⟨areaIndex (0, 7, 9), true, ((mkRat (75223) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 86], ⟨areaIndex (4, 6, 7), true, ((mkRat (282663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [96, 15, 10, 13, 95], ⟨areaIndex (0, 3, 5), true, ((mkRat (18239) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 95], ⟨areaIndex (0, 4, 5), true, ((mkRat (5111) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 78, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (67443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 99, 32, 6, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (140443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 102, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (10463) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 85], ⟨areaIndex (1, 3, 4), true, ((mkRat (4821) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 98, 97, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (393) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 97, 40, 10, 85], ⟨areaIndex (3, 7, 9), true, ((mkRat (164849) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [77, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (62599) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 83, 94, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (4017) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [78, 1, 11, 108, 96, 80, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (2108) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 97, 77, 15, 78, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (67109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [109, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (20057) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (189477) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 99, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (721199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 102, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (326443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 110], ⟨areaIndex (0, 7, 9), true, ((mkRat (160109) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 107], ⟨areaIndex (3, 4, 5), true, ((mkRat (155599) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 106, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (350849) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 105], ⟨areaIndex (4, 6, 7), true, ((mkRat (1137) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 99, 0, 104, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (24947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [112, 107, 12, 100, 3, 101, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 115, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (135117) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 115, 65, 16, 118], ⟨areaIndex (6, 7, 9), true, ((mkRat (104511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [95, 110, 15, 13, 114, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (73) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [95, 110, 15, 13, 48, 117, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (644171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [95, 110, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (713) 1000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 107, 32, 28, 6, 123], ⟨areaIndex (0, 3, 6), true, ((mkRat (142069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [113, 42, 103, 32, 56, 125, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (24443) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [127, 122, 40, 38, 0, 2, 111], ⟨areaIndex (0, 1, 9), true, ((mkRat (155993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [127, 122, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (20289) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 126, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (328069) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 122], ⟨areaIndex (4, 6, 7), true, ((mkRat (290511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [130, 15, 10, 13, 129], ⟨areaIndex (0, 3, 5), true, ((mkRat (146403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 129], ⟨areaIndex (0, 4, 5), true, ((mkRat (31981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 117, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (33987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 132, 32, 6, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (8883) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 135, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (6569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 121], ⟨areaIndex (1, 3, 4), true, ((mkRat (160209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 131, 115, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (106613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 115, 40, 10, 121], ⟨areaIndex (3, 7, 9), true, ((mkRat (174519) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [116, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (15697) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 120, 128, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (10081) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [117, 1, 11, 141, 130, 119, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (136509) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 115, 116, 15, 117, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (71079) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [142, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (322509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 135], ⟨areaIndex (0, 4, 6), false, ((mkRat (756223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 132, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (180177) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 135, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (5127) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 143], ⟨areaIndex (0, 7, 9), true, ((mkRat (164079) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (38947) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 139, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (360519) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 138], ⟨areaIndex (4, 6, 7), true, ((mkRat (292613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 132, 0, 137, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (50223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [145, 140, 12, 133, 3, 134, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 148, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (33283) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 148, 65, 16, 151], ⟨areaIndex (6, 7, 9), true, ((mkRat (21951) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [129, 143, 15, 13, 147, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (36603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [129, 143, 15, 13, 48, 150, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (642381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [129, 143, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (712719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [157, 140, 32, 28, 6, 156], ⟨areaIndex (0, 3, 6), true, ((mkRat (5701) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [146, 42, 136, 32, 56, 158, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (610961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [160, 155, 40, 38, 0, 2, 144], ⟨areaIndex (0, 1, 9), true, ((mkRat (19531) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [160, 155, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (649191) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 159, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (13141) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 155], ⟨areaIndex (4, 6, 7), true, ((mkRat (59151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [163, 15, 10, 13, 162], ⟨areaIndex (0, 3, 5), true, ((mkRat (73241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (25587) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 150, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (68527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 165, 32, 6, 157], ⟨areaIndex (0, 3, 6), true, ((mkRat (28507) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 168, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (105219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 154], ⟨areaIndex (1, 3, 4), true, ((mkRat (81299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 164, 148, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (27709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 148, 40, 10, 154], ⟨areaIndex (3, 7, 9), true, ((mkRat (44627) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [149, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (125619) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 153, 161, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100863) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [150, 1, 11, 174, 163, 152, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (137717) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 148, 149, 15, 150, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (145683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [175, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (323717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 168], ⟨areaIndex (0, 4, 6), false, ((mkRat (94477) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 165, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (720629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 168, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (65707) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 176], ⟨areaIndex (0, 7, 9), true, ((mkRat (331683) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 173], ⟨areaIndex (3, 4, 5), true, ((mkRat (311619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 172, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (91127) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 171], ⟨areaIndex (4, 6, 7), true, ((mkRat (74209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 165, 0, 170, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (10071) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [178, 173, 12, 166, 3, 167, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (4921) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 181, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (529003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 181, 65, 16, 184], ⟨areaIndex (6, 7, 9), true, ((mkRat (22461) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [162, 176, 15, 13, 180, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (146483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [162, 176, 15, 13, 48, 183, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (641779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [162, 176, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (356349) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [190, 173, 32, 28, 6, 189], ⟨areaIndex (0, 3, 6), true, ((mkRat (142669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [190, 173, 32, 28, 183, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (373) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [179, 42, 169, 32, 56, 191, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (305473) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [194, 188, 40, 38, 0, 2, 177], ⟨areaIndex (0, 1, 9), true, ((mkRat (156433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [194, 188, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (20287) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [193, 192, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (328919) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 193, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (1117) 4000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 188], ⟨areaIndex (4, 6, 7), true, ((mkRat (59661) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [197, 15, 10, 13, 196], ⟨areaIndex (0, 3, 5), true, ((mkRat (7327) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 196], ⟨areaIndex (0, 4, 5), true, ((mkRat (1999) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 183, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (13751) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 200, 32, 6, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (142677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 203, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (105259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [183, 32, 28, 198, 190], ⟨areaIndex (3, 6, 7), true, ((mkRat (46643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 187], ⟨areaIndex (1, 3, 4), true, ((mkRat (81841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 199, 181, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (7051) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 181, 40, 10, 187], ⟨areaIndex (3, 7, 9), true, ((mkRat (180317) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [182, 16, 32, 11, 28, 13, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (15703) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 186, 195, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100909) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [183, 1, 11, 210, 197, 185, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (138251) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 181, 182, 15, 183, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (147179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [211, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (324251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 203], ⟨areaIndex (0, 4, 6), false, ((mkRat (377837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 200, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (720571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [205, 203, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (328963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [209, 201, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (1083) 3125))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 212], ⟨areaIndex (0, 7, 9), true, ((mkRat (333179) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [28, 32, 209], ⟨areaIndex (3, 4, 5), true, ((mkRat (38953) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 208, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (366317) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 205, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (139643) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 207], ⟨areaIndex (4, 6, 7), true, ((mkRat (4669) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [48, 28, 217, 203, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (164037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 200, 0, 206, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (10083) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [214, 209, 12, 201, 3, 202, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 218, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (527507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 218, 65, 16, 222], ⟨areaIndex (6, 7, 9), true, ((mkRat (113463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [196, 212, 15, 13, 216, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (73273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [196, 212, 15, 13, 48, 220, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (160379) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [196, 212, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (142539) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [229, 209, 32, 28, 6, 228], ⟨areaIndex (0, 3, 6), true, ((mkRat (142737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [229, 209, 32, 28, 220, 221], ⟨areaIndex (3, 6, 7), true, ((mkRat (11699) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [215, 42, 204, 32, 56, 230, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (610937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [233, 227, 40, 38, 0, 2, 213], ⟨areaIndex (0, 1, 9), true, ((mkRat (39129) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [233, 227, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (649179) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [232, 231, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (329329) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 232, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (34949) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 227], ⟨areaIndex (4, 6, 7), true, ((mkRat (299463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [236, 15, 10, 13, 235], ⟨areaIndex (0, 3, 5), true, ((mkRat (146599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 235], ⟨areaIndex (0, 4, 5), true, ((mkRat (127937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 220, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (137717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 239, 32, 6, 229], ⟨areaIndex (0, 3, 6), true, ((mkRat (17843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 242, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (52639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [220, 32, 28, 237, 229], ⟨areaIndex (3, 6, 7), true, ((mkRat (23409) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 226], ⟨areaIndex (1, 3, 4), true, ((mkRat (82073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 238, 218, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (113689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 218, 40, 10, 226], ⟨areaIndex (3, 7, 9), true, ((mkRat (45273) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 225, 234, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (1577) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [220, 1, 11, 248, 236, 224, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (27703) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 218, 219, 15, 220, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (147821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [249, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (64903) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 242], ⟨areaIndex (0, 4, 6), false, ((mkRat (755607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 239, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (11258) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [244, 242, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (16469) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 250], ⟨areaIndex (0, 7, 9), true, ((mkRat (333821) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 247, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (91773) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 244, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (69909) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 246], ⟨areaIndex (4, 6, 7), true, ((mkRat (299689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [223, 24, 12, 1, 65, 23, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (52513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 239, 0, 245, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (50441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [252, 209, 12, 240, 3, 241, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 255, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (105373) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 255, 65, 16, 258], ⟨areaIndex (6, 7, 9), true, ((mkRat (113969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [235, 250, 15, 13, 254, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (146607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [235, 250, 15, 13, 48, 256, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (320701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [235, 250, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (712693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [265, 209, 32, 28, 6, 264], ⟨areaIndex (0, 3, 6), true, ((mkRat (142771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [265, 209, 32, 28, 256, 257], ⟨areaIndex (3, 6, 7), true, ((mkRat (23443) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [253, 42, 243, 32, 56, 266, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (38183) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [269, 263, 40, 38, 0, 2, 251], ⟨areaIndex (0, 1, 9), true, ((mkRat (156557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [269, 263, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (25967) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [268, 267, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (329543) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 268, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (69943) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 263], ⟨areaIndex (4, 6, 7), true, ((mkRat (299969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [272, 15, 10, 13, 271], ⟨areaIndex (0, 3, 5), true, ((mkRat (146631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 271], ⟨areaIndex (0, 4, 5), true, ((mkRat (63969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 256, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (27561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 275, 32, 6, 265], ⟨areaIndex (0, 3, 6), true, ((mkRat (71387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 278, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (52643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [256, 32, 28, 273, 265], ⟨areaIndex (3, 6, 7), true, ((mkRat (93791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 262], ⟨areaIndex (1, 3, 4), true, ((mkRat (82173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 274, 255, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (114067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 255, 40, 10, 262], ⟨areaIndex (3, 7, 9), true, ((mkRat (90713) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 261, 270, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (50469) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [256, 1, 11, 284, 272, 260, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (69317) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 255, 219, 15, 256, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (2314) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [285, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (162317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 278], ⟨areaIndex (0, 4, 6), false, ((mkRat (755577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 275, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (4503) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [280, 278, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (65913) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 286], ⟨areaIndex (0, 7, 9), true, ((mkRat (20881) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 283, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (183713) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 280, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279791) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 282], ⟨areaIndex (4, 6, 7), true, ((mkRat (300067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 275, 0, 281, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (12613) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [288, 209, 12, 276, 3, 277, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (49257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 291, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (52659) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 291, 65, 16, 294], ⟨areaIndex (6, 7, 9), true, ((mkRat (28547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [271, 286, 15, 13, 290, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (73317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [271, 286, 15, 13, 48, 292, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (80169) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [271, 286, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (178173) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [300, 209, 32, 28, 6, 299], ⟨areaIndex (0, 3, 6), true, ((mkRat (71393) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [300, 209, 32, 28, 292, 293], ⟨areaIndex (3, 6, 7), true, ((mkRat (1877) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [289, 42, 279, 32, 56, 301, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (610923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [304, 298, 40, 38, 0, 2, 287], ⟨areaIndex (0, 1, 9), true, ((mkRat (6263) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [304, 298, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (162293) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [303, 302, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (82409) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 303, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (5597) 20000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 298], ⟨areaIndex (4, 6, 7), true, ((mkRat (75047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [307, 15, 10, 13, 306], ⟨areaIndex (0, 3, 5), true, ((mkRat (29329) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 65, 13, 306], ⟨areaIndex (0, 4, 5), true, ((mkRat (127939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 292, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (137843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 310, 32, 6, 300], ⟨areaIndex (0, 3, 6), true, ((mkRat (142787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 313, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (10529) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [292, 32, 28, 308, 300], ⟨areaIndex (3, 6, 7), true, ((mkRat (93859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 297], ⟨areaIndex (1, 3, 4), true, ((mkRat (10277) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 309, 291, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (114231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 291, 40, 10, 297], ⟨areaIndex (3, 7, 9), true, ((mkRat (181569) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 296, 305, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (50471) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [292, 1, 11, 319, 307, 295, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (27737) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 291, 219, 15, 292, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (148213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [320, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (64937) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 313], ⟨areaIndex (0, 4, 6), false, ((mkRat (188891) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 310, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (360233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [315, 313, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (164823) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [209, 311, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (346563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 321], ⟨areaIndex (0, 7, 9), true, ((mkRat (334213) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 318, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (367569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 315, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279859) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [40, 259, 321], ⟨areaIndex (4, 5, 7), true, ((mkRat (346239) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 317], ⟨areaIndex (4, 6, 7), true, ((mkRat (300231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [48, 28, 326, 313, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (410059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [92, 34, 15, 310, 0, 316, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (50457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [323, 209, 12, 311, 3, 312, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 327, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (526473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 327, 65, 16, 331], ⟨areaIndex (6, 7, 9), true, ((mkRat (114283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [306, 321, 15, 13, 325, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (73323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [306, 321, 15, 13, 48, 328, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (64133) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [306, 321, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (712691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [338, 209, 32, 28, 6, 337], ⟨areaIndex (0, 3, 6), true, ((mkRat (17849) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [338, 209, 32, 28, 328, 329], ⟨areaIndex (3, 6, 7), true, ((mkRat (23471) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [324, 42, 314, 32, 56, 339, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (610921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [342, 336, 40, 38, 0, 2, 322], ⟨areaIndex (0, 1, 9), true, ((mkRat (156583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [342, 336, 40, 38, 52, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (649171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [341, 340, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (82419) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 341, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (69971) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 336], ⟨areaIndex (4, 6, 7), true, ((mkRat (300283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [345, 15, 10, 13, 344], ⟨areaIndex (0, 3, 5), true, ((mkRat (146651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 6, 328, 3, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (6893) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [28, 348, 32, 6, 338], ⟨areaIndex (0, 3, 6), true, ((mkRat (142793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [30, 350, 28, 9, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (105291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [328, 32, 28, 346, 338], ⟨areaIndex (3, 6, 7), true, ((mkRat (93887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 0, 23, 6, 335], ⟨areaIndex (1, 3, 4), true, ((mkRat (41117) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 347, 327, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (114301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 327, 40, 10, 335], ⟨areaIndex (3, 7, 9), true, ((mkRat (18163) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 334, 343, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (100943) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [328, 1, 11, 356, 345, 333, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (69353) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [353, 5, 6, 21, 0, 334, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (102397) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 327, 219, 15, 328, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (18533) 125000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 330, 349, 13, 4, 346, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (138433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [357, 1, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (162353) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [28, 48, 350], ⟨areaIndex (0, 4, 6), false, ((mkRat (377779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [50, 348, 14], ⟨areaIndex (3, 5, 8), false, ((mkRat (36023) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [352, 350, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (4121) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 359], ⟨areaIndex (0, 7, 9), true, ((mkRat (41783) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 355, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (36763) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 352, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (279887) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 354], ⟨areaIndex (4, 6, 7), true, ((mkRat (300301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [332, 24, 12, 1, 65, 23, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (105027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [362, 209, 12, 311, 3, 349, 25], ⟨areaIndex (2, 3, 5), true, ((mkRat (98521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [52, 40, 365, 65, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (263211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 7, false⟩, [52, 40, 365, 65, 16, 368], ⟨areaIndex (6, 7, 9), true, ((mkRat (114323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 0, 3, false⟩, [344, 359, 15, 13, 364, 10], ⟨areaIndex (0, 3, 5), true, ((mkRat (36663) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [344, 359, 15, 13, 48, 366, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (641321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 4, 7, false⟩, [344, 359, 15, 13, 52, 57], ⟨areaIndex (4, 5, 7), false, ((mkRat (71269) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [374, 209, 32, 28, 6, 373], ⟨areaIndex (0, 3, 6), true, ((mkRat (28559) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [374, 209, 32, 28, 366, 367], ⟨areaIndex (3, 6, 7), true, ((mkRat (46949) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [56, 40, 355, 31, 370, 358, 360], ⟨areaIndex (2, 5, 9), true, ((mkRat (10469) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 7, false⟩, [363, 42, 351, 32, 56, 375, 39], ⟨areaIndex (4, 6, 7), false, ((mkRat (15273) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 1, true⟩, [379, 372, 40, 38, 0, 2, 361], ⟨areaIndex (0, 1, 9), true, ((mkRat (156587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [378, 5, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (29069) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [377, 376, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (329693) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 377, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (139949) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 38, 372], ⟨areaIndex (4, 6, 7), true, ((mkRat (300323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [382, 15, 10, 13, 344], ⟨areaIndex (0, 3, 5), true, ((mkRat (146653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [366, 32, 28, 383, 374], ⟨areaIndex (3, 6, 7), true, ((mkRat (939) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 9⟩), [40, 16, 384, 365, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (114331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [31, 365, 40, 10, 371], ⟨areaIndex (3, 7, 9), true, ((mkRat (181657) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 370, 380, 21, 10, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (6309) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 31, 365, 219, 15, 366, 48], ⟨areaIndex (5, 7, 9), true, ((mkRat (29657) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [389, 385, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (340597) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 388, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (367657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 386, 41], ⟨areaIndex (3, 5, 7), true, ((mkRat (2799) 10000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [40, 369, 390], ⟨areaIndex (4, 5, 7), true, ((mkRat (43289) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [40, 38, 387], ⟨areaIndex (4, 6, 7), true, ((mkRat (300331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 5, 3, 4, true⟩, [344, 390, 15, 13, 48, 392, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (641317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [396, 209, 32, 28, 392, 393], ⟨areaIndex (3, 6, 7), true, ((mkRat (5869) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 391 (0, 1, 3) false, [((mkRat (-340597) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 392 (3, 4, 7) false, [((mkRat (-1367657) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 393 (3, 5, 7) false, [((mkRat (-2799) 10000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 397 (3, 6, 7) false, [((mkRat (-5869) 62500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 388 (3, 7, 9) true, [((mkRat (-181657) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 381 (0, 2, 9) true, [((mkRat (-29069) 100000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 32 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 394 (4, 5, 7) true, [((mkRat (-43289) 125000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 395 (4, 6, 7) true, [((mkRat (-300331) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 17 (0, 6, 9) true, [((mkRat (-279) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 11 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 0, true, ((mkRat (340597) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (99671) 200000))⟩,
    ⟨2, 4, false, ((mkRat (16133) 25000))⟩,
    ⟨3, 6, false, ((mkRat (906049) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (76981) 100000))⟩,
    ⟨5, 1, true, ((mkRat (329523) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (214421) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (177209) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (169007) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (308209) 500000))⟩,
    ⟨10, 7, false, ((mkRat (157493) 250000))⟩,
    ⟨11, 6, true, ((mkRat (98111) 250000))⟩,
    ⟨12, 8, true, ((mkRat (740347) 1000000))⟩,
    ⟨3, 6, false, ((mkRat (453007) 500000))⟩,
    ⟨6, 7, true, ((mkRat (107219) 500000))⟩,
    ⟨7, 5, true, ((mkRat (7089) 40000))⟩,
    ⟨3, 6, false, ((mkRat (226501) 250000))⟩],
    [((mkRat (340597) 1000000), 1), ((mkRat (329523) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (7089) 40000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (226501) 250000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmmppppmmpppStage0Input : Box := [((mkRat (5139) 15625), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168139) 1000000), (mkRat (32323) 50000)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (9807) 25000), (mkRat (907) 1000)), ((mkRat (213981) 1000000), (mkRat (25741) 40000)), ((mkRat (739461) 1000000), 1), ((mkRat (488829) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (780759) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmpppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppppmmpppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmpppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmpppStage0Facts1 : List SFact := bittt_node_rmmppppmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage0Facts0
theorem bittt_node_rmmppppmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts0 bittt_node_rmmppppmmpppStage0SignData1 = some bittt_node_rmmppppmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmpppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmpppStage0Facts2 : List SFact := bittt_node_rmmppppmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage0Facts1
theorem bittt_node_rmmppppmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts1 bittt_node_rmmppppmmpppStage0SignData2 = some bittt_node_rmmppppmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmpppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmpppStage0Facts3 : List SFact := bittt_node_rmmppppmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage0Facts2
theorem bittt_node_rmmppppmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts2 bittt_node_rmmppppmmpppStage0SignData3 = some bittt_node_rmmppppmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmpppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmpppStage0Facts4 : List SFact := bittt_node_rmmppppmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage0Facts3
theorem bittt_node_rmmppppmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts3 bittt_node_rmmppppmmpppStage0SignData4 = some bittt_node_rmmppppmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmpppStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmpppStage0Facts5 : List SFact := bittt_node_rmmppppmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage0Facts4
theorem bittt_node_rmmppppmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts4 bittt_node_rmmppppmmpppStage0SignData5 = some bittt_node_rmmppppmmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts0 bittt_node_rmmppppmmpppStage0.signs = some bittt_node_rmmppppmmpppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmpppStage0SignData1 ++ (bittt_node_rmmppppmmpppStage0SignData2 ++ (bittt_node_rmmppppmmpppStage0SignData3 ++ (bittt_node_rmmppppmmpppStage0SignData4 ++ (bittt_node_rmmppppmmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts0 steps = some bittt_node_rmmppppmmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmpppStage0Signs4_checked (bittt_node_rmmppppmmpppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Seeds_checked : bittt_node_rmmppppmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppStage0Seeds0_checked, bittt_node_rmmppppmmpppStage0Seeds1_checked, bittt_node_rmmppppmmpppStage0Seeds2_checked, bittt_node_rmmppppmmpppStage0Seeds3_checked, bittt_node_rmmppppmmpppStage0Seeds4_checked, bittt_node_rmmppppmmpppStage0Seeds5_checked, bittt_node_rmmppppmmpppStage0Seeds6_checked, bittt_node_rmmppppmmpppStage0Seeds7_checked]

def bittt_node_rmmppppmmpppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (5139) 15625))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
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
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813390127) 1000000000))⟩,
    ⟨38, false, ((mkRat (480055499) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (954538903) 1000000000))⟩,
    ⟨78, false, ((mkRat (395167199147) 500000000000))⟩,
    ⟨79, false, ((mkRat (364481395161) 500000000000))⟩,
    ⟨345, false, ((mkRat (127956895809) 181400000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨479, false, ((mkRat (1407116107) 6250000000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨49, false, ((mkRat (582539) 1000000))⟩,
    ⟨35, true, ((mkRat (124133) 1000000))⟩,
    ⟨234, true, ((mkRat (3193) 25000))⟩,
    ⟨36, true, ((mkRat (126857) 1000000))⟩,
    ⟨368, true, ((mkRat (50403) 500000))⟩,
    ⟨134, true, ((mkRat (148639) 1000000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (31067) 200000))⟩,
    ⟨456, true, ((mkRat (60941) 500000))⟩,
    ⟨157, true, ((mkRat (123099) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨579, true, ((mkRat (113417) 1000000))⟩,
    ⟨17, true, ((mkRat (309099) 1000000))⟩,
    ⟨46, false, ((mkRat (385747) 500000))⟩,
    ⟨37, true, ((mkRat (312857) 1000000))⟩,
    ⟨79, false, ((mkRat (662479) 1000000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (299417) 1000000))⟩,
    ⟨345, true, ((mkRat (153941) 500000))⟩,
    ⟨347, true, ((mkRat (68267) 200000))⟩,
    ⟨45, true, ((mkRat (120337) 1000000))⟩,
    ⟨145, true, ((mkRat (49533) 500000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨579, true, ((mkRat (28717) 250000))⟩,
    ⟨235, true, ((mkRat (19437) 200000))⟩,
    ⟨29, false, ((mkRat (877997) 1000000))⟩,
    ⟨49, false, ((mkRat (281061) 500000))⟩,
    ⟨679, true, ((mkRat (1509) 15625))⟩,
    ⟨358, false, ((mkRat (180803) 250000))⟩,
    ⟨35, true, ((mkRat (4417) 31250))⟩,
    ⟨345, false, ((mkRat (652043) 1000000))⟩,
    ⟨457, false, ((mkRat (143629) 200000))⟩,
    ⟨36, true, ((mkRat (13969) 100000))⟩,
    ⟨39, false, ((mkRat (419711) 500000))⟩,
    ⟨467, false, ((mkRat (153383) 250000))⟩,
    ⟨19, true, ((mkRat (3079) 20000))⟩,
    ⟨79, false, ((mkRat (325531) 500000))⟩,
    ⟨37, true, ((mkRat (32569) 100000))⟩,
    ⟨79, true, ((mkRat (75217) 250000))⟩,
    ⟨467, true, ((mkRat (17661) 62500))⟩,
    ⟨35, true, ((mkRat (18207) 125000))⟩,
    ⟨45, true, ((mkRat (127567) 1000000))⟩,
    ⟨234, true, ((mkRat (134847) 1000000))⟩,
    ⟨36, true, ((mkRat (28061) 200000))⟩,
    ⟨368, true, ((mkRat (104591) 1000000))⟩,
    ⟨134, true, ((mkRat (77019) 500000))⟩,
    ⟨679, true, ((mkRat (6133) 62500))⟩,
    ⟨379, true, ((mkRat (32919) 200000))⟩,
    ⟨456, true, ((mkRat (1956) 15625))⟩,
    ⟨135, true, ((mkRat (100401) 1000000))⟩,
    ⟨157, true, ((mkRat (134853) 1000000))⟩,
    ⟨579, true, ((mkRat (26837) 200000))⟩,
    ⟨17, true, ((mkRat (320853) 1000000))⟩,
    ⟨46, false, ((mkRat (379023) 500000))⟩,
    ⟨358, false, ((mkRat (144291) 200000))⟩,
    ⟨37, true, ((mkRat (65261) 200000))⟩,
    ⟨79, true, ((mkRat (64037) 200000))⟩,
    ⟨345, true, ((mkRat (19449) 62500))⟩,
    ⟨347, true, ((mkRat (70119) 200000))⟩,
    ⟨467, true, ((mkRat (8879) 31250))⟩,
    ⟨145, true, ((mkRat (49881) 500000))⟩,
    ⟨235, true, ((mkRat (98133) 1000000))⟩,
    ⟨49, false, ((mkRat (270677) 500000))⟩,
    ⟨679, true, ((mkRat (104367) 1000000))⟩,
    ⟨35, true, ((mkRat (145743) 1000000))⟩,
    ⟨345, false, ((mkRat (644771) 1000000))⟩,
    ⟨457, false, ((mkRat (357) 500))⟩,
    ⟨36, true, ((mkRat (1419) 10000))⟩,
    ⟨467, false, ((mkRat (611257) 1000000))⟩,
    ⟨19, true, ((mkRat (31193) 200000))⟩,
    ⟨79, false, ((mkRat (162483) 250000))⟩,
    ⟨37, true, ((mkRat (3279) 10000))⟩,
    ⟨467, true, ((mkRat (290367) 1000000))⟩,
    ⟨35, true, ((mkRat (5849) 40000))⟩,
    ⟨45, true, ((mkRat (127789) 1000000))⟩,
    ⟨234, true, ((mkRat (67953) 500000))⟩,
    ⟨36, true, ((mkRat (14197) 100000))⟩,
    ⟨368, true, ((mkRat (5253) 50000))⟩,
    ⟨134, true, ((mkRat (159947) 1000000))⟩,
    ⟨679, true, ((mkRat (106459) 1000000))⟩,
    ⟨379, true, ((mkRat (43557) 250000))⟩,
    ⟨456, true, ((mkRat (62781) 500000))⟩,
    ⟨135, true, ((mkRat (100793) 1000000))⟩,
    ⟨157, true, ((mkRat (136447) 1000000))⟩,
    ⟨579, true, ((mkRat (142119) 1000000))⟩,
    ⟨17, true, ((mkRat (322447) 1000000))⟩,
    ⟨46, false, ((mkRat (756381) 1000000))⟩,
    ⟨358, false, ((mkRat (360443) 500000))⟩,
    ⟨37, true, ((mkRat (32797) 100000))⟩,
    ⟨79, true, ((mkRat (328119) 1000000))⟩,
    ⟨345, true, ((mkRat (155781) 500000))⟩,
    ⟨347, true, ((mkRat (90057) 250000))⟩,
    ⟨467, true, ((mkRat (292459) 1000000))⟩,
    ⟨145, true, ((mkRat (100417) 1000000))⟩,
    ⟨235, true, ((mkRat (3931) 40000))⟩,
    ⟨49, false, ((mkRat (26671) 50000))⟩,
    ⟨679, true, ((mkRat (13699) 125000))⟩,
    ⟨35, true, ((mkRat (29247) 200000))⟩,
    ⟨345, false, ((mkRat (64279) 100000))⟩,
    ⟨457, false, ((mkRat (713581) 1000000))⟩,
    ⟨36, true, ((mkRat (142409) 1000000))⟩,
    ⟨467, false, ((mkRat (76389) 125000))⟩,
    ⟨19, true, ((mkRat (156223) 1000000))⟩,
    ⟨79, false, ((mkRat (32493) 50000))⟩,
    ⟨37, true, ((mkRat (328409) 1000000))⟩,
    ⟨467, true, ((mkRat (36949) 125000))⟩,
    ⟨35, true, ((mkRat (73157) 500000))⟩,
    ⟨45, true, ((mkRat (127803) 1000000))⟩,
    ⟨234, true, ((mkRat (137007) 1000000))⟩,
    ⟨36, true, ((mkRat (7121) 50000))⟩,
    ⟨368, true, ((mkRat (52593) 500000))⟩,
    ⟨134, true, ((mkRat (81163) 500000))⟩,
    ⟨679, true, ((mkRat (110669) 1000000))⟩,
    ⟨379, true, ((mkRat (178203) 1000000))⟩,
    ⟨456, true, ((mkRat (25121) 200000))⟩,
    ⟨135, true, ((mkRat (100847) 1000000))⟩,
    ⟨157, true, ((mkRat (137657) 1000000))⟩,
    ⟨579, true, ((mkRat (145639) 1000000))⟩,
    ⟨17, true, ((mkRat (323657) 1000000))⟩,
    ⟨46, false, ((mkRat (755931) 1000000))⟩,
    ⟨358, false, ((mkRat (720797) 1000000))⟩,
    ⟨37, true, ((mkRat (16421) 50000))⟩,
    ⟨79, true, ((mkRat (331639) 1000000))⟩,
    ⟨345, true, ((mkRat (62321) 200000))⟩,
    ⟨347, true, ((mkRat (364203) 1000000))⟩,
    ⟨467, true, ((mkRat (296669) 1000000))⟩,
    ⟨145, true, ((mkRat (2517) 25000))⟩,
    ⟨235, true, ((mkRat (49207) 500000))⟩,
    ⟨49, false, ((mkRat (5299) 10000))⟩,
    ⟨679, true, ((mkRat (112133) 1000000))⟩,
    ⟨35, true, ((mkRat (36579) 250000))⟩,
    ⟨345, false, ((mkRat (321091) 500000))⟩,
    ⟨457, false, ((mkRat (142711) 200000))⟩,
    ⟨36, true, ((mkRat (28511) 200000))⟩,
    ⟨367, true, ((mkRat (93147) 1000000))⟩,
    ⟨467, false, ((mkRat (122219) 200000))⟩,
    ⟨19, true, ((mkRat (156409) 1000000))⟩,
    ⟨79, false, ((mkRat (162463) 250000))⟩,
    ⟨37, true, ((mkRat (164351) 500000))⟩,
    ⟨357, true, ((mkRat (279147) 1000000))⟩,
    ⟨467, true, ((mkRat (298133) 1000000))⟩,
    ⟨35, true, ((mkRat (73179) 500000))⟩,
    ⟨45, true, ((mkRat (25561) 200000))⟩,
    ⟨234, true, ((mkRat (137461) 1000000))⟩,
    ⟨36, true, ((mkRat (142561) 1000000))⟩,
    ⟨368, true, ((mkRat (52613) 500000))⟩,
    ⟨367, true, ((mkRat (93169) 1000000))⟩,
    ⟨134, true, ((mkRat (32681) 200000))⟩,
    ⟨679, true, ((mkRat (56321) 500000))⟩,
    ⟨379, true, ((mkRat (45001) 250000))⟩,
    ⟨456, true, ((mkRat (12561) 100000))⟩,
    ⟨135, true, ((mkRat (100893) 1000000))⟩,
    ⟨157, true, ((mkRat (138179) 1000000))⟩,
    ⟨579, true, ((mkRat (36783) 250000))⟩,
    ⟨17, true, ((mkRat (324179) 1000000))⟩,
    ⟨46, false, ((mkRat (75579) 100000))⟩,
    ⟨358, false, ((mkRat (720753) 1000000))⟩,
    ⟨37, true, ((mkRat (32873) 100000))⟩,
    ⟨46, true, ((mkRat (69283) 200000))⟩,
    ⟨79, true, ((mkRat (83283) 250000))⟩,
    ⟨345, true, ((mkRat (31161) 100000))⟩,
    ⟨347, true, ((mkRat (91501) 250000))⟩,
    ⟨357, true, ((mkRat (279169) 1000000))⟩,
    ⟨467, true, ((mkRat (149321) 500000))⟩,
    ⟨16, false, ((mkRat (410127) 500000))⟩,
    ⟨145, true, ((mkRat (63) 625))⟩,
    ⟨235, true, ((mkRat (9847) 100000))⟩,
    ⟨49, false, ((mkRat (528407) 1000000))⟩,
    ⟨679, true, ((mkRat (56643) 500000))⟩,
    ⟨35, true, ((mkRat (73181) 500000))⟩,
    ⟨345, false, ((mkRat (2006) 3125))⟩,
    ⟨457, false, ((mkRat (44597) 62500))⟩,
    ⟨36, true, ((mkRat (7131) 50000))⟩,
    ⟨367, true, ((mkRat (93471) 1000000))⟩,
    ⟨467, false, ((mkRat (38193) 62500))⟩,
    ⟨19, true, ((mkRat (156489) 1000000))⟩,
    ⟨79, false, ((mkRat (81231) 125000))⟩,
    ⟨37, true, ((mkRat (329091) 1000000))⟩,
    ⟨357, true, ((mkRat (279471) 1000000))⟩,
    ⟨467, true, ((mkRat (149643) 500000))⟩,
    ⟨35, true, ((mkRat (73207) 500000))⟩,
    ⟨45, true, ((mkRat (63903) 500000))⟩,
    ⟨234, true, ((mkRat (137667) 1000000))⟩,
    ⟨36, true, ((mkRat (35657) 250000))⟩,
    ⟨368, true, ((mkRat (21049) 200000))⟩,
    ⟨367, true, ((mkRat (18703) 200000))⟩,
    ⟨134, true, ((mkRat (81933) 500000))⟩,
    ⟨679, true, ((mkRat (113511) 1000000))⟩,
    ⟨379, true, ((mkRat (7231) 40000))⟩,
    ⟨135, true, ((mkRat (6307) 62500))⟩,
    ⟨157, true, ((mkRat (138441) 1000000))⟩,
    ⟨579, true, ((mkRat (36943) 250000))⟩,
    ⟨17, true, ((mkRat (324441) 1000000))⟩,
    ⟨46, false, ((mkRat (755723) 1000000))⟩,
    ⟨358, false, ((mkRat (720697) 1000000))⟩,
    ⟨37, true, ((mkRat (329143) 1000000))⟩,
    ⟨79, true, ((mkRat (83443) 250000))⟩,
    ⟨347, true, ((mkRat (14671) 40000))⟩,
    ⟨357, true, ((mkRat (55903) 200000))⟩,
    ⟨467, true, ((mkRat (299511) 1000000))⟩,
    ⟨459, true, ((mkRat (4201) 40000))⟩,
    ⟨145, true, ((mkRat (100851) 1000000))⟩,
    ⟨235, true, ((mkRat (1539) 15625))⟩,
    ⟨49, false, ((mkRat (527767) 1000000))⟩,
    ⟨679, true, ((mkRat (11379) 100000))⟩,
    ⟨35, true, ((mkRat (73211) 500000))⟩,
    ⟨345, false, ((mkRat (40113) 62500))⟩,
    ⟨457, false, ((mkRat (14271) 20000))⟩,
    ⟨36, true, ((mkRat (71327) 500000))⟩,
    ⟨367, true, ((mkRat (93649) 1000000))⟩,
    ⟨467, false, ((mkRat (15277) 25000))⟩,
    ⟨19, true, ((mkRat (15653) 100000))⟩,
    ⟨79, false, ((mkRat (162461) 250000))⟩,
    ⟨37, true, ((mkRat (329303) 1000000))⟩,
    ⟨357, true, ((mkRat (279649) 1000000))⟩,
    ⟨467, true, ((mkRat (29979) 100000))⟩,
    ⟨35, true, ((mkRat (73223) 500000))⟩,
    ⟨234, true, ((mkRat (34439) 250000))⟩,
    ⟨36, true, ((mkRat (142657) 1000000))⟩,
    ⟨368, true, ((mkRat (105253) 1000000))⟩,
    ⟨367, true, ((mkRat (23417) 250000))⟩,
    ⟨134, true, ((mkRat (32813) 200000))⟩,
    ⟨679, true, ((mkRat (113887) 1000000))⟩,
    ⟨379, true, ((mkRat (181107) 1000000))⟩,
    ⟨135, true, ((mkRat (100921) 1000000))⟩,
    ⟨157, true, ((mkRat (69279) 500000))⟩,
    ⟨579, true, ((mkRat (74023) 500000))⟩,
    ⟨17, true, ((mkRat (162279) 500000))⟩,
    ⟨46, false, ((mkRat (377847) 500000))⟩,
    ⟨358, false, ((mkRat (144133) 200000))⟩,
    ⟨37, true, ((mkRat (13173) 40000))⟩,
    ⟨79, true, ((mkRat (167023) 500000))⟩,
    ⟨347, true, ((mkRat (367107) 1000000))⟩,
    ⟨357, true, ((mkRat (69917) 250000))⟩,
    ⟨467, true, ((mkRat (299887) 1000000))⟩,
    ⟨145, true, ((mkRat (100873) 1000000))⟩,
    ⟨235, true, ((mkRat (98507) 1000000))⟩,
    ⟨49, false, ((mkRat (527493) 1000000))⟩,
    ⟨679, true, ((mkRat (114007) 1000000))⟩,
    ⟨35, true, ((mkRat (146449) 1000000))⟩,
    ⟨345, false, ((mkRat (320879) 500000))⟩,
    ⟨457, false, ((mkRat (713549) 1000000))⟩,
    ⟨36, true, ((mkRat (142669) 1000000))⟩,
    ⟨367, true, ((mkRat (93727) 1000000))⟩,
    ⟨467, false, ((mkRat (24443) 40000))⟩,
    ⟨19, true, ((mkRat (39137) 250000))⟩,
    ⟨79, false, ((mkRat (324921) 500000))⟩,
    ⟨37, true, ((mkRat (82349) 250000))⟩,
    ⟨357, true, ((mkRat (279727) 1000000))⟩,
    ⟨467, true, ((mkRat (300007) 1000000))⟩,
    ⟨35, true, ((mkRat (146459) 1000000))⟩,
    ⟨45, true, ((mkRat (127807) 1000000))⟩,
    ⟨234, true, ((mkRat (137793) 1000000))⟩,
    ⟨36, true, ((mkRat (14267) 100000))⟩,
    ⟨368, true, ((mkRat (105257) 1000000))⟩,
    ⟨367, true, ((mkRat (18747) 200000))⟩,
    ⟨679, true, ((mkRat (114049) 1000000))⟩,
    ⟨379, true, ((mkRat (29) 160))⟩,
    ⟨135, true, ((mkRat (4037) 40000))⟩,
    ⟨157, true, ((mkRat (8663) 62500))⟩,
    ⟨579, true, ((mkRat (148163) 1000000))⟩,
    ⟨17, true, ((mkRat (5072) 15625))⟩,
    ⟨46, false, ((mkRat (755681) 1000000))⟩,
    ⟨358, false, ((mkRat (180163) 250000))⟩,
    ⟨37, true, ((mkRat (65881) 200000))⟩,
    ⟨79, true, ((mkRat (334163) 1000000))⟩,
    ⟨347, true, ((mkRat (1469) 4000))⟩,
    ⟨357, true, ((mkRat (55947) 200000))⟩,
    ⟨457, true, ((mkRat (86547) 250000))⟩,
    ⟨467, true, ((mkRat (300049) 1000000))⟩,
    ⟨235, true, ((mkRat (6157) 62500))⟩,
    ⟨49, false, ((mkRat (32961) 62500))⟩,
    ⟨679, true, ((mkRat (114101) 1000000))⟩,
    ⟨35, true, ((mkRat (146461) 1000000))⟩,
    ⟨345, false, ((mkRat (80217) 125000))⟩,
    ⟨457, false, ((mkRat (178387) 250000))⟩,
    ⟨36, true, ((mkRat (5707) 40000))⟩,
    ⟨367, true, ((mkRat (293) 3125))⟩,
    ⟨467, false, ((mkRat (611073) 1000000))⟩,
    ⟨19, true, ((mkRat (39139) 250000))⟩,
    ⟨79, false, ((mkRat (649841) 1000000))⟩,
    ⟨37, true, ((mkRat (65887) 200000))⟩,
    ⟨357, true, ((mkRat (3497) 12500))⟩,
    ⟨467, true, ((mkRat (300101) 1000000))⟩,
    ⟨35, true, ((mkRat (29293) 200000))⟩,
    ⟨234, true, ((mkRat (13781) 100000))⟩,
    ⟨36, true, ((mkRat (35669) 250000))⟩,
    ⟨368, true, ((mkRat (52629) 500000))⟩,
    ⟨367, true, ((mkRat (23441) 250000))⟩,
    ⟨134, true, ((mkRat (164187) 1000000))⟩,
    ⟨679, true, ((mkRat (114119) 1000000))⟩,
    ⟨379, true, ((mkRat (181311) 1000000))⟩,
    ⟨135, true, ((mkRat (100927) 1000000))⟩,
    ⟨245, true, ((mkRat (10237) 100000))⟩,
    ⟨579, true, ((mkRat (148213) 1000000))⟩,
    ⟨257, true, ((mkRat (138219) 1000000))⟩,
    ⟨46, false, ((mkRat (30227) 40000))⟩,
    ⟨358, false, ((mkRat (360323) 500000))⟩,
    ⟨37, true, ((mkRat (2059) 6250))⟩,
    ⟨79, true, ((mkRat (334213) 1000000))⟩,
    ⟨347, true, ((mkRat (367311) 1000000))⟩,
    ⟨357, true, ((mkRat (69941) 250000))⟩,
    ⟨467, true, ((mkRat (300119) 1000000))⟩,
    ⟨235, true, ((mkRat (49257) 500000))⟩,
    ⟨49, false, ((mkRat (263663) 500000))⟩,
    ⟨679, true, ((mkRat (114141) 1000000))⟩,
    ⟨35, true, ((mkRat (73233) 500000))⟩,
    ⟨345, false, ((mkRat (641727) 1000000))⟩,
    ⟨36, true, ((mkRat (71339) 500000))⟩,
    ⟨367, true, ((mkRat (3751) 40000))⟩,
    ⟨259, true, ((mkRat (104649) 1000000))⟩,
    ⟨467, false, ((mkRat (9548) 15625))⟩,
    ⟨79, false, ((mkRat (8123) 12500))⟩,
    ⟨29, true, ((mkRat (290649) 1000000))⟩,
    ⟨37, true, ((mkRat (329453) 1000000))⟩,
    ⟨357, true, ((mkRat (11191) 40000))⟩,
    ⟨467, true, ((mkRat (300141) 1000000))⟩,
    ⟨35, true, ((mkRat (36617) 250000))⟩,
    ⟨367, true, ((mkRat (5861) 62500))⟩,
    ⟨679, true, ((mkRat (114149) 1000000))⟩,
    ⟨379, true, ((mkRat (181337) 1000000))⟩,
    ⟨579, true, ((mkRat (29647) 200000))⟩,
    ⟨13, true, ((mkRat (68079) 200000))⟩,
    ⟨347, true, ((mkRat (367337) 1000000))⟩,
    ⟨357, true, ((mkRat (8743) 31250))⟩,
    ⟨457, true, ((mkRat (17313) 50000))⟩,
    ⟨467, true, ((mkRat (300149) 1000000))⟩,
    ⟨345, false, ((mkRat (641723) 1000000))⟩,
    ⟨367, true, ((mkRat (93781) 1000000))⟩]
theorem bittt_node_rmmppppmmpppStage0Records_eq : bittt_node_rmmppppmmpppStage0Records = bittt_node_rmmppppmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmpppStage0Area0_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area1_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area2_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area3_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area4_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area5_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area6_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area7_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area8_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area9_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area10_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area11_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area12_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area13_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area14_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area15_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area16_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area17_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area18_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area19_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area20_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area21_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area22_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area23_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area24_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area25_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area26_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area27_checked :
    bittt_node_rmmppppmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records (324,6) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Area_checked :
    bittt_node_rmmppppmmpppStage0.area.check .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 6)] bittt_node_rmmppppmmpppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppStage0Area0_checked, bittt_node_rmmppppmmpppStage0Area1_checked, bittt_node_rmmppppmmpppStage0Area2_checked, bittt_node_rmmppppmmpppStage0Area3_checked, bittt_node_rmmppppmmpppStage0Area4_checked, bittt_node_rmmppppmmpppStage0Area5_checked, bittt_node_rmmppppmmpppStage0Area6_checked, bittt_node_rmmppppmmpppStage0Area7_checked, bittt_node_rmmppppmmpppStage0Area8_checked, bittt_node_rmmppppmmpppStage0Area9_checked, bittt_node_rmmppppmmpppStage0Area10_checked, bittt_node_rmmppppmmpppStage0Area11_checked, bittt_node_rmmppppmmpppStage0Area12_checked, bittt_node_rmmppppmmpppStage0Area13_checked, bittt_node_rmmppppmmpppStage0Area14_checked, bittt_node_rmmppppmmpppStage0Area15_checked, bittt_node_rmmppppmmpppStage0Area16_checked, bittt_node_rmmppppmmpppStage0Area17_checked, bittt_node_rmmppppmmpppStage0Area18_checked, bittt_node_rmmppppmmpppStage0Area19_checked, bittt_node_rmmppppmmpppStage0Area20_checked, bittt_node_rmmppppmmpppStage0Area21_checked, bittt_node_rmmppppmmpppStage0Area22_checked, bittt_node_rmmppppmmpppStage0Area23_checked, bittt_node_rmmppppmmpppStage0Area24_checked, bittt_node_rmmppppmmpppStage0Area25_checked, bittt_node_rmmppppmmpppStage0Area26_checked, bittt_node_rmmppppmmpppStage0Area27_checked]

theorem bittt_node_rmmppppmmpppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmpppStage0.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Factors_checked : bittt_node_rmmppppmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppStage0Factors0_checked, bittt_node_rmmppppmmpppStage0Factors1_checked]

def bittt_node_rmmppppmmpppStage0CutData1 : List Cut := (bittt_node_rmmppppmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmpppStage0CutBox1 : Box := [((mkRat (68079) 200000), 1), ((mkRat (5139) 15625), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168139) 1000000), (mkRat (645477) 1000000)), ((mkRat (87593) 500000), (mkRat (648441) 1000000)), ((mkRat (9807) 25000), (mkRat (113357) 125000)), ((mkRat (213981) 1000000), (mkRat (25741) 40000)), ((mkRat (739461) 1000000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0CutData1 = some bittt_node_rmmppppmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0CutData2 : List Cut := (bittt_node_rmmppppmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmpppStage0CutBox2 : Box := [((mkRat (68079) 200000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168803) 1000000), (mkRat (645477) 1000000)), ((mkRat (176733) 1000000), (mkRat (308407) 500000)), ((mkRat (9807) 25000), (mkRat (113357) 125000)), ((mkRat (213999) 1000000), (mkRat (25741) 40000)), ((mkRat (739461) 1000000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0CutBox1 bittt_node_rmmppppmmpppStage0CutData2 = some bittt_node_rmmppppmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0CutData3 : List Cut := (bittt_node_rmmppppmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmpppStage0CutBox3 : Box := [((mkRat (68079) 200000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (168803) 1000000), (mkRat (645477) 1000000)), ((mkRat (176733) 1000000), (mkRat (308407) 500000)), ((mkRat (196147) 500000), (mkRat (906511) 1000000)), ((mkRat (6697) 31250), (mkRat (39387) 62500)), ((mkRat (370157) 500000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0CutBox2 bittt_node_rmmppppmmpppStage0CutData3 = some bittt_node_rmmppppmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0CutData4 : List Cut := (bittt_node_rmmppppmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmpppStage0CutBox4 : Box := [((mkRat (68079) 200000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (33789) 200000), (mkRat (645477) 1000000)), ((mkRat (22133) 125000), (mkRat (123339) 200000)), ((mkRat (196201) 500000), (mkRat (453173) 500000)), ((mkRat (6697) 31250), (mkRat (39387) 62500)), ((mkRat (370157) 500000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0CutBox3 bittt_node_rmmppppmmpppStage0CutData4 = some bittt_node_rmmppppmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0CutData5 : List Cut := (bittt_node_rmmppppmmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmpppStage0CutBox5 : Box := [((mkRat (68079) 200000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6759) 40000), (mkRat (645477) 1000000)), ((mkRat (88567) 500000), (mkRat (61667) 100000)), ((mkRat (196201) 500000), (mkRat (453173) 500000)), ((mkRat (214379) 1000000), (mkRat (19693) 31250)), ((mkRat (370157) 500000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0CutBox4 bittt_node_rmmppppmmpppStage0CutData5 = some bittt_node_rmmppppmmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage0CutData6 : List Cut := (bittt_node_rmmppppmmpppStage0.coordinate.updates.drop 25).take 1
def bittt_node_rmmppppmmpppStage0CutBox6 : Box := [((mkRat (68079) 200000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6759) 40000), (mkRat (645477) 1000000)), ((mkRat (88567) 500000), (mkRat (61667) 100000)), ((mkRat (392429) 1000000), (mkRat (453173) 500000)), ((mkRat (214379) 1000000), (mkRat (19693) 31250)), ((mkRat (370157) 500000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0CutBox5 bittt_node_rmmppppmmpppStage0CutData6 = some bittt_node_rmmppppmmpppStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0.coordinate.updates = some bittt_node_rmmppppmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmpppStage0CutData1 ++ (bittt_node_rmmppppmmpppStage0CutData2 ++ (bittt_node_rmmppppmmpppStage0CutData3 ++ (bittt_node_rmmppppmmpppStage0CutData4 ++ (bittt_node_rmmppppmmpppStage0CutData5 ++ (bittt_node_rmmppppmmpppStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rmmppppmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmpppStage0CutBox6 = bittt_node_rmmppppmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0Input updates = some bittt_node_rmmppppmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmpppStage0Cut5_checked (bittt_node_rmmppppmmpppStage0Cut6_checked)))))))

theorem bittt_node_rmmppppmmpppStage0Coordinate_checked :
    bittt_node_rmmppppmmpppStage0.coordinate.check .bittt bittt_node_rmmppppmmpppStage0Input bittt_node_rmmppppmmpppStage0Facts5 bittt_node_rmmppppmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmpppStage0Factors_checked bittt_node_rmmppppmmpppStage0Cuts_checked

theorem bittt_node_rmmppppmmpppStage0_checked : bittt_node_rmmppppmmpppStage0.check .bittt bittt_node_rmmppppmmpppStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmpppStage0Signs_checked bittt_node_rmmppppmmpppStage0Area_checked (bittt_node_rmmppppmmpppStage0Records_eq ▸ bittt_node_rmmppppmmpppStage0Coordinate_checked)

def bittt_node_rmmppppmmpppStage1Input : Box := [((mkRat (68079) 200000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6759) 40000), (mkRat (645477) 1000000)), ((mkRat (88567) 500000), (mkRat (61667) 100000)), ((mkRat (392429) 1000000), (mkRat (453173) 500000)), ((mkRat (214379) 1000000), (mkRat (19693) 31250)), ((mkRat (370157) 500000), 1), ((mkRat (249001) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (96277) 125000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmpppStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmmppppmmpppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmpppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmpppStage1Facts1 : List SFact := bittt_node_rmmppppmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage1Facts0
theorem bittt_node_rmmppppmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts0 bittt_node_rmmppppmmpppStage1SignData1 = some bittt_node_rmmppppmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmpppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmpppStage1Facts2 : List SFact := bittt_node_rmmppppmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage1Facts1
theorem bittt_node_rmmppppmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts1 bittt_node_rmmppppmmpppStage1SignData2 = some bittt_node_rmmppppmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmpppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmpppStage1Facts3 : List SFact := bittt_node_rmmppppmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage1Facts2
theorem bittt_node_rmmppppmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts2 bittt_node_rmmppppmmpppStage1SignData3 = some bittt_node_rmmppppmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmpppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmpppStage1Facts4 : List SFact := bittt_node_rmmppppmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage1Facts3
theorem bittt_node_rmmppppmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts3 bittt_node_rmmppppmmpppStage1SignData4 = some bittt_node_rmmppppmmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmpppStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmpppStage1Facts5 : List SFact := bittt_node_rmmppppmmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmpppStage1Facts4
theorem bittt_node_rmmppppmmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts4 bittt_node_rmmppppmmpppStage1SignData5 = some bittt_node_rmmppppmmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts0 bittt_node_rmmppppmmpppStage1.signs = some bittt_node_rmmppppmmpppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmpppStage1SignData1 ++ (bittt_node_rmmppppmmpppStage1SignData2 ++ (bittt_node_rmmppppmmpppStage1SignData3 ++ (bittt_node_rmmppppmmpppStage1SignData4 ++ (bittt_node_rmmppppmmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts0 steps = some bittt_node_rmmppppmmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmpppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmpppStage1Signs4_checked (bittt_node_rmmppppmmpppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Seeds_checked : bittt_node_rmmppppmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppStage1Seeds0_checked, bittt_node_rmmppppmmpppStage1Seeds1_checked, bittt_node_rmmppppmmpppStage1Seeds2_checked, bittt_node_rmmppppmmpppStage1Seeds3_checked, bittt_node_rmmppppmmpppStage1Seeds4_checked, bittt_node_rmmppppmmpppStage1Seeds5_checked, bittt_node_rmmppppmmpppStage1Seeds6_checked, bittt_node_rmmppppmmpppStage1Seeds7_checked]

def bittt_node_rmmppppmmpppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (82369) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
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
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (406655399) 500000000))⟩,
    ⟨38, false, ((mkRat (480055499) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (476842907) 500000000))⟩,
    ⟨78, false, ((mkRat (196599992543) 250000000000))⟩,
    ⟨79, false, ((mkRat (181522034309) 250000000000))⟩,
    ⟨345, false, ((mkRat (638040920689) 907000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨479, false, ((mkRat (1407116107) 6250000000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨49, false, ((mkRat (290843) 500000))⟩,
    ⟨35, true, ((mkRat (997) 8000))⟩,
    ⟨234, true, ((mkRat (31933) 250000))⟩,
    ⟨36, true, ((mkRat (127269) 1000000))⟩,
    ⟨368, true, ((mkRat (50461) 500000))⟩,
    ⟨134, true, ((mkRat (148857) 1000000))⟩,
    ⟨49, true, ((mkRat (9953) 50000))⟩,
    ⟨379, true, ((mkRat (155563) 1000000))⟩,
    ⟨456, true, ((mkRat (60947) 500000))⟩,
    ⟨157, true, ((mkRat (123099) 1000000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨579, true, ((mkRat (113417) 1000000))⟩,
    ⟨17, true, ((mkRat (309099) 1000000))⟩,
    ⟨46, false, ((mkRat (385541) 500000))⟩,
    ⟨37, true, ((mkRat (313269) 1000000))⟩,
    ⟨79, false, ((mkRat (330813) 500000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨79, true, ((mkRat (299417) 1000000))⟩,
    ⟨345, true, ((mkRat (153947) 500000))⟩,
    ⟨347, true, ((mkRat (341563) 1000000))⟩,
    ⟨45, true, ((mkRat (30113) 250000))⟩,
    ⟨145, true, ((mkRat (99089) 1000000))⟩,
    ⟨578, true, ((mkRat (166221) 1000000))⟩,
    ⟨579, true, ((mkRat (28723) 250000))⟩,
    ⟨235, true, ((mkRat (97189) 1000000))⟩,
    ⟨29, false, ((mkRat (13717) 15625))⟩,
    ⟨49, false, ((mkRat (561269) 1000000))⟩,
    ⟨679, true, ((mkRat (96663) 1000000))⟩,
    ⟨358, false, ((mkRat (722027) 1000000))⟩,
    ⟨457, false, ((mkRat (358561) 500000))⟩,
    ⟨35, true, ((mkRat (8849) 62500))⟩,
    ⟨345, false, ((mkRat (325787) 500000))⟩,
    ⟨36, true, ((mkRat (5593) 40000))⟩,
    ⟨39, false, ((mkRat (209853) 250000))⟩,
    ⟨467, false, ((mkRat (612601) 1000000))⟩,
    ⟨19, true, ((mkRat (154043) 1000000))⟩,
    ⟨79, false, ((mkRat (325003) 500000))⟩,
    ⟨37, true, ((mkRat (13033) 40000))⟩,
    ⟨79, true, ((mkRat (75223) 250000))⟩,
    ⟨467, true, ((mkRat (282663) 1000000))⟩,
    ⟨35, true, ((mkRat (18239) 125000))⟩,
    ⟨45, true, ((mkRat (5111) 40000))⟩,
    ⟨234, true, ((mkRat (67443) 500000))⟩,
    ⟨36, true, ((mkRat (140443) 1000000))⟩,
    ⟨368, true, ((mkRat (10463) 100000))⟩,
    ⟨134, true, ((mkRat (4821) 31250))⟩,
    ⟨679, true, ((mkRat (393) 4000))⟩,
    ⟨379, true, ((mkRat (164849) 1000000))⟩,
    ⟨456, true, ((mkRat (62599) 500000))⟩,
    ⟨135, true, ((mkRat (4017) 40000))⟩,
    ⟨157, true, ((mkRat (2108) 15625))⟩,
    ⟨579, true, ((mkRat (67109) 500000))⟩,
    ⟨17, true, ((mkRat (20057) 62500))⟩,
    ⟨46, false, ((mkRat (189477) 250000))⟩,
    ⟨358, false, ((mkRat (721199) 1000000))⟩,
    ⟨37, true, ((mkRat (326443) 1000000))⟩,
    ⟨79, true, ((mkRat (160109) 500000))⟩,
    ⟨345, true, ((mkRat (155599) 500000))⟩,
    ⟨347, true, ((mkRat (350849) 1000000))⟩,
    ⟨467, true, ((mkRat (1137) 4000))⟩,
    ⟨145, true, ((mkRat (24947) 250000))⟩,
    ⟨235, true, ((mkRat (98139) 1000000))⟩,
    ⟨49, false, ((mkRat (135117) 250000))⟩,
    ⟨679, true, ((mkRat (104511) 1000000))⟩,
    ⟨35, true, ((mkRat (73) 500))⟩,
    ⟨345, false, ((mkRat (644171) 1000000))⟩,
    ⟨457, false, ((mkRat (713) 1000))⟩,
    ⟨36, true, ((mkRat (142069) 1000000))⟩,
    ⟨467, false, ((mkRat (24443) 40000))⟩,
    ⟨19, true, ((mkRat (155993) 1000000))⟩,
    ⟨79, false, ((mkRat (20289) 31250))⟩,
    ⟨37, true, ((mkRat (328069) 1000000))⟩,
    ⟨467, true, ((mkRat (290511) 1000000))⟩,
    ⟨35, true, ((mkRat (146403) 1000000))⟩,
    ⟨45, true, ((mkRat (31981) 250000))⟩,
    ⟨234, true, ((mkRat (33987) 250000))⟩,
    ⟨36, true, ((mkRat (8883) 62500))⟩,
    ⟨368, true, ((mkRat (6569) 62500))⟩,
    ⟨134, true, ((mkRat (160209) 1000000))⟩,
    ⟨679, true, ((mkRat (106613) 1000000))⟩,
    ⟨379, true, ((mkRat (174519) 1000000))⟩,
    ⟨456, true, ((mkRat (15697) 125000))⟩,
    ⟨135, true, ((mkRat (10081) 100000))⟩,
    ⟨157, true, ((mkRat (136509) 1000000))⟩,
    ⟨579, true, ((mkRat (71079) 500000))⟩,
    ⟨17, true, ((mkRat (322509) 1000000))⟩,
    ⟨46, false, ((mkRat (756223) 1000000))⟩,
    ⟨358, false, ((mkRat (180177) 250000))⟩,
    ⟨37, true, ((mkRat (5127) 15625))⟩,
    ⟨79, true, ((mkRat (164079) 500000))⟩,
    ⟨345, true, ((mkRat (38947) 125000))⟩,
    ⟨347, true, ((mkRat (360519) 1000000))⟩,
    ⟨467, true, ((mkRat (292613) 1000000))⟩,
    ⟨145, true, ((mkRat (50223) 500000))⟩,
    ⟨235, true, ((mkRat (98281) 1000000))⟩,
    ⟨49, false, ((mkRat (33283) 62500))⟩,
    ⟨679, true, ((mkRat (21951) 200000))⟩,
    ⟨35, true, ((mkRat (36603) 250000))⟩,
    ⟨345, false, ((mkRat (642381) 1000000))⟩,
    ⟨457, false, ((mkRat (712719) 1000000))⟩,
    ⟨36, true, ((mkRat (5701) 40000))⟩,
    ⟨467, false, ((mkRat (610961) 1000000))⟩,
    ⟨19, true, ((mkRat (19531) 125000))⟩,
    ⟨79, false, ((mkRat (649191) 1000000))⟩,
    ⟨37, true, ((mkRat (13141) 40000))⟩,
    ⟨467, true, ((mkRat (59151) 200000))⟩,
    ⟨35, true, ((mkRat (73241) 500000))⟩,
    ⟨45, true, ((mkRat (25587) 200000))⟩,
    ⟨234, true, ((mkRat (68527) 500000))⟩,
    ⟨36, true, ((mkRat (28507) 200000))⟩,
    ⟨368, true, ((mkRat (105219) 1000000))⟩,
    ⟨134, true, ((mkRat (81299) 500000))⟩,
    ⟨679, true, ((mkRat (27709) 250000))⟩,
    ⟨379, true, ((mkRat (44627) 250000))⟩,
    ⟨456, true, ((mkRat (125619) 1000000))⟩,
    ⟨135, true, ((mkRat (100863) 1000000))⟩,
    ⟨157, true, ((mkRat (137717) 1000000))⟩,
    ⟨579, true, ((mkRat (145683) 1000000))⟩,
    ⟨17, true, ((mkRat (323717) 1000000))⟩,
    ⟨46, false, ((mkRat (94477) 125000))⟩,
    ⟨358, false, ((mkRat (720629) 1000000))⟩,
    ⟨37, true, ((mkRat (65707) 200000))⟩,
    ⟨79, true, ((mkRat (331683) 1000000))⟩,
    ⟨345, true, ((mkRat (311619) 1000000))⟩,
    ⟨347, true, ((mkRat (91127) 250000))⟩,
    ⟨467, true, ((mkRat (74209) 250000))⟩,
    ⟨145, true, ((mkRat (10071) 100000))⟩,
    ⟨235, true, ((mkRat (4921) 50000))⟩,
    ⟨49, false, ((mkRat (529003) 1000000))⟩,
    ⟨679, true, ((mkRat (22461) 200000))⟩,
    ⟨35, true, ((mkRat (146483) 1000000))⟩,
    ⟨345, false, ((mkRat (641779) 1000000))⟩,
    ⟨457, false, ((mkRat (356349) 500000))⟩,
    ⟨36, true, ((mkRat (142669) 1000000))⟩,
    ⟨367, true, ((mkRat (373) 4000))⟩,
    ⟨467, false, ((mkRat (305473) 500000))⟩,
    ⟨19, true, ((mkRat (156433) 1000000))⟩,
    ⟨79, false, ((mkRat (20287) 31250))⟩,
    ⟨37, true, ((mkRat (328919) 1000000))⟩,
    ⟨357, true, ((mkRat (1117) 4000))⟩,
    ⟨467, true, ((mkRat (59661) 200000))⟩,
    ⟨35, true, ((mkRat (7327) 50000))⟩,
    ⟨45, true, ((mkRat (1999) 15625))⟩,
    ⟨234, true, ((mkRat (13751) 100000))⟩,
    ⟨36, true, ((mkRat (142677) 1000000))⟩,
    ⟨368, true, ((mkRat (105259) 1000000))⟩,
    ⟨367, true, ((mkRat (46643) 500000))⟩,
    ⟨134, true, ((mkRat (81841) 500000))⟩,
    ⟨679, true, ((mkRat (7051) 62500))⟩,
    ⟨379, true, ((mkRat (180317) 1000000))⟩,
    ⟨456, true, ((mkRat (15703) 125000))⟩,
    ⟨135, true, ((mkRat (100909) 1000000))⟩,
    ⟨157, true, ((mkRat (138251) 1000000))⟩,
    ⟨579, true, ((mkRat (147179) 1000000))⟩,
    ⟨17, true, ((mkRat (324251) 1000000))⟩,
    ⟨46, false, ((mkRat (377837) 500000))⟩,
    ⟨358, false, ((mkRat (720571) 1000000))⟩,
    ⟨37, true, ((mkRat (328963) 1000000))⟩,
    ⟨46, true, ((mkRat (1083) 3125))⟩,
    ⟨79, true, ((mkRat (333179) 1000000))⟩,
    ⟨345, true, ((mkRat (38953) 125000))⟩,
    ⟨347, true, ((mkRat (366317) 1000000))⟩,
    ⟨357, true, ((mkRat (139643) 500000))⟩,
    ⟨467, true, ((mkRat (4669) 15625))⟩,
    ⟨16, false, ((mkRat (164037) 200000))⟩,
    ⟨145, true, ((mkRat (10083) 100000))⟩,
    ⟨235, true, ((mkRat (98477) 1000000))⟩,
    ⟨49, false, ((mkRat (527507) 1000000))⟩,
    ⟨679, true, ((mkRat (113463) 1000000))⟩,
    ⟨35, true, ((mkRat (73273) 500000))⟩,
    ⟨345, false, ((mkRat (160379) 250000))⟩,
    ⟨457, false, ((mkRat (142539) 200000))⟩,
    ⟨36, true, ((mkRat (142737) 1000000))⟩,
    ⟨367, true, ((mkRat (11699) 125000))⟩,
    ⟨467, false, ((mkRat (610937) 1000000))⟩,
    ⟨19, true, ((mkRat (39129) 250000))⟩,
    ⟨79, false, ((mkRat (649179) 1000000))⟩,
    ⟨37, true, ((mkRat (329329) 1000000))⟩,
    ⟨357, true, ((mkRat (34949) 125000))⟩,
    ⟨467, true, ((mkRat (299463) 1000000))⟩,
    ⟨35, true, ((mkRat (146599) 1000000))⟩,
    ⟨45, true, ((mkRat (127937) 1000000))⟩,
    ⟨234, true, ((mkRat (137717) 1000000))⟩,
    ⟨36, true, ((mkRat (17843) 125000))⟩,
    ⟨368, true, ((mkRat (52639) 500000))⟩,
    ⟨367, true, ((mkRat (23409) 250000))⟩,
    ⟨134, true, ((mkRat (82073) 500000))⟩,
    ⟨679, true, ((mkRat (113689) 1000000))⟩,
    ⟨379, true, ((mkRat (45273) 250000))⟩,
    ⟨135, true, ((mkRat (1577) 15625))⟩,
    ⟨157, true, ((mkRat (27703) 200000))⟩,
    ⟨579, true, ((mkRat (147821) 1000000))⟩,
    ⟨17, true, ((mkRat (64903) 200000))⟩,
    ⟨46, false, ((mkRat (755607) 1000000))⟩,
    ⟨358, false, ((mkRat (11258) 15625))⟩,
    ⟨37, true, ((mkRat (16469) 50000))⟩,
    ⟨79, true, ((mkRat (333821) 1000000))⟩,
    ⟨347, true, ((mkRat (91773) 250000))⟩,
    ⟨357, true, ((mkRat (69909) 250000))⟩,
    ⟨467, true, ((mkRat (299689) 1000000))⟩,
    ⟨459, true, ((mkRat (52513) 500000))⟩,
    ⟨145, true, ((mkRat (50441) 500000))⟩,
    ⟨235, true, ((mkRat (98503) 1000000))⟩,
    ⟨49, false, ((mkRat (105373) 200000))⟩,
    ⟨679, true, ((mkRat (113969) 1000000))⟩,
    ⟨35, true, ((mkRat (146607) 1000000))⟩,
    ⟨345, false, ((mkRat (320701) 500000))⟩,
    ⟨457, false, ((mkRat (712693) 1000000))⟩,
    ⟨36, true, ((mkRat (142771) 1000000))⟩,
    ⟨367, true, ((mkRat (23443) 250000))⟩,
    ⟨467, false, ((mkRat (38183) 62500))⟩,
    ⟨19, true, ((mkRat (156557) 1000000))⟩,
    ⟨79, false, ((mkRat (25967) 40000))⟩,
    ⟨37, true, ((mkRat (329543) 1000000))⟩,
    ⟨357, true, ((mkRat (69943) 250000))⟩,
    ⟨467, true, ((mkRat (299969) 1000000))⟩,
    ⟨35, true, ((mkRat (146631) 1000000))⟩,
    ⟨45, true, ((mkRat (63969) 500000))⟩,
    ⟨234, true, ((mkRat (27561) 200000))⟩,
    ⟨36, true, ((mkRat (71387) 500000))⟩,
    ⟨368, true, ((mkRat (52643) 500000))⟩,
    ⟨367, true, ((mkRat (93791) 1000000))⟩,
    ⟨134, true, ((mkRat (82173) 500000))⟩,
    ⟨679, true, ((mkRat (114067) 1000000))⟩,
    ⟨379, true, ((mkRat (90713) 500000))⟩,
    ⟨135, true, ((mkRat (50469) 500000))⟩,
    ⟨157, true, ((mkRat (69317) 500000))⟩,
    ⟨579, true, ((mkRat (2314) 15625))⟩,
    ⟨17, true, ((mkRat (162317) 500000))⟩,
    ⟨46, false, ((mkRat (755577) 1000000))⟩,
    ⟨358, false, ((mkRat (4503) 6250))⟩,
    ⟨37, true, ((mkRat (65913) 200000))⟩,
    ⟨79, true, ((mkRat (20881) 62500))⟩,
    ⟨347, true, ((mkRat (183713) 500000))⟩,
    ⟨357, true, ((mkRat (279791) 1000000))⟩,
    ⟨467, true, ((mkRat (300067) 1000000))⟩,
    ⟨145, true, ((mkRat (12613) 125000))⟩,
    ⟨235, true, ((mkRat (49257) 500000))⟩,
    ⟨49, false, ((mkRat (52659) 100000))⟩,
    ⟨679, true, ((mkRat (28547) 250000))⟩,
    ⟨35, true, ((mkRat (73317) 500000))⟩,
    ⟨345, false, ((mkRat (80169) 125000))⟩,
    ⟨457, false, ((mkRat (178173) 250000))⟩,
    ⟨36, true, ((mkRat (71393) 500000))⟩,
    ⟨367, true, ((mkRat (1877) 20000))⟩,
    ⟨467, false, ((mkRat (610923) 1000000))⟩,
    ⟨19, true, ((mkRat (6263) 40000))⟩,
    ⟨79, false, ((mkRat (162293) 250000))⟩,
    ⟨37, true, ((mkRat (82409) 250000))⟩,
    ⟨357, true, ((mkRat (5597) 20000))⟩,
    ⟨467, true, ((mkRat (75047) 250000))⟩,
    ⟨35, true, ((mkRat (29329) 200000))⟩,
    ⟨45, true, ((mkRat (127939) 1000000))⟩,
    ⟨234, true, ((mkRat (137843) 1000000))⟩,
    ⟨36, true, ((mkRat (142787) 1000000))⟩,
    ⟨368, true, ((mkRat (10529) 100000))⟩,
    ⟨367, true, ((mkRat (93859) 1000000))⟩,
    ⟨134, true, ((mkRat (10277) 62500))⟩,
    ⟨679, true, ((mkRat (114231) 1000000))⟩,
    ⟨379, true, ((mkRat (181569) 1000000))⟩,
    ⟨135, true, ((mkRat (50471) 500000))⟩,
    ⟨157, true, ((mkRat (27737) 200000))⟩,
    ⟨579, true, ((mkRat (148213) 1000000))⟩,
    ⟨17, true, ((mkRat (64937) 200000))⟩,
    ⟨46, false, ((mkRat (188891) 250000))⟩,
    ⟨358, false, ((mkRat (360233) 500000))⟩,
    ⟨37, true, ((mkRat (164823) 500000))⟩,
    ⟨46, true, ((mkRat (346563) 1000000))⟩,
    ⟨79, true, ((mkRat (334213) 1000000))⟩,
    ⟨347, true, ((mkRat (367569) 1000000))⟩,
    ⟨357, true, ((mkRat (279859) 1000000))⟩,
    ⟨457, true, ((mkRat (346239) 1000000))⟩,
    ⟨467, true, ((mkRat (300231) 1000000))⟩,
    ⟨16, false, ((mkRat (410059) 500000))⟩,
    ⟨145, true, ((mkRat (50457) 500000))⟩,
    ⟨235, true, ((mkRat (98519) 1000000))⟩,
    ⟨49, false, ((mkRat (526473) 1000000))⟩,
    ⟨679, true, ((mkRat (114283) 1000000))⟩,
    ⟨35, true, ((mkRat (73323) 500000))⟩,
    ⟨345, false, ((mkRat (64133) 100000))⟩,
    ⟨457, false, ((mkRat (712691) 1000000))⟩,
    ⟨36, true, ((mkRat (17849) 125000))⟩,
    ⟨367, true, ((mkRat (23471) 250000))⟩,
    ⟨467, false, ((mkRat (610921) 1000000))⟩,
    ⟨19, true, ((mkRat (156583) 1000000))⟩,
    ⟨79, false, ((mkRat (649171) 1000000))⟩,
    ⟨37, true, ((mkRat (82419) 250000))⟩,
    ⟨357, true, ((mkRat (69971) 250000))⟩,
    ⟨467, true, ((mkRat (300283) 1000000))⟩,
    ⟨35, true, ((mkRat (146651) 1000000))⟩,
    ⟨234, true, ((mkRat (6893) 50000))⟩,
    ⟨36, true, ((mkRat (142793) 1000000))⟩,
    ⟨368, true, ((mkRat (105291) 1000000))⟩,
    ⟨367, true, ((mkRat (93887) 1000000))⟩,
    ⟨134, true, ((mkRat (41117) 250000))⟩,
    ⟨679, true, ((mkRat (114301) 1000000))⟩,
    ⟨379, true, ((mkRat (18163) 100000))⟩,
    ⟨135, true, ((mkRat (100943) 1000000))⟩,
    ⟨157, true, ((mkRat (69353) 500000))⟩,
    ⟨245, true, ((mkRat (102397) 1000000))⟩,
    ⟨579, true, ((mkRat (18533) 125000))⟩,
    ⟨257, true, ((mkRat (138433) 1000000))⟩,
    ⟨17, true, ((mkRat (162353) 500000))⟩,
    ⟨46, false, ((mkRat (377779) 500000))⟩,
    ⟨358, false, ((mkRat (36023) 50000))⟩,
    ⟨37, true, ((mkRat (4121) 12500))⟩,
    ⟨79, true, ((mkRat (41783) 125000))⟩,
    ⟨347, true, ((mkRat (36763) 100000))⟩,
    ⟨357, true, ((mkRat (279887) 1000000))⟩,
    ⟨467, true, ((mkRat (300301) 1000000))⟩,
    ⟨459, true, ((mkRat (105027) 1000000))⟩,
    ⟨235, true, ((mkRat (98521) 1000000))⟩,
    ⟨49, false, ((mkRat (263211) 500000))⟩,
    ⟨679, true, ((mkRat (114323) 1000000))⟩,
    ⟨35, true, ((mkRat (36663) 250000))⟩,
    ⟨345, false, ((mkRat (641321) 1000000))⟩,
    ⟨457, false, ((mkRat (71269) 100000))⟩,
    ⟨36, true, ((mkRat (28559) 200000))⟩,
    ⟨367, true, ((mkRat (46949) 500000))⟩,
    ⟨259, true, ((mkRat (10469) 100000))⟩,
    ⟨467, false, ((mkRat (15273) 25000))⟩,
    ⟨19, true, ((mkRat (156587) 1000000))⟩,
    ⟨29, true, ((mkRat (29069) 100000))⟩,
    ⟨37, true, ((mkRat (329693) 1000000))⟩,
    ⟨357, true, ((mkRat (139949) 500000))⟩,
    ⟨467, true, ((mkRat (300323) 1000000))⟩,
    ⟨35, true, ((mkRat (146653) 1000000))⟩,
    ⟨367, true, ((mkRat (939) 10000))⟩,
    ⟨679, true, ((mkRat (114331) 1000000))⟩,
    ⟨379, true, ((mkRat (181657) 1000000))⟩,
    ⟨135, true, ((mkRat (6309) 62500))⟩,
    ⟨579, true, ((mkRat (29657) 200000))⟩,
    ⟨13, true, ((mkRat (340597) 1000000))⟩,
    ⟨347, true, ((mkRat (367657) 1000000))⟩,
    ⟨357, true, ((mkRat (2799) 10000))⟩,
    ⟨457, true, ((mkRat (43289) 125000))⟩,
    ⟨467, true, ((mkRat (300331) 1000000))⟩,
    ⟨345, false, ((mkRat (641317) 1000000))⟩,
    ⟨367, true, ((mkRat (5869) 62500))⟩]
theorem bittt_node_rmmppppmmpppStage1Records_eq : bittt_node_rmmppppmmpppStage1Records = bittt_node_rmmppppmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmpppStage1Area0_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area1_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area2_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area3_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area4_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area5_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area6_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area7_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area8_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area9_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area10_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area11_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area12_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area13_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area14_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area15_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area16_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area17_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area18_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area19_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area20_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area21_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area22_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area23_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area24_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area25_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area26_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area27_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area28_checked :
    bittt_node_rmmppppmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records (336,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Area_checked :
    bittt_node_rmmppppmmpppStage1.area.check .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 4)] bittt_node_rmmppppmmpppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppStage1Area0_checked, bittt_node_rmmppppmmpppStage1Area1_checked, bittt_node_rmmppppmmpppStage1Area2_checked, bittt_node_rmmppppmmpppStage1Area3_checked, bittt_node_rmmppppmmpppStage1Area4_checked, bittt_node_rmmppppmmpppStage1Area5_checked, bittt_node_rmmppppmmpppStage1Area6_checked, bittt_node_rmmppppmmpppStage1Area7_checked, bittt_node_rmmppppmmpppStage1Area8_checked, bittt_node_rmmppppmmpppStage1Area9_checked, bittt_node_rmmppppmmpppStage1Area10_checked, bittt_node_rmmppppmmpppStage1Area11_checked, bittt_node_rmmppppmmpppStage1Area12_checked, bittt_node_rmmppppmmpppStage1Area13_checked, bittt_node_rmmppppmmpppStage1Area14_checked, bittt_node_rmmppppmmpppStage1Area15_checked, bittt_node_rmmppppmmpppStage1Area16_checked, bittt_node_rmmppppmmpppStage1Area17_checked, bittt_node_rmmppppmmpppStage1Area18_checked, bittt_node_rmmppppmmpppStage1Area19_checked, bittt_node_rmmppppmmpppStage1Area20_checked, bittt_node_rmmppppmmpppStage1Area21_checked, bittt_node_rmmppppmmpppStage1Area22_checked, bittt_node_rmmppppmmpppStage1Area23_checked, bittt_node_rmmppppmmpppStage1Area24_checked, bittt_node_rmmppppmmpppStage1Area25_checked, bittt_node_rmmppppmmpppStage1Area26_checked, bittt_node_rmmppppmmpppStage1Area27_checked, bittt_node_rmmppppmmpppStage1Area28_checked]

theorem bittt_node_rmmppppmmpppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmpppStage1.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Factors_checked : bittt_node_rmmppppmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmpppStage1Factors0_checked, bittt_node_rmmppppmmpppStage1Factors1_checked]

def bittt_node_rmmppppmmpppStage1CutData1 : List Cut := (bittt_node_rmmppppmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmpppStage1CutBox1 : Box := [((mkRat (340597) 1000000), 1), ((mkRat (82369) 250000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (6759) 40000), (mkRat (16133) 25000)), ((mkRat (88567) 500000), (mkRat (61667) 100000)), ((mkRat (392429) 1000000), (mkRat (906049) 1000000)), ((mkRat (214379) 1000000), (mkRat (19693) 31250)), ((mkRat (370157) 500000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1CutData1 = some bittt_node_rmmppppmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage1CutData2 : List Cut := (bittt_node_rmmppppmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmpppStage1CutBox2 : Box := [((mkRat (340597) 1000000), 1), ((mkRat (329523) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (177209) 1000000), (mkRat (308209) 500000)), ((mkRat (392429) 1000000), (mkRat (906049) 1000000)), ((mkRat (214421) 1000000), (mkRat (19693) 31250)), ((mkRat (370157) 500000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage1CutBox1 bittt_node_rmmppppmmpppStage1CutData2 = some bittt_node_rmmppppmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage1CutData3 : List Cut := (bittt_node_rmmppppmmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmpppStage1CutBox3 : Box := [((mkRat (340597) 1000000), 1), ((mkRat (329523) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (177209) 1000000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (453007) 500000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage1CutBox2 bittt_node_rmmppppmmpppStage1CutData3 = some bittt_node_rmmppppmmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmpppStage1CutData4 : List Cut := (bittt_node_rmmppppmmpppStage1.coordinate.updates.drop 15).take 2
def bittt_node_rmmppppmmpppStage1CutBox4 : Box := [((mkRat (340597) 1000000), 1), ((mkRat (329523) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169007) 1000000), (mkRat (16133) 25000)), ((mkRat (7089) 40000), (mkRat (308209) 500000)), ((mkRat (98111) 250000), (mkRat (226501) 250000)), ((mkRat (107219) 500000), (mkRat (157493) 250000)), ((mkRat (740347) 1000000), 1), ((mkRat (99671) 200000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (76981) 100000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmpppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage1CutBox3 bittt_node_rmmppppmmpppStage1CutData4 = some bittt_node_rmmppppmmpppStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1.coordinate.updates = some bittt_node_rmmppppmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmpppStage1CutData1 ++ (bittt_node_rmmppppmmpppStage1CutData2 ++ (bittt_node_rmmppppmmpppStage1CutData3 ++ (bittt_node_rmmppppmmpppStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmpppStage1CutBox4 = bittt_node_rmmppppmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage1Input updates = some bittt_node_rmmppppmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmpppStage1Cut3_checked (bittt_node_rmmppppmmpppStage1Cut4_checked)))))

theorem bittt_node_rmmppppmmpppStage1Coordinate_checked :
    bittt_node_rmmppppmmpppStage1.coordinate.check .bittt bittt_node_rmmppppmmpppStage1Input bittt_node_rmmppppmmpppStage1Facts5 bittt_node_rmmppppmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmpppStage1Factors_checked bittt_node_rmmppppmmpppStage1Cuts_checked

theorem bittt_node_rmmppppmmpppStage1_checked : bittt_node_rmmppppmmpppStage1.check .bittt bittt_node_rmmppppmmpppStage1Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmpppStage1Signs_checked bittt_node_rmmppppmmpppStage1Area_checked (bittt_node_rmmppppmmpppStage1Records_eq ▸ bittt_node_rmmppppmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
