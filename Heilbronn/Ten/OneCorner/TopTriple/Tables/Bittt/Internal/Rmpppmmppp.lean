module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-91994687061) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-4974619097) 28343750000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (75130311921) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-564987439) 250000000000)),
    .box (1, 5, 9) true ((mkRat (4757978179) 100000000000)),
    .box (1, 6, 8) true ((mkRat (9195462691) 250000000000)),
    .box (2, 5, 7) false ((mkRat (558832499) 25000000000)),
    .box (3, 5, 8) false ((mkRat (11310338439) 250000000000)),
    .box (4, 5, 7) true ((mkRat (18587118921) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (266229447) 1000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (119332887) 500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (979581) 6250000))),
    (.floor (0, 1, 7) false, ((mkRat (256366723) 500000000))),
    (.floor (0, 1, 8) false, ((mkRat (74416579) 250000000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (481661) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (14918486153) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 2, 9) true .box, ((mkRat (882153) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (15078847) 25000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813450763) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (477595277) 500000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (161484452839) 226750000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (386810739823261) 907000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [22, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (398917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [50, 37, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (583191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 16, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (30447) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [21, 2, 22, 0, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (10827) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [24, 1, 25, 0, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [59, 10, 58, 9, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (23871) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 59, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (68457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [35, 0, 58, 11, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (123701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [61, 10, 58, 14, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (56669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [60, 11, 35, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (73811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [63, 11, 35, 14, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (124483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (148473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 26, 14, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (18169) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 20, 37, 14, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (155161) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [21, 18, 29, 4, 22, 13, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (173537) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [10, 23, 35, 55, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (100671) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [9, 28, 34, 4, 14, 25, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (203503) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 8, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (31509) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [32, 8, 15, 29, 12, 72, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (272771) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [34, 8, 71, 29, 14, 72, 45], ⟨areaIndex (2, 5, 9), true, ((mkRat (319) 2000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [62, 11, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (783299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 70], ⟨areaIndex (0, 3, 5), true, ((mkRat (286671) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 68, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (341161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [75, 27, 70, 2, 9, 66, 64], ⟨areaIndex (3, 4, 5), true, ((mkRat (45941) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [75, 27, 70, 2, 14, 67, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (194783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [44, 74, 19, 8, 6, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (599047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 78, 57, 76, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (150707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, false⟩, [45, 78, 57, 76, 13, 33], ⟨areaIndex (3, 5, 8), true, ((mkRat (48297) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [80, 35, 70, 11, 0, 69], ⟨areaIndex (1, 3, 6), true, ((mkRat (67341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [50, 37, 20, 71, 41, 42], ⟨areaIndex (0, 2, 9), false, ((mkRat (219383) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [54, 37, 68, 34, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (28203) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [54, 37, 68, 34, 45, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (83943) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 68, 34, 29, 72, 73], ⟨areaIndex (2, 5, 9), true, ((mkRat (6599) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 81, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (400439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [86, 76, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (459759) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [86, 79, 19], ⟨areaIndex (0, 3, 5), false, ((mkRat (551647) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 83], ⟨areaIndex (1, 2, 3), true, ((mkRat (160341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 66, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (42261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [35, 0, 69, 11, 90], ⟨areaIndex (1, 3, 6), true, ((mkRat (73127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [78, 11, 35, 9, 90], ⟨areaIndex (3, 4, 6), true, ((mkRat (180009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [82, 11, 35, 13, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (157709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [79, 11, 35, 14, 90], ⟨areaIndex (3, 6, 9), true, ((mkRat (37459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 87, 76, 89], ⟨areaIndex (0, 2, 5), true, ((mkRat (79651) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [91, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (179269) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [76, 23, 35, 88, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (6367) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 97, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (63769) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [77, 97, 15, 29, 12, 100, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (28603) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 20, 78, 19, 77, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (3293) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [66, 99, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (101713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 97, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (204517) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [93, 11, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (380373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [94, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (359171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 99], ⟨areaIndex (0, 3, 5), true, ((mkRat (4498) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 107, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (229279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 102], ⟨areaIndex (0, 7, 9), true, ((mkRat (18211) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 92, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (88761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 98, 107, 2, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (532859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [105, 27, 99, 2, 9, 66, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (23927) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [105, 27, 99, 2, 13, 110, 95], ⟨areaIndex (3, 5, 8), true, ((mkRat (124847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [105, 27, 99, 2, 14, 92, 96], ⟨areaIndex (3, 5, 9), true, ((mkRat (218931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [90, 35, 99, 11, 39, 111], ⟨areaIndex (0, 1, 6), false, ((mkRat (752661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [90, 35, 99, 11, 0, 98], ⟨areaIndex (1, 3, 6), true, ((mkRat (7361) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [90, 35, 99, 11, 13, 113], ⟨areaIndex (3, 6, 8), true, ((mkRat (159093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 114, 19, 107, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (527499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 114, 19, 107, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (40659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [106, 103, 99, 119, 13, 33, 117], ⟨areaIndex (3, 5, 8), true, ((mkRat (251837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 109, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (114163) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 68, 34, 29, 100, 101], ⟨areaIndex (2, 5, 9), true, ((mkRat (16781) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 116], ⟨areaIndex (1, 2, 3), true, ((mkRat (16661) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [112, 11, 35, 9, 118], ⟨areaIndex (3, 4, 6), true, ((mkRat (11871) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [120, 11, 35, 13, 118], ⟨areaIndex (3, 6, 8), true, ((mkRat (83377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [114, 11, 35, 14, 118], ⟨areaIndex (3, 6, 9), true, ((mkRat (160953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 121], ⟨areaIndex (1, 3, 4), true, ((mkRat (37923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 122, 107, 108], ⟨areaIndex (0, 2, 5), true, ((mkRat (161931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 109, 37, 14, 121], ⟨areaIndex (3, 7, 9), true, ((mkRat (80271) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [123, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (90299) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [107, 23, 35, 104, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (103151) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 128, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (128449) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [77, 128, 15, 29, 12, 132, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (287191) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 109, 112, 19, 77, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (22211) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [127, 131, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (20447) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [124, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (141683) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 131], ⟨areaIndex (0, 3, 5), true, ((mkRat (289151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 137, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (457279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 134], ⟨areaIndex (0, 7, 9), true, ((mkRat (59411) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 129, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (173271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 130, 137, 2, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (530251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [115, 27, 131, 2, 9, 127, 124], ⟨areaIndex (3, 4, 5), true, ((mkRat (15279) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [115, 27, 131, 2, 13, 110, 125], ⟨areaIndex (3, 5, 8), true, ((mkRat (128853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [115, 27, 131, 2, 14, 92, 126], ⟨areaIndex (3, 5, 9), true, ((mkRat (113963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [118, 35, 131, 11, 39, 141], ⟨areaIndex (0, 1, 6), false, ((mkRat (370439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [118, 35, 131, 11, 0, 130], ⟨areaIndex (1, 3, 6), true, ((mkRat (77097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [118, 35, 131, 11, 13, 143], ⟨areaIndex (3, 6, 8), true, ((mkRat (167789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 143, 18, 137, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (156869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 144, 19, 137, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (64813) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 144, 19, 137, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (81473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [136, 135, 131, 150, 13, 33, 147], ⟨areaIndex (3, 5, 8), true, ((mkRat (129961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 139, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (35321) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 129, 34, 29, 132, 133], ⟨areaIndex (2, 5, 9), true, ((mkRat (33727) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 128, 148], ⟨areaIndex (0, 1, 2), true, ((mkRat (2059) 5000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 146], ⟨areaIndex (1, 2, 3), true, ((mkRat (170097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 127, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (171297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [142, 11, 35, 9, 149], ⟨areaIndex (3, 4, 6), true, ((mkRat (194163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [151, 11, 35, 13, 149], ⟨areaIndex (3, 6, 8), true, ((mkRat (171097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [144, 11, 35, 14, 149], ⟨areaIndex (3, 6, 9), true, ((mkRat (82679) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 152], ⟨areaIndex (1, 3, 4), true, ((mkRat (2394) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 153, 137, 138], ⟨areaIndex (0, 2, 5), true, ((mkRat (1307) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 139, 37, 14, 152], ⟨areaIndex (3, 7, 9), true, ((mkRat (16309) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [155, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (181337) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [137, 23, 35, 154, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (103679) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [160, 161, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (128917) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [140, 161, 15, 29, 12, 165, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (288707) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 139, 142, 19, 140, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (57243) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [160, 164, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (102473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [157, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (176047) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 164], ⟨areaIndex (0, 3, 5), true, ((mkRat (289679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 170, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (456751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 167], ⟨areaIndex (0, 7, 9), true, ((mkRat (150243) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 156, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (357297) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 162, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (34909) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 163, 170, 148, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (66123) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [145, 27, 164, 148, 9, 160, 157], ⟨areaIndex (3, 4, 5), true, ((mkRat (247851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [145, 27, 164, 148, 13, 173, 158], ⟨areaIndex (3, 5, 8), true, ((mkRat (32849) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [145, 27, 164, 148, 14, 156, 159], ⟨areaIndex (3, 5, 9), true, ((mkRat (232547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [149, 35, 164, 11, 39, 175], ⟨areaIndex (0, 1, 6), false, ((mkRat (184039) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [149, 35, 164, 11, 0, 163], ⟨areaIndex (1, 3, 6), true, ((mkRat (78501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [149, 35, 164, 11, 13, 177], ⟨areaIndex (3, 6, 8), true, ((mkRat (42903) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 177, 18, 170, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (157033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 178, 19, 170, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (513883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 178, 19, 170, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (81537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [169, 168, 164, 184, 13, 33, 181], ⟨areaIndex (3, 5, 8), true, ((mkRat (3293) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 172, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (112341) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 162, 34, 29, 165, 166], ⟨areaIndex (2, 5, 9), true, ((mkRat (84589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 161, 182], ⟨areaIndex (0, 1, 2), true, ((mkRat (12919) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 180], ⟨areaIndex (1, 2, 3), true, ((mkRat (171501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 160, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (43091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [176, 11, 35, 9, 183], ⟨areaIndex (3, 4, 6), true, ((mkRat (98261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [185, 11, 35, 13, 183], ⟨areaIndex (3, 6, 8), true, ((mkRat (21659) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [178, 11, 35, 14, 183], ⟨areaIndex (3, 6, 9), true, ((mkRat (167681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 186], ⟨areaIndex (1, 3, 4), true, ((mkRat (19269) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 187, 170, 171], ⟨areaIndex (0, 2, 5), true, ((mkRat (164103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 172, 37, 14, 186], ⟨areaIndex (3, 7, 9), true, ((mkRat (82327) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [189, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (90817) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [170, 23, 35, 188, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (51979) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [194, 195, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (129183) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [174, 195, 15, 29, 12, 199, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (144729) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 172, 176, 19, 174, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (58299) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [194, 198, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (102613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [191, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (701829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 198], ⟨areaIndex (0, 3, 5), true, ((mkRat (144979) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 204, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (57059) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 201], ⟨areaIndex (0, 7, 9), true, ((mkRat (151299) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 190, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (89591) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 196, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (175327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 197, 204, 182, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (66051) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [179, 27, 198, 182, 9, 194, 191], ⟨areaIndex (3, 4, 5), true, ((mkRat (249589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [179, 27, 198, 182, 13, 207, 192], ⟨areaIndex (3, 5, 8), true, ((mkRat (132597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [179, 27, 198, 182, 14, 190, 193], ⟨areaIndex (3, 5, 9), true, ((mkRat (234833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [183, 35, 198, 11, 39, 209], ⟨areaIndex (0, 1, 6), false, ((mkRat (733679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [183, 35, 198, 11, 0, 197], ⟨areaIndex (1, 3, 6), true, ((mkRat (158467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [183, 35, 198, 11, 13, 211], ⟨areaIndex (3, 6, 8), true, ((mkRat (17359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 211, 18, 204, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (491) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 212, 19, 204, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (511597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 212, 19, 204, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (81571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [203, 202, 198, 218, 13, 33, 215], ⟨areaIndex (3, 5, 8), true, ((mkRat (265291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 206, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (559593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 196, 34, 29, 199, 200], ⟨areaIndex (2, 5, 9), true, ((mkRat (169473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 195, 216], ⟨areaIndex (0, 1, 2), true, ((mkRat (414223) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 214], ⟨areaIndex (1, 2, 3), true, ((mkRat (344467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 194, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (173019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [210, 11, 35, 9, 217], ⟨areaIndex (3, 4, 6), true, ((mkRat (49429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [219, 11, 35, 13, 217], ⟨areaIndex (3, 6, 8), true, ((mkRat (174383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [212, 11, 35, 14, 217], ⟨areaIndex (3, 6, 9), true, ((mkRat (84423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 220], ⟨areaIndex (1, 3, 4), true, ((mkRat (77367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 221, 204, 205], ⟨areaIndex (0, 2, 5), true, ((mkRat (82247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 206, 37, 14, 220], ⟨areaIndex (3, 7, 9), true, ((mkRat (82813) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [223, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (181789) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [204, 23, 35, 222, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (104101) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [228, 229, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (129339) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [208, 229, 15, 29, 12, 233, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (289899) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 206, 210, 19, 208, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (117803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 232], ⟨areaIndex (0, 3, 5), true, ((mkRat (290101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 236, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (456329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 235], ⟨areaIndex (0, 7, 9), true, ((mkRat (303803) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 224, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (359019) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 230, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (175813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 231, 236, 216, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (52811) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [213, 27, 232, 216, 9, 228, 225], ⟨areaIndex (3, 4, 5), true, ((mkRat (50111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [213, 27, 232, 216, 13, 239, 226], ⟨areaIndex (3, 5, 8), true, ((mkRat (133223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [213, 27, 232, 216, 14, 224, 227], ⟨areaIndex (3, 5, 9), true, ((mkRat (47201) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [217, 35, 232, 11, 39, 241], ⟨areaIndex (0, 1, 6), false, ((mkRat (146487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [217, 35, 232, 11, 0, 231], ⟨areaIndex (1, 3, 6), true, ((mkRat (39801) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 243, 18, 236, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (39291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 244, 19, 236, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (20417) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 238, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (139597) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 230, 34, 29, 233, 234], ⟨areaIndex (2, 5, 9), true, ((mkRat (84823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 229, 247], ⟨areaIndex (0, 1, 2), true, ((mkRat (207329) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 246], ⟨areaIndex (1, 2, 3), true, ((mkRat (86301) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 228, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (173427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [242, 11, 35, 9, 248], ⟨areaIndex (3, 4, 6), true, ((mkRat (99173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [243, 11, 35, 13, 248], ⟨areaIndex (3, 6, 8), true, ((mkRat (87497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [244, 11, 35, 14, 248], ⟨areaIndex (3, 6, 9), true, ((mkRat (169447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 249], ⟨areaIndex (1, 3, 4), true, ((mkRat (38767) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 250, 236, 237], ⟨areaIndex (0, 2, 5), true, ((mkRat (41177) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 238, 37, 14, 249], ⟨areaIndex (3, 7, 9), true, ((mkRat (20773) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [252, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (45467) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [236, 23, 35, 251, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (6511) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [257, 258, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (129427) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [240, 258, 15, 29, 12, 262, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (290161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 238, 242, 19, 240, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (59247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 261], ⟨areaIndex (0, 3, 5), true, ((mkRat (4534) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 265, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (228127) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 264], ⟨areaIndex (0, 7, 9), true, ((mkRat (152247) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 253, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (359427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 259, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (44023) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 260, 265, 247, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (131989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [245, 27, 261, 247, 9, 257, 254], ⟨areaIndex (3, 4, 5), true, ((mkRat (62769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [245, 27, 261, 247, 13, 268, 255], ⟨areaIndex (3, 5, 8), true, ((mkRat (133563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [245, 27, 261, 247, 14, 253, 256], ⟨areaIndex (3, 5, 9), true, ((mkRat (236617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [248, 35, 261, 11, 39, 270], ⟨areaIndex (0, 1, 6), false, ((mkRat (45737) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [248, 35, 261, 11, 0, 260], ⟨areaIndex (1, 3, 6), true, ((mkRat (4987) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 272, 18, 265, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (157187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 273, 19, 265, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (509813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 267, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (557697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 259, 34, 29, 262, 263], ⟨areaIndex (2, 5, 9), true, ((mkRat (33949) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 258, 276], ⟨areaIndex (0, 1, 2), true, ((mkRat (82979) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 275], ⟨areaIndex (1, 2, 3), true, ((mkRat (21599) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 257, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (173661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [271, 11, 35, 9, 277], ⟨areaIndex (3, 4, 6), true, ((mkRat (198679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [272, 11, 35, 13, 277], ⟨areaIndex (3, 6, 8), true, ((mkRat (5479) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [273, 11, 35, 14, 277], ⟨areaIndex (3, 6, 9), true, ((mkRat (84881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 278], ⟨areaIndex (1, 3, 4), true, ((mkRat (7763) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 279, 265, 266], ⟨areaIndex (0, 2, 5), true, ((mkRat (82413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 267, 37, 14, 278], ⟨areaIndex (3, 7, 9), true, ((mkRat (83253) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [281, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (45477) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [265, 23, 35, 280, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (104217) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [286, 287, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (129477) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [269, 287, 15, 29, 12, 291, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (29031) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 267, 271, 19, 269, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (118881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 290], ⟨areaIndex (0, 3, 5), true, ((mkRat (290217) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 294, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (456213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 293], ⟨areaIndex (0, 7, 9), true, ((mkRat (304881) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 282, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (359661) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 288, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (176253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 289, 294, 276, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (4223) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [274, 27, 290, 276, 9, 286, 283], ⟨areaIndex (3, 4, 5), true, ((mkRat (251359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [274, 27, 290, 276, 13, 297, 284], ⟨areaIndex (3, 5, 8), true, ((mkRat (53499) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [274, 27, 290, 276, 14, 282, 285], ⟨areaIndex (3, 5, 9), true, ((mkRat (11847) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [277, 35, 290, 11, 39, 299], ⟨areaIndex (0, 1, 6), false, ((mkRat (11429) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [277, 35, 290, 11, 0, 289], ⟨areaIndex (1, 3, 6), true, ((mkRat (79891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 301, 18, 294, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (393) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 302, 19, 294, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (50949) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 296, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (55731) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 288, 34, 29, 291, 292], ⟨areaIndex (2, 5, 9), true, ((mkRat (169801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 287, 305], ⟨areaIndex (0, 1, 2), true, ((mkRat (207513) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 304], ⟨areaIndex (1, 2, 3), true, ((mkRat (172891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 286, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (34759) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [300, 11, 35, 9, 306], ⟨areaIndex (3, 4, 6), true, ((mkRat (198857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [301, 11, 35, 13, 306], ⟨areaIndex (3, 6, 8), true, ((mkRat (87753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [302, 11, 35, 14, 306], ⟨areaIndex (3, 6, 9), true, ((mkRat (169929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 307], ⟨areaIndex (1, 3, 4), true, ((mkRat (19421) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 308, 294, 295], ⟨areaIndex (0, 2, 5), true, ((mkRat (41223) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 296, 37, 14, 307], ⟨areaIndex (3, 7, 9), true, ((mkRat (83343) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [310, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (181929) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [294, 23, 35, 309, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (1303) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [315, 316, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (25901) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [298, 316, 15, 29, 12, 320, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (145197) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 296, 300, 19, 298, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (14887) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 319], ⟨areaIndex (0, 3, 5), true, ((mkRat (907) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 323, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (45619) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 322], ⟨areaIndex (0, 7, 9), true, ((mkRat (38137) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 311, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (71959) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 317, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (176343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 318, 323, 305, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (527831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 318, 323, 305, 71, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (113103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [303, 27, 319, 305, 9, 315, 312], ⟨areaIndex (3, 4, 5), true, ((mkRat (251513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [303, 27, 319, 305, 13, 326, 313], ⟨areaIndex (3, 5, 8), true, ((mkRat (66923) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [303, 27, 319, 305, 14, 311, 314], ⟨areaIndex (3, 5, 9), true, ((mkRat (29639) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [306, 35, 319, 11, 39, 328], ⟨areaIndex (0, 1, 6), false, ((mkRat (731277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 331, 18, 323, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (157207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 332, 19, 323, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (254659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 325, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (111419) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 317, 34, 29, 320, 321], ⟨areaIndex (2, 5, 9), true, ((mkRat (169833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 316, 334], ⟨areaIndex (0, 1, 2), true, ((mkRat (415099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 315, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (173871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [332, 11, 35, 14, 335], ⟨areaIndex (3, 6, 9), true, ((mkRat (85009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 337, 323, 324], ⟨areaIndex (0, 2, 5), true, ((mkRat (164929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 325, 37, 14, 336], ⟨areaIndex (3, 7, 9), true, ((mkRat (83393) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [323, 23, 35, 338, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (26063) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 325, 330, 19, 327, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (23843) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [337, 341, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (213881) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 343], ⟨areaIndex (0, 3, 5), true, ((mkRat (72563) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 342, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (176393) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [37, 329, 344], ⟨areaIndex (4, 5, 7), true, ((mkRat (162659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [333, 27, 343, 334, 14, 339, 340], ⟨areaIndex (3, 5, 9), true, ((mkRat (59301) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [335, 35, 343, 11, 15, 347, 348], ⟨areaIndex (4, 6, 7), true, ((mkRat (19913) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 349, 19, 346, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (163213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [53, 35, 31, 30, 7, 9, 351], ⟨areaIndex (0, 4, 6), true, ((mkRat (189909) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 347 (3, 4, 7) false, [((mkRat (-676393) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 342 (3, 7, 9) true, [((mkRat (-83393) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 345 (0, 2, 9) true, [((mkRat (-213881) 500000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 346 (0, 3, 5) true, [((mkRat (-72563) 250000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 18 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 352 (0, 4, 6) false, [((mkRat (-189909) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 348 (4, 5, 7) true, [((mkRat (-162659) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 350 (4, 6, 7) true, [((mkRat (-19913) 50000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 15 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 11 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 9, true, ((mkRat (481959) 1000000))⟩,
    ⟨1, 4, false, ((mkRat (59727) 100000))⟩,
    ⟨2, 12, false, ((mkRat (394327) 500000))⟩,
    ⟨3, 1, true, ((mkRat (242453) 500000))⟩,
    ⟨4, 5, true, ((mkRat (62251) 200000))⟩,
    ⟨5, 4, true, ((mkRat (226501) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (78361) 200000))⟩,
    ⟨7, 5, false, ((mkRat (623981) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (522083) 1000000))⟩,
    ⟨9, 8, true, ((mkRat (369411) 500000))⟩,
    ⟨1, 4, false, ((mkRat (119149) 200000))⟩,
    ⟨4, 5, true, ((mkRat (77829) 250000))⟩,
    ⟨10, 7, true, ((mkRat (129437) 1000000))⟩,
    ⟨5, 4, true, ((mkRat (226527) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (78371) 200000))⟩,
    ⟨1, 4, false, ((mkRat (148921) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (242453) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (226527) 1000000), (mkRat (148921) 250000)), ((mkRat (77829) 250000), (mkRat (623981) 1000000)), ((mkRat (78371) 200000), (mkRat (907) 1000)), ((mkRat (129437) 1000000), (mkRat (522083) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481959) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (394327) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-46004506577) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-41213569583) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .box (1, 2, 9) true ((mkRat (-18263) 500000)),
    .box (1, 3, 9) true ((mkRat (10156761809) 113375000000)),
    .box (1, 5, 7) true ((mkRat (37288926713) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-1380874221) 500000000000)),
    .box (1, 5, 9) true ((mkRat (23540551623) 500000000000)),
    .box (1, 6, 8) true ((mkRat (18188692431) 500000000000)),
    .box (2, 5, 7) false ((mkRat (1167237939) 62500000000)),
    .box (3, 5, 8) false ((mkRat (22057069221) 500000000000)),
    .box (4, 5, 7) true ((mkRat (8784789713) 500000000000)),
    .box (6, 7, 9) true ((mkRat (5792687313) 62500000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (266229447) 1000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (59654433) 250000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (78604869) 500000000))),
    (.floor (0, 1, 7) false, ((mkRat (128185617) 250000000))),
    (.floor (0, 1, 8) false, ((mkRat (74416579) 250000000))),
    (.floor (0, 1, 9) false, ((mkRat (54371777) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (242453) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (18869874537) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 2, 9) true .box, ((mkRat (882153) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (602913989) 1000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (406724777) 500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480055499) 500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (955177813) 1000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (80522376047) 113375000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (192912572930549) 453500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [22, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (25073) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [50, 37, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (291589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 16, 49], ⟨areaIndex (0, 4, 5), true, ((mkRat (30447) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [21, 2, 22, 0, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (108403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [24, 1, 25, 0, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [59, 10, 58, 9, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (59733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 59, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (68457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [35, 0, 58, 11, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (123771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 9⟩), [61, 10, 58, 14, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (11343) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [60, 11, 35, 9, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (73849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [63, 11, 35, 14, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (62273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (37119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [34, 5, 26, 14, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (29071) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 20, 37, 14, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (31033) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [21, 18, 29, 4, 22, 13, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (173537) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [10, 23, 35, 55, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (101241) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [9, 28, 34, 4, 14, 25, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (203503) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 8, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (1263) 10000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [32, 8, 15, 29, 12, 72, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (54669) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [34, 8, 71, 29, 14, 72, 45], ⟨areaIndex (2, 5, 9), true, ((mkRat (159851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [62, 11, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (783229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 70], ⟨areaIndex (0, 3, 5), true, ((mkRat (287241) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 68, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (68233) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [75, 27, 70, 2, 9, 66, 64], ⟨areaIndex (3, 4, 5), true, ((mkRat (229771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [75, 27, 70, 2, 14, 67, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (48713) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 5, 0, 3, true⟩, [44, 74, 19, 8, 6, 49], ⟨areaIndex (0, 3, 5), false, ((mkRat (598707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [45, 78, 57, 76, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (6077) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, false⟩, [45, 78, 57, 76, 13, 33], ⟨areaIndex (3, 5, 8), true, ((mkRat (241691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [80, 35, 70, 11, 0, 69], ⟨areaIndex (1, 3, 6), true, ((mkRat (67379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [50, 37, 20, 71, 41, 42], ⟨areaIndex (0, 2, 9), false, ((mkRat (87753) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [54, 37, 68, 34, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (361) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [54, 37, 68, 34, 45, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (83943) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 68, 34, 29, 72, 73], ⟨areaIndex (2, 5, 9), true, ((mkRat (33049) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 81, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (201067) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [86, 76, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (459189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [86, 79, 19], ⟨areaIndex (0, 3, 5), false, ((mkRat (275789) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 83], ⟨areaIndex (1, 2, 3), true, ((mkRat (160379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 66, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (84523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [35, 0, 69, 11, 90], ⟨areaIndex (1, 3, 6), true, ((mkRat (4571) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [78, 11, 35, 9, 90], ⟨areaIndex (3, 4, 6), true, ((mkRat (180043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [82, 11, 35, 13, 90], ⟨areaIndex (3, 6, 8), true, ((mkRat (39441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [79, 11, 35, 14, 90], ⟨areaIndex (3, 6, 9), true, ((mkRat (74933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 87, 76, 89], ⟨areaIndex (0, 2, 5), true, ((mkRat (159873) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [91, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (89639) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [76, 23, 35, 88, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (51223) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 97, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (127623) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [77, 97, 15, 29, 12, 100, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (286251) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 20, 78, 19, 77, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (21079) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [66, 99, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (101799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 97, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (205041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [93, 11, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (95091) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [94, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (179577) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 99], ⟨areaIndex (0, 3, 5), true, ((mkRat (144223) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 107, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (7156) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 102], ⟨areaIndex (0, 7, 9), true, ((mkRat (58279) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 92, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (177523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 98, 107, 2, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (133069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [105, 27, 99, 2, 9, 66, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (239301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [105, 27, 99, 2, 13, 110, 95], ⟨areaIndex (3, 5, 8), true, ((mkRat (249887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [105, 27, 99, 2, 14, 92, 96], ⟨areaIndex (3, 5, 9), true, ((mkRat (21897) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [90, 35, 99, 11, 39, 111], ⟨areaIndex (0, 1, 6), false, ((mkRat (188133) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [90, 35, 99, 11, 0, 98], ⟨areaIndex (1, 3, 6), true, ((mkRat (3681) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [90, 35, 99, 11, 13, 113], ⟨areaIndex (3, 6, 8), true, ((mkRat (79573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 114, 19, 107, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (26373) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 114, 19, 107, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (6511) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [106, 103, 99, 119, 13, 33, 117], ⟨areaIndex (3, 5, 8), true, ((mkRat (252039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 109, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (570783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 68, 34, 29, 100, 101], ⟨areaIndex (2, 5, 9), true, ((mkRat (83951) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 116], ⟨areaIndex (1, 2, 3), true, ((mkRat (8331) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [112, 11, 35, 9, 118], ⟨areaIndex (3, 4, 6), true, ((mkRat (47489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [120, 11, 35, 13, 118], ⟨areaIndex (3, 6, 8), true, ((mkRat (83401) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [114, 11, 35, 14, 118], ⟨areaIndex (3, 6, 9), true, ((mkRat (160971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 121], ⟨areaIndex (1, 3, 4), true, ((mkRat (1517) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 122, 107, 108], ⟨areaIndex (0, 2, 5), true, ((mkRat (81201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 109, 37, 14, 121], ⟨areaIndex (3, 7, 9), true, ((mkRat (80277) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [123, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (903) 5000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [107, 23, 35, 104, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (20729) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 128, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (64261) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [77, 128, 15, 29, 12, 132, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (2299) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 109, 112, 19, 77, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (111069) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [127, 131, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (102311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 128, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (412611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [124, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (141679) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 131], ⟨areaIndex (0, 3, 5), true, ((mkRat (57929) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 138, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (91357) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 134], ⟨areaIndex (0, 7, 9), true, ((mkRat (297069) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 129, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (173277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 130, 138, 2, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (105951) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [115, 27, 131, 2, 9, 127, 124], ⟨areaIndex (3, 4, 5), true, ((mkRat (244513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [115, 27, 131, 2, 13, 110, 125], ⟨areaIndex (3, 5, 8), true, ((mkRat (257881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [115, 27, 131, 2, 14, 92, 126], ⟨areaIndex (3, 5, 9), true, ((mkRat (56989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [118, 35, 131, 11, 39, 142], ⟨areaIndex (0, 1, 6), false, ((mkRat (185193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [118, 35, 131, 11, 0, 130], ⟨areaIndex (1, 3, 6), true, ((mkRat (77103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [118, 35, 131, 11, 13, 144], ⟨areaIndex (3, 6, 8), true, ((mkRat (20979) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 145, 19, 138, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (259237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 145, 19, 138, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (81533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [137, 135, 131, 150, 13, 33, 148], ⟨areaIndex (3, 5, 8), true, ((mkRat (260089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 140, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (565109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 129, 34, 29, 132, 133], ⟨areaIndex (2, 5, 9), true, ((mkRat (168713) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 147], ⟨areaIndex (1, 2, 3), true, ((mkRat (170103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 127, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (171303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [143, 11, 35, 9, 149], ⟨areaIndex (3, 4, 6), true, ((mkRat (194183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [151, 11, 35, 13, 149], ⟨areaIndex (3, 6, 8), true, ((mkRat (171137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [145, 11, 35, 14, 149], ⟨areaIndex (3, 6, 9), true, ((mkRat (165373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 152], ⟨areaIndex (1, 3, 4), true, ((mkRat (19153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 153, 138, 139], ⟨areaIndex (0, 2, 5), true, ((mkRat (163783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 140, 37, 14, 152], ⟨areaIndex (3, 7, 9), true, ((mkRat (1631) 10000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [154, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (181339) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [138, 23, 35, 136, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (104133) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [159, 160, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (128981) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [141, 160, 15, 29, 12, 164, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (288869) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 140, 143, 19, 141, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (57253) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [159, 163, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (102543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 160, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (51749) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [156, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (88021) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 163], ⟨areaIndex (0, 3, 5), true, ((mkRat (290133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 170, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (456297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 166], ⟨areaIndex (0, 7, 9), true, ((mkRat (150253) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 155, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (357303) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 161, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (3491) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 162, 170, 2, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (33033) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [146, 27, 163, 2, 9, 159, 156], ⟨areaIndex (3, 4, 5), true, ((mkRat (247893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [146, 27, 163, 2, 13, 173, 157], ⟨areaIndex (3, 5, 8), true, ((mkRat (262949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [146, 27, 163, 2, 14, 155, 158], ⟨areaIndex (3, 5, 9), true, ((mkRat (58143) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [149, 35, 163, 11, 39, 175], ⟨areaIndex (0, 1, 6), false, ((mkRat (736059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [149, 35, 163, 11, 0, 162], ⟨areaIndex (1, 3, 6), true, ((mkRat (157011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [149, 35, 163, 11, 13, 177], ⟨areaIndex (3, 6, 8), true, ((mkRat (3433) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 178, 19, 170, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (256929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 178, 19, 170, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (10199) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [169, 167, 163, 183, 13, 33, 181], ⟨areaIndex (3, 5, 8), true, ((mkRat (263591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 172, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (70209) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 161, 34, 29, 164, 165], ⟨areaIndex (2, 5, 9), true, ((mkRat (169247) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 180], ⟨areaIndex (1, 2, 3), true, ((mkRat (343011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 159, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (17237) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [176, 11, 35, 9, 182], ⟨areaIndex (3, 4, 6), true, ((mkRat (196539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [184, 11, 35, 13, 182], ⟨areaIndex (3, 6, 8), true, ((mkRat (43327) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [178, 11, 35, 14, 182], ⟨areaIndex (3, 6, 9), true, ((mkRat (83847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 185], ⟨areaIndex (1, 3, 4), true, ((mkRat (154161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 186, 170, 171], ⟨areaIndex (0, 2, 5), true, ((mkRat (82239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 172, 37, 14, 185], ⟨areaIndex (3, 7, 9), true, ((mkRat (164667) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [187, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (45409) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [170, 23, 35, 168, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (52189) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [192, 193, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (64621) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [174, 193, 15, 29, 12, 197, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (36201) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 172, 176, 19, 174, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (116617) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [192, 196, 9, 27, 1, 35, 39], ⟨areaIndex (4, 5, 6), true, ((mkRat (102679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [189, 45, 11], ⟨areaIndex (0, 4, 6), false, ((mkRat (175453) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 196], ⟨areaIndex (0, 3, 5), true, ((mkRat (145189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 202, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (114013) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 199], ⟨areaIndex (0, 7, 9), true, ((mkRat (302617) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 188, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (35837) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 194, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (350667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 195, 202, 2, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (263993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [179, 27, 196, 2, 9, 192, 189], ⟨areaIndex (3, 4, 5), true, ((mkRat (249621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [179, 27, 196, 2, 13, 205, 190], ⟨areaIndex (3, 5, 8), true, ((mkRat (265339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [179, 27, 196, 2, 14, 188, 191], ⟨areaIndex (3, 5, 9), true, ((mkRat (46971) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [182, 35, 196, 11, 39, 207], ⟨areaIndex (0, 1, 6), false, ((mkRat (73359) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [182, 35, 196, 11, 0, 195], ⟨areaIndex (1, 3, 6), true, ((mkRat (6339) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [182, 35, 196, 11, 13, 209], ⟨areaIndex (3, 6, 8), true, ((mkRat (21703) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 209, 18, 202, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (629) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 210, 19, 202, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (20463) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 210, 19, 202, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (40811) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [201, 200, 196, 216, 13, 33, 213], ⟨areaIndex (3, 5, 8), true, ((mkRat (26543) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 204, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (559561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 194, 34, 29, 197, 198], ⟨areaIndex (2, 5, 9), true, ((mkRat (2649) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 193, 214], ⟨areaIndex (0, 1, 2), true, ((mkRat (51841) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 212], ⟨areaIndex (1, 2, 3), true, ((mkRat (13779) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 192, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (86513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [208, 11, 35, 9, 215], ⟨areaIndex (3, 4, 6), true, ((mkRat (19773) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [217, 11, 35, 13, 215], ⟨areaIndex (3, 6, 8), true, ((mkRat (10901) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [210, 11, 35, 14, 215], ⟨areaIndex (3, 6, 9), true, ((mkRat (168857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 218], ⟨areaIndex (1, 3, 4), true, ((mkRat (154743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 219, 202, 203], ⟨areaIndex (0, 2, 5), true, ((mkRat (82421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 204, 37, 14, 218], ⟨areaIndex (3, 7, 9), true, ((mkRat (165639) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [221, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (181791) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [202, 23, 35, 220, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (52253) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [226, 227, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (64697) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [206, 227, 15, 29, 12, 231, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (7251) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 204, 208, 19, 206, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (117819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 230], ⟨areaIndex (0, 3, 5), true, ((mkRat (145253) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 234, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (113981) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 233], ⟨areaIndex (0, 7, 9), true, ((mkRat (303819) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 222, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (179513) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 228, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (351639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 229, 234, 214, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (527703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [211, 27, 230, 214, 9, 226, 223], ⟨areaIndex (3, 4, 5), true, ((mkRat (250583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [211, 27, 230, 214, 13, 237, 224], ⟨areaIndex (3, 5, 8), true, ((mkRat (33323) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [211, 27, 230, 214, 14, 222, 225], ⟨areaIndex (3, 5, 9), true, ((mkRat (9441) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [215, 35, 230, 11, 39, 239], ⟨areaIndex (0, 1, 6), false, ((mkRat (732349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [215, 35, 230, 11, 0, 229], ⟨areaIndex (1, 3, 6), true, ((mkRat (159211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 241, 18, 234, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (157289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 242, 19, 234, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (102081) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 236, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (558359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 228, 34, 29, 231, 232], ⟨areaIndex (2, 5, 9), true, ((mkRat (33941) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 227, 245], ⟨areaIndex (0, 1, 2), true, ((mkRat (415131) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 244], ⟨areaIndex (1, 2, 3), true, ((mkRat (345211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 226, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (173433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [240, 11, 35, 9, 246], ⟨areaIndex (3, 4, 6), true, ((mkRat (198359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [241, 11, 35, 13, 246], ⟨areaIndex (3, 6, 8), true, ((mkRat (87513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [242, 11, 35, 14, 246], ⟨areaIndex (3, 6, 9), true, ((mkRat (84729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 247], ⟨areaIndex (1, 3, 4), true, ((mkRat (38769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 248, 234, 235], ⟨areaIndex (0, 2, 5), true, ((mkRat (165043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 236, 37, 14, 247], ⟨areaIndex (3, 7, 9), true, ((mkRat (41549) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [250, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (181869) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [234, 23, 35, 249, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (1634) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [255, 256, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (3237) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [238, 256, 15, 29, 12, 260, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (290297) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 236, 240, 19, 238, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (29627) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 259], ⟨areaIndex (0, 3, 5), true, ((mkRat (18161) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 263, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (227927) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 262], ⟨areaIndex (0, 7, 9), true, ((mkRat (76127) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 251, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (359433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 257, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (88049) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 258, 263, 245, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (105511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [243, 27, 259, 245, 9, 255, 252], ⟨areaIndex (3, 4, 5), true, ((mkRat (125551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [243, 27, 259, 245, 13, 266, 253], ⟨areaIndex (3, 5, 8), true, ((mkRat (133631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [243, 27, 259, 245, 14, 251, 254], ⟨areaIndex (3, 5, 9), true, ((mkRat (59159) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [246, 35, 259, 11, 39, 268], ⟨areaIndex (0, 1, 6), false, ((mkRat (731709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [246, 35, 259, 11, 0, 258], ⟨areaIndex (1, 3, 6), true, ((mkRat (15959) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 270, 18, 263, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (157311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 271, 19, 263, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (254897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 265, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (55767) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 257, 34, 29, 260, 261], ⟨areaIndex (2, 5, 9), true, ((mkRat (84901) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 256, 274], ⟨areaIndex (0, 1, 2), true, ((mkRat (207677) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 273], ⟨areaIndex (1, 2, 3), true, ((mkRat (34559) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 255, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (86833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [269, 11, 35, 9, 275], ⟨areaIndex (3, 4, 6), true, ((mkRat (198691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [270, 11, 35, 13, 275], ⟨areaIndex (3, 6, 8), true, ((mkRat (175359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [271, 11, 35, 14, 275], ⟨areaIndex (3, 6, 9), true, ((mkRat (42443) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 276], ⟨areaIndex (1, 3, 4), true, ((mkRat (38817) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 277, 263, 264], ⟨areaIndex (0, 2, 5), true, ((mkRat (41289) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 265, 37, 14, 276], ⟨areaIndex (3, 7, 9), true, ((mkRat (41629) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [279, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (181909) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [263, 23, 35, 278, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (52307) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [284, 285, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (129529) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [267, 285, 15, 29, 12, 289, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (290443) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 265, 269, 19, 267, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (59447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 288], ⟨areaIndex (0, 3, 5), true, ((mkRat (145307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 292, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (56977) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 291], ⟨areaIndex (0, 7, 9), true, ((mkRat (152447) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 280, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (179833) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 286, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (88129) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 287, 292, 274, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (527477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [272, 27, 288, 274, 9, 284, 281], ⟨areaIndex (3, 4, 5), true, ((mkRat (50277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [272, 27, 288, 274, 13, 295, 282], ⟨areaIndex (3, 5, 8), true, ((mkRat (66907) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [272, 27, 288, 274, 14, 280, 283], ⟨areaIndex (3, 5, 9), true, ((mkRat (236957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [275, 35, 288, 11, 39, 297], ⟨areaIndex (0, 1, 6), false, ((mkRat (731373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [275, 35, 288, 11, 0, 287], ⟨areaIndex (1, 3, 6), true, ((mkRat (159789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 299, 18, 292, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (157323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 300, 19, 292, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (509473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 294, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (139321) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 286, 34, 29, 289, 290], ⟨areaIndex (2, 5, 9), true, ((mkRat (169857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 285, 303], ⟨areaIndex (0, 1, 2), true, ((mkRat (415479) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 23, 302], ⟨areaIndex (1, 2, 3), true, ((mkRat (345789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 284, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (173801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [298, 11, 35, 9, 304], ⟨areaIndex (3, 4, 6), true, ((mkRat (49717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [299, 11, 35, 13, 304], ⟨areaIndex (3, 6, 8), true, ((mkRat (175537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [300, 11, 35, 14, 304], ⟨areaIndex (3, 6, 9), true, ((mkRat (84969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 26, 9, 305], ⟨areaIndex (1, 3, 4), true, ((mkRat (1243) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 306, 292, 293], ⟨areaIndex (0, 2, 5), true, ((mkRat (165219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 294, 37, 14, 305], ⟨areaIndex (3, 7, 9), true, ((mkRat (20837) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [308, 19, 29, 85, 22, 14, 84], ⟨areaIndex (1, 3, 5), true, ((mkRat (18193) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [292, 23, 35, 307, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (20927) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [313, 314, 9, 22, 1, 29, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (129557) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [296, 314, 15, 29, 12, 318, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (290527) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 294, 298, 19, 296, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (29777) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 317], ⟨areaIndex (0, 3, 5), true, ((mkRat (58127) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [86, 321, 19], ⟨areaIndex (3, 5, 9), false, ((mkRat (91159) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [17, 19, 320], ⟨areaIndex (0, 7, 9), true, ((mkRat (76277) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [36, 309, 28], ⟨areaIndex (1, 3, 8), true, ((mkRat (359801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 315, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (44087) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [39, 316, 321, 303, 39], ⟨areaIndex (0, 1, 5), false, ((mkRat (105487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [39, 316, 321, 303, 71, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (113103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [301, 27, 317, 303, 9, 313, 310], ⟨areaIndex (3, 4, 5), true, ((mkRat (251539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [301, 27, 317, 303, 13, 324, 311], ⟨areaIndex (3, 5, 8), true, ((mkRat (10713) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [301, 27, 317, 303, 14, 309, 312], ⟨areaIndex (3, 5, 9), true, ((mkRat (237129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [304, 35, 317, 11, 39, 326], ⟨areaIndex (0, 1, 6), false, ((mkRat (182799) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [48, 329, 18, 321, 0, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (157329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [86, 330, 19, 321, 86], ⟨areaIndex (0, 3, 5), false, ((mkRat (509301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [50, 37, 323, 71, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (55707) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [54, 37, 315, 34, 29, 318, 319], ⟨areaIndex (2, 5, 9), true, ((mkRat (169889) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 314, 332], ⟨areaIndex (0, 1, 2), true, ((mkRat (103887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [34, 0, 313, 14, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (43469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 9⟩), [330, 11, 35, 14, 333], ⟨areaIndex (3, 6, 9), true, ((mkRat (170027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 9⟩), [29, 19, 335, 321, 322], ⟨areaIndex (0, 2, 5), true, ((mkRat (33051) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [34, 323, 37, 14, 334], ⟨areaIndex (3, 7, 9), true, ((mkRat (33359) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [321, 23, 35, 336, 11, 22, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (104647) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [17, 34, 323, 328, 19, 325, 45], ⟨areaIndex (5, 7, 9), true, ((mkRat (119227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [335, 339, 19], ⟨areaIndex (0, 2, 9), true, ((mkRat (26759) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [35, 11, 341], ⟨areaIndex (0, 3, 5), true, ((mkRat (290647) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 340, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (70559) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [37, 327, 342], ⟨areaIndex (4, 5, 7), true, ((mkRat (32533) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [331, 27, 341, 332, 14, 337, 338], ⟨areaIndex (3, 5, 9), true, ((mkRat (237221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [333, 35, 341, 11, 15, 345, 346], ⟨areaIndex (4, 6, 7), true, ((mkRat (398293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [86, 347, 19, 344, 9, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (163309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [53, 35, 31, 30, 7, 9, 349], ⟨areaIndex (0, 4, 6), true, ((mkRat (190567) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 345 (3, 4, 7) false, [((mkRat (-270559) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 340 (3, 7, 9) true, [((mkRat (-33359) 200000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 343 (0, 2, 9) true, [((mkRat (-26759) 62500), []), (1, [1, 13])]⟩,
    ⟨.endpoint 344 (0, 3, 5) true, [((mkRat (-290647) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 18 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 350 (0, 4, 6) false, [((mkRat (-190567) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 346 (4, 5, 7) true, [((mkRat (-32533) 100000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 348 (4, 6, 7) true, [((mkRat (-398293) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 11 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 9, true, ((mkRat (481969) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (788643) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (485339) 1000000))⟩,
    ⟨3, 5, true, ((mkRat (155857) 500000))⟩,
    ⟨4, 4, true, ((mkRat (113349) 500000))⟩,
    ⟨5, 6, true, ((mkRat (393171) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (311971) 500000))⟩,
    ⟨7, 7, false, ((mkRat (521869) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (297643) 500000))⟩,
    ⟨3, 5, true, ((mkRat (311729) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (32391) 250000))⟩,
    ⟨5, 6, true, ((mkRat (393183) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (595271) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (595271) 1000000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmpppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (481661) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2823) 12500), (mkRat (298643) 500000)), ((mkRat (30973) 100000), (mkRat (624157) 1000000)), ((mkRat (385987) 1000000), (mkRat (907) 1000)), ((mkRat (2014) 15625), (mkRat (261513) 500000)), ((mkRat (738809) 1000000), 1), ((mkRat (240911) 500000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788811) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmpppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmpppStage0SignData1 : List SignStep := (bittt_node_rmpppmmpppStage0.signs.drop 0).take 8
def bittt_node_rmpppmmpppStage0Facts1 : List SFact := bittt_node_rmpppmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage0Facts0
theorem bittt_node_rmpppmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts0 bittt_node_rmpppmmpppStage0SignData1 = some bittt_node_rmpppmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmpppStage0SignData2 : List SignStep := (bittt_node_rmpppmmpppStage0.signs.drop 8).take 8
def bittt_node_rmpppmmpppStage0Facts2 : List SFact := bittt_node_rmpppmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage0Facts1
theorem bittt_node_rmpppmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts1 bittt_node_rmpppmmpppStage0SignData2 = some bittt_node_rmpppmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmpppStage0SignData3 : List SignStep := (bittt_node_rmpppmmpppStage0.signs.drop 16).take 8
def bittt_node_rmpppmmpppStage0Facts3 : List SFact := bittt_node_rmpppmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage0Facts2
theorem bittt_node_rmpppmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts2 bittt_node_rmpppmmpppStage0SignData3 = some bittt_node_rmpppmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmpppStage0SignData4 : List SignStep := (bittt_node_rmpppmmpppStage0.signs.drop 24).take 8
def bittt_node_rmpppmmpppStage0Facts4 : List SFact := bittt_node_rmpppmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage0Facts3
theorem bittt_node_rmpppmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts3 bittt_node_rmpppmmpppStage0SignData4 = some bittt_node_rmpppmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmpppStage0SignData5 : List SignStep := (bittt_node_rmpppmmpppStage0.signs.drop 32).take 8
def bittt_node_rmpppmmpppStage0Facts5 : List SFact := bittt_node_rmpppmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage0Facts4
theorem bittt_node_rmpppmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts4 bittt_node_rmpppmmpppStage0SignData5 = some bittt_node_rmpppmmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts0 bittt_node_rmpppmmpppStage0.signs = some bittt_node_rmpppmmpppStage0Facts5 := by
  let chunks := bittt_node_rmpppmmpppStage0SignData1 ++ (bittt_node_rmpppmmpppStage0SignData2 ++ (bittt_node_rmpppmmpppStage0SignData3 ++ (bittt_node_rmpppmmpppStage0SignData4 ++ (bittt_node_rmpppmmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts0 steps = some bittt_node_rmpppmmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmpppStage0Signs4_checked (bittt_node_rmpppmmpppStage0Signs5_checked)))))

theorem bittt_node_rmpppmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmpppStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Seeds_checked : bittt_node_rmpppmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpppStage0Seeds0_checked, bittt_node_rmpppmmpppStage0Seeds1_checked, bittt_node_rmpppmmpppStage0Seeds2_checked, bittt_node_rmpppmmpppStage0Seeds3_checked, bittt_node_rmpppmmpppStage0Seeds4_checked, bittt_node_rmpppmmpppStage0Seeds5_checked, bittt_node_rmpppmmpppStage0Seeds6_checked]

def bittt_node_rmpppmmpppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (979581) 6250000))⟩,
    ⟨17, true, ((mkRat (256366723) 500000000))⟩,
    ⟨18, true, ((mkRat (74416579) 250000000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (481661) 1000000))⟩,
    ⟨25, true, ((mkRat (14918486153) 100000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨29, false, ((mkRat (882153) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (15078847) 25000000))⟩,
    ⟨37, false, ((mkRat (813450763) 1000000000))⟩,
    ⟨38, false, ((mkRat (480055499) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (477595277) 500000000))⟩,
    ⟨123, false, ((mkRat (161484452839) 226750000000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨235, false, ((mkRat (386810739823261) 907000000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨12, true, ((mkRat (398917) 1000000))⟩,
    ⟨49, false, ((mkRat (583191) 1000000))⟩,
    ⟨45, true, ((mkRat (30447) 250000))⟩,
    ⟨135, true, ((mkRat (10827) 100000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (23871) 200000))⟩,
    ⟨139, true, ((mkRat (68457) 500000))⟩,
    ⟨136, true, ((mkRat (123701) 1000000))⟩,
    ⟨359, true, ((mkRat (56669) 500000))⟩,
    ⟨346, true, ((mkRat (73811) 500000))⟩,
    ⟨369, true, ((mkRat (124483) 1000000))⟩,
    ⟨134, true, ((mkRat (148473) 1000000))⟩,
    ⟨139, true, ((mkRat (18169) 125000))⟩,
    ⟨379, true, ((mkRat (155161) 1000000))⟩,
    ⟨135, true, ((mkRat (173537) 1000000))⟩,
    ⟨56, true, ((mkRat (100671) 1000000))⟩,
    ⟨49, true, ((mkRat (203503) 1000000))⟩,
    ⟨245, true, ((mkRat (31509) 250000))⟩,
    ⟨257, true, ((mkRat (272771) 1000000))⟩,
    ⟨259, true, ((mkRat (319) 2000))⟩,
    ⟨16, false, ((mkRat (783299) 1000000))⟩,
    ⟨35, true, ((mkRat (286671) 1000000))⟩,
    ⟨347, true, ((mkRat (341161) 1000000))⟩,
    ⟨345, true, ((mkRat (45941) 200000))⟩,
    ⟨359, true, ((mkRat (194783) 1000000))⟩,
    ⟨35, false, ((mkRat (599047) 1000000))⟩,
    ⟨25, true, ((mkRat (150707) 1000000))⟩,
    ⟨358, true, ((mkRat (48297) 200000))⟩,
    ⟨136, true, ((mkRat (67341) 500000))⟩,
    ⟨29, false, ((mkRat (219383) 250000))⟩,
    ⟨19, true, ((mkRat (28203) 125000))⟩,
    ⟨39, false, ((mkRat (83943) 100000))⟩,
    ⟨259, true, ((mkRat (6599) 40000))⟩,
    ⟨12, true, ((mkRat (400439) 1000000))⟩,
    ⟨359, false, ((mkRat (459759) 1000000))⟩,
    ⟨35, false, ((mkRat (551647) 1000000))⟩,
    ⟨123, true, ((mkRat (160341) 500000))⟩,
    ⟨139, true, ((mkRat (42261) 250000))⟩,
    ⟨136, true, ((mkRat (73127) 500000))⟩,
    ⟨346, true, ((mkRat (180009) 1000000))⟩,
    ⟨368, true, ((mkRat (157709) 1000000))⟩,
    ⟨369, true, ((mkRat (37459) 250000))⟩,
    ⟨25, true, ((mkRat (79651) 500000))⟩,
    ⟨135, true, ((mkRat (179269) 1000000))⟩,
    ⟨56, true, ((mkRat (6367) 62500))⟩,
    ⟨245, true, ((mkRat (63769) 500000))⟩,
    ⟨257, true, ((mkRat (28603) 100000))⟩,
    ⟨579, true, ((mkRat (3293) 31250))⟩,
    ⟨456, true, ((mkRat (101713) 1000000))⟩,
    ⟨12, true, ((mkRat (204517) 500000))⟩,
    ⟨16, false, ((mkRat (380373) 500000))⟩,
    ⟨46, false, ((mkRat (359171) 500000))⟩,
    ⟨35, true, ((mkRat (4498) 15625))⟩,
    ⟨359, false, ((mkRat (229279) 500000))⟩,
    ⟨79, true, ((mkRat (18211) 62500))⟩,
    ⟨138, true, ((mkRat (88761) 250000))⟩,
    ⟨15, false, ((mkRat (532859) 1000000))⟩,
    ⟨345, true, ((mkRat (23927) 100000))⟩,
    ⟨358, true, ((mkRat (124847) 500000))⟩,
    ⟨359, true, ((mkRat (218931) 1000000))⟩,
    ⟨16, false, ((mkRat (752661) 1000000))⟩,
    ⟨136, true, ((mkRat (7361) 50000))⟩,
    ⟨368, true, ((mkRat (159093) 1000000))⟩,
    ⟨35, false, ((mkRat (527499) 1000000))⟩,
    ⟨45, true, ((mkRat (40659) 250000))⟩,
    ⟨358, true, ((mkRat (251837) 1000000))⟩,
    ⟨49, false, ((mkRat (114163) 200000))⟩,
    ⟨259, true, ((mkRat (16781) 100000))⟩,
    ⟨123, true, ((mkRat (16661) 50000))⟩,
    ⟨346, true, ((mkRat (11871) 62500))⟩,
    ⟨368, true, ((mkRat (83377) 500000))⟩,
    ⟨369, true, ((mkRat (160953) 1000000))⟩,
    ⟨134, true, ((mkRat (37923) 250000))⟩,
    ⟨25, true, ((mkRat (161931) 1000000))⟩,
    ⟨379, true, ((mkRat (80271) 500000))⟩,
    ⟨135, true, ((mkRat (90299) 500000))⟩,
    ⟨56, true, ((mkRat (103151) 1000000))⟩,
    ⟨245, true, ((mkRat (128449) 1000000))⟩,
    ⟨257, true, ((mkRat (287191) 1000000))⟩,
    ⟨579, true, ((mkRat (22211) 200000))⟩,
    ⟨456, true, ((mkRat (20447) 200000))⟩,
    ⟨46, false, ((mkRat (141683) 200000))⟩,
    ⟨35, true, ((mkRat (289151) 1000000))⟩,
    ⟨359, false, ((mkRat (457279) 1000000))⟩,
    ⟨79, true, ((mkRat (59411) 200000))⟩,
    ⟨347, true, ((mkRat (173271) 500000))⟩,
    ⟨15, false, ((mkRat (530251) 1000000))⟩,
    ⟨345, true, ((mkRat (15279) 62500))⟩,
    ⟨358, true, ((mkRat (128853) 500000))⟩,
    ⟨359, true, ((mkRat (113963) 500000))⟩,
    ⟨16, false, ((mkRat (370439) 500000))⟩,
    ⟨136, true, ((mkRat (77097) 500000))⟩,
    ⟨368, true, ((mkRat (167789) 1000000))⟩,
    ⟨15, true, ((mkRat (156869) 1000000))⟩,
    ⟨35, false, ((mkRat (64813) 125000))⟩,
    ⟨45, true, ((mkRat (81473) 500000))⟩,
    ⟨358, true, ((mkRat (129961) 500000))⟩,
    ⟨49, false, ((mkRat (35321) 62500))⟩,
    ⟨259, true, ((mkRat (33727) 200000))⟩,
    ⟨12, true, ((mkRat (2059) 5000))⟩,
    ⟨123, true, ((mkRat (170097) 500000))⟩,
    ⟨139, true, ((mkRat (171297) 1000000))⟩,
    ⟨346, true, ((mkRat (194163) 1000000))⟩,
    ⟨368, true, ((mkRat (171097) 1000000))⟩,
    ⟨369, true, ((mkRat (82679) 500000))⟩,
    ⟨134, true, ((mkRat (2394) 15625))⟩,
    ⟨25, true, ((mkRat (1307) 8000))⟩,
    ⟨379, true, ((mkRat (16309) 100000))⟩,
    ⟨135, true, ((mkRat (181337) 1000000))⟩,
    ⟨56, true, ((mkRat (103679) 1000000))⟩,
    ⟨245, true, ((mkRat (128917) 1000000))⟩,
    ⟨257, true, ((mkRat (288707) 1000000))⟩,
    ⟨579, true, ((mkRat (57243) 500000))⟩,
    ⟨456, true, ((mkRat (102473) 1000000))⟩,
    ⟨46, false, ((mkRat (176047) 250000))⟩,
    ⟨35, true, ((mkRat (289679) 1000000))⟩,
    ⟨359, false, ((mkRat (456751) 1000000))⟩,
    ⟨79, true, ((mkRat (150243) 500000))⟩,
    ⟨138, true, ((mkRat (357297) 1000000))⟩,
    ⟨347, true, ((mkRat (34909) 100000))⟩,
    ⟨15, false, ((mkRat (66123) 125000))⟩,
    ⟨345, true, ((mkRat (247851) 1000000))⟩,
    ⟨358, true, ((mkRat (32849) 125000))⟩,
    ⟨359, true, ((mkRat (232547) 1000000))⟩,
    ⟨16, false, ((mkRat (184039) 250000))⟩,
    ⟨136, true, ((mkRat (78501) 500000))⟩,
    ⟨368, true, ((mkRat (42903) 250000))⟩,
    ⟨15, true, ((mkRat (157033) 1000000))⟩,
    ⟨35, false, ((mkRat (513883) 1000000))⟩,
    ⟨45, true, ((mkRat (81537) 500000))⟩,
    ⟨358, true, ((mkRat (3293) 12500))⟩,
    ⟨49, false, ((mkRat (112341) 200000))⟩,
    ⟨259, true, ((mkRat (84589) 500000))⟩,
    ⟨12, true, ((mkRat (12919) 31250))⟩,
    ⟨123, true, ((mkRat (171501) 500000))⟩,
    ⟨139, true, ((mkRat (43091) 250000))⟩,
    ⟨346, true, ((mkRat (98261) 500000))⟩,
    ⟨368, true, ((mkRat (21659) 125000))⟩,
    ⟨369, true, ((mkRat (167681) 1000000))⟩,
    ⟨134, true, ((mkRat (19269) 125000))⟩,
    ⟨25, true, ((mkRat (164103) 1000000))⟩,
    ⟨379, true, ((mkRat (82327) 500000))⟩,
    ⟨135, true, ((mkRat (90817) 500000))⟩,
    ⟨56, true, ((mkRat (51979) 500000))⟩,
    ⟨245, true, ((mkRat (129183) 1000000))⟩,
    ⟨257, true, ((mkRat (144729) 500000))⟩,
    ⟨579, true, ((mkRat (58299) 500000))⟩,
    ⟨456, true, ((mkRat (102613) 1000000))⟩,
    ⟨46, false, ((mkRat (701829) 1000000))⟩,
    ⟨35, true, ((mkRat (144979) 500000))⟩,
    ⟨359, false, ((mkRat (57059) 125000))⟩,
    ⟨79, true, ((mkRat (151299) 500000))⟩,
    ⟨138, true, ((mkRat (89591) 250000))⟩,
    ⟨347, true, ((mkRat (175327) 500000))⟩,
    ⟨15, false, ((mkRat (66051) 125000))⟩,
    ⟨345, true, ((mkRat (249589) 1000000))⟩,
    ⟨358, true, ((mkRat (132597) 500000))⟩,
    ⟨359, true, ((mkRat (234833) 1000000))⟩,
    ⟨16, false, ((mkRat (733679) 1000000))⟩,
    ⟨136, true, ((mkRat (158467) 1000000))⟩,
    ⟨368, true, ((mkRat (17359) 100000))⟩,
    ⟨15, true, ((mkRat (491) 3125))⟩,
    ⟨35, false, ((mkRat (511597) 1000000))⟩,
    ⟨45, true, ((mkRat (81571) 500000))⟩,
    ⟨358, true, ((mkRat (265291) 1000000))⟩,
    ⟨49, false, ((mkRat (559593) 1000000))⟩,
    ⟨259, true, ((mkRat (169473) 1000000))⟩,
    ⟨12, true, ((mkRat (414223) 1000000))⟩,
    ⟨123, true, ((mkRat (344467) 1000000))⟩,
    ⟨139, true, ((mkRat (173019) 1000000))⟩,
    ⟨346, true, ((mkRat (49429) 250000))⟩,
    ⟨368, true, ((mkRat (174383) 1000000))⟩,
    ⟨369, true, ((mkRat (84423) 500000))⟩,
    ⟨134, true, ((mkRat (77367) 500000))⟩,
    ⟨25, true, ((mkRat (82247) 500000))⟩,
    ⟨379, true, ((mkRat (82813) 500000))⟩,
    ⟨135, true, ((mkRat (181789) 1000000))⟩,
    ⟨56, true, ((mkRat (104101) 1000000))⟩,
    ⟨245, true, ((mkRat (129339) 1000000))⟩,
    ⟨257, true, ((mkRat (289899) 1000000))⟩,
    ⟨579, true, ((mkRat (117803) 1000000))⟩,
    ⟨35, true, ((mkRat (290101) 1000000))⟩,
    ⟨359, false, ((mkRat (456329) 1000000))⟩,
    ⟨79, true, ((mkRat (303803) 1000000))⟩,
    ⟨138, true, ((mkRat (359019) 1000000))⟩,
    ⟨347, true, ((mkRat (175813) 500000))⟩,
    ⟨15, false, ((mkRat (52811) 100000))⟩,
    ⟨345, true, ((mkRat (50111) 200000))⟩,
    ⟨358, true, ((mkRat (133223) 500000))⟩,
    ⟨359, true, ((mkRat (47201) 200000))⟩,
    ⟨16, false, ((mkRat (146487) 200000))⟩,
    ⟨136, true, ((mkRat (39801) 250000))⟩,
    ⟨15, true, ((mkRat (39291) 250000))⟩,
    ⟨35, false, ((mkRat (20417) 40000))⟩,
    ⟨49, false, ((mkRat (139597) 250000))⟩,
    ⟨259, true, ((mkRat (84823) 500000))⟩,
    ⟨12, true, ((mkRat (207329) 500000))⟩,
    ⟨123, true, ((mkRat (86301) 250000))⟩,
    ⟨139, true, ((mkRat (173427) 1000000))⟩,
    ⟨346, true, ((mkRat (99173) 500000))⟩,
    ⟨368, true, ((mkRat (87497) 500000))⟩,
    ⟨369, true, ((mkRat (169447) 1000000))⟩,
    ⟨134, true, ((mkRat (38767) 250000))⟩,
    ⟨25, true, ((mkRat (41177) 250000))⟩,
    ⟨379, true, ((mkRat (20773) 125000))⟩,
    ⟨135, true, ((mkRat (45467) 250000))⟩,
    ⟨56, true, ((mkRat (6511) 62500))⟩,
    ⟨245, true, ((mkRat (129427) 1000000))⟩,
    ⟨257, true, ((mkRat (290161) 1000000))⟩,
    ⟨579, true, ((mkRat (59247) 500000))⟩,
    ⟨35, true, ((mkRat (4534) 15625))⟩,
    ⟨359, false, ((mkRat (228127) 500000))⟩,
    ⟨79, true, ((mkRat (152247) 500000))⟩,
    ⟨138, true, ((mkRat (359427) 1000000))⟩,
    ⟨347, true, ((mkRat (44023) 125000))⟩,
    ⟨15, false, ((mkRat (131989) 250000))⟩,
    ⟨345, true, ((mkRat (62769) 250000))⟩,
    ⟨358, true, ((mkRat (133563) 500000))⟩,
    ⟨359, true, ((mkRat (236617) 1000000))⟩,
    ⟨16, false, ((mkRat (45737) 62500))⟩,
    ⟨136, true, ((mkRat (4987) 31250))⟩,
    ⟨15, true, ((mkRat (157187) 1000000))⟩,
    ⟨35, false, ((mkRat (509813) 1000000))⟩,
    ⟨49, false, ((mkRat (557697) 1000000))⟩,
    ⟨259, true, ((mkRat (33949) 200000))⟩,
    ⟨12, true, ((mkRat (82979) 200000))⟩,
    ⟨123, true, ((mkRat (21599) 62500))⟩,
    ⟨139, true, ((mkRat (173661) 1000000))⟩,
    ⟨346, true, ((mkRat (198679) 1000000))⟩,
    ⟨368, true, ((mkRat (5479) 31250))⟩,
    ⟨369, true, ((mkRat (84881) 500000))⟩,
    ⟨134, true, ((mkRat (7763) 50000))⟩,
    ⟨25, true, ((mkRat (82413) 500000))⟩,
    ⟨379, true, ((mkRat (83253) 500000))⟩,
    ⟨135, true, ((mkRat (45477) 250000))⟩,
    ⟨56, true, ((mkRat (104217) 1000000))⟩,
    ⟨245, true, ((mkRat (129477) 1000000))⟩,
    ⟨257, true, ((mkRat (29031) 100000))⟩,
    ⟨579, true, ((mkRat (118881) 1000000))⟩,
    ⟨35, true, ((mkRat (290217) 1000000))⟩,
    ⟨359, false, ((mkRat (456213) 1000000))⟩,
    ⟨79, true, ((mkRat (304881) 1000000))⟩,
    ⟨138, true, ((mkRat (359661) 1000000))⟩,
    ⟨347, true, ((mkRat (176253) 500000))⟩,
    ⟨15, false, ((mkRat (4223) 8000))⟩,
    ⟨345, true, ((mkRat (251359) 1000000))⟩,
    ⟨358, true, ((mkRat (53499) 200000))⟩,
    ⟨359, true, ((mkRat (11847) 50000))⟩,
    ⟨16, false, ((mkRat (11429) 15625))⟩,
    ⟨136, true, ((mkRat (79891) 500000))⟩,
    ⟨15, true, ((mkRat (393) 2500))⟩,
    ⟨35, false, ((mkRat (50949) 100000))⟩,
    ⟨49, false, ((mkRat (55731) 100000))⟩,
    ⟨259, true, ((mkRat (169801) 1000000))⟩,
    ⟨12, true, ((mkRat (207513) 500000))⟩,
    ⟨123, true, ((mkRat (172891) 500000))⟩,
    ⟨139, true, ((mkRat (34759) 200000))⟩,
    ⟨346, true, ((mkRat (198857) 1000000))⟩,
    ⟨368, true, ((mkRat (87753) 500000))⟩,
    ⟨369, true, ((mkRat (169929) 1000000))⟩,
    ⟨134, true, ((mkRat (19421) 125000))⟩,
    ⟨25, true, ((mkRat (41223) 250000))⟩,
    ⟨379, true, ((mkRat (83343) 500000))⟩,
    ⟨135, true, ((mkRat (181929) 1000000))⟩,
    ⟨56, true, ((mkRat (1303) 12500))⟩,
    ⟨245, true, ((mkRat (25901) 200000))⟩,
    ⟨257, true, ((mkRat (145197) 500000))⟩,
    ⟨579, true, ((mkRat (14887) 125000))⟩,
    ⟨35, true, ((mkRat (907) 3125))⟩,
    ⟨359, false, ((mkRat (45619) 100000))⟩,
    ⟨79, true, ((mkRat (38137) 125000))⟩,
    ⟨138, true, ((mkRat (71959) 200000))⟩,
    ⟨347, true, ((mkRat (176343) 500000))⟩,
    ⟨15, false, ((mkRat (527831) 1000000))⟩,
    ⟨459, true, ((mkRat (113103) 1000000))⟩,
    ⟨345, true, ((mkRat (251513) 1000000))⟩,
    ⟨358, true, ((mkRat (66923) 250000))⟩,
    ⟨359, true, ((mkRat (29639) 125000))⟩,
    ⟨16, false, ((mkRat (731277) 1000000))⟩,
    ⟨15, true, ((mkRat (157207) 1000000))⟩,
    ⟨35, false, ((mkRat (254659) 500000))⟩,
    ⟨49, false, ((mkRat (111419) 200000))⟩,
    ⟨259, true, ((mkRat (169833) 1000000))⟩,
    ⟨12, true, ((mkRat (415099) 1000000))⟩,
    ⟨139, true, ((mkRat (173871) 1000000))⟩,
    ⟨369, true, ((mkRat (85009) 500000))⟩,
    ⟨25, true, ((mkRat (164929) 1000000))⟩,
    ⟨379, true, ((mkRat (83393) 500000))⟩,
    ⟨56, true, ((mkRat (26063) 250000))⟩,
    ⟨579, true, ((mkRat (23843) 200000))⟩,
    ⟨29, true, ((mkRat (213881) 500000))⟩,
    ⟨35, true, ((mkRat (72563) 250000))⟩,
    ⟨347, true, ((mkRat (176393) 500000))⟩,
    ⟨457, true, ((mkRat (162659) 500000))⟩,
    ⟨359, true, ((mkRat (59301) 250000))⟩,
    ⟨467, true, ((mkRat (19913) 50000))⟩,
    ⟨45, true, ((mkRat (163213) 1000000))⟩,
    ⟨46, true, ((mkRat (189909) 500000))⟩]
theorem bittt_node_rmpppmmpppStage0Records_eq : bittt_node_rmpppmmpppStage0Records = bittt_node_rmpppmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmpppStage0Area0_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area1_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area2_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area3_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area4_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area5_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area6_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area7_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area8_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area9_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area10_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area11_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area12_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area13_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area14_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area15_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area16_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area17_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area18_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area19_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area20_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area21_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area22_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area23_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area24_checked :
    bittt_node_rmpppmmpppStage0.area.checkSlice .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records (288,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Area_checked :
    bittt_node_rmpppmmpppStage0.area.check .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 10)] bittt_node_rmpppmmpppStage0Records_eq (by decide +kernel) bittt_node_rmpppmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpppStage0Area0_checked, bittt_node_rmpppmmpppStage0Area1_checked, bittt_node_rmpppmmpppStage0Area2_checked, bittt_node_rmpppmmpppStage0Area3_checked, bittt_node_rmpppmmpppStage0Area4_checked, bittt_node_rmpppmmpppStage0Area5_checked, bittt_node_rmpppmmpppStage0Area6_checked, bittt_node_rmpppmmpppStage0Area7_checked, bittt_node_rmpppmmpppStage0Area8_checked, bittt_node_rmpppmmpppStage0Area9_checked, bittt_node_rmpppmmpppStage0Area10_checked, bittt_node_rmpppmmpppStage0Area11_checked, bittt_node_rmpppmmpppStage0Area12_checked, bittt_node_rmpppmmpppStage0Area13_checked, bittt_node_rmpppmmpppStage0Area14_checked, bittt_node_rmpppmmpppStage0Area15_checked, bittt_node_rmpppmmpppStage0Area16_checked, bittt_node_rmpppmmpppStage0Area17_checked, bittt_node_rmpppmmpppStage0Area18_checked, bittt_node_rmpppmmpppStage0Area19_checked, bittt_node_rmpppmmpppStage0Area20_checked, bittt_node_rmpppmmpppStage0Area21_checked, bittt_node_rmpppmmpppStage0Area22_checked, bittt_node_rmpppmmpppStage0Area23_checked, bittt_node_rmpppmmpppStage0Area24_checked]

theorem bittt_node_rmpppmmpppStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmpppStage0.coordinate.factors (8,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Factors_checked : bittt_node_rmpppmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpppStage0Factors0_checked, bittt_node_rmpppmmpppStage0Factors1_checked]

def bittt_node_rmpppmmpppStage0CutData1 : List Cut := (bittt_node_rmpppmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmpppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (242453) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2823) 12500), (mkRat (59727) 100000)), ((mkRat (62251) 200000), (mkRat (624157) 1000000)), ((mkRat (385987) 1000000), (mkRat (907) 1000)), ((mkRat (2014) 15625), (mkRat (261513) 500000)), ((mkRat (738809) 1000000), 1), ((mkRat (481959) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (394327) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0CutData1 = some bittt_node_rmpppmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmpppStage0CutData2 : List Cut := (bittt_node_rmpppmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmpppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (242453) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (226501) 1000000), (mkRat (59727) 100000)), ((mkRat (62251) 200000), (mkRat (623981) 1000000)), ((mkRat (78361) 200000), (mkRat (907) 1000)), ((mkRat (2014) 15625), (mkRat (522083) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481959) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (394327) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage0CutBox1 bittt_node_rmpppmmpppStage0CutData2 = some bittt_node_rmpppmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmpppStage0CutData3 : List Cut := (bittt_node_rmpppmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmpppStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (242453) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (226527) 1000000), (mkRat (119149) 200000)), ((mkRat (77829) 250000), (mkRat (623981) 1000000)), ((mkRat (78371) 200000), (mkRat (907) 1000)), ((mkRat (129437) 1000000), (mkRat (522083) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481959) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (394327) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage0CutBox2 bittt_node_rmpppmmpppStage0CutData3 = some bittt_node_rmpppmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmpppStage0CutData4 : List Cut := (bittt_node_rmpppmmpppStage0.coordinate.updates.drop 15).take 1
def bittt_node_rmpppmmpppStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (242453) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (226527) 1000000), (mkRat (148921) 250000)), ((mkRat (77829) 250000), (mkRat (623981) 1000000)), ((mkRat (78371) 200000), (mkRat (907) 1000)), ((mkRat (129437) 1000000), (mkRat (522083) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481959) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (394327) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage0CutBox3 bittt_node_rmpppmmpppStage0CutData4 = some bittt_node_rmpppmmpppStage0CutBox4 := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0.coordinate.updates = some bittt_node_rmpppmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmpppStage0CutData1 ++ (bittt_node_rmpppmmpppStage0CutData2 ++ (bittt_node_rmpppmmpppStage0CutData3 ++ (bittt_node_rmpppmmpppStage0CutData4)))
  have hUpdates : chunks = bittt_node_rmpppmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmpppStage0CutBox4 = bittt_node_rmpppmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage0Input updates = some bittt_node_rmpppmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmpppStage0Cut3_checked (bittt_node_rmpppmmpppStage0Cut4_checked)))))

theorem bittt_node_rmpppmmpppStage0Coordinate_checked :
    bittt_node_rmpppmmpppStage0.coordinate.check .bittt bittt_node_rmpppmmpppStage0Input bittt_node_rmpppmmpppStage0Facts5 bittt_node_rmpppmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmpppStage0Factors_checked bittt_node_rmpppmmpppStage0Cuts_checked

theorem bittt_node_rmpppmmpppStage0_checked : bittt_node_rmpppmmpppStage0.check .bittt bittt_node_rmpppmmpppStage0Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmpppStage0Signs_checked bittt_node_rmpppmmpppStage0Area_checked (bittt_node_rmpppmmpppStage0Records_eq ▸ bittt_node_rmpppmmpppStage0Coordinate_checked)

def bittt_node_rmpppmmpppStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (242453) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (226527) 1000000), (mkRat (148921) 250000)), ((mkRat (77829) 250000), (mkRat (623981) 1000000)), ((mkRat (78371) 200000), (mkRat (907) 1000)), ((mkRat (129437) 1000000), (mkRat (522083) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481959) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (394327) 500000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmpppStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmpppStage1SignData1 : List SignStep := (bittt_node_rmpppmmpppStage1.signs.drop 0).take 8
def bittt_node_rmpppmmpppStage1Facts1 : List SFact := bittt_node_rmpppmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage1Facts0
theorem bittt_node_rmpppmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts0 bittt_node_rmpppmmpppStage1SignData1 = some bittt_node_rmpppmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmpppStage1SignData2 : List SignStep := (bittt_node_rmpppmmpppStage1.signs.drop 8).take 8
def bittt_node_rmpppmmpppStage1Facts2 : List SFact := bittt_node_rmpppmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage1Facts1
theorem bittt_node_rmpppmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts1 bittt_node_rmpppmmpppStage1SignData2 = some bittt_node_rmpppmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmpppStage1SignData3 : List SignStep := (bittt_node_rmpppmmpppStage1.signs.drop 16).take 8
def bittt_node_rmpppmmpppStage1Facts3 : List SFact := bittt_node_rmpppmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage1Facts2
theorem bittt_node_rmpppmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts2 bittt_node_rmpppmmpppStage1SignData3 = some bittt_node_rmpppmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmpppStage1SignData4 : List SignStep := (bittt_node_rmpppmmpppStage1.signs.drop 24).take 8
def bittt_node_rmpppmmpppStage1Facts4 : List SFact := bittt_node_rmpppmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage1Facts3
theorem bittt_node_rmpppmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts3 bittt_node_rmpppmmpppStage1SignData4 = some bittt_node_rmpppmmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmpppStage1SignData5 : List SignStep := (bittt_node_rmpppmmpppStage1.signs.drop 32).take 8
def bittt_node_rmpppmmpppStage1Facts5 : List SFact := bittt_node_rmpppmmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpppStage1Facts4
theorem bittt_node_rmpppmmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts4 bittt_node_rmpppmmpppStage1SignData5 = some bittt_node_rmpppmmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts0 bittt_node_rmpppmmpppStage1.signs = some bittt_node_rmpppmmpppStage1Facts5 := by
  let chunks := bittt_node_rmpppmmpppStage1SignData1 ++ (bittt_node_rmpppmmpppStage1SignData2 ++ (bittt_node_rmpppmmpppStage1SignData3 ++ (bittt_node_rmpppmmpppStage1SignData4 ++ (bittt_node_rmpppmmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts0 steps = some bittt_node_rmpppmmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmpppStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmpppStage1Signs4_checked (bittt_node_rmpppmmpppStage1Signs5_checked)))))

theorem bittt_node_rmpppmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmpppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmpppStage1.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Seeds_checked : bittt_node_rmpppmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpppStage1Seeds0_checked, bittt_node_rmpppmmpppStage1Seeds1_checked, bittt_node_rmpppmmpppStage1Seeds2_checked, bittt_node_rmpppmmpppStage1Seeds3_checked, bittt_node_rmpppmmpppStage1Seeds4_checked, bittt_node_rmpppmmpppStage1Seeds5_checked, bittt_node_rmpppmmpppStage1Seeds6_checked]

def bittt_node_rmpppmmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (78604869) 500000000))⟩,
    ⟨17, true, ((mkRat (128185617) 250000000))⟩,
    ⟨18, true, ((mkRat (74416579) 250000000))⟩,
    ⟨19, true, ((mkRat (54371777) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (242453) 500000))⟩,
    ⟨25, true, ((mkRat (18869874537) 125000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨29, false, ((mkRat (882153) 1000000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (602913989) 1000000000))⟩,
    ⟨37, false, ((mkRat (406724777) 500000000))⟩,
    ⟨38, false, ((mkRat (480055499) 500000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (955177813) 1000000000))⟩,
    ⟨123, false, ((mkRat (80522376047) 113375000000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨235, false, ((mkRat (192912572930549) 453500000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨12, true, ((mkRat (25073) 62500))⟩,
    ⟨49, false, ((mkRat (291589) 500000))⟩,
    ⟨45, true, ((mkRat (30447) 250000))⟩,
    ⟨135, true, ((mkRat (108403) 1000000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (59733) 500000))⟩,
    ⟨139, true, ((mkRat (68457) 500000))⟩,
    ⟨136, true, ((mkRat (123771) 1000000))⟩,
    ⟨359, true, ((mkRat (11343) 100000))⟩,
    ⟨346, true, ((mkRat (73849) 500000))⟩,
    ⟨369, true, ((mkRat (62273) 500000))⟩,
    ⟨134, true, ((mkRat (37119) 250000))⟩,
    ⟨139, true, ((mkRat (29071) 200000))⟩,
    ⟨379, true, ((mkRat (31033) 200000))⟩,
    ⟨135, true, ((mkRat (173537) 1000000))⟩,
    ⟨56, true, ((mkRat (101241) 1000000))⟩,
    ⟨49, true, ((mkRat (203503) 1000000))⟩,
    ⟨245, true, ((mkRat (1263) 10000))⟩,
    ⟨257, true, ((mkRat (54669) 200000))⟩,
    ⟨259, true, ((mkRat (159851) 1000000))⟩,
    ⟨16, false, ((mkRat (783229) 1000000))⟩,
    ⟨35, true, ((mkRat (287241) 1000000))⟩,
    ⟨347, true, ((mkRat (68233) 200000))⟩,
    ⟨345, true, ((mkRat (229771) 1000000))⟩,
    ⟨359, true, ((mkRat (48713) 250000))⟩,
    ⟨35, false, ((mkRat (598707) 1000000))⟩,
    ⟨25, true, ((mkRat (6077) 40000))⟩,
    ⟨358, true, ((mkRat (241691) 1000000))⟩,
    ⟨136, true, ((mkRat (67379) 500000))⟩,
    ⟨29, false, ((mkRat (87753) 100000))⟩,
    ⟨19, true, ((mkRat (361) 1600))⟩,
    ⟨39, false, ((mkRat (83943) 100000))⟩,
    ⟨259, true, ((mkRat (33049) 200000))⟩,
    ⟨12, true, ((mkRat (201067) 500000))⟩,
    ⟨359, false, ((mkRat (459189) 1000000))⟩,
    ⟨35, false, ((mkRat (275789) 500000))⟩,
    ⟨123, true, ((mkRat (160379) 500000))⟩,
    ⟨139, true, ((mkRat (84523) 500000))⟩,
    ⟨136, true, ((mkRat (4571) 31250))⟩,
    ⟨346, true, ((mkRat (180043) 1000000))⟩,
    ⟨368, true, ((mkRat (39441) 250000))⟩,
    ⟨369, true, ((mkRat (74933) 500000))⟩,
    ⟨25, true, ((mkRat (159873) 1000000))⟩,
    ⟨135, true, ((mkRat (89639) 500000))⟩,
    ⟨56, true, ((mkRat (51223) 500000))⟩,
    ⟨245, true, ((mkRat (127623) 1000000))⟩,
    ⟨257, true, ((mkRat (286251) 1000000))⟩,
    ⟨579, true, ((mkRat (21079) 200000))⟩,
    ⟨456, true, ((mkRat (101799) 1000000))⟩,
    ⟨12, true, ((mkRat (205041) 500000))⟩,
    ⟨16, false, ((mkRat (95091) 125000))⟩,
    ⟨46, false, ((mkRat (179577) 250000))⟩,
    ⟨35, true, ((mkRat (144223) 500000))⟩,
    ⟨359, false, ((mkRat (7156) 15625))⟩,
    ⟨79, true, ((mkRat (58279) 200000))⟩,
    ⟨138, true, ((mkRat (177523) 500000))⟩,
    ⟨15, false, ((mkRat (133069) 250000))⟩,
    ⟨345, true, ((mkRat (239301) 1000000))⟩,
    ⟨358, true, ((mkRat (249887) 1000000))⟩,
    ⟨359, true, ((mkRat (21897) 100000))⟩,
    ⟨16, false, ((mkRat (188133) 250000))⟩,
    ⟨136, true, ((mkRat (3681) 25000))⟩,
    ⟨368, true, ((mkRat (79573) 500000))⟩,
    ⟨35, false, ((mkRat (26373) 50000))⟩,
    ⟨45, true, ((mkRat (6511) 40000))⟩,
    ⟨358, true, ((mkRat (252039) 1000000))⟩,
    ⟨49, false, ((mkRat (570783) 1000000))⟩,
    ⟨259, true, ((mkRat (83951) 500000))⟩,
    ⟨123, true, ((mkRat (8331) 25000))⟩,
    ⟨346, true, ((mkRat (47489) 250000))⟩,
    ⟨368, true, ((mkRat (83401) 500000))⟩,
    ⟨369, true, ((mkRat (160971) 1000000))⟩,
    ⟨134, true, ((mkRat (1517) 10000))⟩,
    ⟨25, true, ((mkRat (81201) 500000))⟩,
    ⟨379, true, ((mkRat (80277) 500000))⟩,
    ⟨135, true, ((mkRat (903) 5000))⟩,
    ⟨56, true, ((mkRat (20729) 200000))⟩,
    ⟨245, true, ((mkRat (64261) 500000))⟩,
    ⟨257, true, ((mkRat (2299) 8000))⟩,
    ⟨579, true, ((mkRat (111069) 1000000))⟩,
    ⟨456, true, ((mkRat (102311) 1000000))⟩,
    ⟨12, true, ((mkRat (412611) 1000000))⟩,
    ⟨46, false, ((mkRat (141679) 200000))⟩,
    ⟨35, true, ((mkRat (57929) 200000))⟩,
    ⟨359, false, ((mkRat (91357) 200000))⟩,
    ⟨79, true, ((mkRat (297069) 1000000))⟩,
    ⟨347, true, ((mkRat (173277) 500000))⟩,
    ⟨15, false, ((mkRat (105951) 200000))⟩,
    ⟨345, true, ((mkRat (244513) 1000000))⟩,
    ⟨358, true, ((mkRat (257881) 1000000))⟩,
    ⟨359, true, ((mkRat (56989) 250000))⟩,
    ⟨16, false, ((mkRat (185193) 250000))⟩,
    ⟨136, true, ((mkRat (77103) 500000))⟩,
    ⟨368, true, ((mkRat (20979) 125000))⟩,
    ⟨35, false, ((mkRat (259237) 500000))⟩,
    ⟨45, true, ((mkRat (81533) 500000))⟩,
    ⟨358, true, ((mkRat (260089) 1000000))⟩,
    ⟨49, false, ((mkRat (565109) 1000000))⟩,
    ⟨259, true, ((mkRat (168713) 1000000))⟩,
    ⟨123, true, ((mkRat (170103) 500000))⟩,
    ⟨139, true, ((mkRat (171303) 1000000))⟩,
    ⟨346, true, ((mkRat (194183) 1000000))⟩,
    ⟨368, true, ((mkRat (171137) 1000000))⟩,
    ⟨369, true, ((mkRat (165373) 1000000))⟩,
    ⟨134, true, ((mkRat (19153) 125000))⟩,
    ⟨25, true, ((mkRat (163783) 1000000))⟩,
    ⟨379, true, ((mkRat (1631) 10000))⟩,
    ⟨135, true, ((mkRat (181339) 1000000))⟩,
    ⟨56, true, ((mkRat (104133) 1000000))⟩,
    ⟨245, true, ((mkRat (128981) 1000000))⟩,
    ⟨257, true, ((mkRat (288869) 1000000))⟩,
    ⟨579, true, ((mkRat (57253) 500000))⟩,
    ⟨456, true, ((mkRat (102543) 1000000))⟩,
    ⟨12, true, ((mkRat (51749) 125000))⟩,
    ⟨46, false, ((mkRat (88021) 125000))⟩,
    ⟨35, true, ((mkRat (290133) 1000000))⟩,
    ⟨359, false, ((mkRat (456297) 1000000))⟩,
    ⟨79, true, ((mkRat (150253) 500000))⟩,
    ⟨138, true, ((mkRat (357303) 1000000))⟩,
    ⟨347, true, ((mkRat (3491) 10000))⟩,
    ⟨15, false, ((mkRat (33033) 62500))⟩,
    ⟨345, true, ((mkRat (247893) 1000000))⟩,
    ⟨358, true, ((mkRat (262949) 1000000))⟩,
    ⟨359, true, ((mkRat (58143) 250000))⟩,
    ⟨16, false, ((mkRat (736059) 1000000))⟩,
    ⟨136, true, ((mkRat (157011) 1000000))⟩,
    ⟨368, true, ((mkRat (3433) 20000))⟩,
    ⟨35, false, ((mkRat (256929) 500000))⟩,
    ⟨45, true, ((mkRat (10199) 62500))⟩,
    ⟨358, true, ((mkRat (263591) 1000000))⟩,
    ⟨49, false, ((mkRat (70209) 125000))⟩,
    ⟨259, true, ((mkRat (169247) 1000000))⟩,
    ⟨123, true, ((mkRat (343011) 1000000))⟩,
    ⟨139, true, ((mkRat (17237) 100000))⟩,
    ⟨346, true, ((mkRat (196539) 1000000))⟩,
    ⟨368, true, ((mkRat (43327) 250000))⟩,
    ⟨369, true, ((mkRat (83847) 500000))⟩,
    ⟨134, true, ((mkRat (154161) 1000000))⟩,
    ⟨25, true, ((mkRat (82239) 500000))⟩,
    ⟨379, true, ((mkRat (164667) 1000000))⟩,
    ⟨135, true, ((mkRat (45409) 250000))⟩,
    ⟨56, true, ((mkRat (52189) 500000))⟩,
    ⟨245, true, ((mkRat (64621) 500000))⟩,
    ⟨257, true, ((mkRat (36201) 125000))⟩,
    ⟨579, true, ((mkRat (116617) 1000000))⟩,
    ⟨456, true, ((mkRat (102679) 1000000))⟩,
    ⟨46, false, ((mkRat (175453) 250000))⟩,
    ⟨35, true, ((mkRat (145189) 500000))⟩,
    ⟨359, false, ((mkRat (114013) 250000))⟩,
    ⟨79, true, ((mkRat (302617) 1000000))⟩,
    ⟨138, true, ((mkRat (35837) 100000))⟩,
    ⟨347, true, ((mkRat (350667) 1000000))⟩,
    ⟨15, false, ((mkRat (263993) 500000))⟩,
    ⟨345, true, ((mkRat (249621) 1000000))⟩,
    ⟨358, true, ((mkRat (265339) 1000000))⟩,
    ⟨359, true, ((mkRat (46971) 200000))⟩,
    ⟨16, false, ((mkRat (73359) 100000))⟩,
    ⟨136, true, ((mkRat (6339) 40000))⟩,
    ⟨368, true, ((mkRat (21703) 125000))⟩,
    ⟨15, true, ((mkRat (629) 4000))⟩,
    ⟨35, false, ((mkRat (20463) 40000))⟩,
    ⟨45, true, ((mkRat (40811) 250000))⟩,
    ⟨358, true, ((mkRat (26543) 100000))⟩,
    ⟨49, false, ((mkRat (559561) 1000000))⟩,
    ⟨259, true, ((mkRat (2649) 15625))⟩,
    ⟨12, true, ((mkRat (51841) 125000))⟩,
    ⟨123, true, ((mkRat (13779) 40000))⟩,
    ⟨139, true, ((mkRat (86513) 500000))⟩,
    ⟨346, true, ((mkRat (19773) 100000))⟩,
    ⟨368, true, ((mkRat (10901) 62500))⟩,
    ⟨369, true, ((mkRat (168857) 1000000))⟩,
    ⟨134, true, ((mkRat (154743) 1000000))⟩,
    ⟨25, true, ((mkRat (82421) 500000))⟩,
    ⟨379, true, ((mkRat (165639) 1000000))⟩,
    ⟨135, true, ((mkRat (181791) 1000000))⟩,
    ⟨56, true, ((mkRat (52253) 500000))⟩,
    ⟨245, true, ((mkRat (64697) 500000))⟩,
    ⟨257, true, ((mkRat (7251) 25000))⟩,
    ⟨579, true, ((mkRat (117819) 1000000))⟩,
    ⟨35, true, ((mkRat (145253) 500000))⟩,
    ⟨359, false, ((mkRat (113981) 250000))⟩,
    ⟨79, true, ((mkRat (303819) 1000000))⟩,
    ⟨138, true, ((mkRat (179513) 500000))⟩,
    ⟨347, true, ((mkRat (351639) 1000000))⟩,
    ⟨15, false, ((mkRat (527703) 1000000))⟩,
    ⟨345, true, ((mkRat (250583) 1000000))⟩,
    ⟨358, true, ((mkRat (33323) 125000))⟩,
    ⟨359, true, ((mkRat (9441) 40000))⟩,
    ⟨16, false, ((mkRat (732349) 1000000))⟩,
    ⟨136, true, ((mkRat (159211) 1000000))⟩,
    ⟨15, true, ((mkRat (157289) 1000000))⟩,
    ⟨35, false, ((mkRat (102081) 200000))⟩,
    ⟨49, false, ((mkRat (558359) 1000000))⟩,
    ⟨259, true, ((mkRat (33941) 200000))⟩,
    ⟨12, true, ((mkRat (415131) 1000000))⟩,
    ⟨123, true, ((mkRat (345211) 1000000))⟩,
    ⟨139, true, ((mkRat (173433) 1000000))⟩,
    ⟨346, true, ((mkRat (198359) 1000000))⟩,
    ⟨368, true, ((mkRat (87513) 500000))⟩,
    ⟨369, true, ((mkRat (84729) 500000))⟩,
    ⟨134, true, ((mkRat (38769) 250000))⟩,
    ⟨25, true, ((mkRat (165043) 1000000))⟩,
    ⟨379, true, ((mkRat (41549) 250000))⟩,
    ⟨135, true, ((mkRat (181869) 1000000))⟩,
    ⟨56, true, ((mkRat (1634) 15625))⟩,
    ⟨245, true, ((mkRat (3237) 25000))⟩,
    ⟨257, true, ((mkRat (290297) 1000000))⟩,
    ⟨579, true, ((mkRat (29627) 250000))⟩,
    ⟨35, true, ((mkRat (18161) 62500))⟩,
    ⟨359, false, ((mkRat (227927) 500000))⟩,
    ⟨79, true, ((mkRat (76127) 250000))⟩,
    ⟨138, true, ((mkRat (359433) 1000000))⟩,
    ⟨347, true, ((mkRat (88049) 250000))⟩,
    ⟨15, false, ((mkRat (105511) 200000))⟩,
    ⟨345, true, ((mkRat (125551) 500000))⟩,
    ⟨358, true, ((mkRat (133631) 500000))⟩,
    ⟨359, true, ((mkRat (59159) 250000))⟩,
    ⟨16, false, ((mkRat (731709) 1000000))⟩,
    ⟨136, true, ((mkRat (15959) 100000))⟩,
    ⟨15, true, ((mkRat (157311) 1000000))⟩,
    ⟨35, false, ((mkRat (254897) 500000))⟩,
    ⟨49, false, ((mkRat (55767) 100000))⟩,
    ⟨259, true, ((mkRat (84901) 500000))⟩,
    ⟨12, true, ((mkRat (207677) 500000))⟩,
    ⟨123, true, ((mkRat (34559) 100000))⟩,
    ⟨139, true, ((mkRat (86833) 500000))⟩,
    ⟨346, true, ((mkRat (198691) 1000000))⟩,
    ⟨368, true, ((mkRat (175359) 1000000))⟩,
    ⟨369, true, ((mkRat (42443) 250000))⟩,
    ⟨134, true, ((mkRat (38817) 250000))⟩,
    ⟨25, true, ((mkRat (41289) 250000))⟩,
    ⟨379, true, ((mkRat (41629) 250000))⟩,
    ⟨135, true, ((mkRat (181909) 1000000))⟩,
    ⟨56, true, ((mkRat (52307) 500000))⟩,
    ⟨245, true, ((mkRat (129529) 1000000))⟩,
    ⟨257, true, ((mkRat (290443) 1000000))⟩,
    ⟨579, true, ((mkRat (59447) 500000))⟩,
    ⟨35, true, ((mkRat (145307) 500000))⟩,
    ⟨359, false, ((mkRat (56977) 125000))⟩,
    ⟨79, true, ((mkRat (152447) 500000))⟩,
    ⟨138, true, ((mkRat (179833) 500000))⟩,
    ⟨347, true, ((mkRat (88129) 250000))⟩,
    ⟨15, false, ((mkRat (527477) 1000000))⟩,
    ⟨345, true, ((mkRat (50277) 200000))⟩,
    ⟨358, true, ((mkRat (66907) 250000))⟩,
    ⟨359, true, ((mkRat (236957) 1000000))⟩,
    ⟨16, false, ((mkRat (731373) 1000000))⟩,
    ⟨136, true, ((mkRat (159789) 1000000))⟩,
    ⟨15, true, ((mkRat (157323) 1000000))⟩,
    ⟨35, false, ((mkRat (509473) 1000000))⟩,
    ⟨49, false, ((mkRat (139321) 250000))⟩,
    ⟨259, true, ((mkRat (169857) 1000000))⟩,
    ⟨12, true, ((mkRat (415479) 1000000))⟩,
    ⟨123, true, ((mkRat (345789) 1000000))⟩,
    ⟨139, true, ((mkRat (173801) 1000000))⟩,
    ⟨346, true, ((mkRat (49717) 250000))⟩,
    ⟨368, true, ((mkRat (175537) 1000000))⟩,
    ⟨369, true, ((mkRat (84969) 500000))⟩,
    ⟨134, true, ((mkRat (1243) 8000))⟩,
    ⟨25, true, ((mkRat (165219) 1000000))⟩,
    ⟨379, true, ((mkRat (20837) 125000))⟩,
    ⟨135, true, ((mkRat (18193) 100000))⟩,
    ⟨56, true, ((mkRat (20927) 200000))⟩,
    ⟨245, true, ((mkRat (129557) 1000000))⟩,
    ⟨257, true, ((mkRat (290527) 1000000))⟩,
    ⟨579, true, ((mkRat (29777) 250000))⟩,
    ⟨35, true, ((mkRat (58127) 200000))⟩,
    ⟨359, false, ((mkRat (91159) 200000))⟩,
    ⟨79, true, ((mkRat (76277) 250000))⟩,
    ⟨138, true, ((mkRat (359801) 1000000))⟩,
    ⟨347, true, ((mkRat (44087) 125000))⟩,
    ⟨15, false, ((mkRat (105487) 200000))⟩,
    ⟨459, true, ((mkRat (113103) 1000000))⟩,
    ⟨345, true, ((mkRat (251539) 1000000))⟩,
    ⟨358, true, ((mkRat (10713) 40000))⟩,
    ⟨359, true, ((mkRat (237129) 1000000))⟩,
    ⟨16, false, ((mkRat (182799) 250000))⟩,
    ⟨15, true, ((mkRat (157329) 1000000))⟩,
    ⟨35, false, ((mkRat (509301) 1000000))⟩,
    ⟨49, false, ((mkRat (55707) 100000))⟩,
    ⟨259, true, ((mkRat (169889) 1000000))⟩,
    ⟨12, true, ((mkRat (103887) 250000))⟩,
    ⟨139, true, ((mkRat (43469) 250000))⟩,
    ⟨369, true, ((mkRat (170027) 1000000))⟩,
    ⟨25, true, ((mkRat (33051) 200000))⟩,
    ⟨379, true, ((mkRat (33359) 200000))⟩,
    ⟨56, true, ((mkRat (104647) 1000000))⟩,
    ⟨579, true, ((mkRat (119227) 1000000))⟩,
    ⟨29, true, ((mkRat (26759) 62500))⟩,
    ⟨35, true, ((mkRat (290647) 1000000))⟩,
    ⟨347, true, ((mkRat (70559) 200000))⟩,
    ⟨457, true, ((mkRat (32533) 100000))⟩,
    ⟨359, true, ((mkRat (237221) 1000000))⟩,
    ⟨467, true, ((mkRat (398293) 1000000))⟩,
    ⟨45, true, ((mkRat (163309) 1000000))⟩,
    ⟨46, true, ((mkRat (190567) 500000))⟩]
theorem bittt_node_rmpppmmpppStage1Records_eq : bittt_node_rmpppmmpppStage1Records = bittt_node_rmpppmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmpppStage1Area0_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area1_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area2_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area3_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area4_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area5_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area6_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area7_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area8_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area9_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area10_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area11_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area12_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area13_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area14_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area15_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area16_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area17_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area18_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area19_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area20_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area21_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area22_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area23_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area24_checked :
    bittt_node_rmpppmmpppStage1.area.checkSlice .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records (288,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Area_checked :
    bittt_node_rmpppmmpppStage1.area.check .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 8)] bittt_node_rmpppmmpppStage1Records_eq (by decide +kernel) bittt_node_rmpppmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpppStage1Area0_checked, bittt_node_rmpppmmpppStage1Area1_checked, bittt_node_rmpppmmpppStage1Area2_checked, bittt_node_rmpppmmpppStage1Area3_checked, bittt_node_rmpppmmpppStage1Area4_checked, bittt_node_rmpppmmpppStage1Area5_checked, bittt_node_rmpppmmpppStage1Area6_checked, bittt_node_rmpppmmpppStage1Area7_checked, bittt_node_rmpppmmpppStage1Area8_checked, bittt_node_rmpppmmpppStage1Area9_checked, bittt_node_rmpppmmpppStage1Area10_checked, bittt_node_rmpppmmpppStage1Area11_checked, bittt_node_rmpppmmpppStage1Area12_checked, bittt_node_rmpppmmpppStage1Area13_checked, bittt_node_rmpppmmpppStage1Area14_checked, bittt_node_rmpppmmpppStage1Area15_checked, bittt_node_rmpppmmpppStage1Area16_checked, bittt_node_rmpppmmpppStage1Area17_checked, bittt_node_rmpppmmpppStage1Area18_checked, bittt_node_rmpppmmpppStage1Area19_checked, bittt_node_rmpppmmpppStage1Area20_checked, bittt_node_rmpppmmpppStage1Area21_checked, bittt_node_rmpppmmpppStage1Area22_checked, bittt_node_rmpppmmpppStage1Area23_checked, bittt_node_rmpppmmpppStage1Area24_checked]

theorem bittt_node_rmpppmmpppStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmpppStage1.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Factors_checked : bittt_node_rmpppmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpppStage1Factors0_checked, bittt_node_rmpppmmpppStage1Factors1_checked]

def bittt_node_rmpppmmpppStage1CutData1 : List Cut := (bittt_node_rmpppmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmpppStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (148921) 250000)), ((mkRat (155857) 500000), (mkRat (623981) 1000000)), ((mkRat (78371) 200000), (mkRat (907) 1000)), ((mkRat (129437) 1000000), (mkRat (522083) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1CutData1 = some bittt_node_rmpppmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmpppStage1CutData2 : List Cut := (bittt_node_rmpppmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmpppStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (297643) 500000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393171) 1000000), (mkRat (907) 1000)), ((mkRat (129437) 1000000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage1CutBox1 bittt_node_rmpppmmpppStage1CutData2 = some bittt_node_rmpppmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmpppStage1CutData3 : List Cut := (bittt_node_rmpppmmpppStage1.coordinate.updates.drop 10).take 3
def bittt_node_rmpppmmpppStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (485339) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (113349) 500000), (mkRat (595271) 1000000)), ((mkRat (311729) 1000000), (mkRat (311971) 500000)), ((mkRat (393183) 1000000), (mkRat (907) 1000)), ((mkRat (32391) 250000), (mkRat (521869) 1000000)), ((mkRat (369411) 500000), 1), ((mkRat (481969) 1000000), (mkRat (11027) 12500)), ((mkRat (214457) 500000), (mkRat (441077) 500000)), ((mkRat (733889) 1000000), 1), ((mkRat (156691) 500000), (mkRat (788643) 1000000)), ((mkRat (90393) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage1CutBox2 bittt_node_rmpppmmpppStage1CutData3 = some bittt_node_rmpppmmpppStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rmpppmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1.coordinate.updates = some bittt_node_rmpppmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmpppStage1CutData1 ++ (bittt_node_rmpppmmpppStage1CutData2 ++ (bittt_node_rmpppmmpppStage1CutData3))
  have hUpdates : chunks = bittt_node_rmpppmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmpppStage1CutBox3 = bittt_node_rmpppmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage1Input updates = some bittt_node_rmpppmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmpppStage1Cut2_checked (bittt_node_rmpppmmpppStage1Cut3_checked))))

theorem bittt_node_rmpppmmpppStage1Coordinate_checked :
    bittt_node_rmpppmmpppStage1.coordinate.check .bittt bittt_node_rmpppmmpppStage1Input bittt_node_rmpppmmpppStage1Facts5 bittt_node_rmpppmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmpppStage1Factors_checked bittt_node_rmpppmmpppStage1Cuts_checked

theorem bittt_node_rmpppmmpppStage1_checked : bittt_node_rmpppmmpppStage1.check .bittt bittt_node_rmpppmmpppStage1Input (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmpppStage1Signs_checked bittt_node_rmpppmmpppStage1Area_checked (bittt_node_rmpppmmpppStage1Records_eq ▸ bittt_node_rmpppmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
