module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-60004667957) 226750000000)),
    .box (0, 3, 9) true ((mkRat (5384920519) 226750000000)),
    .box (0, 4, 5) false ((mkRat (-315154991) 50000000000)),
    .box (0, 4, 6) false ((mkRat (1154884821) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-1029122351) 1953125000)),
    .box (0, 6, 7) false ((mkRat (34093805457) 500000000000)),
    .box (0, 6, 9) false ((mkRat (2321062299) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-13857886697) 125000000000)),
    .box (1, 8, 9) false ((mkRat (35466092883) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-4485164047) 250000000000)),
    .box (2, 5, 7) false ((mkRat (1248607809) 15625000000)),
    .box (2, 5, 9) false ((mkRat (17736581) 244140625)),
    .box (2, 6, 7) false ((mkRat (-35023704087) 500000000000)),
    .box (2, 6, 8) false ((mkRat (477832919) 40000000000)),
    .box (2, 6, 9) false ((mkRat (21719472239) 500000000000)),
    .box (3, 4, 5) true ((mkRat (20202335051) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-26349851642807) 453500000000000)),
    .box (3, 6, 8) false ((mkRat (-5294134296717) 907000000000000)),
    .box (4, 5, 7) true ((mkRat (-19251888471) 250000000000)),
    .box (4, 5, 9) true ((mkRat (9877573081) 125000000000)),
    .box (5, 8, 9) false ((mkRat (92779834297) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (6387374657) 125000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (14591121967) 62500000000))),
    (.floor (0, 3, 4) true, ((mkRat (100459890287) 113375000000))),
    (.floor (0, 3, 8) true, ((mkRat (13854806961) 45350000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (228387) 250000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (176161) 200000))),
    (.cap (0, 2, 3) true .box, ((mkRat (20840085363) 56687500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (228387) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990535297) 1000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (396602928061) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (923125545043) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (59439463) 62500000))),
    (.cap (0, 4, 8) false .box, ((mkRat (819428441) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (422101317) 500000000))),
    (.cap (0, 6, 8) false .box, ((mkRat (23402868767) 40000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (641608337859) 1000000000000))),
    (.cap (3, 4, 6) true .box, ((mkRat (409960910131) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (707624167) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (141525859469) 200000000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (128543950491) 200000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (3751369849) 6250000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [56, 30, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (100567) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [60, 41, 16], ⟨areaIndex (0, 4, 6), false, ((mkRat (447429) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [66, 33, 38], ⟨areaIndex (4, 8, 9), false, ((mkRat (52163) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [9, 2, 0, 15, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (105533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 7, 8, 9⟩), [3, 19, 4, 18, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (32271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 14, 72, 10, 69], ⟨areaIndex (0, 4, 5), true, ((mkRat (917) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 15, 9, 74, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (1433) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 16, 9, 10, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (21023) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [12, 14, 10, 15, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (125097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [13, 15, 77, 73, 60], ⟨areaIndex (0, 5, 9), true, ((mkRat (98471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [12, 19, 13, 18, 59], ⟨areaIndex (0, 8, 9), true, ((mkRat (13573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [21, 1, 25, 0, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (51367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [80, 76, 20, 8, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (58481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 9, 38, 8, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (39151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [32, 1, 25, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (132229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [81, 77, 39, 8, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (151241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [31, 12, 42, 8, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (72561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 13, 43, 12, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (13573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [81, 14, 39, 76, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (47113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [42, 79, 12, 49, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (14793) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [83, 16, 23, 9, 20, 12, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (147417) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [8, 27, 77, 20, 75, 23, 63], ⟨areaIndex (0, 1, 6), true, ((mkRat (8367) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [85, 90, 12, 20, 9, 23, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (1143) 8000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [33, 90, 13, 20, 82, 23, 56], ⟨areaIndex (1, 6, 9), true, ((mkRat (95573) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [88, 33, 49, 8, 19, 85, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (174041) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [11, 38, 19, 85, 13, 36, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (84537) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 38, 25, 82, 3, 33, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (107093) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 8), [91, 77, 16, 22, 3, 39, 68], ⟨areaIndex (0, 1, 6), true, ((mkRat (180537) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [3, 94, 93, 24, 4, 42, 59], ⟨areaIndex (1, 8, 9), true, ((mkRat (208263) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [20, 12, 76, 25, 96, 85, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (2316) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [1, 45, 25, 14, 3, 39, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (49937) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [42, 78, 88, 40, 12, 47, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (30223) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [94, 16, 19, 98, 13, 48, 59], ⟨areaIndex (6, 8, 9), true, ((mkRat (3299) 25000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [1, 101, 25, 17, 12, 92, 53], ⟨areaIndex (4, 6, 9), true, ((mkRat (59347) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 49, 85, 19, 12, 37, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (7537) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [89, 56, 84], ⟨areaIndex (0, 3, 6), false, ((mkRat (345939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 82, 93], ⟨areaIndex (0, 3, 8), true, ((mkRat (84729) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [78, 14, 46], ⟨areaIndex (0, 6, 9), true, ((mkRat (284471) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [87, 20, 99], ⟨areaIndex (1, 3, 5), true, ((mkRat (2871) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 95, 97], ⟨areaIndex (1, 3, 8), true, ((mkRat (102089) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 37, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (14977) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (32173) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 34, 100], ⟨areaIndex (3, 5, 8), true, ((mkRat (76723) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 35, 101], ⟨areaIndex (3, 6, 8), true, ((mkRat (7949) 25000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 98, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (20889) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 102, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (152347) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 7, 8, 4) true)) ⟨areaIndex (4, 5, 9), areaIndex (4, 5, 8), areaIndex (5, 8, 9), (mkRat (1023) 1000)⟩, [114, 68], ⟨areaIndex (5, 8, 9), true, ((mkRat (62961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, true⟩, [51, 20, 76, 96, 50, 54], ⟨areaIndex (0, 2, 6), false, ((mkRat (73003) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [51, 20, 76, 96, 11, 24, 109], ⟨areaIndex (4, 6, 7), true, ((mkRat (1997) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [51, 20, 76, 96, 12, 25, 110], ⟨areaIndex (4, 6, 8), true, ((mkRat (190187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 76, 96, 13, 26, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (148893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [116, 29, 14, 5, 82, 28, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (50551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [56, 89, 84, 76, 54, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (138847) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [56, 89, 84, 76, 88, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (50587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [104, 87, 14, 75, 8, 84], ⟨areaIndex (0, 4, 5), true, ((mkRat (150429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [104, 87, 14, 75, 1, 83, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (98273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 37, 19, 82, 12, 110, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (95141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 37, 19, 82, 16, 112, 122], ⟨areaIndex (6, 8, 9), true, ((mkRat (1843) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [60, 113, 15, 123, 8, 105], ⟨areaIndex (0, 3, 5), true, ((mkRat (5573) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [60, 113, 15, 123, 13, 93], ⟨areaIndex (0, 5, 9), true, ((mkRat (55357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [60, 113, 15, 123, 53, 25], ⟨areaIndex (1, 5, 8), false, ((mkRat (152147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [60, 113, 15, 123, 60], ⟨areaIndex (4, 5, 8), false, ((mkRat (72) 125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [60, 113, 15, 123, 19, 103, 49], ⟨areaIndex (5, 7, 9), true, ((mkRat (10383) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [60, 118, 16, 84, 60], ⟨areaIndex (0, 4, 6), false, ((mkRat (175121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [60, 118, 16, 84, 60], ⟨areaIndex (0, 6, 8), false, ((mkRat (478001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 3, false⟩, [60, 118, 16, 84, 51, 83, 108], ⟨areaIndex (1, 3, 6), false, ((mkRat (354559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 4, 7, false⟩, [60, 118, 16, 84, 59, 42], ⟨areaIndex (4, 6, 7), false, ((mkRat (13579) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [61, 119, 106, 84, 88, 42, 49], ⟨areaIndex (6, 7, 8), true, ((mkRat (3209) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [133, 45, 15, 14, 96, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (3403) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [133, 45, 15, 14, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (99703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [133, 45, 15, 14, 84, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (3289) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 1, 3, false⟩, [133, 45, 15, 14, 51, 134, 108], ⟨areaIndex (1, 3, 5), false, ((mkRat (600413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 4, true⟩, [133, 45, 15, 14, 56, 64, 110], ⟨areaIndex (3, 4, 5), false, ((mkRat (77783) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 8, true⟩, [133, 45, 15, 14, 58, 67], ⟨areaIndex (3, 5, 8), false, ((mkRat (688967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 4, 7, false⟩, [133, 45, 15, 14, 59, 135, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (323707) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 3, 5, true⟩, [129, 45, 91, 99, 107, 111], ⟨areaIndex (3, 5, 6), true, ((mkRat (18847) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [141, 39, 144, 89, 8, 139], ⟨areaIndex (0, 4, 6), true, ((mkRat (42847) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [141, 39, 144, 89, 66, 142], ⟨areaIndex (3, 6, 8), false, ((mkRat (11949) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [66, 125, 38, 33, 8, 105], ⟨areaIndex (0, 3, 9), true, ((mkRat (17213) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 5, true⟩, [142, 115, 38, 120, 140, 129], ⟨areaIndex (1, 5, 9), false, ((mkRat (32809) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [142, 115, 38, 120, 141, 130], ⟨areaIndex (4, 5, 9), false, ((mkRat (531479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [146, 126, 38, 35, 83, 23, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (102681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [143, 44, 117, 39, 66, 142, 36], ⟨areaIndex (3, 6, 8), false, ((mkRat (36679) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [149, 46, 119, 39, 1, 137, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (109889) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [29, 138, 14], ⟨areaIndex (0, 2, 6), true, ((mkRat (285703) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [56, 89, 145], ⟨areaIndex (0, 3, 6), false, ((mkRat (671731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 147, 93], ⟨areaIndex (0, 3, 8), true, ((mkRat (439171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [60, 139, 15], ⟨areaIndex (4, 5, 8), false, ((mkRat (561979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [60, 118, 145], ⟨areaIndex (0, 6, 8), false, ((mkRat (228927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [128, 14, 46], ⟨areaIndex (0, 6, 9), true, ((mkRat (148357) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 38, 125], ⟨areaIndex (3, 4, 8), true, ((mkRat (188141) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [39, 119, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (334893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [7, 14, 153, 15, 157], ⟨areaIndex (0, 2, 5), true, ((mkRat (26363) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 14, 127, 145, 154], ⟨areaIndex (0, 4, 5), true, ((mkRat (84089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 15, 155, 162, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (190699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 16, 155, 145, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (7871) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [12, 14, 145, 15, 157], ⟨areaIndex (0, 4, 5), true, ((mkRat (87889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [13, 15, 165, 93, 60], ⟨areaIndex (0, 5, 9), true, ((mkRat (58049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [12, 19, 13, 88, 59], ⟨areaIndex (0, 8, 9), true, ((mkRat (87907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 155, 38, 8, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (174171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [159, 1, 25, 8, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (14327) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 13, 103, 12, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (41073) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [89, 14, 39, 164, 132], ⟨areaIndex (3, 5, 6), true, ((mkRat (143643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [39, 16, 118, 14, 132], ⟨areaIndex (5, 6, 8), true, ((mkRat (124583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [39, 158, 119, 14, 132], ⟨areaIndex (5, 6, 9), true, ((mkRat (59161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [42, 167, 12, 49, 71], ⟨areaIndex (0, 7, 8), true, ((mkRat (38769) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [169, 16, 23, 155, 20, 12, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (165027) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [159, 152, 12, 20, 155, 23, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (4747) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [33, 152, 13, 20, 168, 23, 56], ⟨areaIndex (1, 6, 9), true, ((mkRat (51073) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 5 6), [165, 177, 39, 4, 14, 150, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (35069) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [174, 33, 49, 8, 19, 159, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (11643) 62500))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 8), [176, 165, 16, 124, 3, 39, 156], ⟨areaIndex (0, 1, 6), true, ((mkRat (223027) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 4 7 8), [42, 166, 174, 160, 12, 131, 59], ⟨areaIndex (5, 8, 9), true, ((mkRat (141729) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [103, 16, 19, 118, 13, 136, 59], ⟨areaIndex (6, 8, 9), true, ((mkRat (14881) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 49, 159, 19, 12, 37, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (197093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [175, 56, 178], ⟨areaIndex (0, 3, 6), false, ((mkRat (162541) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [171, 163, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (213671) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [38, 168, 179], ⟨areaIndex (0, 3, 8), true, ((mkRat (453459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [60, 165, 15], ⟨areaIndex (4, 5, 8), false, ((mkRat (550651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [15, 14, 172], ⟨areaIndex (0, 6, 8), true, ((mkRat (310583) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [175, 171, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (40167) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (78273) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 120, 181], ⟨areaIndex (3, 5, 8), true, ((mkRat (335831) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 35, 182], ⟨areaIndex (3, 6, 8), true, ((mkRat (33481) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [187, 39, 172], ⟨areaIndex (4, 6, 8), false, ((mkRat (83267) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [39, 118, 172], ⟨areaIndex (4, 5, 8), true, ((mkRat (40777) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 119, 173], ⟨areaIndex (4, 5, 9), true, ((mkRat (72043) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 7, 8, 4) true)) ⟨areaIndex (4, 5, 9), areaIndex (4, 5, 8), areaIndex (5, 8, 9), (mkRat (1023) 1000)⟩, [195, 187], ⟨areaIndex (5, 8, 9), true, ((mkRat (166321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [51, 20, 185, 180, 12, 25, 190], ⟨areaIndex (4, 6, 8), true, ((mkRat (53859) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 20, 185, 180, 13, 150, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (15303) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [121, 29, 14, 161, 168, 28, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (103873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [56, 175, 178, 185, 174, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (51671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [184, 171, 14, 163, 8, 178], ⟨areaIndex (0, 4, 5), true, ((mkRat (2784) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [184, 171, 14, 163, 1, 169, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (10019) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 37, 19, 168, 188, 192, 200], ⟨areaIndex (6, 8, 9), true, ((mkRat (77389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [60, 194, 15, 201, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (318659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [60, 197, 188, 178, 60], ⟨areaIndex (0, 4, 6), false, ((mkRat (29341) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [60, 197, 188, 178, 60], ⟨areaIndex (0, 6, 8), false, ((mkRat (53581) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, true⟩, [60, 197, 188, 178, 56, 190], ⟨areaIndex (3, 4, 6), false, ((mkRat (159697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [206, 172, 15, 14, 180, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (198959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [206, 172, 15, 14, 178, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (94307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 4, true⟩, [206, 172, 15, 14, 56, 207, 190], ⟨areaIndex (3, 4, 5), false, ((mkRat (109021) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 8, true⟩, [206, 172, 15, 14, 58, 151], ⟨areaIndex (3, 5, 8), false, ((mkRat (20309) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 4, 8, false⟩, [206, 172, 15, 14, 60, 193], ⟨areaIndex (4, 5, 8), false, ((mkRat (536123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [210, 39, 171, 175, 8, 209], ⟨areaIndex (0, 4, 6), true, ((mkRat (52069) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [66, 170, 38, 33, 8, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (176049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [211, 196, 38, 199, 210, 212], ⟨areaIndex (4, 5, 9), false, ((mkRat (93133) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [212, 172, 197, 39, 210, 190], ⟨areaIndex (3, 4, 6), false, ((mkRat (63997) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, true⟩, [212, 172, 197, 39, 189, 191], ⟨areaIndex (3, 5, 6), true, ((mkRat (75797) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [215, 173, 198, 39, 1, 208, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (247849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [176, 218, 188], ⟨areaIndex (0, 1, 8), true, ((mkRat (93539) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [38, 214, 179], ⟨areaIndex (0, 3, 8), true, ((mkRat (455337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [197, 213, 188], ⟨areaIndex (0, 4, 8), true, ((mkRat (146859) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [60, 213, 188], ⟨areaIndex (4, 6, 8), false, ((mkRat (30057) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [60, 197, 213], ⟨areaIndex (0, 6, 8), false, ((mkRat (395717) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [223, 15, 14], ⟨areaIndex (5, 6, 8), false, ((mkRat (209717) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [175, 217, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (409621) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 199, 196], ⟨areaIndex (3, 5, 8), true, ((mkRat (181597) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [38, 35, 203], ⟨areaIndex (3, 6, 8), true, ((mkRat (170389) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 197, 172], ⟨areaIndex (4, 5, 8), true, ((mkRat (433019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [8, 188, 220, 213, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (451581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [220, 14, 229, 15, 223], ⟨areaIndex (0, 3, 5), true, ((mkRat (10657) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 13, 183, 221, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (220041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [225, 14, 39, 230, 204], ⟨areaIndex (3, 5, 6), true, ((mkRat (181751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [226, 14, 232, 15, 224], ⟨areaIndex (0, 3, 5), true, ((mkRat (120829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [228, 14, 39, 15, 224], ⟨areaIndex (0, 4, 5), true, ((mkRat (46653) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [39, 188, 197, 14, 224], ⟨areaIndex (0, 4, 6), true, ((mkRat (46653) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [39, 188, 197, 14, 205], ⟨areaIndex (5, 6, 8), true, ((mkRat (20841) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [227, 23, 197, 20, 216], ⟨areaIndex (1, 6, 8), true, ((mkRat (202071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 5, 8⟩), [39, 237, 23, 236, 222], ⟨areaIndex (1, 5, 6), true, ((mkRat (11411) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [175, 236, 227, 39, 222], ⟨areaIndex (3, 5, 6), true, ((mkRat (98491) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 8), [228, 20, 226, 23, 190, 238, 210], ⟨areaIndex (1, 6, 8), true, ((mkRat (27221) 125000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 8), [240, 234, 188, 202, 219, 39, 212], ⟨areaIndex (0, 1, 6), true, ((mkRat (282599) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 3 6 8), [227, 234, 188, 225, 220, 39, 212], ⟨areaIndex (0, 3, 6), true, ((mkRat (116139) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [20, 221, 242, 25, 241, 190, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (55523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [56, 233, 234], ⟨areaIndex (3, 4, 5), false, ((mkRat (515613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [239, 233, 14], ⟨areaIndex (0, 3, 6), true, ((mkRat (13291) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [60, 234, 15], ⟨areaIndex (4, 5, 8), false, ((mkRat (123291) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [243, 235, 188], ⟨areaIndex (0, 4, 8), true, ((mkRat (38297) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [244, 239, 39], ⟨areaIndex (3, 4, 6), false, ((mkRat (225631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 38, 231], ⟨areaIndex (3, 4, 8), true, ((mkRat (406041) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [246, 39, 236], ⟨areaIndex (4, 6, 8), false, ((mkRat (58359) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 4, 1, 6, 3) true)) ⟨areaIndex (3, 4, 8), areaIndex (3, 6, 8), areaIndex (4, 6, 8), (mkRat (1023) 1000)⟩, [249, 250], ⟨areaIndex (3, 6, 8), true, ((mkRat (434869) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [251, 248], ⟨areaIndex (3, 4, 8), true, ((mkRat (246109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [51, 20, 245, 241, 247, 25, 252], ⟨areaIndex (4, 6, 8), true, ((mkRat (134201) 500000))⟩⟩]⟩, .interval 253 250⟩

def bittt_node_rpmpmmpmmmmEndInput : Box := [((mkRat (42109) 100000), 1), ((mkRat (22109) 62500), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]

def bittt_node_rpmpmmpmmmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpmmmmEndSignData1 : List SignStep := (bittt_node_rpmpmmpmmmmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmmEndFacts1 : List SFact := bittt_node_rpmpmmpmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmmEndFacts0
theorem bittt_node_rpmpmmpmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts0 bittt_node_rpmpmmpmmmmEndSignData1 = some bittt_node_rpmpmmpmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmmEndSignData2 : List SignStep := (bittt_node_rpmpmmpmmmmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmmEndFacts2 : List SFact := bittt_node_rpmpmmpmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmmEndFacts1
theorem bittt_node_rpmpmmpmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts1 bittt_node_rpmpmmpmmmmEndSignData2 = some bittt_node_rpmpmmpmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmmEndSignData3 : List SignStep := (bittt_node_rpmpmmpmmmmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmmEndFacts3 : List SFact := bittt_node_rpmpmmpmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmmEndFacts2
theorem bittt_node_rpmpmmpmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts2 bittt_node_rpmpmmpmmmmEndSignData3 = some bittt_node_rpmpmmpmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmmEndSignData4 : List SignStep := (bittt_node_rpmpmmpmmmmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmmEndFacts4 : List SFact := bittt_node_rpmpmmpmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmmEndFacts3
theorem bittt_node_rpmpmmpmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts3 bittt_node_rpmpmmpmmmmEndSignData4 = some bittt_node_rpmpmmpmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmmEndSignData5 : List SignStep := (bittt_node_rpmpmmpmmmmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmmEndFacts5 : List SFact := bittt_node_rpmpmmpmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmmEndFacts4
theorem bittt_node_rpmpmmpmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts4 bittt_node_rpmpmmpmmmmEndSignData5 = some bittt_node_rpmpmmpmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmmEndSignData6 : List SignStep := (bittt_node_rpmpmmpmmmmEnd.signs.drop 40).take 5
def bittt_node_rpmpmmpmmmmEndFacts6 : List SFact := bittt_node_rpmpmmpmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmmEndFacts5
theorem bittt_node_rpmpmmpmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts5 bittt_node_rpmpmmpmmmmEndSignData6 = some bittt_node_rpmpmmpmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts0 bittt_node_rpmpmmpmmmmEnd.signs = some bittt_node_rpmpmmpmmmmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpmmmmEndSignData1 ++ (bittt_node_rpmpmmpmmmmEndSignData2 ++ (bittt_node_rpmpmmpmmmmEndSignData3 ++ (bittt_node_rpmpmmpmmmmEndSignData4 ++ (bittt_node_rpmpmmpmmmmEndSignData5 ++ (bittt_node_rpmpmmpmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts0 steps = some bittt_node_rpmpmmpmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmmmmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmmmmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmmmmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpmmmmEndSigns5_checked (bittt_node_rpmpmmpmmmmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpmmmmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpmmmmEnd.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndSeeds_checked : bittt_node_rpmpmmpmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmmEndSeeds0_checked, bittt_node_rpmpmmpmmmmEndSeeds1_checked, bittt_node_rpmpmmpmmmmEndSeeds2_checked, bittt_node_rpmpmmpmmmmEndSeeds3_checked, bittt_node_rpmpmmpmmmmEndSeeds4_checked, bittt_node_rpmpmmpmmmmEndSeeds5_checked, bittt_node_rpmpmmpmmmmEndSeeds6_checked, bittt_node_rpmpmmpmmmmEndSeeds7_checked, bittt_node_rpmpmmpmmmmEndSeeds8_checked]

def bittt_node_rpmpmmpmmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (14591121967) 62500000000))⟩,
    ⟨34, true, ((mkRat (100459890287) 113375000000))⟩,
    ⟨38, true, ((mkRat (13854806961) 45350000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (228387) 250000))⟩,
    ⟨13, false, (1)⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (176161) 200000))⟩,
    ⟨23, false, ((mkRat (20840085363) 56687500000))⟩,
    ⟨24, false, ((mkRat (228387) 250000))⟩,
    ⟨34, false, ((mkRat (990535297) 1000000000))⟩,
    ⟨37, false, ((mkRat (396602928061) 500000000000))⟩,
    ⟨38, false, ((mkRat (923125545043) 1000000000000))⟩,
    ⟨47, false, ((mkRat (59439463) 62500000))⟩,
    ⟨48, false, ((mkRat (819428441) 1000000000))⟩,
    ⟨49, false, ((mkRat (422101317) 500000000))⟩,
    ⟨68, false, ((mkRat (23402868767) 40000000000))⟩,
    ⟨345, false, ((mkRat (641608337859) 1000000000000))⟩,
    ⟨346, false, ((mkRat (409960910131) 1000000000000))⟩,
    ⟨347, false, ((mkRat (707624167) 1000000000))⟩,
    ⟨348, false, ((mkRat (141525859469) 200000000000))⟩,
    ⟨368, false, ((mkRat (128543950491) 200000000000))⟩,
    ⟨458, false, ((mkRat (3751369849) 6250000000))⟩,
    ⟨36, false, ((mkRat (100567) 125000))⟩,
    ⟨46, false, ((mkRat (447429) 1000000))⟩,
    ⟨489, false, ((mkRat (52163) 100000))⟩,
    ⟨35, true, ((mkRat (105533) 1000000))⟩,
    ⟨89, true, ((mkRat (32271) 250000))⟩,
    ⟨45, true, ((mkRat (917) 8000))⟩,
    ⟨35, true, ((mkRat (1433) 10000))⟩,
    ⟨36, true, ((mkRat (21023) 62500))⟩,
    ⟨45, true, ((mkRat (125097) 1000000))⟩,
    ⟨59, true, ((mkRat (98471) 1000000))⟩,
    ⟨89, true, ((mkRat (13573) 100000))⟩,
    ⟨134, true, ((mkRat (51367) 500000))⟩,
    ⟨346, true, ((mkRat (58481) 500000))⟩,
    ⟨39, true, ((mkRat (39151) 250000))⟩,
    ⟨134, true, ((mkRat (132229) 1000000))⟩,
    ⟨46, true, ((mkRat (151241) 1000000))⟩,
    ⟨348, true, ((mkRat (72561) 250000))⟩,
    ⟨489, true, ((mkRat (13573) 100000))⟩,
    ⟨356, true, ((mkRat (47113) 500000))⟩,
    ⟨78, true, ((mkRat (14793) 100000))⟩,
    ⟨346, true, ((mkRat (147417) 1000000))⟩,
    ⟨16, true, ((mkRat (8367) 50000))⟩,
    ⟨168, true, ((mkRat (1143) 8000))⟩,
    ⟨169, true, ((mkRat (95573) 1000000))⟩,
    ⟨89, true, ((mkRat (174041) 1000000))⟩,
    ⟨479, true, ((mkRat (84537) 500000))⟩,
    ⟨139, true, ((mkRat (107093) 1000000))⟩,
    ⟨16, true, ((mkRat (180537) 1000000))⟩,
    ⟨189, true, ((mkRat (208263) 1000000))⟩,
    ⟨468, true, ((mkRat (2316) 15625))⟩,
    ⟨156, true, ((mkRat (49937) 500000))⟩,
    ⟨589, true, ((mkRat (30223) 250000))⟩,
    ⟨689, true, ((mkRat (3299) 25000))⟩,
    ⟨469, true, ((mkRat (59347) 500000))⟩,
    ⟨479, true, ((mkRat (7537) 40000))⟩,
    ⟨36, false, ((mkRat (345939) 500000))⟩,
    ⟨38, true, ((mkRat (84729) 200000))⟩,
    ⟨69, true, ((mkRat (284471) 1000000))⟩,
    ⟨135, true, ((mkRat (2871) 10000))⟩,
    ⟨138, true, ((mkRat (102089) 250000))⟩,
    ⟨347, true, ((mkRat (14977) 40000))⟩,
    ⟨348, true, ((mkRat (32173) 100000))⟩,
    ⟨358, true, ((mkRat (76723) 250000))⟩,
    ⟨368, true, ((mkRat (7949) 25000))⟩,
    ⟨458, true, ((mkRat (20889) 62500))⟩,
    ⟨459, true, ((mkRat (152347) 500000))⟩,
    ⟨589, true, ((mkRat (62961) 500000))⟩,
    ⟨26, false, ((mkRat (73003) 100000))⟩,
    ⟨467, true, ((mkRat (1997) 10000))⟩,
    ⟨468, true, ((mkRat (190187) 1000000))⟩,
    ⟨469, true, ((mkRat (148893) 1000000))⟩,
    ⟨359, true, ((mkRat (50551) 500000))⟩,
    ⟨26, false, ((mkRat (138847) 200000))⟩,
    ⟨678, true, ((mkRat (50587) 500000))⟩,
    ⟨45, true, ((mkRat (150429) 1000000))⟩,
    ⟨145, true, ((mkRat (98273) 1000000))⟩,
    ⟨489, true, ((mkRat (95141) 500000))⟩,
    ⟨689, true, ((mkRat (1843) 12500))⟩,
    ⟨35, true, ((mkRat (5573) 31250))⟩,
    ⟨59, true, ((mkRat (55357) 500000))⟩,
    ⟨158, false, ((mkRat (152147) 250000))⟩,
    ⟨458, false, ((mkRat (72) 125))⟩,
    ⟨579, true, ((mkRat (10383) 100000))⟩,
    ⟨46, false, ((mkRat (175121) 500000))⟩,
    ⟨68, false, ((mkRat (478001) 1000000))⟩,
    ⟨136, false, ((mkRat (354559) 1000000))⟩,
    ⟨467, false, ((mkRat (13579) 31250))⟩,
    ⟨678, true, ((mkRat (3209) 31250))⟩,
    ⟨15, true, ((mkRat (3403) 20000))⟩,
    ⟨25, true, ((mkRat (99703) 1000000))⟩,
    ⟨45, true, ((mkRat (3289) 20000))⟩,
    ⟨135, false, ((mkRat (600413) 1000000))⟩,
    ⟨345, false, ((mkRat (77783) 125000))⟩,
    ⟨358, false, ((mkRat (688967) 1000000))⟩,
    ⟨457, false, ((mkRat (323707) 500000))⟩,
    ⟨356, true, ((mkRat (18847) 200000))⟩,
    ⟨46, true, ((mkRat (42847) 250000))⟩,
    ⟨368, false, ((mkRat (11949) 20000))⟩,
    ⟨39, true, ((mkRat (17213) 100000))⟩,
    ⟨159, false, ((mkRat (32809) 62500))⟩,
    ⟨459, false, ((mkRat (531479) 1000000))⟩,
    ⟨149, true, ((mkRat (102681) 1000000))⟩,
    ⟨368, false, ((mkRat (36679) 62500))⟩,
    ⟨16, true, ((mkRat (109889) 500000))⟩,
    ⟨26, true, ((mkRat (285703) 1000000))⟩,
    ⟨36, false, ((mkRat (671731) 1000000))⟩,
    ⟨38, true, ((mkRat (439171) 1000000))⟩,
    ⟨458, false, ((mkRat (561979) 1000000))⟩,
    ⟨68, false, ((mkRat (228927) 500000))⟩,
    ⟨69, true, ((mkRat (148357) 500000))⟩,
    ⟨348, true, ((mkRat (188141) 500000))⟩,
    ⟨459, true, ((mkRat (334893) 1000000))⟩,
    ⟨25, true, ((mkRat (26363) 250000))⟩,
    ⟨45, true, ((mkRat (84089) 500000))⟩,
    ⟨35, true, ((mkRat (190699) 1000000))⟩,
    ⟨36, true, ((mkRat (7871) 20000))⟩,
    ⟨45, true, ((mkRat (87889) 500000))⟩,
    ⟨59, true, ((mkRat (58049) 500000))⟩,
    ⟨89, true, ((mkRat (87907) 500000))⟩,
    ⟨39, true, ((mkRat (174171) 1000000))⟩,
    ⟨134, true, ((mkRat (14327) 100000))⟩,
    ⟨489, true, ((mkRat (41073) 200000))⟩,
    ⟨356, true, ((mkRat (143643) 1000000))⟩,
    ⟨568, true, ((mkRat (124583) 1000000))⟩,
    ⟨569, true, ((mkRat (59161) 500000))⟩,
    ⟨78, true, ((mkRat (38769) 250000))⟩,
    ⟨346, true, ((mkRat (165027) 1000000))⟩,
    ⟨168, true, ((mkRat (4747) 25000))⟩,
    ⟨169, true, ((mkRat (51073) 500000))⟩,
    ⟨46, true, ((mkRat (35069) 200000))⟩,
    ⟨89, true, ((mkRat (11643) 62500))⟩,
    ⟨16, true, ((mkRat (223027) 1000000))⟩,
    ⟨589, true, ((mkRat (141729) 1000000))⟩,
    ⟨689, true, ((mkRat (14881) 100000))⟩,
    ⟨479, true, ((mkRat (197093) 1000000))⟩,
    ⟨36, false, ((mkRat (162541) 250000))⟩,
    ⟨36, true, ((mkRat (213671) 500000))⟩,
    ⟨38, true, ((mkRat (453459) 1000000))⟩,
    ⟨458, false, ((mkRat (550651) 1000000))⟩,
    ⟨68, true, ((mkRat (310583) 1000000))⟩,
    ⟨345, true, ((mkRat (40167) 100000))⟩,
    ⟨348, true, ((mkRat (78273) 200000))⟩,
    ⟨358, true, ((mkRat (335831) 1000000))⟩,
    ⟨368, true, ((mkRat (33481) 100000))⟩,
    ⟨468, false, ((mkRat (83267) 250000))⟩,
    ⟨458, true, ((mkRat (40777) 100000))⟩,
    ⟨459, true, ((mkRat (72043) 200000))⟩,
    ⟨589, true, ((mkRat (166321) 1000000))⟩,
    ⟨468, true, ((mkRat (53859) 250000))⟩,
    ⟨469, true, ((mkRat (15303) 100000))⟩,
    ⟨359, true, ((mkRat (103873) 1000000))⟩,
    ⟨678, true, ((mkRat (51671) 500000))⟩,
    ⟨45, true, ((mkRat (2784) 15625))⟩,
    ⟨145, true, ((mkRat (10019) 100000))⟩,
    ⟨689, true, ((mkRat (77389) 500000))⟩,
    ⟨45, false, ((mkRat (318659) 1000000))⟩,
    ⟨46, false, ((mkRat (29341) 100000))⟩,
    ⟨68, false, ((mkRat (53581) 125000))⟩,
    ⟨346, false, ((mkRat (159697) 500000))⟩,
    ⟨15, true, ((mkRat (198959) 1000000))⟩,
    ⟨45, true, ((mkRat (94307) 500000))⟩,
    ⟨345, false, ((mkRat (109021) 200000))⟩,
    ⟨358, false, ((mkRat (20309) 31250))⟩,
    ⟨458, false, ((mkRat (536123) 1000000))⟩,
    ⟨46, true, ((mkRat (52069) 250000))⟩,
    ⟨39, true, ((mkRat (176049) 1000000))⟩,
    ⟨459, false, ((mkRat (93133) 200000))⟩,
    ⟨346, false, ((mkRat (63997) 250000))⟩,
    ⟨356, true, ((mkRat (75797) 500000))⟩,
    ⟨16, true, ((mkRat (247849) 1000000))⟩,
    ⟨18, true, ((mkRat (93539) 125000))⟩,
    ⟨38, true, ((mkRat (455337) 1000000))⟩,
    ⟨48, true, ((mkRat (146859) 200000))⟩,
    ⟨468, false, ((mkRat (30057) 100000))⟩,
    ⟨68, false, ((mkRat (395717) 1000000))⟩,
    ⟨568, false, ((mkRat (209717) 1000000))⟩,
    ⟨345, true, ((mkRat (409621) 1000000))⟩,
    ⟨358, true, ((mkRat (181597) 500000))⟩,
    ⟨368, true, ((mkRat (170389) 500000))⟩,
    ⟨458, true, ((mkRat (433019) 1000000))⟩,
    ⟨36, true, ((mkRat (451581) 1000000))⟩,
    ⟨35, true, ((mkRat (10657) 50000))⟩,
    ⟨489, true, ((mkRat (220041) 1000000))⟩,
    ⟨356, true, ((mkRat (181751) 1000000))⟩,
    ⟨35, true, ((mkRat (120829) 500000))⟩,
    ⟨45, true, ((mkRat (46653) 200000))⟩,
    ⟨46, true, ((mkRat (46653) 200000))⟩,
    ⟨568, true, ((mkRat (20841) 125000))⟩,
    ⟨168, true, ((mkRat (202071) 1000000))⟩,
    ⟨156, true, ((mkRat (11411) 100000))⟩,
    ⟨356, true, ((mkRat (98491) 500000))⟩,
    ⟨168, true, ((mkRat (27221) 125000))⟩,
    ⟨16, true, ((mkRat (282599) 1000000))⟩,
    ⟨36, true, ((mkRat (116139) 250000))⟩,
    ⟨468, true, ((mkRat (55523) 250000))⟩,
    ⟨345, false, ((mkRat (515613) 1000000))⟩,
    ⟨36, true, ((mkRat (13291) 25000))⟩,
    ⟨458, false, ((mkRat (123291) 250000))⟩,
    ⟨48, true, ((mkRat (38297) 50000))⟩,
    ⟨346, false, ((mkRat (225631) 1000000))⟩,
    ⟨348, true, ((mkRat (406041) 1000000))⟩,
    ⟨468, false, ((mkRat (58359) 250000))⟩,
    ⟨368, true, ((mkRat (434869) 1000000))⟩,
    ⟨348, true, ((mkRat (246109) 500000))⟩,
    ⟨468, true, ((mkRat (134201) 500000))⟩]
theorem bittt_node_rpmpmmpmmmmEndRecords_eq : bittt_node_rpmpmmpmmmmEndRecords = bittt_node_rpmpmmpmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmmEndArea0_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea1_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea2_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea3_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea4_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea5_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea6_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea7_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea8_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea9_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea10_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea11_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea12_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea13_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea14_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea15_checked :
    bittt_node_rpmpmmpmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 bittt_node_rpmpmmpmmmmEndRecords (180,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmmEndArea_checked :
    bittt_node_rpmpmmpmmmmEnd.area.check .bittt bittt_node_rpmpmmpmmmmEndInput bittt_node_rpmpmmpmmmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 5)] bittt_node_rpmpmmpmmmmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmmEndArea0_checked, bittt_node_rpmpmmpmmmmEndArea1_checked, bittt_node_rpmpmmpmmmmEndArea2_checked, bittt_node_rpmpmmpmmmmEndArea3_checked, bittt_node_rpmpmmpmmmmEndArea4_checked, bittt_node_rpmpmmpmmmmEndArea5_checked, bittt_node_rpmpmmpmmmmEndArea6_checked, bittt_node_rpmpmmpmmmmEndArea7_checked, bittt_node_rpmpmmpmmmmEndArea8_checked, bittt_node_rpmpmmpmmmmEndArea9_checked, bittt_node_rpmpmmpmmmmEndArea10_checked, bittt_node_rpmpmmpmmmmEndArea11_checked, bittt_node_rpmpmmpmmmmEndArea12_checked, bittt_node_rpmpmmpmmmmEndArea13_checked, bittt_node_rpmpmmpmmmmEndArea14_checked, bittt_node_rpmpmmpmmmmEndArea15_checked]

theorem bittt_node_rpmpmmpmmmmEnd_checked : bittt_node_rpmpmmpmmmmEnd.check .bittt bittt_node_rpmpmmpmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpmmmmEndSigns_checked bittt_node_rpmpmmpmmmmEndArea_checked
  rw [← bittt_node_rpmpmmpmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpmmmm : Branch :=
  .area bittt_node_rpmpmmpmmmmEnd

theorem bittt_node_rpmpmmpmmmm_checked : bittt_node_rpmpmmpmmmm.check .bittt [((mkRat (42109) 100000), 1), ((mkRat (22109) 62500), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  change bittt_node_rpmpmmpmmmmEnd.check .bittt bittt_node_rpmpmmpmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true
  rw [bittt_node_rpmpmmpmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
