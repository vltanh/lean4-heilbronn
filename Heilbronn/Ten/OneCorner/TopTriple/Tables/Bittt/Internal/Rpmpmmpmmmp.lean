module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmmmpStage0 : Stage :=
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
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (100459890287) 113375000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (13854806961) 45350000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (75307984727) 500000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (228387) 250000))),
    (.cap (0, 1, 4) false .box, ((mkRat (141537) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990535297) 1000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (396602928061) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (923125545043) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (59439463) 62500000))),
    (.cap (0, 4, 8) false .box, ((mkRat (819428441) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (422101317) 500000000))),
    (.cap (0, 6, 8) false .box, ((mkRat (23402868767) 40000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (641608337859) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (707624167) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (141525859469) 200000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (1027498377) 1600000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [41, 24, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (100567) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 27, 30], ⟨areaIndex (4, 8, 9), false, ((mkRat (52163) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 7, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (14147) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 6, 54, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (3569) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 6, 7, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (21023) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [8, 10, 7, 11, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (125097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [8, 15, 9, 14, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (13573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 6, 30, 4, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (39151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 57, 31, 4, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (146569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [26, 60, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (53221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [25, 8, 34, 4, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (72561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 35, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (13573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 58, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (14793) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [64, 27, 38, 4, 15, 62, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (174041) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 62, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (7537) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [17, 41, 40], ⟨areaIndex (0, 1, 3), false, ((mkRat (99461) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 60], ⟨areaIndex (0, 3, 6), false, ((mkRat (750967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [30, 59, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (84729) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (32173) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 61, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (146221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 56, 18, 20], ⟨areaIndex (3, 5, 6), true, ((mkRat (4711) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [41, 24, 60, 56, 8, 70], ⟨areaIndex (4, 6, 8), true, ((mkRat (28191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [68, 72, 10, 55, 4, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (34399) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 29, 15, 59, 8, 70, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (95141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 71, 11, 74, 4, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (85851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [45, 73, 12, 60, 2, 19, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (112617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 8, true⟩, [46, 33, 13, 60, 45, 65], ⟨areaIndex (0, 6, 8), false, ((mkRat (278337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [78, 36, 11, 10, 60, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (35107) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [48, 31, 72, 24, 4, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (148791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [50, 75, 30, 27, 4, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (17213) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [50, 75, 30, 27, 41, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (837867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 80], ⟨areaIndex (0, 3, 6), false, ((mkRat (149749) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 81, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (439171) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 30, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (188141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 76, 80, 83], ⟨areaIndex (0, 4, 5), true, ((mkRat (144179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 84, 86, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (177837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 86, 65, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (109387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [8, 15, 9, 64, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (87907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 84, 30, 4, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (174171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 86, 31, 4, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (74667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [85, 91, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (121887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 66, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (41073) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 89, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (38769) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [94, 27, 38, 4, 15, 85, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (11643) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 85, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (197093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 91], ⟨areaIndex (0, 3, 6), false, ((mkRat (374101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [72, 87, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (97153) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [30, 90, 95], ⟨areaIndex (0, 3, 8), true, ((mkRat (453459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [88, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (295387) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 93], ⟨areaIndex (3, 4, 8), true, ((mkRat (78273) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 92, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (307887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 98, 18, 77], ⟨areaIndex (3, 5, 6), true, ((mkRat (12509) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [97, 103, 10, 87, 4, 91], ⟨areaIndex (0, 4, 5), true, ((mkRat (145633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 102, 11, 104, 4, 99], ⟨areaIndex (0, 3, 5), true, ((mkRat (45289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 102, 11, 104, 41, 101], ⟨areaIndex (3, 4, 5), false, ((mkRat (316259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [82, 33, 100, 91, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (3541) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [106, 31, 103, 24, 4, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (75847) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [50, 93, 30, 27, 4, 99], ⟨areaIndex (0, 3, 9), true, ((mkRat (176049) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 108], ⟨areaIndex (0, 3, 6), false, ((mkRat (372921) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 109, 95], ⟨areaIndex (0, 3, 8), true, ((mkRat (455337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 105, 108, 110], ⟨areaIndex (0, 4, 5), true, ((mkRat (147331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 111, 112, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (182433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 112, 95, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (56129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 112, 31, 4, 106], ⟨areaIndex (0, 4, 6), true, ((mkRat (18993) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [101, 115, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (15649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 96, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (21169) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 95, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (9809) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [118, 27, 38, 4, 15, 101, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (47129) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 101, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (198613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 115], ⟨areaIndex (0, 3, 6), false, ((mkRat (93199) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [101, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (458021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [103, 113, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (400523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [114, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (149129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (39769) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 116, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (38899) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 123, 18, 107], ⟨areaIndex (3, 5, 6), true, ((mkRat (126373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [121, 127, 10, 113, 4, 115], ⟨areaIndex (0, 4, 5), true, ((mkRat (73851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 126, 11, 128, 4, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (183123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 126, 11, 128, 41, 125], ⟨areaIndex (3, 4, 5), false, ((mkRat (627889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [82, 33, 124, 115, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (113509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [130, 31, 127, 24, 4, 128], ⟨areaIndex (0, 4, 6), true, ((mkRat (153119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [50, 117, 30, 27, 4, 122], ⟨areaIndex (0, 3, 9), true, ((mkRat (22081) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 132], ⟨areaIndex (0, 3, 6), false, ((mkRat (744417) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 133, 119], ⟨areaIndex (0, 3, 8), true, ((mkRat (114541) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 129, 132, 134], ⟨areaIndex (0, 4, 5), true, ((mkRat (29673) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 135, 136, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (183519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 136, 119, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (112897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 136, 31, 4, 130], ⟨areaIndex (0, 4, 6), true, ((mkRat (153217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [125, 139, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (126673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 120, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (212799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 119, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (157341) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [142, 27, 38, 4, 15, 125, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (189399) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 125, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (797) 4000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 139], ⟨areaIndex (0, 3, 6), false, ((mkRat (744319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [125, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (232173) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [127, 137, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (100723) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [138, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (298897) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 141], ⟨areaIndex (3, 4, 8), true, ((mkRat (398799) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 140, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (312673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 147, 18, 131], ⟨areaIndex (3, 5, 6), true, ((mkRat (25327) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [145, 151, 10, 137, 4, 139], ⟨areaIndex (0, 4, 5), true, ((mkRat (14849) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 150, 11, 152, 4, 146], ⟨areaIndex (0, 3, 5), true, ((mkRat (18471) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 150, 11, 152, 41, 149], ⟨areaIndex (3, 4, 5), false, ((mkRat (626353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [82, 33, 148, 139, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (113553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [154, 31, 151, 24, 4, 152], ⟨areaIndex (0, 4, 6), true, ((mkRat (38403) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 156], ⟨areaIndex (0, 3, 6), false, ((mkRat (185981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 153, 156, 157], ⟨areaIndex (0, 4, 5), true, ((mkRat (9307) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 146, 158, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (184949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 158, 143, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (113183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 158, 31, 4, 154], ⟨areaIndex (0, 4, 6), true, ((mkRat (76837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [149, 161, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (127029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 144, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (13329) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 143, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (78749) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [164, 27, 38, 4, 15, 149, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (94783) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 149, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (99681) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 161], ⟨areaIndex (0, 3, 6), false, ((mkRat (371931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [149, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (93091) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [151, 159, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (50573) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [160, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (299183) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (12477) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 162, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (313029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 169, 18, 155], ⟨areaIndex (3, 5, 6), true, ((mkRat (126811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [167, 173, 10, 159, 4, 161], ⟨areaIndex (0, 4, 5), true, ((mkRat (148989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 172, 11, 174, 4, 168], ⟨areaIndex (0, 3, 5), true, ((mkRat (92597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 172, 11, 174, 41, 171], ⟨areaIndex (3, 4, 5), false, ((mkRat (312711) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [82, 33, 170, 161, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (113573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [176, 31, 173, 24, 4, 174], ⟨areaIndex (0, 4, 6), true, ((mkRat (30783) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 178], ⟨areaIndex (0, 3, 6), false, ((mkRat (743621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 175, 178, 179], ⟨areaIndex (0, 4, 5), true, ((mkRat (37287) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 168, 180, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (46321) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 180, 165, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (28317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 180, 31, 4, 176], ⟨areaIndex (0, 4, 6), true, ((mkRat (76969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [171, 183, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (127207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 166, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (106673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 165, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (19691) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [186, 27, 38, 4, 15, 171, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (189631) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 171, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (12463) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 183], ⟨areaIndex (0, 3, 6), false, ((mkRat (371799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [171, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (1456) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [173, 181, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (81019) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [182, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (74817) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (199673) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 184, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (313207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 191, 18, 177], ⟨areaIndex (3, 5, 6), true, ((mkRat (25373) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [189, 195, 10, 181, 4, 183], ⟨areaIndex (0, 4, 5), true, ((mkRat (149177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 194, 11, 196, 4, 190], ⟨areaIndex (0, 3, 5), true, ((mkRat (37077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [45, 194, 11, 196, 9, 187], ⟨areaIndex (0, 5, 9), true, ((mkRat (56643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 194, 11, 196, 41, 193], ⟨areaIndex (3, 4, 5), false, ((mkRat (9767) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [82, 32, 198, 196, 2, 19, 23], ⟨areaIndex (2, 3, 5), true, ((mkRat (10079) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [82, 33, 192, 183, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (113579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [199, 31, 195, 24, 4, 196], ⟨areaIndex (0, 4, 6), true, ((mkRat (6161) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 202], ⟨areaIndex (0, 3, 6), false, ((mkRat (743511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 197, 202, 203], ⟨areaIndex (0, 4, 5), true, ((mkRat (149237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 190, 204, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (185419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 204, 187, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (1133) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 204, 31, 4, 199], ⟨areaIndex (0, 4, 6), true, ((mkRat (77017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [193, 207, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (127259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 188, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (10669) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 187, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (7877) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [17, 3, 4, 16, 0, 200, 67], ⟨areaIndex (2, 4, 5), true, ((mkRat (29591) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [210, 27, 38, 4, 15, 193, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (189643) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 193, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (199417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 207], ⟨areaIndex (0, 3, 6), false, ((mkRat (371751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [193, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (233001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [195, 205, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (101321) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [206, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (2993) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 209], ⟨areaIndex (3, 4, 8), true, ((mkRat (19969) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 208, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (313259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 216, 18, 201], ⟨areaIndex (3, 5, 6), true, ((mkRat (25377) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [214, 220, 10, 205, 4, 207], ⟨areaIndex (0, 4, 5), true, ((mkRat (2332) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 219, 11, 221, 4, 215], ⟨areaIndex (0, 3, 5), true, ((mkRat (185441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 219, 11, 221, 41, 218], ⟨areaIndex (3, 4, 5), false, ((mkRat (312481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [82, 33, 217, 207, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (113581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [223, 31, 220, 24, 4, 221], ⟨areaIndex (0, 4, 6), true, ((mkRat (77033) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 225], ⟨areaIndex (0, 3, 6), false, ((mkRat (74347) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 222, 225, 226], ⟨areaIndex (0, 4, 5), true, ((mkRat (149267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 215, 227, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (185451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 227, 212, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (11331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 227, 31, 4, 223], ⟨areaIndex (0, 4, 6), true, ((mkRat (154069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [218, 230, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (63639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 213, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (106693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 212, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (78771) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [233, 27, 38, 4, 15, 218, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (11853) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 218, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (9971) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 230], ⟨areaIndex (0, 3, 6), false, ((mkRat (743467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [218, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (116509) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [220, 228, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (50667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [229, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (29931) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 232], ⟨areaIndex (3, 4, 8), true, ((mkRat (199693) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 231, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (156639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 238, 18, 224], ⟨areaIndex (3, 5, 6), true, ((mkRat (126891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [236, 242, 10, 228, 4, 230], ⟨areaIndex (0, 4, 5), true, ((mkRat (149271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 241, 11, 243, 4, 237], ⟨areaIndex (0, 3, 5), true, ((mkRat (9273) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 241, 11, 243, 41, 240], ⟨areaIndex (3, 4, 5), false, ((mkRat (312461) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [82, 33, 239, 230, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (56791) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [245, 31, 242, 24, 4, 243], ⟨areaIndex (0, 4, 6), true, ((mkRat (963) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [50, 232, 30, 27, 4, 237], ⟨areaIndex (0, 3, 9), true, ((mkRat (88851) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 247], ⟨areaIndex (0, 3, 6), false, ((mkRat (23233) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [29, 248, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (181851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 244, 247, 249], ⟨areaIndex (0, 4, 5), true, ((mkRat (149277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 237, 251, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (185463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 251, 234, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (113313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 251, 31, 4, 245], ⟨areaIndex (0, 4, 6), true, ((mkRat (154081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [240, 254, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (31821) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 235, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (53347) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 234, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (157543) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [257, 27, 38, 4, 15, 240, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (189649) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 240, 15, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (199421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 254], ⟨areaIndex (0, 3, 6), false, ((mkRat (148691) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [240, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (233021) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [242, 252, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (202677) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [253, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (299313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 29, 259], ⟨areaIndex (3, 4, 7), true, ((mkRat (385421) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 256], ⟨areaIndex (3, 4, 8), true, ((mkRat (99847) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 255, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (78321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 262, 18, 246], ⟨areaIndex (3, 5, 6), true, ((mkRat (126893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [260, 267, 10, 252, 4, 254], ⟨areaIndex (0, 4, 5), true, ((mkRat (149279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 266, 11, 268, 4, 261], ⟨areaIndex (0, 3, 5), true, ((mkRat (92733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 266, 11, 268, 41, 265], ⟨areaIndex (3, 4, 5), false, ((mkRat (156227) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [82, 33, 263, 254, 257, 34, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (25041) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [270, 31, 267, 24, 4, 268], ⟨areaIndex (0, 4, 6), true, ((mkRat (38521) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [270, 31, 267, 24, 49, 51], ⟨areaIndex (3, 6, 7), false, ((mkRat (9259) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 272], ⟨areaIndex (0, 3, 6), false, ((mkRat (185863) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [267, 269, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (405359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 269, 272, 274], ⟨areaIndex (0, 4, 5), true, ((mkRat (933) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 276, 258, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (56657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [265, 272, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (63643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 259, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (213389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [211, 3, 276], ⟨areaIndex (0, 2, 4), true, ((mkRat (90161) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [277, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (149657) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 279], ⟨areaIndex (3, 4, 8), true, ((mkRat (399389) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 278, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (156643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [45, 283, 11, 276, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (413143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [82, 33, 281, 272, 44, 15], ⟨areaIndex (0, 6, 7), false, ((mkRat (653473) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 280 (0, 2, 4) true, [((mkRat (-90161) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 67 (0, 1, 3) false, [((mkRat (99461) 100000), []), (-1, [0])]⟩,
    ⟨.endpoint 8 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 264 (3, 4, 7) false, [((mkRat (-1385421) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 282 (3, 4, 8) false, [((mkRat (-1399389) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 17 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 283 (4, 5, 8) true, [((mkRat (-156643) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 278 (4, 6, 8) true, [((mkRat (-63643) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 259 (4, 7, 9) false, [((mkRat (-199421) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 31 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 284 (0, 4, 5) false, [((mkRat (413143) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 9 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 12 (0, 6, 8) false, [((mkRat (-279) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (791) 2500), (mkRat (2641) 5000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 271, (mkRat (25041) 250000)⟩, ⟨.record 12, (mkRat (279) 1000)⟩, ⟨.record 250, (mkRat (181851) 500000)⟩, ⟨.record 273, (mkRat (9259) 15625)⟩, ⟨.record 275, (mkRat (405359) 1000000)⟩, ⟨.record 285, (mkRat (653473) 1000000)⟩⟩, false, ⟨.record 274, (mkRat (185863) 250000)⟩⟩, [((mkRat (5285401) 4000000), [2, 6]), ((mkRat (-185863) 250000), [2, 8]), ((mkRat (-5285401) 4000000), [6, 9]), ((mkRat (-5285401) 4000000), [7]), ((mkRat (5285401) 4000000), [7, 8]), ((mkRat (185863) 250000), [9])]⟩],
    [⟨0, 2, true, ((mkRat (509) 5000))⟩,
    ⟨1, 1, true, ((mkRat (90161) 250000))⟩,
    ⟨2, 0, false, ((mkRat (99461) 100000))⟩,
    ⟨3, 3, false, ((mkRat (141527) 500000))⟩,
    ⟨4, 3, true, ((mkRat (93503) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (913463) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (880793) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (8234) 15625))⟩,
    ⟨8, 11, true, ((mkRat (1321) 2000))⟩,
    ⟨9, 0, false, ((mkRat (120683) 125000))⟩,
    ⟨10, 9, false, ((mkRat (440937) 500000))⟩,
    ⟨11, 0, true, ((mkRat (421547) 1000000))⟩,
    ⟨11, 1, true, ((mkRat (362639) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (602071) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (209581) 250000))⟩,
    ⟨14, 8, true, ((mkRat (872097) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (65703) 200000))⟩,
    ⟨16, 13, false, ((mkRat (697781) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (218657) 250000))⟩,
    ⟨18, 4, true, ((mkRat (88527) 500000))⟩,
    ⟨19, 6, true, ((mkRat (116649) 500000))⟩,
    ⟨20, 5, true, ((mkRat (119179) 500000))⟩,
    ⟨21, 4, false, ((mkRat (291781) 500000))⟩,
    ⟨22, 12, true, ((mkRat (724717) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (122927) 250000))⟩,
    ⟨24, 2, false, ((mkRat (40209) 100000))⟩,
    ⟨25, 6, false, ((mkRat (281323) 500000))⟩,
    ⟨0, 2, true, ((mkRat (10181) 100000))⟩,
    ⟨3, 3, false, ((mkRat (141403) 500000))⟩,
    ⟨3, 10, true, ((mkRat (377879) 500000))⟩,
    ⟨4, 3, true, ((mkRat (48163) 500000))⟩,
    ⟨5, 1, false, ((mkRat (456677) 500000))⟩,
    ⟨6, 10, false, ((mkRat (44039) 50000))⟩,
    ⟨7, 9, true, ((mkRat (264157) 500000))⟩,
    ⟨8, 11, true, ((mkRat (662267) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (965161) 1000000))⟩,
    ⟨10, 9, false, ((mkRat (881447) 1000000))⟩,
    ⟨11, 0, true, ((mkRat (421981) 1000000))⟩,
    ⟨11, 1, true, ((mkRat (363077) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (75079) 125000))⟩,
    ⟨13, 7, false, ((mkRat (41887) 50000))⟩,
    ⟨14, 8, true, ((mkRat (218113) 250000))⟩,
    ⟨15, 13, true, ((mkRat (164667) 500000))⟩,
    ⟨16, 13, false, ((mkRat (174221) 250000))⟩,
    ⟨17, 12, false, ((mkRat (874179) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (11087) 62500))⟩,
    ⟨19, 6, true, ((mkRat (2357) 10000))⟩,
    ⟨20, 5, true, ((mkRat (23897) 100000))⟩,
    ⟨21, 4, false, ((mkRat (291503) 500000))⟩,
    ⟨22, 12, true, ((mkRat (725723) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (493989) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (200111) 500000))⟩,
    ⟨0, 2, true, ((mkRat (50911) 500000))⟩,
    ⟨3, 3, false, ((mkRat (17627) 62500))⟩,
    ⟨3, 10, true, ((mkRat (757793) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (24089) 250000))⟩,
    ⟨5, 1, false, ((mkRat (456411) 500000))⟩,
    ⟨6, 10, false, ((mkRat (110089) 125000))⟩,
    ⟨7, 9, true, ((mkRat (26417) 50000))⟩,
    ⟨8, 11, true, ((mkRat (165591) 250000))⟩,
    ⟨9, 0, false, ((mkRat (482113) 500000))⟩,
    ⟨10, 9, false, ((mkRat (110179) 125000))⟩,
    ⟨11, 0, true, ((mkRat (105767) 250000))⟩,
    ⟨11, 1, true, ((mkRat (45509) 125000))⟩,
    ⟨12, 5, false, ((mkRat (300291) 500000))⟩,
    ⟨13, 7, false, ((mkRat (20943) 25000))⟩,
    ⟨14, 8, true, ((mkRat (873907) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (164899) 500000))⟩,
    ⟨16, 13, false, ((mkRat (139347) 200000))⟩,
    ⟨17, 12, false, ((mkRat (436691) 500000))⟩,
    ⟨18, 4, true, ((mkRat (178251) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (236021) 1000000))⟩,
    ⟨20, 5, true, ((mkRat (47931) 200000))⟩,
    ⟨21, 4, false, ((mkRat (582527) 1000000))⟩,
    ⟨22, 12, true, ((mkRat (362889) 500000))⟩,
    ⟨23, 7, true, ((mkRat (98859) 200000))⟩,
    ⟨24, 2, false, ((mkRat (200101) 500000))⟩],
    [((mkRat (105767) 250000), (mkRat (482113) 500000)), ((mkRat (45509) 125000), (mkRat (456411) 500000)), ((mkRat (50911) 500000), (mkRat (200101) 500000)), ((mkRat (24089) 250000), (mkRat (17627) 62500)), ((mkRat (178251) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (300291) 500000)), ((mkRat (236021) 1000000), (mkRat (281323) 500000)), ((mkRat (98859) 200000), (mkRat (20943) 25000)), ((mkRat (873907) 1000000), 1), ((mkRat (26417) 50000), (mkRat (110179) 125000)), ((mkRat (757793) 1000000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (362889) 500000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]⟩⟩

def bittt_node_rpmpmmpmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-67280736377) 250000000000)),
    .box (0, 3, 9) true ((mkRat (4932805791) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-277114293) 31250000000)),
    .box (0, 4, 6) false ((mkRat (758897) 3125000000)),
    .box (0, 4, 9) false ((mkRat (-6615955431) 12500000000)),
    .box (0, 6, 7) false ((mkRat (63966328507) 1000000000000)),
    .box (0, 6, 9) false ((mkRat (332667243) 10000000000)),
    .box (1, 2, 9) true ((mkRat (-30173545503) 250000000000)),
    .box (1, 8, 9) false ((mkRat (8418254827) 125000000000)),
    .box (2, 4, 9) false ((mkRat (-1049464021) 50000000000)),
    .box (2, 5, 7) false ((mkRat (14073744127) 200000000000)),
    .box (2, 5, 9) false ((mkRat (13104118599) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-76979413357) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (791935661) 200000000000)),
    .box (2, 6, 9) false ((mkRat (1287598601) 31250000000)),
    .box (3, 4, 5) true ((mkRat (37868208623) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-30456058983) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-4343838561) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-40630225729) 500000000000)),
    .box (4, 5, 9) true ((mkRat (37215150073) 500000000000)),
    .box (5, 8, 9) false ((mkRat (89636283237) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (48198276807) 1000000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (27722819673) 31250000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (19368831011) 62500000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (7570314969) 50000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (220041676443) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (482113) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123773604921) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (396224520723) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (461420000577) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (11863640887) 12500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (51055578401) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (105200497989) 125000000000))),
    (.cap (0, 6, 8) false .box, ((mkRat (145364560749) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (319558594989) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17612247471) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (88061412921) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (64064373789) 100000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [41, 24, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (804189) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [50, 27, 30], ⟨areaIndex (4, 8, 9), false, ((mkRat (129623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 5, 7, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (56673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 6, 54, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (35999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 12, 6, 7, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (338271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [8, 10, 7, 11, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (62937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 57, 15, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (93339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [8, 14, 9, 13, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (136007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 6, 30, 4, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (7901) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 57, 31, 4, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (29481) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [26, 61, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (53357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [25, 8, 34, 4, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (14547) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 35, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (136007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 59, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (1191) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [65, 27, 38, 4, 14, 63, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (17517) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 63, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (188659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 61], ⟨areaIndex (0, 3, 6), false, ((mkRat (93723) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [30, 60, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (42619) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [58, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (279339) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (322007) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 62, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (146357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 56, 18, 20], ⟨areaIndex (3, 5, 6), true, ((mkRat (23783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [41, 24, 61, 56, 8, 71], ⟨areaIndex (4, 6, 8), true, ((mkRat (113117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [68, 73, 10, 55, 4, 61], ⟨areaIndex (0, 4, 5), true, ((mkRat (17293) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 29, 14, 60, 8, 71, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (190407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 72, 11, 75, 4, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (173173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [45, 74, 12, 61, 2, 19, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (28237) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 8, true⟩, [46, 33, 70, 61, 45, 66], ⟨areaIndex (0, 6, 8), false, ((mkRat (17277) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [79, 36, 11, 10, 61, 8], ⟨areaIndex (0, 4, 5), true, ((mkRat (4423) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [48, 31, 73, 24, 4, 80], ⟨areaIndex (0, 4, 6), true, ((mkRat (37421) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [50, 76, 30, 27, 4, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (173371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [50, 76, 30, 27, 41, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (836597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 81], ⟨areaIndex (0, 3, 6), false, ((mkRat (149501) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 82, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (441541) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 30, 76], ⟨areaIndex (3, 4, 8), true, ((mkRat (376407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 77, 81, 84], ⟨areaIndex (0, 4, 5), true, ((mkRat (18131) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 85, 87, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (179397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 87, 66, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (3441) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [8, 14, 9, 65, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (35373) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 85, 30, 4, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (87699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 87, 31, 4, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (30039) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [86, 92, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (30569) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 67, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (51489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 90, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (156203) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [95, 27, 38, 4, 14, 86, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (9371) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 86, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (24659) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 92], ⟨areaIndex (0, 3, 6), false, ((mkRat (373497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [73, 88, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (24457) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [30, 91, 96], ⟨areaIndex (0, 3, 8), true, ((mkRat (227909) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [89, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (18507) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (97989) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 93, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (77069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 99, 18, 78], ⟨areaIndex (3, 5, 6), true, ((mkRat (126627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [98, 104, 10, 88, 4, 92], ⟨areaIndex (0, 4, 5), true, ((mkRat (146517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 103, 11, 105, 4, 100], ⟨areaIndex (0, 3, 5), true, ((mkRat (5711) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 103, 11, 105, 41, 102], ⟨areaIndex (3, 4, 5), false, ((mkRat (629559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [83, 33, 101, 92, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (14209) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [107, 31, 104, 24, 4, 105], ⟨areaIndex (0, 4, 6), true, ((mkRat (38173) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [50, 94, 30, 27, 4, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (88641) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 109], ⟨areaIndex (0, 3, 6), false, ((mkRat (744497) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 110, 96], ⟨areaIndex (0, 3, 8), true, ((mkRat (228851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 106, 109, 111], ⟨areaIndex (0, 4, 5), true, ((mkRat (74149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 112, 113, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (184087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 113, 96, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (113033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 113, 31, 4, 107], ⟨areaIndex (0, 4, 6), true, ((mkRat (30591) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [102, 116, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (125727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 97, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (106127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 96, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (158097) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [119, 27, 38, 4, 14, 102, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (189723) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 102, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (198839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 116], ⟨areaIndex (0, 3, 6), false, ((mkRat (372117) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [102, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (115549) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [104, 114, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (201857) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [115, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (299033) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 118], ⟨areaIndex (3, 4, 8), true, ((mkRat (199127) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 117, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (311727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 124, 18, 108], ⟨areaIndex (3, 5, 6), true, ((mkRat (64007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [122, 128, 10, 114, 4, 116], ⟨areaIndex (0, 4, 5), true, ((mkRat (148689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 127, 11, 129, 4, 123], ⟨areaIndex (0, 3, 5), true, ((mkRat (46281) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 127, 11, 129, 41, 126], ⟨areaIndex (3, 4, 5), false, ((mkRat (624737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [83, 33, 125, 116, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (28469) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [131, 31, 128, 24, 4, 129], ⟨areaIndex (0, 4, 6), true, ((mkRat (77097) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 133], ⟨areaIndex (0, 3, 6), false, ((mkRat (148599) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 130, 133, 134], ⟨areaIndex (0, 4, 5), true, ((mkRat (7473) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 123, 135, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (185561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 135, 120, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (113721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 135, 31, 4, 131], ⟨areaIndex (0, 4, 6), true, ((mkRat (154309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [126, 138, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (31811) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 121, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (1067) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 120, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (15851) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [141, 27, 38, 4, 14, 126, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (190609) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 126, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (99737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 138], ⟨areaIndex (0, 3, 6), false, ((mkRat (4643) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [126, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (234247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [128, 136, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (16263) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [137, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (299721) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 140], ⟨areaIndex (3, 4, 8), true, ((mkRat (1997) 5000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 139, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (78311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 146, 18, 132], ⟨areaIndex (3, 5, 6), true, ((mkRat (64169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [144, 150, 10, 136, 4, 138], ⟨areaIndex (0, 4, 5), true, ((mkRat (74801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 149, 11, 151, 4, 145], ⟨areaIndex (0, 3, 5), true, ((mkRat (93397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 149, 11, 151, 41, 148], ⟨areaIndex (3, 4, 5), false, ((mkRat (9734) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [83, 33, 147, 138, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (28481) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [153, 31, 150, 24, 4, 151], ⟨areaIndex (0, 4, 6), true, ((mkRat (77383) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 155], ⟨areaIndex (0, 3, 6), false, ((mkRat (742423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 152, 155, 156], ⟨areaIndex (0, 4, 5), true, ((mkRat (75033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 145, 157, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (187061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 157, 142, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (4561) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 157, 31, 4, 153], ⟨areaIndex (0, 4, 6), true, ((mkRat (38709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [148, 160, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (25527) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 143, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (26733) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 142, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (158669) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [163, 27, 38, 4, 14, 148, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (190781) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 148, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (199589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 160], ⟨areaIndex (0, 3, 6), false, ((mkRat (742353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [148, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (11741) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [150, 158, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (408399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [159, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (12001) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (49983) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 161, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (62727) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 168, 18, 154], ⟨areaIndex (3, 5, 6), true, ((mkRat (16067) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [166, 172, 10, 158, 4, 160], ⟨areaIndex (0, 4, 5), true, ((mkRat (150153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 171, 11, 173, 4, 167], ⟨areaIndex (0, 3, 5), true, ((mkRat (187321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 171, 11, 173, 41, 170], ⟨areaIndex (3, 4, 5), false, ((mkRat (621953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [83, 33, 169, 160, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (22789) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [175, 31, 172, 24, 4, 173], ⟨areaIndex (0, 4, 6), true, ((mkRat (155103) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 177], ⟨areaIndex (0, 3, 6), false, ((mkRat (371043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 174, 177, 178], ⟨areaIndex (0, 4, 5), true, ((mkRat (150329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 167, 179, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (93711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 179, 164, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (57059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 179, 31, 4, 175], ⟨areaIndex (0, 4, 6), true, ((mkRat (15513) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [170, 182, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (127827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 165, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (53487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 164, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (158699) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [185, 27, 38, 4, 14, 170, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (95423) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 170, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (49909) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 182], ⟨areaIndex (0, 3, 6), false, ((mkRat (742059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [170, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (58763) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [172, 180, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (204479) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [181, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (150059) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 184], ⟨areaIndex (3, 4, 8), true, ((mkRat (99987) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 183, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (313827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 190, 18, 176], ⟨areaIndex (3, 5, 6), true, ((mkRat (128597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [188, 194, 10, 180, 4, 182], ⟨areaIndex (0, 4, 5), true, ((mkRat (75181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 193, 11, 195, 4, 189], ⟨areaIndex (0, 3, 5), true, ((mkRat (187527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [45, 193, 11, 195, 9, 186], ⟨areaIndex (0, 5, 9), true, ((mkRat (114137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 193, 11, 195, 41, 192], ⟨areaIndex (3, 4, 5), false, ((mkRat (310791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [83, 32, 197, 195, 2, 19, 23], ⟨areaIndex (2, 3, 5), true, ((mkRat (12621) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [83, 33, 191, 182, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (3561) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [198, 31, 194, 24, 4, 195], ⟨areaIndex (0, 4, 6), true, ((mkRat (155227) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 201], ⟨areaIndex (0, 3, 6), false, ((mkRat (370981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 196, 201, 202], ⟨areaIndex (0, 4, 5), true, ((mkRat (37607) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 189, 203, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (37513) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 203, 186, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (114153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 203, 31, 4, 198], ⟨areaIndex (0, 4, 6), true, ((mkRat (155237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [192, 206, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (127883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 187, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (106991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 186, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (158711) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [17, 3, 4, 16, 0, 199, 40], ⟨areaIndex (2, 4, 5), true, ((mkRat (30553) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [209, 27, 38, 4, 14, 192, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (190859) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 192, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (49911) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 206], ⟨areaIndex (0, 3, 6), false, ((mkRat (11593) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [192, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (117547) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [194, 204, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (204581) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [205, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (300153) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 208], ⟨areaIndex (3, 4, 8), true, ((mkRat (199991) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 207, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (313883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 215, 18, 200], ⟨areaIndex (3, 5, 6), true, ((mkRat (6431) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [213, 219, 10, 204, 4, 206], ⟨areaIndex (0, 4, 5), true, ((mkRat (150441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 218, 11, 220, 4, 214], ⟨areaIndex (0, 3, 5), true, ((mkRat (46897) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 218, 11, 220, 41, 217], ⟨areaIndex (3, 4, 5), false, ((mkRat (621441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [83, 33, 216, 206, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (56977) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [222, 31, 219, 24, 4, 220], ⟨areaIndex (0, 4, 6), true, ((mkRat (77637) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 224], ⟨areaIndex (0, 3, 6), false, ((mkRat (148383) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 221, 224, 225], ⟨areaIndex (0, 4, 5), true, ((mkRat (75231) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 214, 226, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (469) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 226, 211, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (114163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 226, 31, 4, 222], ⟨areaIndex (0, 4, 6), true, ((mkRat (155277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [217, 229, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (3997) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 212, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (53497) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 211, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (158713) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [232, 27, 38, 4, 14, 217, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (190863) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 217, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (6239) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 229], ⟨areaIndex (0, 3, 6), false, ((mkRat (92739) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [217, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (235111) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [219, 227, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (20461) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [228, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (300163) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 231], ⟨areaIndex (3, 4, 8), true, ((mkRat (99997) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 230, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (19619) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 237, 18, 223], ⟨areaIndex (3, 5, 6), true, ((mkRat (64313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [235, 241, 10, 227, 4, 229], ⟨areaIndex (0, 4, 5), true, ((mkRat (75233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 240, 11, 242, 4, 236], ⟨areaIndex (0, 3, 5), true, ((mkRat (23451) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 240, 11, 242, 41, 239], ⟨areaIndex (3, 4, 5), false, ((mkRat (310699) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 2, 3, false⟩, [83, 33, 238, 229, 2, 19, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (22791) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [244, 31, 241, 24, 4, 242], ⟨areaIndex (0, 4, 6), true, ((mkRat (155289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 246], ⟨areaIndex (0, 3, 6), false, ((mkRat (7419) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 243, 246, 247], ⟨areaIndex (0, 4, 5), true, ((mkRat (150473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 236, 248, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (46903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 248, 233, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (57083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [24, 248, 31, 4, 244], ⟨areaIndex (0, 4, 6), true, ((mkRat (15529) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [239, 251, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (127911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 9, 234, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (213991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [34, 233, 8, 38, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (79357) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [254, 27, 38, 4, 14, 239, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (11929) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [24, 41, 251], ⟨areaIndex (0, 3, 6), false, ((mkRat (741899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [239, 4, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (117557) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [241, 249, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (204619) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [250, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (150083) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 30, 253], ⟨areaIndex (3, 4, 8), true, ((mkRat (399991) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 252, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (313911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [39, 16, 3, 1, 258, 18, 245], ⟨areaIndex (3, 5, 6), true, ((mkRat (32157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [256, 262, 10, 249, 4, 251], ⟨areaIndex (0, 4, 5), true, ((mkRat (6019) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [45, 261, 11, 263, 4, 257], ⟨areaIndex (0, 3, 5), true, ((mkRat (93807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [45, 261, 11, 263, 41, 260], ⟨areaIndex (3, 4, 5), false, ((mkRat (310691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [83, 33, 259, 251, 254, 34, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (20061) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [265, 31, 262, 24, 4, 263], ⟨areaIndex (0, 4, 6), true, ((mkRat (77647) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [265, 31, 262, 24, 49, 51], ⟨areaIndex (3, 6, 7), false, ((mkRat (73687) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [50, 253, 30, 27, 4, 257], ⟨areaIndex (0, 3, 9), true, ((mkRat (35837) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 24, 267], ⟨areaIndex (0, 3, 6), false, ((mkRat (148379) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [29, 269, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (73037) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [4, 10, 264, 267, 270], ⟨areaIndex (0, 4, 5), true, ((mkRat (150477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 11, 257, 272, 45], ⟨areaIndex (0, 3, 5), true, ((mkRat (5863) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [9, 11, 272, 255, 45], ⟨areaIndex (0, 5, 9), true, ((mkRat (14271) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [260, 267, 24, 8, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (127913) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 38, 260, 14, 8, 29, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (199649) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [210, 3, 272], ⟨areaIndex (0, 2, 4), true, ((mkRat (365689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [262, 273, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (102311) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [274, 10, 37], ⟨areaIndex (0, 6, 9), true, ((mkRat (37521) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 29, 276], ⟨areaIndex (3, 4, 7), true, ((mkRat (385649) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [31, 275, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (313913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [45, 281, 11, 272, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (409977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [83, 33, 279, 267, 44, 14], ⟨areaIndex (0, 6, 7), false, ((mkRat (650147) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 277 (0, 2, 4) true, [((mkRat (-365689) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 8 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 280 (3, 4, 7) false, [((mkRat (-1385649) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 260 (3, 4, 8) false, [((mkRat (-1399991) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 17 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 281 (4, 5, 8) true, [((mkRat (-313913) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 275 (4, 6, 8) true, [((mkRat (-127913) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 276 (4, 7, 9) false, [((mkRat (-199649) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 31 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 282 (0, 4, 5) false, [((mkRat (409977) 1000000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 9 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 12 (0, 6, 8) false, [((mkRat (-279) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (3167) 10000), (mkRat (2641) 5000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 266, (mkRat (20061) 200000)⟩, ⟨.record 12, (mkRat (279) 1000)⟩, ⟨.record 271, (mkRat (73037) 200000)⟩, ⟨.record 268, (mkRat (73687) 125000)⟩, ⟨.record 278, (mkRat (102311) 250000)⟩, ⟨.record 283, (mkRat (650147) 1000000)⟩⟩, false, ⟨.record 270, (mkRat (148379) 200000)⟩⟩, [((mkRat (33051001) 25000000), [2, 6]), ((mkRat (-148379) 200000), [2, 8]), ((mkRat (-33051001) 25000000), [6, 9]), ((mkRat (-33051001) 25000000), [7]), ((mkRat (33051001) 25000000), [7, 8]), ((mkRat (148379) 200000), [9])]⟩],
    [⟨0, 2, true, ((mkRat (101881) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (365689) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (8809) 31250))⟩,
    ⟨2, 10, true, ((mkRat (378911) 500000))⟩,
    ⟨3, 3, true, ((mkRat (1929) 20000))⟩,
    ⟨4, 1, false, ((mkRat (113951) 125000))⟩,
    ⟨5, 10, false, ((mkRat (880701) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (66087) 125000))⟩,
    ⟨7, 11, true, ((mkRat (663151) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (96403) 100000))⟩,
    ⟨9, 9, false, ((mkRat (110177) 125000))⟩,
    ⟨10, 0, true, ((mkRat (5309) 12500))⟩,
    ⟨11, 5, false, ((mkRat (599729) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (418449) 500000))⟩,
    ⟨13, 8, true, ((mkRat (874051) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (66133) 200000))⟩,
    ⟨15, 13, false, ((mkRat (139289) 200000))⟩,
    ⟨16, 12, false, ((mkRat (34921) 40000))⟩,
    ⟨17, 4, true, ((mkRat (178711) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (29551) 125000))⟩,
    ⟨19, 5, true, ((mkRat (240163) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (289517) 500000))⟩,
    ⟨21, 12, true, ((mkRat (181473) 250000))⟩,
    ⟨22, 7, true, ((mkRat (494803) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (20007) 50000))⟩,
    ⟨24, 6, false, ((mkRat (22447) 40000))⟩,
    ⟨0, 2, true, ((mkRat (102017) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (281537) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (18949) 25000))⟩,
    ⟨3, 3, true, ((mkRat (9647) 100000))⟩,
    ⟨4, 1, false, ((mkRat (22787) 25000))⟩,
    ⟨5, 10, false, ((mkRat (440339) 500000))⟩,
    ⟨6, 9, true, ((mkRat (528841) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (82913) 125000))⟩,
    ⟨8, 0, false, ((mkRat (192711) 200000))⟩,
    ⟨10, 0, true, ((mkRat (8513) 20000))⟩,
    ⟨10, 1, true, ((mkRat (366603) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (599707) 1000000))⟩,
    ⟨13, 8, true, ((mkRat (87433) 100000))⟩,
    ⟨14, 13, true, ((mkRat (165571) 500000))⟩,
    ⟨15, 13, false, ((mkRat (348213) 500000))⟩,
    ⟨16, 12, false, ((mkRat (174561) 200000))⟩,
    ⟨17, 4, true, ((mkRat (89483) 500000))⟩,
    ⟨18, 6, true, ((mkRat (59143) 250000))⟩,
    ⟨19, 5, true, ((mkRat (240393) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (578817) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (145189) 200000))⟩,
    ⟨22, 7, true, ((mkRat (494981) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (400127) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (102031) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (281437) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (189497) 250000))⟩,
    ⟨3, 3, true, ((mkRat (96517) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (911247) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (528877) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (132669) 200000))⟩,
    ⟨8, 0, false, ((mkRat (96343) 100000))⟩,
    ⟨9, 9, false, ((mkRat (440701) 500000))⟩,
    ⟨10, 0, true, ((mkRat (13317) 31250))⟩,
    ⟨10, 1, true, ((mkRat (91773) 250000))⟩,
    ⟨11, 5, false, ((mkRat (599683) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (10461) 12500))⟩,
    ⟨13, 8, true, ((mkRat (43723) 50000))⟩,
    ⟨14, 13, true, ((mkRat (41423) 125000))⟩,
    ⟨15, 13, false, ((mkRat (1741) 2500))⟩,
    ⟨16, 12, false, ((mkRat (872701) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (89541) 500000))⟩,
    ⟨18, 6, true, ((mkRat (118339) 500000))⟩,
    ⟨19, 5, true, ((mkRat (30061) 125000))⟩,
    ⟨20, 4, false, ((mkRat (463) 800))⟩,
    ⟨21, 12, true, ((mkRat (22687) 31250))⟩,
    ⟨22, 7, true, ((mkRat (15471) 31250))⟩,
    ⟨23, 2, false, ((mkRat (80019) 200000))⟩],
    [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]⟩⟩

def bittt_node_rpmpmmpmmmpStage0Input : Box := [((mkRat (42109) 100000), 1), ((mkRat (22109) 62500), (mkRat (228387) 250000)), ((mkRat (101771) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (141537) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]

def bittt_node_rpmpmmpmmmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpmmmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmpStage0Facts1 : List SFact := bittt_node_rpmpmmpmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage0Facts0
theorem bittt_node_rpmpmmpmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts0 bittt_node_rpmpmmpmmmpStage0SignData1 = some bittt_node_rpmpmmpmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmpStage0Facts2 : List SFact := bittt_node_rpmpmmpmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage0Facts1
theorem bittt_node_rpmpmmpmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts1 bittt_node_rpmpmmpmmmpStage0SignData2 = some bittt_node_rpmpmmpmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmpStage0Facts3 : List SFact := bittt_node_rpmpmmpmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage0Facts2
theorem bittt_node_rpmpmmpmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts2 bittt_node_rpmpmmpmmmpStage0SignData3 = some bittt_node_rpmpmmpmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmpStage0Facts4 : List SFact := bittt_node_rpmpmmpmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage0Facts3
theorem bittt_node_rpmpmmpmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts3 bittt_node_rpmpmmpmmmpStage0SignData4 = some bittt_node_rpmpmmpmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmmmpStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmpStage0Facts5 : List SFact := bittt_node_rpmpmmpmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage0Facts4
theorem bittt_node_rpmpmmpmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts4 bittt_node_rpmpmmpmmmpStage0SignData5 = some bittt_node_rpmpmmpmmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmmmpStage0.signs.drop 40).take 2
def bittt_node_rpmpmmpmmmpStage0Facts6 : List SFact := bittt_node_rpmpmmpmmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage0Facts5
theorem bittt_node_rpmpmmpmmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts5 bittt_node_rpmpmmpmmmpStage0SignData6 = some bittt_node_rpmpmmpmmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts0 bittt_node_rpmpmmpmmmpStage0.signs = some bittt_node_rpmpmmpmmmpStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmmmpStage0SignData1 ++ (bittt_node_rpmpmmpmmmpStage0SignData2 ++ (bittt_node_rpmpmmpmmmpStage0SignData3 ++ (bittt_node_rpmpmmpmmmpStage0SignData4 ++ (bittt_node_rpmpmmpmmmpStage0SignData5 ++ (bittt_node_rpmpmmpmmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts0 steps = some bittt_node_rpmpmmpmmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage0Signs5_checked (bittt_node_rpmpmmpmmmpStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.area.seeds (48,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Seeds_checked : bittt_node_rpmpmmpmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpStage0Seeds0_checked, bittt_node_rpmpmmpmmmpStage0Seeds1_checked, bittt_node_rpmpmmpmmmpStage0Seeds2_checked, bittt_node_rpmpmmpmmmpStage0Seeds3_checked, bittt_node_rpmpmmpmmmpStage0Seeds4_checked, bittt_node_rpmpmmpmmmpStage0Seeds5_checked, bittt_node_rpmpmmpmmmpStage0Seeds6_checked]

def bittt_node_rpmpmmpmmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (100459890287) 113375000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (13854806961) 45350000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (75307984727) 500000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (228387) 250000))⟩,
    ⟨14, false, ((mkRat (141537) 500000))⟩,
    ⟨34, false, ((mkRat (990535297) 1000000000))⟩,
    ⟨37, false, ((mkRat (396602928061) 500000000000))⟩,
    ⟨38, false, ((mkRat (923125545043) 1000000000000))⟩,
    ⟨47, false, ((mkRat (59439463) 62500000))⟩,
    ⟨48, false, ((mkRat (819428441) 1000000000))⟩,
    ⟨49, false, ((mkRat (422101317) 500000000))⟩,
    ⟨68, false, ((mkRat (23402868767) 40000000000))⟩,
    ⟨345, false, ((mkRat (641608337859) 1000000000000))⟩,
    ⟨347, false, ((mkRat (707624167) 1000000000))⟩,
    ⟨348, false, ((mkRat (141525859469) 200000000000))⟩,
    ⟨357, false, ((mkRat (1027498377) 1600000000))⟩,
    ⟨36, false, ((mkRat (100567) 125000))⟩,
    ⟨489, false, ((mkRat (52163) 100000))⟩,
    ⟨45, true, ((mkRat (14147) 125000))⟩,
    ⟨35, true, ((mkRat (3569) 25000))⟩,
    ⟨36, true, ((mkRat (21023) 62500))⟩,
    ⟨45, true, ((mkRat (125097) 1000000))⟩,
    ⟨89, true, ((mkRat (13573) 100000))⟩,
    ⟨39, true, ((mkRat (39151) 250000))⟩,
    ⟨46, true, ((mkRat (146569) 1000000))⟩,
    ⟨468, true, ((mkRat (53221) 500000))⟩,
    ⟨348, true, ((mkRat (72561) 250000))⟩,
    ⟨489, true, ((mkRat (13573) 100000))⟩,
    ⟨78, true, ((mkRat (14793) 100000))⟩,
    ⟨89, true, ((mkRat (174041) 1000000))⟩,
    ⟨479, true, ((mkRat (7537) 40000))⟩,
    ⟨13, false, ((mkRat (99461) 100000))⟩,
    ⟨36, false, ((mkRat (750967) 1000000))⟩,
    ⟨38, true, ((mkRat (84729) 200000))⟩,
    ⟨348, true, ((mkRat (32173) 100000))⟩,
    ⟨458, true, ((mkRat (146221) 500000))⟩,
    ⟨356, true, ((mkRat (4711) 40000))⟩,
    ⟨468, true, ((mkRat (28191) 250000))⟩,
    ⟨45, true, ((mkRat (34399) 250000))⟩,
    ⟨489, true, ((mkRat (95141) 500000))⟩,
    ⟨35, true, ((mkRat (85851) 500000))⟩,
    ⟨236, true, ((mkRat (112617) 1000000))⟩,
    ⟨68, false, ((mkRat (278337) 500000))⟩,
    ⟨45, true, ((mkRat (35107) 250000))⟩,
    ⟨46, true, ((mkRat (148791) 1000000))⟩,
    ⟨39, true, ((mkRat (17213) 100000))⟩,
    ⟨49, false, ((mkRat (837867) 1000000))⟩,
    ⟨36, false, ((mkRat (149749) 200000))⟩,
    ⟨38, true, ((mkRat (439171) 1000000))⟩,
    ⟨348, true, ((mkRat (188141) 500000))⟩,
    ⟨45, true, ((mkRat (144179) 1000000))⟩,
    ⟨35, true, ((mkRat (177837) 1000000))⟩,
    ⟨59, true, ((mkRat (109387) 1000000))⟩,
    ⟨89, true, ((mkRat (87907) 500000))⟩,
    ⟨39, true, ((mkRat (174171) 1000000))⟩,
    ⟨46, true, ((mkRat (74667) 500000))⟩,
    ⟨468, true, ((mkRat (121887) 1000000))⟩,
    ⟨489, true, ((mkRat (41073) 200000))⟩,
    ⟨78, true, ((mkRat (38769) 250000))⟩,
    ⟨89, true, ((mkRat (11643) 62500))⟩,
    ⟨479, true, ((mkRat (197093) 1000000))⟩,
    ⟨36, false, ((mkRat (374101) 500000))⟩,
    ⟨36, true, ((mkRat (97153) 250000))⟩,
    ⟨38, true, ((mkRat (453459) 1000000))⟩,
    ⟨69, true, ((mkRat (295387) 1000000))⟩,
    ⟨348, true, ((mkRat (78273) 200000))⟩,
    ⟨458, true, ((mkRat (307887) 1000000))⟩,
    ⟨356, true, ((mkRat (12509) 100000))⟩,
    ⟨45, true, ((mkRat (145633) 1000000))⟩,
    ⟨35, true, ((mkRat (45289) 250000))⟩,
    ⟨345, false, ((mkRat (316259) 500000))⟩,
    ⟨236, true, ((mkRat (3541) 31250))⟩,
    ⟨46, true, ((mkRat (75847) 500000))⟩,
    ⟨39, true, ((mkRat (176049) 1000000))⟩,
    ⟨36, false, ((mkRat (372921) 500000))⟩,
    ⟨38, true, ((mkRat (455337) 1000000))⟩,
    ⟨45, true, ((mkRat (147331) 1000000))⟩,
    ⟨35, true, ((mkRat (182433) 1000000))⟩,
    ⟨59, true, ((mkRat (56129) 500000))⟩,
    ⟨46, true, ((mkRat (18993) 125000))⟩,
    ⟨468, true, ((mkRat (15649) 125000))⟩,
    ⟨489, true, ((mkRat (21169) 100000))⟩,
    ⟨78, true, ((mkRat (9809) 62500))⟩,
    ⟨89, true, ((mkRat (47129) 250000))⟩,
    ⟨479, true, ((mkRat (198613) 1000000))⟩,
    ⟨36, false, ((mkRat (93199) 125000))⟩,
    ⟨38, true, ((mkRat (458021) 1000000))⟩,
    ⟨36, true, ((mkRat (400523) 1000000))⟩,
    ⟨69, true, ((mkRat (149129) 500000))⟩,
    ⟨348, true, ((mkRat (39769) 100000))⟩,
    ⟨458, true, ((mkRat (38899) 125000))⟩,
    ⟨356, true, ((mkRat (126373) 1000000))⟩,
    ⟨45, true, ((mkRat (73851) 500000))⟩,
    ⟨35, true, ((mkRat (183123) 1000000))⟩,
    ⟨345, false, ((mkRat (627889) 1000000))⟩,
    ⟨236, true, ((mkRat (113509) 1000000))⟩,
    ⟨46, true, ((mkRat (153119) 1000000))⟩,
    ⟨39, true, ((mkRat (22081) 125000))⟩,
    ⟨36, false, ((mkRat (744417) 1000000))⟩,
    ⟨38, true, ((mkRat (114541) 250000))⟩,
    ⟨45, true, ((mkRat (29673) 200000))⟩,
    ⟨35, true, ((mkRat (183519) 1000000))⟩,
    ⟨59, true, ((mkRat (112897) 1000000))⟩,
    ⟨46, true, ((mkRat (153217) 1000000))⟩,
    ⟨468, true, ((mkRat (126673) 1000000))⟩,
    ⟨489, true, ((mkRat (212799) 1000000))⟩,
    ⟨78, true, ((mkRat (157341) 1000000))⟩,
    ⟨89, true, ((mkRat (189399) 1000000))⟩,
    ⟨479, true, ((mkRat (797) 4000))⟩,
    ⟨36, false, ((mkRat (744319) 1000000))⟩,
    ⟨38, true, ((mkRat (232173) 500000))⟩,
    ⟨36, true, ((mkRat (100723) 250000))⟩,
    ⟨69, true, ((mkRat (298897) 1000000))⟩,
    ⟨348, true, ((mkRat (398799) 1000000))⟩,
    ⟨458, true, ((mkRat (312673) 1000000))⟩,
    ⟨356, true, ((mkRat (25327) 200000))⟩,
    ⟨45, true, ((mkRat (14849) 100000))⟩,
    ⟨35, true, ((mkRat (18471) 100000))⟩,
    ⟨345, false, ((mkRat (626353) 1000000))⟩,
    ⟨236, true, ((mkRat (113553) 1000000))⟩,
    ⟨46, true, ((mkRat (38403) 250000))⟩,
    ⟨36, false, ((mkRat (185981) 250000))⟩,
    ⟨45, true, ((mkRat (9307) 62500))⟩,
    ⟨35, true, ((mkRat (184949) 1000000))⟩,
    ⟨59, true, ((mkRat (113183) 1000000))⟩,
    ⟨46, true, ((mkRat (76837) 500000))⟩,
    ⟨468, true, ((mkRat (127029) 1000000))⟩,
    ⟨489, true, ((mkRat (13329) 62500))⟩,
    ⟨78, true, ((mkRat (78749) 500000))⟩,
    ⟨89, true, ((mkRat (94783) 500000))⟩,
    ⟨479, true, ((mkRat (99681) 500000))⟩,
    ⟨36, false, ((mkRat (371931) 500000))⟩,
    ⟨38, true, ((mkRat (93091) 200000))⟩,
    ⟨36, true, ((mkRat (50573) 125000))⟩,
    ⟨69, true, ((mkRat (299183) 1000000))⟩,
    ⟨348, true, ((mkRat (12477) 31250))⟩,
    ⟨458, true, ((mkRat (313029) 1000000))⟩,
    ⟨356, true, ((mkRat (126811) 1000000))⟩,
    ⟨45, true, ((mkRat (148989) 1000000))⟩,
    ⟨35, true, ((mkRat (92597) 500000))⟩,
    ⟨345, false, ((mkRat (312711) 500000))⟩,
    ⟨236, true, ((mkRat (113573) 1000000))⟩,
    ⟨46, true, ((mkRat (30783) 200000))⟩,
    ⟨36, false, ((mkRat (743621) 1000000))⟩,
    ⟨45, true, ((mkRat (37287) 250000))⟩,
    ⟨35, true, ((mkRat (46321) 250000))⟩,
    ⟨59, true, ((mkRat (28317) 250000))⟩,
    ⟨46, true, ((mkRat (76969) 500000))⟩,
    ⟨468, true, ((mkRat (127207) 1000000))⟩,
    ⟨489, true, ((mkRat (106673) 500000))⟩,
    ⟨78, true, ((mkRat (19691) 125000))⟩,
    ⟨89, true, ((mkRat (189631) 1000000))⟩,
    ⟨479, true, ((mkRat (12463) 62500))⟩,
    ⟨36, false, ((mkRat (371799) 500000))⟩,
    ⟨38, true, ((mkRat (1456) 3125))⟩,
    ⟨36, true, ((mkRat (81019) 200000))⟩,
    ⟨69, true, ((mkRat (74817) 250000))⟩,
    ⟨348, true, ((mkRat (199673) 500000))⟩,
    ⟨458, true, ((mkRat (313207) 1000000))⟩,
    ⟨356, true, ((mkRat (25373) 200000))⟩,
    ⟨45, true, ((mkRat (149177) 1000000))⟩,
    ⟨35, true, ((mkRat (37077) 200000))⟩,
    ⟨59, true, ((mkRat (56643) 500000))⟩,
    ⟨345, false, ((mkRat (9767) 15625))⟩,
    ⟨235, true, ((mkRat (10079) 100000))⟩,
    ⟨236, true, ((mkRat (113579) 1000000))⟩,
    ⟨46, true, ((mkRat (6161) 40000))⟩,
    ⟨36, false, ((mkRat (743511) 1000000))⟩,
    ⟨45, true, ((mkRat (149237) 1000000))⟩,
    ⟨35, true, ((mkRat (185419) 1000000))⟩,
    ⟨59, true, ((mkRat (1133) 10000))⟩,
    ⟨46, true, ((mkRat (77017) 500000))⟩,
    ⟨468, true, ((mkRat (127259) 1000000))⟩,
    ⟨489, true, ((mkRat (10669) 50000))⟩,
    ⟨78, true, ((mkRat (7877) 50000))⟩,
    ⟨245, true, ((mkRat (29591) 250000))⟩,
    ⟨89, true, ((mkRat (189643) 1000000))⟩,
    ⟨479, true, ((mkRat (199417) 1000000))⟩,
    ⟨36, false, ((mkRat (371751) 500000))⟩,
    ⟨38, true, ((mkRat (233001) 500000))⟩,
    ⟨36, true, ((mkRat (101321) 250000))⟩,
    ⟨69, true, ((mkRat (2993) 10000))⟩,
    ⟨348, true, ((mkRat (19969) 50000))⟩,
    ⟨458, true, ((mkRat (313259) 1000000))⟩,
    ⟨356, true, ((mkRat (25377) 200000))⟩,
    ⟨45, true, ((mkRat (2332) 15625))⟩,
    ⟨35, true, ((mkRat (185441) 1000000))⟩,
    ⟨345, false, ((mkRat (312481) 500000))⟩,
    ⟨236, true, ((mkRat (113581) 1000000))⟩,
    ⟨46, true, ((mkRat (77033) 500000))⟩,
    ⟨36, false, ((mkRat (74347) 100000))⟩,
    ⟨45, true, ((mkRat (149267) 1000000))⟩,
    ⟨35, true, ((mkRat (185451) 1000000))⟩,
    ⟨59, true, ((mkRat (11331) 100000))⟩,
    ⟨46, true, ((mkRat (154069) 1000000))⟩,
    ⟨468, true, ((mkRat (63639) 500000))⟩,
    ⟨489, true, ((mkRat (106693) 500000))⟩,
    ⟨78, true, ((mkRat (78771) 500000))⟩,
    ⟨89, true, ((mkRat (11853) 62500))⟩,
    ⟨479, true, ((mkRat (9971) 50000))⟩,
    ⟨36, false, ((mkRat (743467) 1000000))⟩,
    ⟨38, true, ((mkRat (116509) 250000))⟩,
    ⟨36, true, ((mkRat (50667) 125000))⟩,
    ⟨69, true, ((mkRat (29931) 100000))⟩,
    ⟨348, true, ((mkRat (199693) 500000))⟩,
    ⟨458, true, ((mkRat (156639) 500000))⟩,
    ⟨356, true, ((mkRat (126891) 1000000))⟩,
    ⟨45, true, ((mkRat (149271) 1000000))⟩,
    ⟨35, true, ((mkRat (9273) 50000))⟩,
    ⟨345, false, ((mkRat (312461) 500000))⟩,
    ⟨236, true, ((mkRat (56791) 500000))⟩,
    ⟨46, true, ((mkRat (963) 6250))⟩,
    ⟨39, true, ((mkRat (88851) 500000))⟩,
    ⟨36, false, ((mkRat (23233) 31250))⟩,
    ⟨37, true, ((mkRat (181851) 500000))⟩,
    ⟨45, true, ((mkRat (149277) 1000000))⟩,
    ⟨35, true, ((mkRat (185463) 1000000))⟩,
    ⟨59, true, ((mkRat (113313) 1000000))⟩,
    ⟨46, true, ((mkRat (154081) 1000000))⟩,
    ⟨468, true, ((mkRat (31821) 250000))⟩,
    ⟨489, true, ((mkRat (53347) 250000))⟩,
    ⟨78, true, ((mkRat (157543) 1000000))⟩,
    ⟨89, true, ((mkRat (189649) 1000000))⟩,
    ⟨479, true, ((mkRat (199421) 1000000))⟩,
    ⟨36, false, ((mkRat (148691) 200000))⟩,
    ⟨38, true, ((mkRat (233021) 500000))⟩,
    ⟨36, true, ((mkRat (202677) 500000))⟩,
    ⟨69, true, ((mkRat (299313) 1000000))⟩,
    ⟨347, true, ((mkRat (385421) 1000000))⟩,
    ⟨348, true, ((mkRat (99847) 250000))⟩,
    ⟨458, true, ((mkRat (78321) 250000))⟩,
    ⟨356, true, ((mkRat (126893) 1000000))⟩,
    ⟨45, true, ((mkRat (149279) 1000000))⟩,
    ⟨35, true, ((mkRat (92733) 500000))⟩,
    ⟨345, false, ((mkRat (156227) 250000))⟩,
    ⟨678, true, ((mkRat (25041) 250000))⟩,
    ⟨46, true, ((mkRat (38521) 250000))⟩,
    ⟨367, false, ((mkRat (9259) 15625))⟩,
    ⟨36, false, ((mkRat (185863) 250000))⟩,
    ⟨36, true, ((mkRat (405359) 1000000))⟩,
    ⟨45, true, ((mkRat (933) 6250))⟩,
    ⟨59, true, ((mkRat (56657) 500000))⟩,
    ⟨468, true, ((mkRat (63643) 500000))⟩,
    ⟨489, true, ((mkRat (213389) 1000000))⟩,
    ⟨24, true, ((mkRat (90161) 250000))⟩,
    ⟨69, true, ((mkRat (149657) 500000))⟩,
    ⟨348, true, ((mkRat (399389) 1000000))⟩,
    ⟨458, true, ((mkRat (156643) 500000))⟩,
    ⟨45, false, ((mkRat (413143) 1000000))⟩,
    ⟨67, false, ((mkRat (653473) 1000000))⟩]
theorem bittt_node_rpmpmmpmmmpStage0Records_eq : bittt_node_rpmpmmpmmmpStage0Records = bittt_node_rpmpmmpmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmpStage0Area0_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area1_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area2_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area3_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area4_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area5_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area6_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area7_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area8_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area9_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area10_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area11_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area12_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area13_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area14_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area15_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area16_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area17_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area18_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area19_checked :
    bittt_node_rpmpmmpmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records (228,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Area_checked :
    bittt_node_rpmpmmpmmmpStage0.area.check .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 6)] bittt_node_rpmpmmpmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpStage0Area0_checked, bittt_node_rpmpmmpmmmpStage0Area1_checked, bittt_node_rpmpmmpmmmpStage0Area2_checked, bittt_node_rpmpmmpmmmpStage0Area3_checked, bittt_node_rpmpmmpmmmpStage0Area4_checked, bittt_node_rpmpmmpmmmpStage0Area5_checked, bittt_node_rpmpmmpmmmpStage0Area6_checked, bittt_node_rpmpmmpmmmpStage0Area7_checked, bittt_node_rpmpmmpmmmpStage0Area8_checked, bittt_node_rpmpmmpmmmpStage0Area9_checked, bittt_node_rpmpmmpmmmpStage0Area10_checked, bittt_node_rpmpmmpmmmpStage0Area11_checked, bittt_node_rpmpmmpmmmpStage0Area12_checked, bittt_node_rpmpmmpmmmpStage0Area13_checked, bittt_node_rpmpmmpmmmpStage0Area14_checked, bittt_node_rpmpmmpmmmpStage0Area15_checked, bittt_node_rpmpmmpmmmpStage0Area16_checked, bittt_node_rpmpmmpmmmpStage0Area17_checked, bittt_node_rpmpmmpmmmpStage0Area18_checked, bittt_node_rpmpmmpmmmpStage0Area19_checked]

theorem bittt_node_rpmpmmpmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Factors_checked : bittt_node_rpmpmmpmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpStage0Factors0_checked, bittt_node_rpmpmmpmmmpStage0Factors1_checked, bittt_node_rpmpmmpmmmpStage0Factors2_checked, bittt_node_rpmpmmpmmmpStage0Factors3_checked]

def bittt_node_rpmpmmpmmmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox1 : Box := [((mkRat (42109) 100000), (mkRat (99461) 100000)), ((mkRat (90161) 250000), (mkRat (228387) 250000)), ((mkRat (509) 5000), (mkRat (91249) 226750)), ((mkRat (93503) 1000000), (mkRat (141527) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (32909) 62500), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (176161) 200000)), ((mkRat (659963) 1000000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0CutData1 = some bittt_node_rpmpmmpmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox2 : Box := [((mkRat (42109) 100000), (mkRat (120683) 125000)), ((mkRat (90161) 250000), (mkRat (913463) 1000000)), ((mkRat (509) 5000), (mkRat (91249) 226750)), ((mkRat (93503) 1000000), (mkRat (141527) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (60257) 100000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (419333) 500000)), ((mkRat (436009) 500000), 1), ((mkRat (8234) 15625), (mkRat (27561) 31250)), ((mkRat (755367) 1000000), (mkRat (880793) 1000000)), ((mkRat (1321) 2000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox1 bittt_node_rpmpmmpmmmpStage0CutData2 = some bittt_node_rpmpmmpmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData3 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox3 : Box := [((mkRat (421547) 1000000), (mkRat (120683) 125000)), ((mkRat (362639) 1000000), (mkRat (913463) 1000000)), ((mkRat (509) 5000), (mkRat (91249) 226750)), ((mkRat (93503) 1000000), (mkRat (141527) 500000)), ((mkRat (283) 1600), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (602071) 1000000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (209581) 250000)), ((mkRat (436009) 500000), 1), ((mkRat (8234) 15625), (mkRat (440937) 500000)), ((mkRat (755367) 1000000), (mkRat (880793) 1000000)), ((mkRat (1321) 2000), 1), ((mkRat (45283) 62500), (mkRat (874731) 1000000)), ((mkRat (164131) 500000), (mkRat (10908) 15625))]
theorem bittt_node_rpmpmmpmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox2 bittt_node_rpmpmmpmmmpStage0CutData3 = some bittt_node_rpmpmmpmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData4 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox4 : Box := [((mkRat (421547) 1000000), (mkRat (120683) 125000)), ((mkRat (362639) 1000000), (mkRat (913463) 1000000)), ((mkRat (509) 5000), (mkRat (91249) 226750)), ((mkRat (93503) 1000000), (mkRat (141527) 500000)), ((mkRat (88527) 500000), (mkRat (146069) 250000)), ((mkRat (7441) 31250), (mkRat (602071) 1000000)), ((mkRat (46557) 200000), (mkRat (562957) 1000000)), ((mkRat (19647) 40000), (mkRat (209581) 250000)), ((mkRat (872097) 1000000), 1), ((mkRat (8234) 15625), (mkRat (440937) 500000)), ((mkRat (755367) 1000000), (mkRat (880793) 1000000)), ((mkRat (1321) 2000), 1), ((mkRat (45283) 62500), (mkRat (218657) 250000)), ((mkRat (65703) 200000), (mkRat (697781) 1000000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox3 bittt_node_rpmpmmpmmmpStage0CutData4 = some bittt_node_rpmpmmpmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData5 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox5 : Box := [((mkRat (421547) 1000000), (mkRat (120683) 125000)), ((mkRat (362639) 1000000), (mkRat (913463) 1000000)), ((mkRat (509) 5000), (mkRat (91249) 226750)), ((mkRat (93503) 1000000), (mkRat (141527) 500000)), ((mkRat (88527) 500000), (mkRat (291781) 500000)), ((mkRat (119179) 500000), (mkRat (602071) 1000000)), ((mkRat (116649) 500000), (mkRat (562957) 1000000)), ((mkRat (122927) 250000), (mkRat (209581) 250000)), ((mkRat (872097) 1000000), 1), ((mkRat (8234) 15625), (mkRat (440937) 500000)), ((mkRat (755367) 1000000), (mkRat (880793) 1000000)), ((mkRat (1321) 2000), 1), ((mkRat (724717) 1000000), (mkRat (218657) 250000)), ((mkRat (65703) 200000), (mkRat (697781) 1000000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox4 bittt_node_rpmpmmpmmmpStage0CutData5 = some bittt_node_rpmpmmpmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData6 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox6 : Box := [((mkRat (421547) 1000000), (mkRat (120683) 125000)), ((mkRat (362639) 1000000), (mkRat (913463) 1000000)), ((mkRat (10181) 100000), (mkRat (40209) 100000)), ((mkRat (93503) 1000000), (mkRat (141403) 500000)), ((mkRat (88527) 500000), (mkRat (291781) 500000)), ((mkRat (119179) 500000), (mkRat (602071) 1000000)), ((mkRat (116649) 500000), (mkRat (281323) 500000)), ((mkRat (122927) 250000), (mkRat (209581) 250000)), ((mkRat (872097) 1000000), 1), ((mkRat (8234) 15625), (mkRat (440937) 500000)), ((mkRat (377879) 500000), (mkRat (880793) 1000000)), ((mkRat (1321) 2000), 1), ((mkRat (724717) 1000000), (mkRat (218657) 250000)), ((mkRat (65703) 200000), (mkRat (697781) 1000000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox5 bittt_node_rpmpmmpmmmpStage0CutData6 = some bittt_node_rpmpmmpmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData7 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox7 : Box := [((mkRat (421547) 1000000), (mkRat (120683) 125000)), ((mkRat (362639) 1000000), (mkRat (456677) 500000)), ((mkRat (10181) 100000), (mkRat (40209) 100000)), ((mkRat (48163) 500000), (mkRat (141403) 500000)), ((mkRat (88527) 500000), (mkRat (291781) 500000)), ((mkRat (119179) 500000), (mkRat (602071) 1000000)), ((mkRat (116649) 500000), (mkRat (281323) 500000)), ((mkRat (122927) 250000), (mkRat (209581) 250000)), ((mkRat (872097) 1000000), 1), ((mkRat (264157) 500000), (mkRat (440937) 500000)), ((mkRat (377879) 500000), (mkRat (44039) 50000)), ((mkRat (662267) 1000000), 1), ((mkRat (724717) 1000000), (mkRat (218657) 250000)), ((mkRat (65703) 200000), (mkRat (697781) 1000000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox6 bittt_node_rpmpmmpmmmpStage0CutData7 = some bittt_node_rpmpmmpmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData8 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox8 : Box := [((mkRat (421981) 1000000), (mkRat (965161) 1000000)), ((mkRat (363077) 1000000), (mkRat (456677) 500000)), ((mkRat (10181) 100000), (mkRat (40209) 100000)), ((mkRat (48163) 500000), (mkRat (141403) 500000)), ((mkRat (88527) 500000), (mkRat (291781) 500000)), ((mkRat (119179) 500000), (mkRat (75079) 125000)), ((mkRat (116649) 500000), (mkRat (281323) 500000)), ((mkRat (122927) 250000), (mkRat (209581) 250000)), ((mkRat (872097) 1000000), 1), ((mkRat (264157) 500000), (mkRat (881447) 1000000)), ((mkRat (377879) 500000), (mkRat (44039) 50000)), ((mkRat (662267) 1000000), 1), ((mkRat (724717) 1000000), (mkRat (218657) 250000)), ((mkRat (65703) 200000), (mkRat (697781) 1000000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox7 bittt_node_rpmpmmpmmmpStage0CutData8 = some bittt_node_rpmpmmpmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData9 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox9 : Box := [((mkRat (421981) 1000000), (mkRat (965161) 1000000)), ((mkRat (363077) 1000000), (mkRat (456677) 500000)), ((mkRat (10181) 100000), (mkRat (40209) 100000)), ((mkRat (48163) 500000), (mkRat (141403) 500000)), ((mkRat (88527) 500000), (mkRat (291781) 500000)), ((mkRat (119179) 500000), (mkRat (75079) 125000)), ((mkRat (116649) 500000), (mkRat (281323) 500000)), ((mkRat (122927) 250000), (mkRat (41887) 50000)), ((mkRat (218113) 250000), 1), ((mkRat (264157) 500000), (mkRat (881447) 1000000)), ((mkRat (377879) 500000), (mkRat (44039) 50000)), ((mkRat (662267) 1000000), 1), ((mkRat (724717) 1000000), (mkRat (874179) 1000000)), ((mkRat (164667) 500000), (mkRat (174221) 250000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox8 bittt_node_rpmpmmpmmmpStage0CutData9 = some bittt_node_rpmpmmpmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData10 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox10 : Box := [((mkRat (421981) 1000000), (mkRat (965161) 1000000)), ((mkRat (363077) 1000000), (mkRat (456677) 500000)), ((mkRat (10181) 100000), (mkRat (40209) 100000)), ((mkRat (48163) 500000), (mkRat (141403) 500000)), ((mkRat (11087) 62500), (mkRat (291503) 500000)), ((mkRat (23897) 100000), (mkRat (75079) 125000)), ((mkRat (2357) 10000), (mkRat (281323) 500000)), ((mkRat (122927) 250000), (mkRat (41887) 50000)), ((mkRat (218113) 250000), 1), ((mkRat (264157) 500000), (mkRat (881447) 1000000)), ((mkRat (377879) 500000), (mkRat (44039) 50000)), ((mkRat (662267) 1000000), 1), ((mkRat (725723) 1000000), (mkRat (874179) 1000000)), ((mkRat (164667) 500000), (mkRat (174221) 250000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox9 bittt_node_rpmpmmpmmmpStage0CutData10 = some bittt_node_rpmpmmpmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData11 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox11 : Box := [((mkRat (421981) 1000000), (mkRat (965161) 1000000)), ((mkRat (363077) 1000000), (mkRat (456677) 500000)), ((mkRat (50911) 500000), (mkRat (200111) 500000)), ((mkRat (48163) 500000), (mkRat (17627) 62500)), ((mkRat (11087) 62500), (mkRat (291503) 500000)), ((mkRat (23897) 100000), (mkRat (75079) 125000)), ((mkRat (2357) 10000), (mkRat (281323) 500000)), ((mkRat (493989) 1000000), (mkRat (41887) 50000)), ((mkRat (218113) 250000), 1), ((mkRat (264157) 500000), (mkRat (881447) 1000000)), ((mkRat (757793) 1000000), (mkRat (44039) 50000)), ((mkRat (662267) 1000000), 1), ((mkRat (725723) 1000000), (mkRat (874179) 1000000)), ((mkRat (164667) 500000), (mkRat (174221) 250000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox10 bittt_node_rpmpmmpmmmpStage0CutData11 = some bittt_node_rpmpmmpmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData12 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox12 : Box := [((mkRat (421981) 1000000), (mkRat (965161) 1000000)), ((mkRat (363077) 1000000), (mkRat (456411) 500000)), ((mkRat (50911) 500000), (mkRat (200111) 500000)), ((mkRat (24089) 250000), (mkRat (17627) 62500)), ((mkRat (11087) 62500), (mkRat (291503) 500000)), ((mkRat (23897) 100000), (mkRat (75079) 125000)), ((mkRat (2357) 10000), (mkRat (281323) 500000)), ((mkRat (493989) 1000000), (mkRat (41887) 50000)), ((mkRat (218113) 250000), 1), ((mkRat (26417) 50000), (mkRat (881447) 1000000)), ((mkRat (757793) 1000000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (725723) 1000000), (mkRat (874179) 1000000)), ((mkRat (164667) 500000), (mkRat (174221) 250000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox11 bittt_node_rpmpmmpmmmpStage0CutData12 = some bittt_node_rpmpmmpmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData13 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox13 : Box := [((mkRat (105767) 250000), (mkRat (482113) 500000)), ((mkRat (45509) 125000), (mkRat (456411) 500000)), ((mkRat (50911) 500000), (mkRat (200111) 500000)), ((mkRat (24089) 250000), (mkRat (17627) 62500)), ((mkRat (11087) 62500), (mkRat (291503) 500000)), ((mkRat (23897) 100000), (mkRat (300291) 500000)), ((mkRat (2357) 10000), (mkRat (281323) 500000)), ((mkRat (493989) 1000000), (mkRat (41887) 50000)), ((mkRat (218113) 250000), 1), ((mkRat (26417) 50000), (mkRat (110179) 125000)), ((mkRat (757793) 1000000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (725723) 1000000), (mkRat (874179) 1000000)), ((mkRat (164667) 500000), (mkRat (174221) 250000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox12 bittt_node_rpmpmmpmmmpStage0CutData13 = some bittt_node_rpmpmmpmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData14 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox14 : Box := [((mkRat (105767) 250000), (mkRat (482113) 500000)), ((mkRat (45509) 125000), (mkRat (456411) 500000)), ((mkRat (50911) 500000), (mkRat (200111) 500000)), ((mkRat (24089) 250000), (mkRat (17627) 62500)), ((mkRat (11087) 62500), (mkRat (291503) 500000)), ((mkRat (23897) 100000), (mkRat (300291) 500000)), ((mkRat (2357) 10000), (mkRat (281323) 500000)), ((mkRat (493989) 1000000), (mkRat (20943) 25000)), ((mkRat (873907) 1000000), 1), ((mkRat (26417) 50000), (mkRat (110179) 125000)), ((mkRat (757793) 1000000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (725723) 1000000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox13 bittt_node_rpmpmmpmmmpStage0CutData14 = some bittt_node_rpmpmmpmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData15 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmmmpStage0CutBox15 : Box := [((mkRat (105767) 250000), (mkRat (482113) 500000)), ((mkRat (45509) 125000), (mkRat (456411) 500000)), ((mkRat (50911) 500000), (mkRat (200111) 500000)), ((mkRat (24089) 250000), (mkRat (17627) 62500)), ((mkRat (178251) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (300291) 500000)), ((mkRat (236021) 1000000), (mkRat (281323) 500000)), ((mkRat (493989) 1000000), (mkRat (20943) 25000)), ((mkRat (873907) 1000000), 1), ((mkRat (26417) 50000), (mkRat (110179) 125000)), ((mkRat (757793) 1000000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (362889) 500000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox14 bittt_node_rpmpmmpmmmpStage0CutData15 = some bittt_node_rpmpmmpmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage0CutData16 : List Cut := (bittt_node_rpmpmmpmmmpStage0.coordinate.updates.drop 75).take 2
def bittt_node_rpmpmmpmmmpStage0CutBox16 : Box := [((mkRat (105767) 250000), (mkRat (482113) 500000)), ((mkRat (45509) 125000), (mkRat (456411) 500000)), ((mkRat (50911) 500000), (mkRat (200101) 500000)), ((mkRat (24089) 250000), (mkRat (17627) 62500)), ((mkRat (178251) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (300291) 500000)), ((mkRat (236021) 1000000), (mkRat (281323) 500000)), ((mkRat (98859) 200000), (mkRat (20943) 25000)), ((mkRat (873907) 1000000), 1), ((mkRat (26417) 50000), (mkRat (110179) 125000)), ((mkRat (757793) 1000000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (362889) 500000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]
theorem bittt_node_rpmpmmpmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0CutBox15 bittt_node_rpmpmmpmmmpStage0CutData16 = some bittt_node_rpmpmmpmmmpStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0.coordinate.updates = some bittt_node_rpmpmmpmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmmpStage0CutData1 ++ (bittt_node_rpmpmmpmmmpStage0CutData2 ++ (bittt_node_rpmpmmpmmmpStage0CutData3 ++ (bittt_node_rpmpmmpmmmpStage0CutData4 ++ (bittt_node_rpmpmmpmmmpStage0CutData5 ++ (bittt_node_rpmpmmpmmmpStage0CutData6 ++ (bittt_node_rpmpmmpmmmpStage0CutData7 ++ (bittt_node_rpmpmmpmmmpStage0CutData8 ++ (bittt_node_rpmpmmpmmmpStage0CutData9 ++ (bittt_node_rpmpmmpmmmpStage0CutData10 ++ (bittt_node_rpmpmmpmmmpStage0CutData11 ++ (bittt_node_rpmpmmpmmmpStage0CutData12 ++ (bittt_node_rpmpmmpmmmpStage0CutData13 ++ (bittt_node_rpmpmmpmmmpStage0CutData14 ++ (bittt_node_rpmpmmpmmmpStage0CutData15 ++ (bittt_node_rpmpmmpmmmpStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmmpStage0CutBox16 = bittt_node_rpmpmmpmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0Input updates = some bittt_node_rpmpmmpmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage0Cut15_checked (bittt_node_rpmpmmpmmmpStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmpmmpmmmpStage0Coordinate_checked :
    bittt_node_rpmpmmpmmmpStage0.coordinate.check .bittt bittt_node_rpmpmmpmmmpStage0Input bittt_node_rpmpmmpmmmpStage0Facts6 bittt_node_rpmpmmpmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmmpStage0Factors_checked bittt_node_rpmpmmpmmmpStage0Cuts_checked

theorem bittt_node_rpmpmmpmmmpStage0_checked : bittt_node_rpmpmmpmmmpStage0.check .bittt bittt_node_rpmpmmpmmmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmmpStage0Signs_checked bittt_node_rpmpmmpmmmpStage0Area_checked (bittt_node_rpmpmmpmmmpStage0Records_eq ▸ bittt_node_rpmpmmpmmmpStage0Coordinate_checked)

def bittt_node_rpmpmmpmmmpStage1Input : Box := [((mkRat (105767) 250000), (mkRat (482113) 500000)), ((mkRat (45509) 125000), (mkRat (456411) 500000)), ((mkRat (50911) 500000), (mkRat (200101) 500000)), ((mkRat (24089) 250000), (mkRat (17627) 62500)), ((mkRat (178251) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (300291) 500000)), ((mkRat (236021) 1000000), (mkRat (281323) 500000)), ((mkRat (98859) 200000), (mkRat (20943) 25000)), ((mkRat (873907) 1000000), 1), ((mkRat (26417) 50000), (mkRat (110179) 125000)), ((mkRat (757793) 1000000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (362889) 500000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]

def bittt_node_rpmpmmpmmmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))

def bittt_node_rpmpmmpmmmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmpStage1Facts1 : List SFact := bittt_node_rpmpmmpmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage1Facts0
theorem bittt_node_rpmpmmpmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts0 bittt_node_rpmpmmpmmmpStage1SignData1 = some bittt_node_rpmpmmpmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmpStage1Facts2 : List SFact := bittt_node_rpmpmmpmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage1Facts1
theorem bittt_node_rpmpmmpmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts1 bittt_node_rpmpmmpmmmpStage1SignData2 = some bittt_node_rpmpmmpmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmpStage1Facts3 : List SFact := bittt_node_rpmpmmpmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage1Facts2
theorem bittt_node_rpmpmmpmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts2 bittt_node_rpmpmmpmmmpStage1SignData3 = some bittt_node_rpmpmmpmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmpStage1Facts4 : List SFact := bittt_node_rpmpmmpmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage1Facts3
theorem bittt_node_rpmpmmpmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts3 bittt_node_rpmpmmpmmmpStage1SignData4 = some bittt_node_rpmpmmpmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmmmpStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmpStage1Facts5 : List SFact := bittt_node_rpmpmmpmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage1Facts4
theorem bittt_node_rpmpmmpmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts4 bittt_node_rpmpmmpmmmpStage1SignData5 = some bittt_node_rpmpmmpmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1SignData6 : List SignStep := (bittt_node_rpmpmmpmmmpStage1.signs.drop 40).take 2
def bittt_node_rpmpmmpmmmpStage1Facts6 : List SFact := bittt_node_rpmpmmpmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpStage1Facts5
theorem bittt_node_rpmpmmpmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts5 bittt_node_rpmpmmpmmmpStage1SignData6 = some bittt_node_rpmpmmpmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts0 bittt_node_rpmpmmpmmmpStage1.signs = some bittt_node_rpmpmmpmmmpStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpmmmpStage1SignData1 ++ (bittt_node_rpmpmmpmmmpStage1SignData2 ++ (bittt_node_rpmpmmpmmmpStage1SignData3 ++ (bittt_node_rpmpmmpmmmpStage1SignData4 ++ (bittt_node_rpmpmmpmmmpStage1SignData5 ++ (bittt_node_rpmpmmpmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts0 steps = some bittt_node_rpmpmmpmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmmmpStage1Signs5_checked (bittt_node_rpmpmmpmmmpStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.area.seeds (48,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Seeds_checked : bittt_node_rpmpmmpmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpStage1Seeds0_checked, bittt_node_rpmpmmpmmmpStage1Seeds1_checked, bittt_node_rpmpmmpmmmpStage1Seeds2_checked, bittt_node_rpmpmmpmmmpStage1Seeds3_checked, bittt_node_rpmpmmpmmmpStage1Seeds4_checked, bittt_node_rpmpmmpmmmpStage1Seeds5_checked, bittt_node_rpmpmmpmmmpStage1Seeds6_checked]

def bittt_node_rpmpmmpmmmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (27722819673) 31250000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (19368831011) 62500000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (7570314969) 50000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (220041676443) 250000000000))⟩,
    ⟨13, false, ((mkRat (482113) 500000))⟩,
    ⟨34, false, ((mkRat (123773604921) 125000000000))⟩,
    ⟨37, false, ((mkRat (396224520723) 500000000000))⟩,
    ⟨38, false, ((mkRat (461420000577) 500000000000))⟩,
    ⟨47, false, ((mkRat (11863640887) 12500000000))⟩,
    ⟨48, false, ((mkRat (51055578401) 62500000000))⟩,
    ⟨49, false, ((mkRat (105200497989) 125000000000))⟩,
    ⟨68, false, ((mkRat (145364560749) 250000000000))⟩,
    ⟨345, false, ((mkRat (319558594989) 500000000000))⟩,
    ⟨347, false, ((mkRat (17612247471) 25000000000))⟩,
    ⟨348, false, ((mkRat (88061412921) 125000000000))⟩,
    ⟨357, false, ((mkRat (64064373789) 100000000000))⟩,
    ⟨36, false, ((mkRat (804189) 1000000))⟩,
    ⟨489, false, ((mkRat (129623) 250000))⟩,
    ⟨45, true, ((mkRat (56673) 500000))⟩,
    ⟨35, true, ((mkRat (35999) 250000))⟩,
    ⟨36, true, ((mkRat (338271) 1000000))⟩,
    ⟨45, true, ((mkRat (62937) 500000))⟩,
    ⟨59, true, ((mkRat (93339) 1000000))⟩,
    ⟨89, true, ((mkRat (136007) 1000000))⟩,
    ⟨39, true, ((mkRat (7901) 50000))⟩,
    ⟨46, true, ((mkRat (29481) 200000))⟩,
    ⟨468, true, ((mkRat (53357) 500000))⟩,
    ⟨348, true, ((mkRat (14547) 50000))⟩,
    ⟨489, true, ((mkRat (136007) 1000000))⟩,
    ⟨78, true, ((mkRat (1191) 8000))⟩,
    ⟨89, true, ((mkRat (17517) 100000))⟩,
    ⟨479, true, ((mkRat (188659) 1000000))⟩,
    ⟨36, false, ((mkRat (93723) 125000))⟩,
    ⟨38, true, ((mkRat (42619) 100000))⟩,
    ⟨69, true, ((mkRat (279339) 1000000))⟩,
    ⟨348, true, ((mkRat (322007) 1000000))⟩,
    ⟨458, true, ((mkRat (146357) 500000))⟩,
    ⟨356, true, ((mkRat (23783) 200000))⟩,
    ⟨468, true, ((mkRat (113117) 1000000))⟩,
    ⟨45, true, ((mkRat (17293) 125000))⟩,
    ⟨489, true, ((mkRat (190407) 1000000))⟩,
    ⟨35, true, ((mkRat (173173) 1000000))⟩,
    ⟨236, true, ((mkRat (28237) 250000))⟩,
    ⟨68, false, ((mkRat (17277) 31250))⟩,
    ⟨45, true, ((mkRat (4423) 31250))⟩,
    ⟨46, true, ((mkRat (37421) 250000))⟩,
    ⟨39, true, ((mkRat (173371) 1000000))⟩,
    ⟨49, false, ((mkRat (836597) 1000000))⟩,
    ⟨36, false, ((mkRat (149501) 200000))⟩,
    ⟨38, true, ((mkRat (441541) 1000000))⟩,
    ⟨348, true, ((mkRat (376407) 1000000))⟩,
    ⟨45, true, ((mkRat (18131) 125000))⟩,
    ⟨35, true, ((mkRat (179397) 1000000))⟩,
    ⟨59, true, ((mkRat (3441) 31250))⟩,
    ⟨89, true, ((mkRat (35373) 200000))⟩,
    ⟨39, true, ((mkRat (87699) 500000))⟩,
    ⟨46, true, ((mkRat (30039) 200000))⟩,
    ⟨468, true, ((mkRat (30569) 250000))⟩,
    ⟨489, true, ((mkRat (51489) 250000))⟩,
    ⟨78, true, ((mkRat (156203) 1000000))⟩,
    ⟨89, true, ((mkRat (9371) 50000))⟩,
    ⟨479, true, ((mkRat (24659) 125000))⟩,
    ⟨36, false, ((mkRat (373497) 500000))⟩,
    ⟨36, true, ((mkRat (24457) 62500))⟩,
    ⟨38, true, ((mkRat (227909) 500000))⟩,
    ⟨69, true, ((mkRat (18507) 62500))⟩,
    ⟨348, true, ((mkRat (97989) 250000))⟩,
    ⟨458, true, ((mkRat (77069) 250000))⟩,
    ⟨356, true, ((mkRat (126627) 1000000))⟩,
    ⟨45, true, ((mkRat (146517) 1000000))⟩,
    ⟨35, true, ((mkRat (5711) 31250))⟩,
    ⟨345, false, ((mkRat (629559) 1000000))⟩,
    ⟨236, true, ((mkRat (14209) 125000))⟩,
    ⟨46, true, ((mkRat (38173) 250000))⟩,
    ⟨39, true, ((mkRat (88641) 500000))⟩,
    ⟨36, false, ((mkRat (744497) 1000000))⟩,
    ⟨38, true, ((mkRat (228851) 500000))⟩,
    ⟨45, true, ((mkRat (74149) 500000))⟩,
    ⟨35, true, ((mkRat (184087) 1000000))⟩,
    ⟨59, true, ((mkRat (113033) 1000000))⟩,
    ⟨46, true, ((mkRat (30591) 200000))⟩,
    ⟨468, true, ((mkRat (125727) 1000000))⟩,
    ⟨489, true, ((mkRat (106127) 500000))⟩,
    ⟨78, true, ((mkRat (158097) 1000000))⟩,
    ⟨89, true, ((mkRat (189723) 1000000))⟩,
    ⟨479, true, ((mkRat (198839) 1000000))⟩,
    ⟨36, false, ((mkRat (372117) 500000))⟩,
    ⟨38, true, ((mkRat (115549) 250000))⟩,
    ⟨36, true, ((mkRat (201857) 500000))⟩,
    ⟨69, true, ((mkRat (299033) 1000000))⟩,
    ⟨348, true, ((mkRat (199127) 500000))⟩,
    ⟨458, true, ((mkRat (311727) 1000000))⟩,
    ⟨356, true, ((mkRat (64007) 500000))⟩,
    ⟨45, true, ((mkRat (148689) 1000000))⟩,
    ⟨35, true, ((mkRat (46281) 250000))⟩,
    ⟨345, false, ((mkRat (624737) 1000000))⟩,
    ⟨236, true, ((mkRat (28469) 250000))⟩,
    ⟨46, true, ((mkRat (77097) 500000))⟩,
    ⟨36, false, ((mkRat (148599) 200000))⟩,
    ⟨45, true, ((mkRat (7473) 50000))⟩,
    ⟨35, true, ((mkRat (185561) 1000000))⟩,
    ⟨59, true, ((mkRat (113721) 1000000))⟩,
    ⟨46, true, ((mkRat (154309) 1000000))⟩,
    ⟨468, true, ((mkRat (31811) 250000))⟩,
    ⟨489, true, ((mkRat (1067) 5000))⟩,
    ⟨78, true, ((mkRat (15851) 100000))⟩,
    ⟨89, true, ((mkRat (190609) 1000000))⟩,
    ⟨479, true, ((mkRat (99737) 500000))⟩,
    ⟨36, false, ((mkRat (4643) 6250))⟩,
    ⟨38, true, ((mkRat (234247) 500000))⟩,
    ⟨36, true, ((mkRat (16263) 40000))⟩,
    ⟨69, true, ((mkRat (299721) 1000000))⟩,
    ⟨348, true, ((mkRat (1997) 5000))⟩,
    ⟨458, true, ((mkRat (78311) 250000))⟩,
    ⟨356, true, ((mkRat (64169) 500000))⟩,
    ⟨45, true, ((mkRat (74801) 500000))⟩,
    ⟨35, true, ((mkRat (93397) 500000))⟩,
    ⟨345, false, ((mkRat (9734) 15625))⟩,
    ⟨236, true, ((mkRat (28481) 250000))⟩,
    ⟨46, true, ((mkRat (77383) 500000))⟩,
    ⟨36, false, ((mkRat (742423) 1000000))⟩,
    ⟨45, true, ((mkRat (75033) 500000))⟩,
    ⟨35, true, ((mkRat (187061) 1000000))⟩,
    ⟨59, true, ((mkRat (4561) 40000))⟩,
    ⟨46, true, ((mkRat (38709) 250000))⟩,
    ⟨468, true, ((mkRat (25527) 200000))⟩,
    ⟨489, true, ((mkRat (26733) 125000))⟩,
    ⟨78, true, ((mkRat (158669) 1000000))⟩,
    ⟨89, true, ((mkRat (190781) 1000000))⟩,
    ⟨479, true, ((mkRat (199589) 1000000))⟩,
    ⟨36, false, ((mkRat (742353) 1000000))⟩,
    ⟨38, true, ((mkRat (11741) 25000))⟩,
    ⟨36, true, ((mkRat (408399) 1000000))⟩,
    ⟨69, true, ((mkRat (12001) 40000))⟩,
    ⟨348, true, ((mkRat (49983) 125000))⟩,
    ⟨458, true, ((mkRat (62727) 200000))⟩,
    ⟨356, true, ((mkRat (16067) 125000))⟩,
    ⟨45, true, ((mkRat (150153) 1000000))⟩,
    ⟨35, true, ((mkRat (187321) 1000000))⟩,
    ⟨345, false, ((mkRat (621953) 1000000))⟩,
    ⟨236, true, ((mkRat (22789) 200000))⟩,
    ⟨46, true, ((mkRat (155103) 1000000))⟩,
    ⟨36, false, ((mkRat (371043) 500000))⟩,
    ⟨45, true, ((mkRat (150329) 1000000))⟩,
    ⟨35, true, ((mkRat (93711) 500000))⟩,
    ⟨59, true, ((mkRat (57059) 500000))⟩,
    ⟨46, true, ((mkRat (15513) 100000))⟩,
    ⟨468, true, ((mkRat (127827) 1000000))⟩,
    ⟨489, true, ((mkRat (53487) 250000))⟩,
    ⟨78, true, ((mkRat (158699) 1000000))⟩,
    ⟨89, true, ((mkRat (95423) 500000))⟩,
    ⟨479, true, ((mkRat (49909) 250000))⟩,
    ⟨36, false, ((mkRat (742059) 1000000))⟩,
    ⟨38, true, ((mkRat (58763) 125000))⟩,
    ⟨36, true, ((mkRat (204479) 500000))⟩,
    ⟨69, true, ((mkRat (150059) 500000))⟩,
    ⟨348, true, ((mkRat (99987) 250000))⟩,
    ⟨458, true, ((mkRat (313827) 1000000))⟩,
    ⟨356, true, ((mkRat (128597) 1000000))⟩,
    ⟨45, true, ((mkRat (75181) 500000))⟩,
    ⟨35, true, ((mkRat (187527) 1000000))⟩,
    ⟨59, true, ((mkRat (114137) 1000000))⟩,
    ⟨345, false, ((mkRat (310791) 500000))⟩,
    ⟨235, true, ((mkRat (12621) 125000))⟩,
    ⟨236, true, ((mkRat (3561) 31250))⟩,
    ⟨46, true, ((mkRat (155227) 1000000))⟩,
    ⟨36, false, ((mkRat (370981) 500000))⟩,
    ⟨45, true, ((mkRat (37607) 250000))⟩,
    ⟨35, true, ((mkRat (37513) 200000))⟩,
    ⟨59, true, ((mkRat (114153) 1000000))⟩,
    ⟨46, true, ((mkRat (155237) 1000000))⟩,
    ⟨468, true, ((mkRat (127883) 1000000))⟩,
    ⟨489, true, ((mkRat (106991) 500000))⟩,
    ⟨78, true, ((mkRat (158711) 1000000))⟩,
    ⟨245, true, ((mkRat (30553) 250000))⟩,
    ⟨89, true, ((mkRat (190859) 1000000))⟩,
    ⟨479, true, ((mkRat (49911) 250000))⟩,
    ⟨36, false, ((mkRat (11593) 15625))⟩,
    ⟨38, true, ((mkRat (117547) 250000))⟩,
    ⟨36, true, ((mkRat (204581) 500000))⟩,
    ⟨69, true, ((mkRat (300153) 1000000))⟩,
    ⟨348, true, ((mkRat (199991) 500000))⟩,
    ⟨458, true, ((mkRat (313883) 1000000))⟩,
    ⟨356, true, ((mkRat (6431) 50000))⟩,
    ⟨45, true, ((mkRat (150441) 1000000))⟩,
    ⟨35, true, ((mkRat (46897) 250000))⟩,
    ⟨345, false, ((mkRat (621441) 1000000))⟩,
    ⟨236, true, ((mkRat (56977) 500000))⟩,
    ⟨46, true, ((mkRat (77637) 500000))⟩,
    ⟨36, false, ((mkRat (148383) 200000))⟩,
    ⟨45, true, ((mkRat (75231) 500000))⟩,
    ⟨35, true, ((mkRat (469) 2500))⟩,
    ⟨59, true, ((mkRat (114163) 1000000))⟩,
    ⟨46, true, ((mkRat (155277) 1000000))⟩,
    ⟨468, true, ((mkRat (3997) 31250))⟩,
    ⟨489, true, ((mkRat (53497) 250000))⟩,
    ⟨78, true, ((mkRat (158713) 1000000))⟩,
    ⟨89, true, ((mkRat (190863) 1000000))⟩,
    ⟨479, true, ((mkRat (6239) 31250))⟩,
    ⟨36, false, ((mkRat (92739) 125000))⟩,
    ⟨38, true, ((mkRat (235111) 500000))⟩,
    ⟨36, true, ((mkRat (20461) 50000))⟩,
    ⟨69, true, ((mkRat (300163) 1000000))⟩,
    ⟨348, true, ((mkRat (99997) 250000))⟩,
    ⟨458, true, ((mkRat (19619) 62500))⟩,
    ⟨356, true, ((mkRat (64313) 500000))⟩,
    ⟨45, true, ((mkRat (75233) 500000))⟩,
    ⟨35, true, ((mkRat (23451) 125000))⟩,
    ⟨345, false, ((mkRat (310699) 500000))⟩,
    ⟨236, true, ((mkRat (22791) 200000))⟩,
    ⟨46, true, ((mkRat (155289) 1000000))⟩,
    ⟨36, false, ((mkRat (7419) 10000))⟩,
    ⟨45, true, ((mkRat (150473) 1000000))⟩,
    ⟨35, true, ((mkRat (46903) 250000))⟩,
    ⟨59, true, ((mkRat (57083) 500000))⟩,
    ⟨46, true, ((mkRat (15529) 100000))⟩,
    ⟨468, true, ((mkRat (127911) 1000000))⟩,
    ⟨489, true, ((mkRat (213991) 1000000))⟩,
    ⟨78, true, ((mkRat (79357) 500000))⟩,
    ⟨89, true, ((mkRat (11929) 62500))⟩,
    ⟨36, false, ((mkRat (741899) 1000000))⟩,
    ⟨38, true, ((mkRat (117557) 250000))⟩,
    ⟨36, true, ((mkRat (204619) 500000))⟩,
    ⟨69, true, ((mkRat (150083) 500000))⟩,
    ⟨348, true, ((mkRat (399991) 1000000))⟩,
    ⟨458, true, ((mkRat (313911) 1000000))⟩,
    ⟨356, true, ((mkRat (32157) 250000))⟩,
    ⟨45, true, ((mkRat (6019) 40000))⟩,
    ⟨35, true, ((mkRat (93807) 500000))⟩,
    ⟨345, false, ((mkRat (310691) 500000))⟩,
    ⟨678, true, ((mkRat (20061) 200000))⟩,
    ⟨46, true, ((mkRat (77647) 500000))⟩,
    ⟨367, false, ((mkRat (73687) 125000))⟩,
    ⟨39, true, ((mkRat (35837) 200000))⟩,
    ⟨36, false, ((mkRat (148379) 200000))⟩,
    ⟨37, true, ((mkRat (73037) 200000))⟩,
    ⟨45, true, ((mkRat (150477) 1000000))⟩,
    ⟨35, true, ((mkRat (5863) 31250))⟩,
    ⟨59, true, ((mkRat (14271) 125000))⟩,
    ⟨468, true, ((mkRat (127913) 1000000))⟩,
    ⟨479, true, ((mkRat (199649) 1000000))⟩,
    ⟨24, true, ((mkRat (365689) 1000000))⟩,
    ⟨36, true, ((mkRat (102311) 250000))⟩,
    ⟨69, true, ((mkRat (37521) 125000))⟩,
    ⟨347, true, ((mkRat (385649) 1000000))⟩,
    ⟨458, true, ((mkRat (313913) 1000000))⟩,
    ⟨45, false, ((mkRat (409977) 1000000))⟩,
    ⟨67, false, ((mkRat (650147) 1000000))⟩]
theorem bittt_node_rpmpmmpmmmpStage1Records_eq : bittt_node_rpmpmmpmmmpStage1Records = bittt_node_rpmpmmpmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmpStage1Area0_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area1_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area2_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area3_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area4_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area5_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area6_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area7_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area8_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area9_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area10_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area11_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area12_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area13_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area14_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area15_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area16_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area17_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area18_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area19_checked :
    bittt_node_rpmpmmpmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records (228,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Area_checked :
    bittt_node_rpmpmmpmmmpStage1.area.check .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 4)] bittt_node_rpmpmmpmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpStage1Area0_checked, bittt_node_rpmpmmpmmmpStage1Area1_checked, bittt_node_rpmpmmpmmmpStage1Area2_checked, bittt_node_rpmpmmpmmmpStage1Area3_checked, bittt_node_rpmpmmpmmmpStage1Area4_checked, bittt_node_rpmpmmpmmmpStage1Area5_checked, bittt_node_rpmpmmpmmmpStage1Area6_checked, bittt_node_rpmpmmpmmmpStage1Area7_checked, bittt_node_rpmpmmpmmmpStage1Area8_checked, bittt_node_rpmpmmpmmmpStage1Area9_checked, bittt_node_rpmpmmpmmmpStage1Area10_checked, bittt_node_rpmpmmpmmmpStage1Area11_checked, bittt_node_rpmpmmpmmmpStage1Area12_checked, bittt_node_rpmpmmpmmmpStage1Area13_checked, bittt_node_rpmpmmpmmmpStage1Area14_checked, bittt_node_rpmpmmpmmmpStage1Area15_checked, bittt_node_rpmpmmpmmmpStage1Area16_checked, bittt_node_rpmpmmpmmmpStage1Area17_checked, bittt_node_rpmpmmpmmmpStage1Area18_checked, bittt_node_rpmpmmpmmmpStage1Area19_checked]

theorem bittt_node_rpmpmmpmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpmmmpStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Factors_checked : bittt_node_rpmpmmpmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpStage1Factors0_checked, bittt_node_rpmpmmpmmmpStage1Factors1_checked, bittt_node_rpmpmmpmmmpStage1Factors2_checked, bittt_node_rpmpmmpmmmpStage1Factors3_checked]

def bittt_node_rpmpmmpmmmpStage1CutData1 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox1 : Box := [((mkRat (105767) 250000), (mkRat (482113) 500000)), ((mkRat (365689) 1000000), (mkRat (456411) 500000)), ((mkRat (101881) 1000000), (mkRat (200101) 500000)), ((mkRat (1929) 20000), (mkRat (8809) 31250)), ((mkRat (178251) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (300291) 500000)), ((mkRat (236021) 1000000), (mkRat (281323) 500000)), ((mkRat (98859) 200000), (mkRat (20943) 25000)), ((mkRat (873907) 1000000), 1), ((mkRat (26417) 50000), (mkRat (110179) 125000)), ((mkRat (378911) 500000), (mkRat (110089) 125000)), ((mkRat (165591) 250000), 1), ((mkRat (362889) 500000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1CutData1 = some bittt_node_rpmpmmpmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData2 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox2 : Box := [((mkRat (105767) 250000), (mkRat (96403) 100000)), ((mkRat (365689) 1000000), (mkRat (113951) 125000)), ((mkRat (101881) 1000000), (mkRat (200101) 500000)), ((mkRat (1929) 20000), (mkRat (8809) 31250)), ((mkRat (178251) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (300291) 500000)), ((mkRat (236021) 1000000), (mkRat (281323) 500000)), ((mkRat (98859) 200000), (mkRat (20943) 25000)), ((mkRat (873907) 1000000), 1), ((mkRat (66087) 125000), (mkRat (110179) 125000)), ((mkRat (378911) 500000), (mkRat (880701) 1000000)), ((mkRat (663151) 1000000), 1), ((mkRat (362889) 500000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox1 bittt_node_rpmpmmpmmmpStage1CutData2 = some bittt_node_rpmpmmpmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData3 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox3 : Box := [((mkRat (5309) 12500), (mkRat (96403) 100000)), ((mkRat (365689) 1000000), (mkRat (113951) 125000)), ((mkRat (101881) 1000000), (mkRat (200101) 500000)), ((mkRat (1929) 20000), (mkRat (8809) 31250)), ((mkRat (178251) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (599729) 1000000)), ((mkRat (236021) 1000000), (mkRat (281323) 500000)), ((mkRat (98859) 200000), (mkRat (418449) 500000)), ((mkRat (874051) 1000000), 1), ((mkRat (66087) 125000), (mkRat (110177) 125000)), ((mkRat (378911) 500000), (mkRat (880701) 1000000)), ((mkRat (663151) 1000000), 1), ((mkRat (362889) 500000), (mkRat (436691) 500000)), ((mkRat (164899) 500000), (mkRat (139347) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox2 bittt_node_rpmpmmpmmmpStage1CutData3 = some bittt_node_rpmpmmpmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData4 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox4 : Box := [((mkRat (5309) 12500), (mkRat (96403) 100000)), ((mkRat (365689) 1000000), (mkRat (113951) 125000)), ((mkRat (101881) 1000000), (mkRat (200101) 500000)), ((mkRat (1929) 20000), (mkRat (8809) 31250)), ((mkRat (178711) 1000000), (mkRat (582527) 1000000)), ((mkRat (47931) 200000), (mkRat (599729) 1000000)), ((mkRat (29551) 125000), (mkRat (281323) 500000)), ((mkRat (98859) 200000), (mkRat (418449) 500000)), ((mkRat (874051) 1000000), 1), ((mkRat (66087) 125000), (mkRat (110177) 125000)), ((mkRat (378911) 500000), (mkRat (880701) 1000000)), ((mkRat (663151) 1000000), 1), ((mkRat (362889) 500000), (mkRat (34921) 40000)), ((mkRat (66133) 200000), (mkRat (139289) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox3 bittt_node_rpmpmmpmmmpStage1CutData4 = some bittt_node_rpmpmmpmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData5 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox5 : Box := [((mkRat (5309) 12500), (mkRat (96403) 100000)), ((mkRat (365689) 1000000), (mkRat (113951) 125000)), ((mkRat (101881) 1000000), (mkRat (20007) 50000)), ((mkRat (1929) 20000), (mkRat (8809) 31250)), ((mkRat (178711) 1000000), (mkRat (289517) 500000)), ((mkRat (240163) 1000000), (mkRat (599729) 1000000)), ((mkRat (29551) 125000), (mkRat (281323) 500000)), ((mkRat (494803) 1000000), (mkRat (418449) 500000)), ((mkRat (874051) 1000000), 1), ((mkRat (66087) 125000), (mkRat (110177) 125000)), ((mkRat (378911) 500000), (mkRat (880701) 1000000)), ((mkRat (663151) 1000000), 1), ((mkRat (181473) 250000), (mkRat (34921) 40000)), ((mkRat (66133) 200000), (mkRat (139289) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox4 bittt_node_rpmpmmpmmmpStage1CutData5 = some bittt_node_rpmpmmpmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData6 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox6 : Box := [((mkRat (5309) 12500), (mkRat (96403) 100000)), ((mkRat (365689) 1000000), (mkRat (113951) 125000)), ((mkRat (102017) 1000000), (mkRat (20007) 50000)), ((mkRat (9647) 100000), (mkRat (281537) 1000000)), ((mkRat (178711) 1000000), (mkRat (289517) 500000)), ((mkRat (240163) 1000000), (mkRat (599729) 1000000)), ((mkRat (29551) 125000), (mkRat (22447) 40000)), ((mkRat (494803) 1000000), (mkRat (418449) 500000)), ((mkRat (874051) 1000000), 1), ((mkRat (66087) 125000), (mkRat (110177) 125000)), ((mkRat (18949) 25000), (mkRat (880701) 1000000)), ((mkRat (663151) 1000000), 1), ((mkRat (181473) 250000), (mkRat (34921) 40000)), ((mkRat (66133) 200000), (mkRat (139289) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox5 bittt_node_rpmpmmpmmmpStage1CutData6 = some bittt_node_rpmpmmpmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData7 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox7 : Box := [((mkRat (5309) 12500), (mkRat (192711) 200000)), ((mkRat (365689) 1000000), (mkRat (22787) 25000)), ((mkRat (102017) 1000000), (mkRat (20007) 50000)), ((mkRat (9647) 100000), (mkRat (281537) 1000000)), ((mkRat (178711) 1000000), (mkRat (289517) 500000)), ((mkRat (240163) 1000000), (mkRat (599729) 1000000)), ((mkRat (29551) 125000), (mkRat (22447) 40000)), ((mkRat (494803) 1000000), (mkRat (418449) 500000)), ((mkRat (874051) 1000000), 1), ((mkRat (528841) 1000000), (mkRat (110177) 125000)), ((mkRat (18949) 25000), (mkRat (440339) 500000)), ((mkRat (82913) 125000), 1), ((mkRat (181473) 250000), (mkRat (34921) 40000)), ((mkRat (66133) 200000), (mkRat (139289) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox6 bittt_node_rpmpmmpmmmpStage1CutData7 = some bittt_node_rpmpmmpmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData8 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox8 : Box := [((mkRat (8513) 20000), (mkRat (192711) 200000)), ((mkRat (366603) 1000000), (mkRat (22787) 25000)), ((mkRat (102017) 1000000), (mkRat (20007) 50000)), ((mkRat (9647) 100000), (mkRat (281537) 1000000)), ((mkRat (178711) 1000000), (mkRat (289517) 500000)), ((mkRat (240163) 1000000), (mkRat (599707) 1000000)), ((mkRat (29551) 125000), (mkRat (22447) 40000)), ((mkRat (494803) 1000000), (mkRat (418449) 500000)), ((mkRat (87433) 100000), 1), ((mkRat (528841) 1000000), (mkRat (110177) 125000)), ((mkRat (18949) 25000), (mkRat (440339) 500000)), ((mkRat (82913) 125000), 1), ((mkRat (181473) 250000), (mkRat (34921) 40000)), ((mkRat (165571) 500000), (mkRat (139289) 200000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox7 bittt_node_rpmpmmpmmmpStage1CutData8 = some bittt_node_rpmpmmpmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData9 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox9 : Box := [((mkRat (8513) 20000), (mkRat (192711) 200000)), ((mkRat (366603) 1000000), (mkRat (22787) 25000)), ((mkRat (102017) 1000000), (mkRat (20007) 50000)), ((mkRat (9647) 100000), (mkRat (281537) 1000000)), ((mkRat (89483) 500000), (mkRat (289517) 500000)), ((mkRat (240393) 1000000), (mkRat (599707) 1000000)), ((mkRat (59143) 250000), (mkRat (22447) 40000)), ((mkRat (494803) 1000000), (mkRat (418449) 500000)), ((mkRat (87433) 100000), 1), ((mkRat (528841) 1000000), (mkRat (110177) 125000)), ((mkRat (18949) 25000), (mkRat (440339) 500000)), ((mkRat (82913) 125000), 1), ((mkRat (181473) 250000), (mkRat (174561) 200000)), ((mkRat (165571) 500000), (mkRat (348213) 500000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox8 bittt_node_rpmpmmpmmmpStage1CutData9 = some bittt_node_rpmpmmpmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData10 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox10 : Box := [((mkRat (8513) 20000), (mkRat (192711) 200000)), ((mkRat (366603) 1000000), (mkRat (22787) 25000)), ((mkRat (102031) 1000000), (mkRat (400127) 1000000)), ((mkRat (9647) 100000), (mkRat (281537) 1000000)), ((mkRat (89483) 500000), (mkRat (578817) 1000000)), ((mkRat (240393) 1000000), (mkRat (599707) 1000000)), ((mkRat (59143) 250000), (mkRat (22447) 40000)), ((mkRat (494981) 1000000), (mkRat (418449) 500000)), ((mkRat (87433) 100000), 1), ((mkRat (528841) 1000000), (mkRat (110177) 125000)), ((mkRat (18949) 25000), (mkRat (440339) 500000)), ((mkRat (82913) 125000), 1), ((mkRat (145189) 200000), (mkRat (174561) 200000)), ((mkRat (165571) 500000), (mkRat (348213) 500000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox9 bittt_node_rpmpmmpmmmpStage1CutData10 = some bittt_node_rpmpmmpmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData11 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox11 : Box := [((mkRat (8513) 20000), (mkRat (192711) 200000)), ((mkRat (366603) 1000000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (400127) 1000000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89483) 500000), (mkRat (578817) 1000000)), ((mkRat (240393) 1000000), (mkRat (599707) 1000000)), ((mkRat (59143) 250000), (mkRat (22447) 40000)), ((mkRat (494981) 1000000), (mkRat (418449) 500000)), ((mkRat (87433) 100000), 1), ((mkRat (528877) 1000000), (mkRat (110177) 125000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (82913) 125000), 1), ((mkRat (145189) 200000), (mkRat (174561) 200000)), ((mkRat (165571) 500000), (mkRat (348213) 500000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox10 bittt_node_rpmpmmpmmmpStage1CutData11 = some bittt_node_rpmpmmpmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData12 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox12 : Box := [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (400127) 1000000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89483) 500000), (mkRat (578817) 1000000)), ((mkRat (240393) 1000000), (mkRat (599707) 1000000)), ((mkRat (59143) 250000), (mkRat (22447) 40000)), ((mkRat (494981) 1000000), (mkRat (418449) 500000)), ((mkRat (87433) 100000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (145189) 200000), (mkRat (174561) 200000)), ((mkRat (165571) 500000), (mkRat (348213) 500000))]
theorem bittt_node_rpmpmmpmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox11 bittt_node_rpmpmmpmmmpStage1CutData12 = some bittt_node_rpmpmmpmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData13 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox13 : Box := [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (400127) 1000000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89483) 500000), (mkRat (578817) 1000000)), ((mkRat (240393) 1000000), (mkRat (599683) 1000000)), ((mkRat (59143) 250000), (mkRat (22447) 40000)), ((mkRat (494981) 1000000), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (145189) 200000), (mkRat (174561) 200000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox12 bittt_node_rpmpmmpmmmpStage1CutData13 = some bittt_node_rpmpmmpmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData14 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmmmpStage1CutBox14 : Box := [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (400127) 1000000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (494981) 1000000), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (145189) 200000), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox13 bittt_node_rpmpmmpmmmpStage1CutData14 = some bittt_node_rpmpmmpmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpStage1CutData15 : List Cut := (bittt_node_rpmpmmpmmmpStage1.coordinate.updates.drop 70).take 3
def bittt_node_rpmpmmpmmmpStage1CutBox15 : Box := [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1CutBox14 bittt_node_rpmpmmpmmmpStage1CutData15 = some bittt_node_rpmpmmpmmmpStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1.coordinate.updates = some bittt_node_rpmpmmpmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmmpStage1CutData1 ++ (bittt_node_rpmpmmpmmmpStage1CutData2 ++ (bittt_node_rpmpmmpmmmpStage1CutData3 ++ (bittt_node_rpmpmmpmmmpStage1CutData4 ++ (bittt_node_rpmpmmpmmmpStage1CutData5 ++ (bittt_node_rpmpmmpmmmpStage1CutData6 ++ (bittt_node_rpmpmmpmmmpStage1CutData7 ++ (bittt_node_rpmpmmpmmmpStage1CutData8 ++ (bittt_node_rpmpmmpmmmpStage1CutData9 ++ (bittt_node_rpmpmmpmmmpStage1CutData10 ++ (bittt_node_rpmpmmpmmmpStage1CutData11 ++ (bittt_node_rpmpmmpmmmpStage1CutData12 ++ (bittt_node_rpmpmmpmmmpStage1CutData13 ++ (bittt_node_rpmpmmpmmmpStage1CutData14 ++ (bittt_node_rpmpmmpmmmpStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmmpStage1CutBox15 = bittt_node_rpmpmmpmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1Input updates = some bittt_node_rpmpmmpmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpStage1Cut14_checked (bittt_node_rpmpmmpmmmpStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpmmmpStage1Coordinate_checked :
    bittt_node_rpmpmmpmmmpStage1.coordinate.check .bittt bittt_node_rpmpmmpmmmpStage1Input bittt_node_rpmpmmpmmmpStage1Facts6 bittt_node_rpmpmmpmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmmpStage1Factors_checked bittt_node_rpmpmmpmmmpStage1Cuts_checked

theorem bittt_node_rpmpmmpmmmpStage1_checked : bittt_node_rpmpmmpmmmpStage1.check .bittt bittt_node_rpmpmmpmmmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmmpStage1Signs_checked bittt_node_rpmpmmpmmmpStage1Area_checked (bittt_node_rpmpmmpmmmpStage1Records_eq ▸ bittt_node_rpmpmmpmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
