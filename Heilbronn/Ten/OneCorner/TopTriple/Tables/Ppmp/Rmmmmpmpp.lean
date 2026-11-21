module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmpp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmpmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-47150107227) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-261024887987) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (3770066789) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-48717934803) 250000000000)),
    .box (1, 2, 9) true ((mkRat (12122511767) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-51242633) 100000000000)),
    .box (2, 7, 9) true ((mkRat (7730296537) 100000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 8), false)⟩ true ((mkRat (343697944041) 500000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (21074238653) 125000000000))),
    (.floor (0, 1, 3) false, ((mkRat (103051) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (3251362101) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204503) 500000))),
    (.floor (0, 2, 9) true, ((mkRat (912696889) 5000000000))),
    (.floor (0, 3, 4) true, ((mkRat (948735756037) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (501767976913) 1000000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (65168566861) 100000000000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (5666533801) 40000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (17188849069) 100000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (46824527973) 250000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (25376983441) 125000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (176383) 200000))),
    (.cap (0, 2, 8) true .box, ((mkRat (176383) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109943763) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20992094111) 40000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189535495567) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (97004896283) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (744002518133) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (7688417971) 10000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (38208297043) 62500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (26697409931) 31250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (131393503911) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (502531) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167559624939) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (307676834109) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (450645175413) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660499818327) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (2224) 3125))),
    (.cap (3, 4, 7) false .box, ((mkRat (450628090727) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (124343979) 195312500))),
    (.cap (4, 7, 8) true .box, ((mkRat (9869139) 19531250)))], #[⟨.relation (.fan (0, 2, 8) 9), [26, 7, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (368539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 27, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (73339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [28, 64, 32, 8, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [28, 2, 17, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (221201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [29, 2, 18, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (52009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [22, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (119797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [22, 11, 65, 6, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (89879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [65, 66, 36, 8, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (20939) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [65, 67, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (37353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [22, 18, 71, 14, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (142993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [70, 16, 68, 17, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (98301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [23, 36, 69, 32, 60], ⟨areaIndex (2, 7, 8), true, ((mkRat (94677) 1000000))⟩⟩,
    ⟨.relation (.six 0 2 1 4 6 8), [16, 63, 73, 0, 19, 6, 57], ⟨areaIndex (0, 2, 6), true, ((mkRat (98619) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [16, 9, 73, 1, 19, 8, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (389257) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [41, 8, 38, 64, 37, 9, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (293959) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 9), [71, 0, 67, 13, 77, 14, 45], ⟨areaIndex (1, 2, 9), true, ((mkRat (6719) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [6, 19, 25, 3, 63, 16, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (132067) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 70, 3, 9, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (22319) 100000))⟩⟩,
    ⟨.relation (.six 2 8 0 4 7 9), [11, 26, 37, 63, 67, 74, 59], ⟨areaIndex (0, 7, 9), true, ((mkRat (18867) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [63, 71, 26, 8, 12, 22, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (126221) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [37, 76, 81, 68, 67, 30, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (25127) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 73, 8, 19, 2, 31, 53], ⟨areaIndex (0, 6, 8), true, ((mkRat (9419) 40000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [8, 39, 65, 84, 64, 73, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (20051) 62500))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 20, 2, 83, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (206881) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 66, 33, 9, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (138257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 82, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (219221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [70, 8, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (539757) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [71, 8, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (65861) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 79, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (318067) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [26, 78, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (14159) 40000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [73, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (284301) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [72, 26, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (328993) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [71, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (83853) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 0, 3, true⟩, [43, 24, 10, 75, 5, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (154139) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [44, 26, 12, 82, 5, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (738001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 4, false⟩, [44, 26, 12, 82, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (749439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 3, true⟩, [44, 26, 12, 82, 1, 13, 55], ⟨areaIndex (1, 3, 9), false, ((mkRat (75337) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [44, 26, 12, 82, 64, 23, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (4933) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 68, 10, 76, 87, 100, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (57879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 90, 3, 80, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (6611) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [98, 35, 86, 10, 64, 65, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (23001) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, true⟩, [51, 24, 16, 79, 13, 53], ⟨areaIndex (1, 3, 6), false, ((mkRat (435533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 68, 16, 80, 93, 95], ⟨areaIndex (4, 6, 8), true, ((mkRat (49661) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 105, 19, 16, 0, 6, 88], ⟨areaIndex (0, 2, 6), true, ((mkRat (34237) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 105, 19, 16, 1, 8, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (549251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [57, 105, 19, 16, 91, 92], ⟨areaIndex (1, 2, 6), true, ((mkRat (138689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 72, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (9237) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 41, 38, 37, 8, 64, 89], ⟨areaIndex (0, 3, 9), true, ((mkRat (366641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 91, 15, 92], ⟨areaIndex (1, 2, 9), true, ((mkRat (46461) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [62, 41, 38, 37, 68, 103, 85], ⟨areaIndex (3, 6, 9), true, ((mkRat (76883) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (948735756037) 1000000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (97004896283) 100000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (450628090727) 1000000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [8, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (679543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 106, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (57487) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 110, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (552641) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 108, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (324689) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 111, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (83661) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [105, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (142661) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 102], ⟨areaIndex (1, 4, 9), true, ((mkRat (4559) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 65, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (48069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 65, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (152773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [71, 121, 100, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (157761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [95, 2, 118, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (229759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [71, 2, 119, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (110627) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [120, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (60161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [122, 123, 36, 8, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (173801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [122, 124, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (81461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [120, 119, 127, 116, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (82957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [126, 16, 125, 118, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (50731) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [122, 0, 113, 13, 121, 116, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (87183) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [114, 19, 94, 3, 88, 16, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (30683) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 126, 3, 115, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (231121) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [88, 127, 26, 8, 12, 120, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (278879) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 102, 2, 112, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (232871) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 101, 122, 134, 121, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (165733) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 123, 100, 115, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (290531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 133, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (464879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [127, 8, 109], ⟨areaIndex (0, 3, 9), true, ((mkRat (372697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 138, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (558697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [136, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (476531) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 131, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (67883) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [129, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (143731) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [128, 26, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (175957) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [127, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (174461) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [44, 26, 12, 133, 121, 23, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (99303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 125, 10, 107, 136, 145, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (117621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 138, 3, 132, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (53277) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 125, 16, 132, 142, 144], ⟨areaIndex (4, 6, 8), true, ((mkRat (102041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 148, 19, 16, 0, 114, 137], ⟨areaIndex (0, 2, 6), true, ((mkRat (144927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 148, 19, 16, 1, 8, 139], ⟨areaIndex (0, 3, 6), true, ((mkRat (13829) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [57, 148, 19, 16, 141, 117], ⟨areaIndex (1, 2, 6), true, ((mkRat (156371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 128, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (367259) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 128, 23, 122, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (50731) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 41, 38, 37, 8, 121, 139], ⟨areaIndex (0, 3, 9), true, ((mkRat (373979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 141, 130, 117], ⟨areaIndex (1, 2, 9), true, ((mkRat (249639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 149, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (237927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 154, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (559979) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 151, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (342371) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 155, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (435639) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [148, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (288041) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 147], ⟨areaIndex (1, 4, 9), true, ((mkRat (146277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 122, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (196081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 122, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (155797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [127, 163, 153, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (41207) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [144, 2, 160, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (465357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [127, 2, 161, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (55693) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [162, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (120723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [164, 10, 167, 113, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (98437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [164, 165, 36, 8, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (175971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [164, 166, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (83331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [162, 161, 170, 158, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (17417) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [169, 16, 167, 160, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (411) 4000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [162, 140, 164, 137, 23, 165, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (1407) 6250))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [164, 0, 113, 13, 163, 158, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (44837) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [156, 19, 143, 3, 137, 16, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (8079) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 169, 3, 157, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (232581) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [113, 19, 36, 3, 140, 16, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (179383) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [137, 170, 26, 8, 12, 162, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (288931) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 147, 2, 135, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (29461) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 146, 164, 179, 163, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (8501) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 165, 153, 157, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (73639) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 178, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (474931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [170, 8, 152], ⟨areaIndex (0, 3, 9), true, ((mkRat (380879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 183, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (566879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [181, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (120139) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 175, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (17379) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [168, 16, 177], ⟨areaIndex (1, 4, 7), true, ((mkRat (18541) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [172, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (231) 800))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [171, 26, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (36017) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [170, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (176331) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [186], ⟨areaIndex (2, 3, 4), false, ((mkRat (32621) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 167, 10, 150, 181, 153, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (23679) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 183, 3, 176, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (106697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 167, 16, 176, 188, 190], ⟨areaIndex (4, 6, 8), true, ((mkRat (51491) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 194, 19, 16, 0, 156, 182], ⟨areaIndex (0, 2, 6), true, ((mkRat (147611) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 194, 19, 16, 1, 8, 184], ⟨areaIndex (0, 3, 6), true, ((mkRat (17339) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [57, 194, 19, 16, 186, 159], ⟨areaIndex (1, 2, 6), true, ((mkRat (161633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 171, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (366459) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 171, 23, 164, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (51193) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 186, 174, 159], ⟨areaIndex (1, 2, 9), true, ((mkRat (257481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 195, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (240611) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 197, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (347633) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 200, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (443481) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [194, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (144491) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 193], ⟨areaIndex (1, 4, 9), true, ((mkRat (292697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 164, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (98667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 164, 5, 191], ⟨areaIndex (0, 3, 7), true, ((mkRat (79367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [170, 207, 199, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (41867) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [190, 2, 204, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (93449) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [170, 2, 205, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (11157) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [206, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (24171) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [208, 10, 211, 113, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (12347) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [208, 209, 36, 8, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (176767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [208, 210, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (168001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [206, 205, 214, 202, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (35363) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [213, 16, 211, 204, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (51603) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [202, 207, 173, 1, 187, 5, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (184471) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [206, 185, 208, 182, 23, 209, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (45969) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [201, 19, 189, 3, 182, 16, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (164539) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 213, 3, 184, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (116821) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [113, 19, 36, 3, 185, 16, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (89943) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [182, 214, 26, 8, 12, 206, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (36593) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 193, 2, 180, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (236501) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 192, 208, 223, 207, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (537) 3125))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 209, 199, 184, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (296543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 222, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (59843) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [214, 8, 198], ⟨areaIndex (0, 3, 9), true, ((mkRat (191909) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 227, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (284909) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [225, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (482543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 219, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (350539) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [212, 16, 221], ⟨areaIndex (1, 4, 7), true, ((mkRat (185831) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [216, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (144603) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [215, 26, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (72563) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [214, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (354001) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [230], ⟨areaIndex (2, 3, 4), false, ((mkRat (649461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 211, 10, 196, 225, 199, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (3711) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 227, 3, 220, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (106801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 211, 16, 220, 232, 234], ⟨areaIndex (4, 6, 8), true, ((mkRat (51657) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 238, 19, 16, 0, 201, 226], ⟨areaIndex (0, 2, 6), true, ((mkRat (297117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 238, 19, 16, 1, 8, 228], ⟨areaIndex (0, 3, 6), true, ((mkRat (111091) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 215, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (366203) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 215, 23, 208, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (102731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 230, 217, 203], ⟨areaIndex (1, 2, 9), true, ((mkRat (131353) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 239, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (483117) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 243, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (224353) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [238, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (144657) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 237], ⟨areaIndex (1, 4, 9), true, ((mkRat (292801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 208, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (197801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 208, 5, 235], ⟨areaIndex (0, 3, 7), true, ((mkRat (31967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [214, 249, 242, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (168451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [234, 2, 246, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (233957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [214, 2, 247, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (22331) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [248, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (15113) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [250, 10, 253, 113, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (49451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [250, 251, 36, 8, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (88531) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [250, 252, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (168513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [248, 247, 256, 230, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (17807) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [255, 16, 253, 246, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (103373) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [230, 249, 218, 1, 231, 5, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (11711) 62500))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [248, 229, 250, 226, 23, 251, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (231733) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [244, 19, 233, 3, 226, 16, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (165583) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 255, 3, 228, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (234083) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [113, 19, 36, 3, 229, 16, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (36027) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [226, 256, 26, 8, 12, 248, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (73551) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 237, 2, 224, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (236909) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 236, 250, 265, 249, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (86303) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 251, 242, 228, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (297333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 264, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (120051) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [256, 8, 241], ⟨areaIndex (0, 3, 9), true, ((mkRat (192421) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 269, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (285421) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [267, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (483333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 261, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (351583) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [254, 16, 263], ⟨areaIndex (1, 4, 7), true, ((mkRat (372037) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [258, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (289373) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [257, 26, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (36407) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [256, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (354513) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [272], ⟨areaIndex (2, 3, 4), false, ((mkRat (648417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 253, 10, 240, 267, 242, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (118891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 269, 3, 262, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (21369) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 253, 16, 262, 274, 276], ⟨areaIndex (4, 6, 8), true, ((mkRat (51719) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 280, 19, 16, 0, 244, 268], ⟨areaIndex (0, 2, 6), true, ((mkRat (297809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 280, 19, 16, 1, 8, 270], ⟨areaIndex (0, 3, 6), true, ((mkRat (277833) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 257, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (732163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 257, 23, 250, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (102859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 272, 259, 245], ⟨areaIndex (1, 2, 9), true, ((mkRat (53139) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 281, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (483809) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 285, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (90339) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [280, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (144719) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 279], ⟨areaIndex (1, 4, 9), true, ((mkRat (58569) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 250, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (24747) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 250, 5, 277], ⟨areaIndex (0, 3, 7), true, ((mkRat (160233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [256, 291, 284, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (168817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [276, 2, 288, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (234083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [256, 2, 289, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (111689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [290, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (120923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [292, 10, 295, 113, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (98949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [292, 294, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (33741) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [290, 289, 297, 272, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (44633) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [276, 16, 295, 288, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (103459) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [272, 291, 260, 1, 273, 5, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (47127) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [290, 271, 292, 268, 23, 293, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (232457) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [286, 19, 275, 3, 268, 16, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (166009) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 276, 3, 270, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (11713) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [113, 19, 36, 3, 271, 16, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (180233) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [268, 297, 26, 8, 12, 290, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (294761) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 279, 2, 266, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (237081) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 278, 292, 306, 291, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (172899) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 293, 284, 270, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (297617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 305, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (480761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [297, 8, 283], ⟨areaIndex (0, 3, 9), true, ((mkRat (385277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 310, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (571277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [308, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (483617) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 302, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (352009) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [296, 16, 304], ⟨areaIndex (1, 4, 7), true, ((mkRat (186091) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [299, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (289459) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [298, 26, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (91133) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [297, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (70941) 200000))⟩⟩,
    ⟨.relation (.anchorQuad true), [313], ⟨areaIndex (2, 3, 4), false, ((mkRat (647991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 295, 10, 282, 308, 284, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (59471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 310, 3, 303, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (53431) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 295, 16, 303, 315, 317], ⟨areaIndex (4, 6, 8), true, ((mkRat (10349) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 321, 19, 16, 0, 286, 309], ⟨areaIndex (0, 2, 6), true, ((mkRat (298067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 321, 19, 16, 1, 8, 311], ⟨areaIndex (0, 3, 6), true, ((mkRat (138939) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 298, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (732073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 298, 23, 292, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (102907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 313, 300, 287], ⟨areaIndex (1, 2, 9), true, ((mkRat (267039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 322, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (484067) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 326, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (453039) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [321, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (28949) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 320], ⟨areaIndex (1, 4, 9), true, ((mkRat (146431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 292, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (198041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 292, 5, 318], ⟨areaIndex (0, 3, 7), true, ((mkRat (160391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [297, 332, 325, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (42239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [317, 2, 329, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (117067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [297, 2, 330, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (446807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [331, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (12093) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [333, 10, 336, 113, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (98967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [333, 335, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (84389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [331, 330, 338, 313, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (35743) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [317, 16, 336, 329, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (103499) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [313, 332, 301, 1, 314, 5, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (188949) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [331, 312, 333, 309, 23, 334, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (232729) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [327, 19, 316, 3, 309, 16, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (166169) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 317, 3, 311, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (117169) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [113, 19, 36, 3, 312, 16, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (180269) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [309, 338, 26, 8, 12, 331, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (294973) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 320, 2, 307, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (237147) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 319, 333, 347, 332, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (17301) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 334, 325, 311, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (297733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 346, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (480973) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [338, 8, 324], ⟨areaIndex (0, 3, 9), true, ((mkRat (2409) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 351, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (7143) 12500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [349, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (483733) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 343, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (352169) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [337, 16, 345], ⟨areaIndex (1, 4, 7), true, ((mkRat (93059) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [340, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (289499) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [338, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (177389) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [354], ⟨areaIndex (2, 3, 4), false, ((mkRat (647831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 336, 10, 323, 349, 325, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (59481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 351, 3, 344, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (10687) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 336, 16, 344, 356, 357], ⟨areaIndex (4, 6, 8), true, ((mkRat (103511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 361, 19, 16, 0, 327, 350], ⟨areaIndex (0, 2, 6), true, ((mkRat (74541) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 361, 19, 16, 1, 8, 352], ⟨areaIndex (0, 3, 6), true, ((mkRat (55579) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [57, 361, 19, 16, 354, 328], ⟨areaIndex (1, 2, 6), true, ((mkRat (166171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 339, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (366019) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 339, 23, 333, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (4117) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 354, 341, 328], ⟨areaIndex (1, 2, 9), true, ((mkRat (53519) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 362, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (121041) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 364, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (352171) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 367, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (90719) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [361, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (289511) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 360], ⟨areaIndex (1, 4, 9), true, ((mkRat (29287) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [369, 19, 370, 16, 57], ⟨areaIndex (1, 2, 6), true, ((mkRat (83143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 333, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (39613) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 333, 5, 358], ⟨areaIndex (0, 3, 7), true, ((mkRat (160451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [338, 375, 366, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (169009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [357, 2, 371, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (117077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [338, 2, 372, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (446829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [374, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (30233) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [376, 10, 379, 113, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (49487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [376, 378, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (84403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [374, 372, 381, 369, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (5587) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [357, 16, 379, 371, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (51757) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [369, 375, 342, 1, 355, 5, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (37823) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [374, 353, 376, 350, 23, 377, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (116417) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 357, 3, 352, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (3662) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [113, 19, 36, 3, 353, 16, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (180283) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [350, 381, 26, 8, 12, 374, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (147527) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 360, 2, 348, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (9487) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 359, 376, 389, 375, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (173053) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 377, 366, 352, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (18611) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 388, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (240527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [381, 8, 365], ⟨areaIndex (0, 3, 9), true, ((mkRat (385503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 393, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (571503) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 373, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (176143) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [379, 386, 16], ⟨areaIndex (1, 3, 4), true, ((mkRat (4483) 10000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [380, 16, 387], ⟨areaIndex (1, 4, 7), true, ((mkRat (372257) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [383, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (144757) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [381, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (177403) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [395], ⟨areaIndex (2, 3, 4), false, ((mkRat (323857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 379, 10, 363, 391, 366, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (118969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 393, 3, 386, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (106873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 379, 16, 386, 398, 399], ⟨areaIndex (4, 6, 8), true, ((mkRat (51759) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 7, true⟩, [56, 380, 387, 16, 54, 60], ⟨areaIndex (3, 6, 7), false, ((mkRat (25711) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 403, 19, 16, 0, 368, 392], ⟨areaIndex (0, 2, 6), true, ((mkRat (1491) 5000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 403, 19, 16, 1, 8, 394], ⟨areaIndex (0, 3, 6), true, ((mkRat (555803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [57, 403, 19, 16, 395, 370], ⟨areaIndex (1, 2, 6), true, ((mkRat (16631) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 382, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (91503) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 382, 23, 376, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (25733) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 395, 384, 370], ⟨areaIndex (1, 2, 9), true, ((mkRat (267823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 405, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (2421) 5000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 407, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (35231) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [26, 410, 21], ⟨areaIndex (1, 2, 8), true, ((mkRat (453823) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [403, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (144759) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 402], ⟨areaIndex (1, 4, 9), true, ((mkRat (292873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [412, 19, 413, 16, 57], ⟨areaIndex (1, 2, 6), true, ((mkRat (83181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 376, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (7923) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 376, 5, 400], ⟨areaIndex (0, 3, 7), true, ((mkRat (160487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [381, 418, 409, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (21129) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [399, 2, 414, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (468323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [381, 2, 415, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (446837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [417, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (120933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [419, 421, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (84409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [417, 415, 423, 412, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (11177) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [399, 16, 422, 414, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (103519) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [412, 418, 385, 1, 397, 5, 45], ⟨areaIndex (1, 2, 7), true, ((mkRat (47299) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 399, 3, 394, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (234379) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [392, 423, 26, 8, 12, 417, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (147543) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 35, 8, 402, 2, 390, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (47437) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 401, 419, 429, 418, 35, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (17307) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 420, 409, 394, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (297793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [396, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (371913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 428, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (240543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [423, 8, 408], ⟨areaIndex (0, 3, 9), true, ((mkRat (385529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 434, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (571529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [431, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (483793) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 416, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (176181) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [422, 427, 16], ⟨areaIndex (1, 3, 4), true, ((mkRat (56039) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [425, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (289519) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [423, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (177409) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 430, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (35907) 100000))⟩⟩,
    ⟨.relation (.anchorQuad true), [437], ⟨areaIndex (2, 3, 4), false, ((mkRat (323819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [44, 26, 12, 428, 8, 417, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (381437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 422, 10, 406, 431, 409, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (29743) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [47, 34, 12, 434, 3, 427, 19], ⟨areaIndex (1, 6, 9), true, ((mkRat (53437) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 422, 16, 427, 439, 440], ⟨areaIndex (4, 6, 8), true, ((mkRat (103521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 446, 19, 16, 0, 411, 433], ⟨areaIndex (0, 2, 6), true, ((mkRat (59643) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 446, 19, 16, 1, 8, 435], ⟨areaIndex (0, 3, 6), true, ((mkRat (17369) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [57, 446, 19, 16, 437, 413], ⟨areaIndex (1, 2, 6), true, ((mkRat (166373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [59, 38, 26, 424, 43, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (146403) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 424, 23, 419, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (20587) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 41, 38, 37, 437, 426, 413], ⟨areaIndex (1, 2, 9), true, ((mkRat (26793) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 447, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (96843) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [24, 449, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (352373) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [446, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (289521) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [35, 16, 445], ⟨areaIndex (1, 4, 9), true, ((mkRat (146437) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [41, 444, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (76243) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [43, 432, 5, 2, 8], ⟨areaIndex (0, 1, 2), false, ((mkRat (682321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [419, 1, 438, 418, 45], ⟨areaIndex (1, 3, 7), true, ((mkRat (143183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 419, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (198079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 419, 5, 442], ⟨areaIndex (0, 3, 7), true, ((mkRat (16051) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [423, 461, 451, 8, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (42261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [440, 2, 455, 8, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (468329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [423, 2, 456, 8, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (446841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [460, 10, 24, 8, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (60467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [462, 464, 37, 8, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (21103) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [460, 456, 466, 454, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (178853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [440, 16, 465, 455, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (51761) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 19, 440, 3, 435, 16, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (14649) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [113, 19, 36, 3, 436, 16, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (180291) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [433, 466, 26, 8, 12, 460, 61], ⟨areaIndex (0, 2, 9), true, ((mkRat (295099) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 468, 8, 19, 2, 441, 53], ⟨areaIndex (0, 6, 8), true, ((mkRat (50017) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 463, 451, 435, 37, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (1489) 5000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [438, 45, 42], ⟨areaIndex (0, 1, 3), false, ((mkRat (371907) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [455, 49, 42], ⟨areaIndex (0, 1, 8), false, ((mkRat (328749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 471, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (481099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [466, 8, 450], ⟨areaIndex (0, 3, 9), true, ((mkRat (48193) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 477, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (71443) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [473, 12, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (2419) 5000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [465, 469, 16], ⟨areaIndex (1, 3, 4), true, ((mkRat (224159) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [468, 16, 19], ⟨areaIndex (1, 4, 8), true, ((mkRat (144761) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [466, 34, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (44353) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [45, 465, 10, 448, 461, 48], ⟨areaIndex (0, 6, 7), false, ((mkRat (372573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 465, 10, 448, 473, 451, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (59487) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 1, false⟩, [52, 26, 21, 452, 458, 475], ⟨areaIndex (0, 1, 9), false, ((mkRat (30013) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 7, true⟩, [53, 465, 16, 469, 459, 56], ⟨areaIndex (1, 6, 7), false, ((mkRat (197351) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [53, 465, 16, 469, 481, 482], ⟨areaIndex (4, 6, 8), true, ((mkRat (103523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [57, 487, 19, 16, 0, 453, 476], ⟨areaIndex (0, 2, 6), true, ((mkRat (14911) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [57, 487, 19, 16, 1, 8, 478], ⟨areaIndex (0, 3, 6), true, ((mkRat (555811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [57, 487, 19, 16, 4, 113, 479], ⟨areaIndex (0, 6, 7), true, ((mkRat (215509) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [59, 38, 26, 467, 23, 462, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (102937) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 476 (0, 2, 8) true, [((mkRat (-481099) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 453 (0, 2, 4) true, [((mkRat (-96843) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 474 (0, 1, 3) false, [((mkRat (371907) 500000), []), (-1, [0])]⟩,
    ⟨.endpoint 463 (0, 4, 8) false, [((mkRat (-468329) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 23 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 482 (3, 4, 8) false, [((mkRat (-169353) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 480 (1, 3, 4) true, [((mkRat (275841) 500000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 481 (1, 4, 8) false, [((mkRat (-144761) 500000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 488 (0, 2, 6) true, [((mkRat (-14911) 50000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 457 (6, 7, 8) true, [((mkRat (-76243) 250000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 487 (4, 6, 8) true, [((mkRat (-103523) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 6) false, [((mkRat (-93) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 491 (3, 7, 9) true, [((mkRat (-102937) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 38 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 466 (3, 4, 9) false, [((mkRat (-146103) 125000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 456 (1, 4, 9) false, [((mkRat (-146437) 500000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 490 (0, 6, 7) false, [((mkRat (-215509) 500000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 469 (1, 3, 6) true, [((mkRat (-14649) 62500), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 470 (1, 6, 7) false, [((mkRat (-180291) 1000000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 24 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 26 (2, 8, 9) true, [((mkRat (-93) 1000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 489 (0, 3, 6) true, [((mkRat (-555811) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 96 (0, 3, 6) true, [((mkRat (154139) 200000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 19 (1, 6, 8) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 1, 0), true, ((mkRat (1027) 2500), (mkRat (5411) 10000), (mkRat (3049) 10000)), ⟨.record 466, (mkRat (21103) 125000)⟩, ⟨.record 456, (mkRat (146437) 500000)⟩, ⟨.record 2, (mkRat (93) 1000)⟩, ⟨.record 477, (mkRat (48193) 125000)⟩, ⟨.record 99, (mkRat (75337) 125000)⟩, ⟨.record 1, (mkRat (103051) 250000)⟩, ⟨.record 485, (mkRat (30013) 50000)⟩⟩, true, ⟨.record 97, (mkRat (738001) 1000000)⟩⟩, [((mkRat (-21038631) 25000000), [0]), ((mkRat (2468041) 1562500), [0, 12])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (6843) 10000)), ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 36, (mkRat (279) 1000)⟩, ⟨.record 463, (mkRat (468329) 1000000)⟩, ⟨.record 461, (mkRat (16051) 100000)⟩, ⟨.record 60, (mkRat (450628090727) 1000000000000)⟩, ⟨.record 8, (mkRat (948735756037) 1000000000000)⟩, ⟨.record 48, (mkRat (97004896283) 100000000000)⟩⟩, true, ⟨.record 46, (mkRat (20992094111) 40000000000)⟩⟩, [((mkRat (-71108016289) 40000000000), []), ((mkRat (71108016289) 40000000000), [2, 3]), ((mkRat (-57562569) 25000000), [3, 9]), ((mkRat (57562569) 25000000), [8])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (6843) 10000)), ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 36, (mkRat (279) 1000)⟩, ⟨.record 463, (mkRat (468329) 1000000)⟩, ⟨.record 461, (mkRat (16051) 100000)⟩, ⟨.record 60, (mkRat (450628090727) 1000000000000)⟩, ⟨.record 8, (mkRat (948735756037) 1000000000000)⟩, ⟨.record 48, (mkRat (97004896283) 100000000000)⟩⟩, false, ⟨.record 45, (mkRat (989109943763) 1000000000000)⟩⟩, [((mkRat (-57562569) 25000000), []), ((mkRat (57562569) 25000000), [2, 3]), ((mkRat (-989109943763) 1000000000000), [2, 8]), ((mkRat (-57562569) 25000000), [3, 9]), ((mkRat (57562569) 25000000), [8]), ((mkRat (989109943763) 1000000000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (2003) 5000), (mkRat (401) 1250), (mkRat (3049) 10000)), ⟨.record 461, (mkRat (16051) 100000)⟩, ⟨.record 491, (mkRat (102937) 1000000)⟩, ⟨.record 37, (mkRat (93) 1000)⟩, ⟨.record 8, (mkRat (948735756037) 1000000000000)⟩, ⟨.record 97, (mkRat (738001) 1000000)⟩, ⟨.record 464, (mkRat (446841) 1000000)⟩, ⟨.record 443, (mkRat (381437) 1000000)⟩⟩, true, ⟨.record 45, (mkRat (989109943763) 1000000000000)⟩⟩, [((mkRat (-1264026446037) 1000000000000), []), ((mkRat (1264026446037) 1000000000000), [2, 3]), ((mkRat (-1264026446037) 1000000000000), [2, 12]), ((mkRat (-989109943763) 1000000000000), [3, 13]), ((mkRat (989109943763) 1000000000000), [12]), ((mkRat (1264026446037) 1000000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (2761) 5000), (mkRat (1) 2)), ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 457, (mkRat (76243) 250000)⟩, ⟨.record 472, (mkRat (50017) 200000)⟩, ⟨.record 461, (mkRat (16051) 100000)⟩, ⟨.record 404, (mkRat (25711) 62500)⟩, ⟨.record 489, (mkRat (555811) 1000000)⟩, ⟨.record 483, (mkRat (372573) 500000)⟩⟩, false, ⟨.record 96, (mkRat (154139) 200000)⟩⟩, [((mkRat (184172041) 100000000), [2, 6]), ((mkRat (-154139) 200000), [2, 8]), ((mkRat (-184172041) 100000000), [6, 9]), ((mkRat (-184172041) 100000000), [7]), ((mkRat (184172041) 100000000), [7, 8]), ((mkRat (154139) 200000), [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 1), true, ((mkRat (3049) 10000), (mkRat (2761) 5000), (mkRat (3049) 10000)), ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 457, (mkRat (76243) 250000)⟩, ⟨.record 19, (mkRat (93) 1000)⟩, ⟨.record 459, (mkRat (143183) 1000000)⟩, ⟨.record 404, (mkRat (25711) 62500)⟩, ⟨.record 469, (mkRat (14649) 62500)⟩, ⟨.record 486, (mkRat (197351) 500000)⟩⟩, false, ⟨.record 104, (mkRat (435533) 1000000)⟩⟩, [((mkRat (914711) 1000000), [0]), ((mkRat (-914711) 1000000), [0, 8]), ((mkRat (337561) 250000), [2, 6]), ((mkRat (-435533) 1000000), [2, 8]), ((mkRat (-337561) 250000), [6, 9]), ((mkRat (-337561) 250000), [7]), ((mkRat (337561) 250000), [7, 8]), ((mkRat (435533) 1000000), [9])]⟩,
    ⟨.endpoint 16 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 35 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    ⟨.endpoint 484 (6, 7, 9) true, [((mkRat (-59487) 500000), []), (1, [6, 9]), (-1, [6, 13]), (-1, [7, 8]), (1, [7, 12]), (1, [8, 13]), (-1, [9, 12])]⟩],
    [⟨0, 1, true, ((mkRat (204531) 500000))⟩,
    ⟨0, 2, true, ((mkRat (26363) 250000))⟩,
    ⟨1, 1, true, ((mkRat (481099) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (96843) 200000))⟩,
    ⟨3, 0, false, ((mkRat (371907) 500000))⟩,
    ⟨4, 10, true, ((mkRat (539289) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (10311) 25000))⟩,
    ⟨5, 3, true, ((mkRat (125031) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (88183) 100000))⟩,
    ⟨7, 9, true, ((mkRat (307313) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (814933) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (700187) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (136319) 200000))⟩,
    ⟨10, 9, false, ((mkRat (119119) 200000))⟩,
    ⟨10, 11, true, ((mkRat (700357) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (79331) 125000))⟩,
    ⟨11, 10, true, ((mkRat (27701) 50000))⟩,
    ⟨12, 7, true, ((mkRat (338183) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (551479) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (174949) 200000))⟩,
    ⟨15, 6, true, ((mkRat (146537) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (394993) 500000))⟩,
    ⟨17, 13, false, ((mkRat (865199) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (445607) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (513113) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (12997) 25000))⟩,
    ⟨20, 7, true, ((mkRat (9521) 20000))⟩,
    ⟨21, 7, true, ((mkRat (238763) 500000))⟩,
    ⟨22, 7, true, ((mkRat (106951) 200000))⟩,
    ⟨23, 6, false, ((mkRat (54731) 125000))⟩,
    ⟨24, 12, false, ((mkRat (151997) 200000))⟩,
    ⟨25, 7, true, ((mkRat (571263) 1000000))⟩,
    ⟨26, 7, false, ((mkRat (5439) 6250))⟩,
    ⟨27, 6, true, ((mkRat (6577) 40000))⟩,
    ⟨28, 7, true, ((mkRat (584651) 1000000))⟩,
    ⟨29, 2, false, ((mkRat (13009) 62500))⟩,
    ⟨29, 3, false, ((mkRat (9019) 40000))⟩,
    ⟨30, 11, true, ((mkRat (704149) 1000000))⟩,
    ⟨31, 12, true, ((mkRat (66597) 125000))⟩,
    ⟨32, 8, true, ((mkRat (790403) 1000000))⟩,
    ⟨33, 8, true, ((mkRat (210911) 250000))⟩,
    ⟨34, 13, true, ((mkRat (523479) 1000000))⟩,
    ⟨35, 6, false, ((mkRat (83693) 200000))⟩,
    ⟨36, 6, false, ((mkRat (322559) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (52731) 500000))⟩,
    ⟨4, 10, true, ((mkRat (556369) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (206231) 500000))⟩,
    ⟨5, 3, true, ((mkRat (146537) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (843967) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (63019) 200000))⟩,
    ⟨7, 10, false, ((mkRat (50641) 62500))⟩,
    ⟨8, 11, true, ((mkRat (180021) 250000))⟩,
    ⟨10, 9, false, ((mkRat (289821) 500000))⟩,
    ⟨10, 11, true, ((mkRat (187031) 250000))⟩,
    ⟨11, 0, false, ((mkRat (309699) 500000))⟩,
    ⟨11, 10, true, ((mkRat (72061) 125000))⟩,
    ⟨37, 6, true, ((mkRat (201233) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (76093) 100000))⟩,
    ⟨14, 7, false, ((mkRat (422013) 500000))⟩,
    ⟨16, 9, true, ((mkRat (162889) 500000))⟩,
    ⟨17, 13, false, ((mkRat (859881) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (277419) 500000))⟩,
    ⟨19, 12, true, ((mkRat (266993) 500000))⟩,
    ⟨24, 12, false, ((mkRat (732263) 1000000))⟩,
    ⟨26, 7, false, ((mkRat (418917) 500000))⟩,
    ⟨38, 7, false, ((mkRat (418893) 500000))⟩,
    ⟨39, 13, true, ((mkRat (27793) 50000))⟩,
    ⟨28, 7, true, ((mkRat (122757) 200000))⟩,
    ⟨29, 2, false, ((mkRat (18819) 100000))⟩,
    ⟨33, 8, true, ((mkRat (859417) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (494181) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (110193) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (579833) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (30029) 200000))⟩,
    ⟨6, 1, false, ((mkRat (166979) 200000))⟩,
    ⟨7, 9, true, ((mkRat (331533) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (100237) 125000))⟩,
    ⟨10, 9, false, ((mkRat (571923) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (155821) 200000))⟩,
    ⟨11, 0, false, ((mkRat (606667) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (293233) 500000))⟩,
    ⟨37, 6, true, ((mkRat (41947) 200000))⟩,
    ⟨13, 11, true, ((mkRat (788199) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (214327) 250000))⟩,
    ⟨18, 13, true, ((mkRat (294583) 500000))⟩,
    ⟨19, 0, false, ((mkRat (302441) 500000))⟩,
    ⟨19, 12, true, ((mkRat (543633) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (361227) 500000))⟩,
    ⟨26, 7, false, ((mkRat (415699) 500000))⟩,
    ⟨38, 7, false, ((mkRat (412941) 500000))⟩,
    ⟨28, 7, true, ((mkRat (62671) 100000))⟩,
    ⟨29, 2, false, ((mkRat (23093) 125000))⟩,
    ⟨29, 3, false, ((mkRat (221349) 1000000))⟩,
    ⟨33, 8, true, ((mkRat (172913) 200000))⟩],
    [((mkRat (206231) 500000), (mkRat (302441) 500000)), ((mkRat (494181) 1000000), (mkRat (166979) 200000)), ((mkRat (110193) 1000000), (mkRat (23093) 125000)), ((mkRat (30029) 200000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (62671) 100000), (mkRat (412941) 500000)), ((mkRat (172913) 200000), 1), ((mkRat (331533) 1000000), (mkRat (571923) 1000000)), ((mkRat (293233) 500000), (mkRat (100237) 125000)), ((mkRat (788199) 1000000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]⟩⟩

def ppmp_node_rmmmmpmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-70889895013) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-28481059889) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-13463422591) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-88467182877) 250000000000)),
    .box (0, 7, 9) true ((mkRat (-24046060937) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-31155171387) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-106342440677) 500000000000)),
    .box (1, 6, 9) false ((mkRat (6955585701) 100000000000)),
    .box (1, 7, 9) true ((mkRat (-2201600047) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-17554610659) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-47112694197) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-24138527641) 125000000000)),
    .box (2, 6, 9) false ((mkRat (-15325727173) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-54758457273) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-143672796963) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (2327772693) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-4570156111) 500000000000)),
    .box (4, 6, 9) true ((mkRat (580047423) 250000000000)),
    .box (6, 8, 9) false ((mkRat (20657572039) 250000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(4, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 8), false)⟩ true ((mkRat (81554330173) 125000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (206231) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 6) true, ((mkRat (30970817451) 100000000000))),
    (.floor (0, 2, 9) true, ((mkRat (145577321523) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (119888387543) 125000000000))),
    (.floor (0, 3, 6) true, ((mkRat (70889895013) 125000000000))),
    (.floor (0, 3, 9) true, ((mkRat (28481059889) 62500000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (32019824649) 200000000000))),
    (.floor (1, 2, 6) true, ((mkRat (68825954569) 500000000000))),
    (.floor (1, 2, 7) true, ((mkRat (11561319663) 40000000000))),
    (.floor (1, 2, 9) true, ((mkRat (31155171387) 100000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (116356737189) 500000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (302441) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (166979) 200000))),
    (.cap (0, 2, 8) true .box, ((mkRat (166979) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (196691014403) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (95330797791) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (467687776031) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (190044395543) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (136710372229) 200000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (63399367093) 100000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (145457647437) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (654444940881) 1000000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (605451553221) 1000000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (414729340183) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (17793049587) 31250000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (651751) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (7848070983) 20000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (579932602057) 1000000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (7297781169) 20000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (435674035717) 1000000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [23, 5, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (238577) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [38, 23, 10], ⟨areaIndex (0, 2, 9), false, ((mkRat (129779) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 8, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (20053) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 12, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (323651) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 14, 19], ⟨areaIndex (1, 2, 8), true, ((mkRat (497551) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [50, 23, 33], ⟨areaIndex (2, 4, 9), false, ((mkRat (465751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [58, 18, 59, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (46037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 6, 24, 3, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (171847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 62, 27, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (146617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 16, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (448529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 17, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (422097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 9, 22, 6, 37], ⟨areaIndex (3, 4, 6), true, ((mkRat (66379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [63, 64, 31, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (70163) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [63, 65, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (79499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [67, 15, 66, 16, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (106449) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 67, 2, 57, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (10621) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [55, 68, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (40243) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 64, 28, 57, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (328637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 71, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (63493) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [68, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (484111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 74, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (670111) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 61, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (92537) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [69, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (292449) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [20, 60], ⟨areaIndex (2, 3, 9), true, ((mkRat (126763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [37, 22, 9, 4, 74, 78, 68], ⟨areaIndex (3, 6, 9), true, ((mkRat (89263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [38, 23, 10, 71, 3, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (716631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [38, 23, 10, 71, 6, 20, 52], ⟨areaIndex (3, 4, 9), false, ((mkRat (39747) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [38, 23, 10, 71, 62, 21, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (50891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 7, 72, 82, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (125639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 29, 10, 74, 2, 70, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (110153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, true⟩, [45, 22, 15, 61, 36, 3, 39], ⟨areaIndex (0, 3, 6), false, ((mkRat (750883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, true⟩, [45, 22, 15, 61, 11, 46], ⟨areaIndex (1, 3, 6), false, ((mkRat (209821) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, true⟩, [45, 22, 15, 61, 13, 47], ⟨areaIndex (1, 6, 7), false, ((mkRat (182851) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 70, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (19269) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [46, 66, 15, 70, 77, 67], ⟨areaIndex (4, 6, 8), true, ((mkRat (109177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 89, 18, 15, 0, 6, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (592819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 89, 18, 15, 76, 59], ⟨areaIndex (1, 2, 6), true, ((mkRat (7783) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 33, 32, 76, 13, 59], ⟨areaIndex (1, 2, 9), true, ((mkRat (175429) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 91, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (15223) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 92, 19], ⟨areaIndex (1, 2, 8), true, ((mkRat (268429) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [89, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (295177) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 84], ⟨areaIndex (1, 4, 9), true, ((mkRat (296153) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 79, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (182263) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 83, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (311639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [93, 18, 94, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (205727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 6, 63, 3, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (45151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 75, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (14889) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [68, 100, 82, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (17629) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [67, 1, 95, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (241221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [68, 1, 96, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (228307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [102, 103, 31, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (371113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [102, 104, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (89291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 96, 106, 93, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (104579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [105, 15, 66, 95, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (22523) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [107, 10, 23, 104, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (47709) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 105, 88, 75, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (273969) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [73, 106, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (173769) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 108, 6, 18, 1, 97, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (25907) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 98, 102, 112, 100, 108, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (384021) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 103, 82, 75, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (172969) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 6), [0, 34, 110, 10, 88, 29, 85], ⟨areaIndex (1, 8, 9), true, ((mkRat (1939) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 111, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (266769) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [102, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (7407) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [106, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (100739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 118, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (137939) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 99, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (391727) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 92, 115], ⟨areaIndex (1, 2, 8), true, ((mkRat (67601) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [108, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (59723) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [107, 23, 109], ⟨areaIndex (2, 4, 8), true, ((mkRat (49697) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [38, 23, 10, 111, 117, 21, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (103267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 111, 119, 101], ⟨areaIndex (3, 8, 9), true, ((mkRat (93411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 111, 103, 123], ⟨areaIndex (4, 8, 9), true, ((mkRat (49013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 90, 114, 124, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (25623) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 125, 10, 118, 88, 110, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (55663) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 110, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (19509) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [46, 66, 15, 110, 122, 105], ⟨areaIndex (4, 6, 8), true, ((mkRat (3541) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 130, 18, 15, 0, 6, 119], ⟨areaIndex (0, 3, 6), true, ((mkRat (59721) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 130, 18, 15, 120, 121], ⟨areaIndex (1, 2, 6), true, ((mkRat (104557) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 126, 23, 107, 21, 102, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (26221) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 126, 32, 120, 13, 121], ⟨areaIndex (1, 2, 9), true, ((mkRat (182349) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [125, 118, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (345053) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 132, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (197557) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 134, 115], ⟨areaIndex (1, 2, 8), true, ((mkRat (69331) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [130, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (18707) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 128], ⟨areaIndex (1, 4, 9), true, ((mkRat (148663) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [107, 23, 126], ⟨areaIndex (2, 4, 8), true, ((mkRat (50023) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 126, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (142013) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 127, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (62823) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [136, 18, 137, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (212977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 6, 102, 3, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (185451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 135, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (152791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [106, 144, 133, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (37317) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [105, 1, 138, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (491387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [106, 1, 139, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (115279) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [146, 147, 141, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (38317) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [146, 148, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (92207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 139, 150, 136, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (217063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [149, 15, 66, 138, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (115167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [145, 10, 23, 135, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (93891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [140, 10, 23, 147, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (99313) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 149, 129, 135, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (279061) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [116, 150, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (72157) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 152, 6, 18, 1, 113, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (263449) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 142, 146, 157, 144, 152, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (391259) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 147, 133, 135, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (353343) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 6), [0, 34, 155, 10, 129, 153, 85], ⟨areaIndex (1, 8, 9), true, ((mkRat (19569) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 156, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (109357) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [146, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (19547) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [150, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (509527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [153, 163, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (348209) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 143, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (398977) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 134, 160], ⟨areaIndex (1, 2, 8), true, ((mkRat (555543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 155, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (504819) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [152, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (301167) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [151, 23, 154], ⟨areaIndex (2, 4, 8), true, ((mkRat (12793) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 156, 164, 145], ⟨areaIndex (3, 8, 9), true, ((mkRat (47297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 156, 147, 169], ⟨areaIndex (4, 8, 9), true, ((mkRat (100337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 131, 159, 133, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (129267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 170, 10, 163, 129, 155, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (55979) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 155, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (24567) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [46, 66, 15, 155, 168, 149], ⟨areaIndex (4, 6, 8), true, ((mkRat (115543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 175, 18, 15, 0, 6, 164], ⟨areaIndex (0, 3, 6), true, ((mkRat (299359) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 175, 18, 15, 165, 166], ⟨areaIndex (1, 2, 6), true, ((mkRat (53511) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 171, 23, 151, 21, 146, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (106353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 171, 32, 165, 13, 166], ⟨areaIndex (1, 2, 9), true, ((mkRat (369391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [170, 163, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (697121) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 177, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (100011) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 179, 160], ⟨areaIndex (1, 2, 8), true, ((mkRat (140059) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [175, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (301543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 173], ⟨areaIndex (1, 4, 9), true, ((mkRat (148979) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [151, 23, 171], ⟨areaIndex (2, 4, 8), true, ((mkRat (513) 1250))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 171, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (286337) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 172, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (315267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [181, 18, 182, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (43067) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 180, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (1927) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [150, 162, 178, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (192639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [149, 1, 183, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (49637) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [150, 1, 184, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (462871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [190, 191, 186, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (389643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [190, 192, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (187707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 184, 194, 181, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (22069) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [193, 15, 66, 183, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (5827) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [189, 10, 23, 180, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (3793) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [185, 10, 23, 191, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (50503) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 193, 174, 180, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (281351) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [161, 194, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (184051) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 196, 6, 18, 1, 158, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (132671) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 187, 190, 201, 162, 196, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (395981) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 191, 178, 180, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (356627) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 198, 167, 10, 1, 197, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (99067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 200, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (277051) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [190, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (50381) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [194, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (25641) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [197, 207, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (140129) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 188, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (80267) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 179, 204], ⟨areaIndex (1, 2, 8), true, ((mkRat (280729) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 199, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (507109) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [196, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (15127) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [195, 23, 198], ⟨areaIndex (2, 4, 8), true, ((mkRat (51837) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 200, 208, 189], ⟨areaIndex (3, 8, 9), true, ((mkRat (95217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 200, 191, 213], ⟨areaIndex (4, 8, 9), true, ((mkRat (25371) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 176, 203, 178, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (2597) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 214, 10, 207, 174, 199, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (112263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 199, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (49297) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [46, 66, 15, 199, 212, 193], ⟨areaIndex (4, 6, 8), true, ((mkRat (58371) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 219, 18, 15, 0, 6, 208], ⟨areaIndex (0, 3, 6), true, ((mkRat (299833) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 219, 18, 15, 209, 210], ⟨areaIndex (1, 2, 6), true, ((mkRat (215899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 215, 23, 195, 21, 190, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (107217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 215, 32, 209, 13, 210], ⟨areaIndex (1, 2, 9), true, ((mkRat (371157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [214, 207, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (701037) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 221, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (401899) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 223, 204], ⟨areaIndex (1, 2, 8), true, ((mkRat (70403) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [219, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (151371) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 217], ⟨areaIndex (1, 4, 9), true, ((mkRat (298263) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [195, 23, 215], ⟨areaIndex (2, 4, 8), true, ((mkRat (207587) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 215, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (71871) 250000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 216, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (6317) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [225, 18, 226, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (216421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 224, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (38731) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [194, 206, 222, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (196279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [193, 1, 227, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (499047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [194, 1, 228, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (231893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [234, 235, 230, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (78651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [234, 236, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (189669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 228, 238, 225, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (27817) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [237, 15, 66, 227, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (7331) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [233, 10, 23, 224, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (47673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [229, 10, 23, 235, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (25459) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 237, 218, 224, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (282591) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [205, 238, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (74469) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 240, 6, 18, 1, 202, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (26649) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 231, 234, 245, 206, 240, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (199363) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 235, 222, 224, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (358489) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 242, 211, 10, 1, 241, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (99681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 244, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (111669) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [234, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (51291) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [238, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (257391) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [241, 251, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (87891) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 232, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (402421) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 223, 248], ⟨areaIndex (1, 2, 8), true, ((mkRat (281919) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 243, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (508349) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [240, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (4739) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [239, 23, 242], ⟨areaIndex (2, 4, 8), true, ((mkRat (104343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 244, 252, 233], ⟨areaIndex (3, 8, 9), true, ((mkRat (95579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 244, 235, 257], ⟨areaIndex (4, 8, 9), true, ((mkRat (102081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 220, 247, 222, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (130183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 258, 10, 251, 218, 243, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (112421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 243, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (9877) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [46, 66, 15, 243, 256, 237], ⟨areaIndex (4, 6, 8), true, ((mkRat (3669) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 263, 18, 15, 0, 6, 252], ⟨areaIndex (0, 3, 6), true, ((mkRat (300111) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 263, 18, 15, 253, 254], ⟨areaIndex (1, 2, 6), true, ((mkRat (54169) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 259, 23, 239, 21, 234, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (107737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 259, 32, 253, 13, 254], ⟨areaIndex (1, 2, 9), true, ((mkRat (371897) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [258, 251, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (703361) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 265, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (100669) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 267, 248], ⟨areaIndex (1, 2, 8), true, ((mkRat (282289) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [263, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (18963) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 261], ⟨areaIndex (1, 4, 9), true, ((mkRat (298421) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [239, 23, 259], ⟨areaIndex (2, 4, 8), true, ((mkRat (417617) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 259, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (288081) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 260, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (316183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [269, 18, 270, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (216899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 268, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (77689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [238, 250, 266, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (19849) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [237, 1, 271, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (62567) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [238, 1, 272, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (464297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [278, 279, 274, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (39533) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [278, 280, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (38171) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 272, 282, 269, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (223547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [66, 18, 246, 15, 86], ⟨areaIndex (4, 6, 8), true, ((mkRat (58893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [277, 10, 23, 268, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (11957) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [273, 10, 23, 279, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (51137) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 281, 262, 268, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (70827) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [249, 282, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (2999) 8000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 284, 6, 18, 1, 246, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (267189) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 275, 278, 289, 250, 284, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (400383) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 279, 266, 268, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (179793) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 286, 255, 10, 1, 285, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (100011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 288, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (4487) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [278, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (1659) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [282, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (8062) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [285, 295, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (44039) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 276, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (402899) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 267, 292], ⟨areaIndex (1, 2, 8), true, ((mkRat (141227) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 287, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (254533) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [284, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (151893) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [283, 23, 286], ⟨areaIndex (2, 4, 8), true, ((mkRat (418821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 288, 296, 277], ⟨areaIndex (3, 8, 9), true, ((mkRat (23949) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 288, 279, 301], ⟨areaIndex (4, 8, 9), true, ((mkRat (12801) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 264, 291, 266, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (6519) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 302, 10, 295, 262, 287, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (1758) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 287, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (12359) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [46, 66, 15, 287, 300, 281], ⟨areaIndex (4, 6, 8), true, ((mkRat (117803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 307, 18, 15, 0, 6, 296], ⟨areaIndex (0, 3, 6), true, ((mkRat (300279) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 307, 18, 15, 297, 298], ⟨areaIndex (1, 2, 6), true, ((mkRat (217023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 303, 23, 283, 21, 278, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (27013) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 303, 32, 297, 13, 298], ⟨areaIndex (1, 2, 9), true, ((mkRat (93057) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [302, 295, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (176191) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 309, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (403023) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 311, 292], ⟨areaIndex (1, 2, 8), true, ((mkRat (565239) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [307, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (303803) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 305], ⟨areaIndex (1, 4, 9), true, ((mkRat (18657) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [283, 23, 303], ⟨areaIndex (2, 4, 8), true, ((mkRat (83791) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 303, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (36051) 125000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 304, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (15819) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [313, 18, 314, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (1737) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 312, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (155651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [282, 294, 310, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (1249) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [281, 1, 315, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (50141) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [282, 1, 316, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (464599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [322, 323, 318, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (79311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [322, 324, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (95789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 316, 326, 313, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (1793) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [66, 18, 290, 15, 86], ⟨areaIndex (4, 6, 8), true, ((mkRat (118153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [321, 10, 23, 312, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (47921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [317, 10, 23, 323, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (2563) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 325, 306, 312, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (56747) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [293, 326, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (188203) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 328, 6, 18, 1, 290, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (33457) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 319, 322, 333, 294, 328, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (200707) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 323, 310, 312, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (72049) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 330, 299, 10, 1, 329, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (100199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 332, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (281203) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [322, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (8349) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [326, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (516691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [329, 339, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (705533) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 320, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (129) 320))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 311, 336], ⟨areaIndex (1, 2, 8), true, ((mkRat (565427) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 331, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (509493) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [328, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (304153) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [327, 23, 330], ⟨areaIndex (2, 4, 8), true, ((mkRat (83929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 332, 340, 321], ⟨areaIndex (3, 8, 9), true, ((mkRat (11991) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 332, 323, 345], ⟨areaIndex (4, 8, 9), true, ((mkRat (102597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 308, 335, 310, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (130499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 346, 10, 339, 306, 331, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (56283) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 331, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (98933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 328, 18, 15, 0, 6, 340], ⟨areaIndex (0, 3, 6), true, ((mkRat (300381) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 328, 18, 15, 341, 342], ⟨areaIndex (1, 2, 6), true, ((mkRat (21719) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 347, 23, 327, 21, 322, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (21649) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 347, 32, 341, 13, 342], ⟨areaIndex (1, 2, 9), true, ((mkRat (372387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [346, 339, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (705619) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 352, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (40319) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 354, 336], ⟨areaIndex (1, 2, 8), true, ((mkRat (282793) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 349], ⟨areaIndex (1, 4, 9), true, ((mkRat (149283) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [327, 23, 347], ⟨areaIndex (2, 4, 8), true, ((mkRat (209861) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 347, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (288597) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 348, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (316499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [356, 18, 357, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (5431) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 355, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (77909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [326, 338, 353, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (200669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [325, 1, 344, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (502097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [326, 1, 358, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (23239) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [364, 365, 360, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (24833) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [364, 366, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (96011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 358, 368, 356, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (224467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [66, 18, 334, 15, 86], ⟨areaIndex (4, 6, 8), true, ((mkRat (118381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [363, 10, 23, 355, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (23989) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [359, 10, 23, 365, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (51341) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 367, 350, 355, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (283999) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [337, 368, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (377343) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 370, 6, 18, 1, 334, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (133973) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 361, 364, 375, 338, 370, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (402047) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 365, 353, 355, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (180339) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 372, 343, 10, 1, 371, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (50159) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 374, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (563343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [364, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (104777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [368, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (103427) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [371, 381, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (706091) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 362, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (10081) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 354, 378], ⟨areaIndex (1, 2, 8), true, ((mkRat (113141) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 373, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (509757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [370, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (304381) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [369, 23, 372], ⟨areaIndex (2, 4, 8), true, ((mkRat (420149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 374, 382, 363], ⟨areaIndex (3, 8, 9), true, ((mkRat (96009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 374, 365, 387], ⟨areaIndex (4, 8, 9), true, ((mkRat (10273) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 351, 377, 353, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (5223) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 388, 10, 381, 350, 373, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (112599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 373, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (9897) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 370, 18, 15, 0, 6, 382], ⟨areaIndex (0, 3, 6), true, ((mkRat (600887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 370, 18, 15, 383, 384], ⟨areaIndex (1, 2, 6), true, ((mkRat (108639) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 389, 23, 369, 21, 364, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (108363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [54, 35, 389, 32, 383, 13, 384], ⟨areaIndex (1, 2, 9), true, ((mkRat (37247) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [388, 381, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (22067) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 394, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (201639) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [23, 396, 378], ⟨areaIndex (1, 2, 8), true, ((mkRat (141447) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 391], ⟨areaIndex (1, 4, 9), true, ((mkRat (298599) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [369, 23, 389], ⟨areaIndex (2, 4, 8), true, ((mkRat (420197) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 389, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (28873) 100000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 390, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (12663) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [398, 18, 399, 15, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (43461) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 397, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (155921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [368, 380, 395, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (100589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [367, 1, 386, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (502541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [368, 1, 400, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (116223) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [406, 407, 402, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (198913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [406, 408, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (38459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 400, 410, 398, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (224673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [66, 18, 376, 15, 86], ⟨areaIndex (4, 6, 8), true, ((mkRat (59261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [405, 10, 23, 397, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (48013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [401, 10, 23, 407, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (1606) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 409, 392, 397, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (71041) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [379, 410, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (188959) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 412, 6, 18, 1, 376, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (429) 1600))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [6, 403, 406, 417, 380, 412, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (402439) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 407, 395, 397, 32, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (360947) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 414, 385, 10, 1, 413, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (100393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 416, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (281959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [406, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (210063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [410, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (16169) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [413, 423, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (353217) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [22, 404, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (80661) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [23, 396, 420], ⟨areaIndex (1, 2, 8), true, ((mkRat (565863) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 415, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (254961) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [412, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (152261) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [411, 23, 414], ⟨areaIndex (2, 4, 8), true, ((mkRat (420457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 416, 424, 405], ⟨areaIndex (3, 8, 9), true, ((mkRat (48029) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 416, 407, 429], ⟨areaIndex (4, 8, 9), true, ((mkRat (102813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [39, 66, 9, 393, 419, 395, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (130623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 430, 10, 423, 392, 415, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (112619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [46, 66, 15, 415, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (49497) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [48, 412, 18, 15, 425, 426], ⟨areaIndex (1, 2, 6), true, ((mkRat (13583) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 431, 23, 411, 21, 406, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (27109) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [430, 423, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (353233) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [22, 435, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (6302) 15625))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [30, 15, 433], ⟨areaIndex (1, 4, 9), true, ((mkRat (298619) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [411, 23, 431], ⟨areaIndex (2, 4, 8), true, ((mkRat (210243) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 431, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (288813) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [35, 432, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (316623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [406, 0, 427, 422, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (48323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [21, 437, 27, 3, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (155983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [410, 422, 436, 6, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (50373) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [409, 1, 428, 6, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (251409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [410, 1, 439, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (1453) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [445, 446, 441, 6, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (199067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [445, 447, 32, 6, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (192463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [20, 439, 449, 438, 46], ⟨areaIndex (2, 4, 9), true, ((mkRat (112399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [66, 18, 418, 15, 86], ⟨areaIndex (4, 6, 8), true, ((mkRat (118609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [444, 10, 23, 437, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (96069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [440, 10, 23, 446, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (102847) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [6, 18, 448, 434, 437, 15, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (142133) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [421, 449, 23, 6, 10, 20, 52], ⟨areaIndex (0, 2, 9), true, ((mkRat (11821) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [23, 455, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (35267) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [445, 6, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (210377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [449, 6, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (64697) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [452, 458, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (141329) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [66, 454, 15], ⟨areaIndex (1, 3, 4), true, ((mkRat (63753) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [451, 15, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (304609) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [450, 23, 453], ⟨areaIndex (2, 4, 8), true, ((mkRat (84129) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 453, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (288847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [38, 23, 10, 455, 459, 444], ⟨areaIndex (3, 8, 9), true, ((mkRat (96089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [38, 23, 10, 455, 446, 462], ⟨areaIndex (4, 8, 9), true, ((mkRat (20573) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 464, 10, 458, 434, 454, 18], ⟨areaIndex (1, 6, 9), true, ((mkRat (14079) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [50, 465, 23, 450, 21, 445, 27], ⟨areaIndex (3, 7, 9), true, ((mkRat (339) 3125))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 456 (0, 2, 8) true, [((mkRat (-35267) 62500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 446 (0, 4, 8) false, [((mkRat (-251409) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 448 (3, 4, 8) false, [((mkRat (-699067) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 460 (1, 3, 4) true, [((mkRat (61247) 125000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 463 (4, 7, 8) true, [((mkRat (-288847) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 461 (1, 4, 8) false, [((mkRat (-304609) 1000000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 442 (6, 7, 8) true, [((mkRat (-316623) 1000000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 451 (4, 6, 8) true, [((mkRat (-118609) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 465 (4, 8, 9) false, [((mkRat (-20573) 200000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 449 (3, 4, 9) false, [((mkRat (-1192463) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 439 (1, 4, 9) false, [((mkRat (-298619) 1000000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 23 (2, 8, 9) true, [((mkRat (-93) 1000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 85 (0, 3, 6) true, [((mkRat (750883) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 466 (1, 6, 9) false, [((mkRat (-14079) 125000), []), (1, [0, 6]), (-1, [0, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 18 (1, 6, 8) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2687) 5000), (mkRat (709) 1000)), ⟨.record 27, (mkRat (93) 1000)⟩, ⟨.record 463, (mkRat (288847) 1000000)⟩, ⟨.record 446, (mkRat (251409) 500000)⟩, ⟨.record 457, (mkRat (210377) 1000000)⟩, ⟨.record 51, (mkRat (7848070983) 20000000000)⟩, ⟨.record 6, (mkRat (119888387543) 125000000000)⟩, ⟨.record 42, (mkRat (190044395543) 200000000000)⟩⟩, false, ⟨.record 39, (mkRat (196691014403) 200000000000)⟩⟩, [((mkRat (-2415416812629) 1000000000000), []), ((mkRat (2415416812629) 1000000000000), [2, 3]), ((mkRat (-196691014403) 200000000000), [2, 8]), ((mkRat (-2415416812629) 1000000000000), [3, 9]), ((mkRat (2415416812629) 1000000000000), [8]), ((mkRat (196691014403) 200000000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (2293) 5000), (mkRat (3293) 10000), (mkRat (3049) 10000)), ⟨.record 457, (mkRat (210377) 1000000)⟩, ⟨.record 467, (mkRat (339) 3125)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (119888387543) 125000000000)⟩, ⟨.record 80, (mkRat (716631) 1000000)⟩, ⟨.record 447, (mkRat (1453) 3125)⟩, ⟨.record 81, (mkRat (39747) 125000)⟩⟩, true, ⟨.record 39, (mkRat (196691014403) 200000000000)⟩⟩, [((mkRat (-179585992543) 125000000000), []), ((mkRat (179585992543) 125000000000), [2, 3]), ((mkRat (-179585992543) 125000000000), [2, 12]), ((mkRat (-196691014403) 200000000000), [3, 13]), ((mkRat (196691014403) 200000000000), [12]), ((mkRat (179585992543) 125000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 1), true, ((mkRat (3049) 10000), (mkRat (2813) 5000), (mkRat (3049) 10000)), ⟨.record 27, (mkRat (93) 1000)⟩, ⟨.record 442, (mkRat (316623) 1000000)⟩, ⟨.record 18, (mkRat (93) 1000)⟩, ⟨.record 443, (mkRat (48323) 250000)⟩, ⟨.record 53, (mkRat (7297781169) 20000000000)⟩, ⟨.record 454, (mkRat (142133) 500000)⟩, ⟨.record 87, (mkRat (182851) 500000)⟩⟩, false, ⟨.record 86, (mkRat (209821) 500000)⟩⟩, [((mkRat (11935997) 12500000), [0]), ((mkRat (-11935997) 12500000), [0, 8]), ((mkRat (8590761) 6250000), [2, 6]), ((mkRat (-209821) 500000), [2, 8]), ((mkRat (-8590761) 6250000), [6, 9]), ((mkRat (-8590761) 6250000), [7]), ((mkRat (8590761) 6250000), [7, 8]), ((mkRat (209821) 500000), [9])]⟩,
    ⟨.endpoint 32 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 34 (6, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [6, 13]), (1, [7, 10]), (-1, [7, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 30 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (503399) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (111391) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (35267) 62500))⟩,
    ⟨2, 10, true, ((mkRat (310581) 500000))⟩,
    ⟨3, 0, true, ((mkRat (8403) 20000))⟩,
    ⟨3, 3, true, ((mkRat (38437) 250000))⟩,
    ⟨4, 1, false, ((mkRat (415409) 500000))⟩,
    ⟨5, 8, true, ((mkRat (87963) 100000))⟩,
    ⟨5, 9, true, ((mkRat (178439) 500000))⟩,
    ⟨5, 10, false, ((mkRat (39903) 50000))⟩,
    ⟨6, 11, true, ((mkRat (396953) 500000))⟩,
    ⟨7, 0, false, ((mkRat (298799) 500000))⟩,
    ⟨8, 9, false, ((mkRat (275849) 500000))⟩,
    ⟨8, 11, true, ((mkRat (827073) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (568499) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (633219) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (43031) 200000))⟩,
    ⟨11, 11, true, ((mkRat (414863) 500000))⟩,
    ⟨12, 7, false, ((mkRat (407957) 500000))⟩,
    ⟨13, 13, false, ((mkRat (16807) 20000))⟩,
    ⟨14, 13, true, ((mkRat (315129) 500000))⟩,
    ⟨15, 12, true, ((mkRat (570703) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (717173) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (405237) 500000))⟩,
    ⟨18, 7, true, ((mkRat (640233) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (647103) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (181273) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (220299) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (883121) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (79887) 125000))⟩,
    ⟨23, 6, false, ((mkRat (305301) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (111937) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (422153) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (40897) 250000))⟩,
    ⟨4, 1, false, ((mkRat (25571) 31250))⟩,
    ⟨5, 8, true, ((mkRat (226213) 250000))⟩,
    ⟨5, 9, true, ((mkRat (182747) 500000))⟩,
    ⟨5, 10, false, ((mkRat (394261) 500000))⟩,
    ⟨8, 9, false, ((mkRat (134449) 250000))⟩,
    ⟨8, 11, true, ((mkRat (427369) 500000))⟩,
    ⟨9, 0, false, ((mkRat (2753) 5000))⟩,
    ⟨9, 10, true, ((mkRat (649609) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (1797) 8000))⟩,
    ⟨12, 7, false, ((mkRat (405103) 500000))⟩,
    ⟨13, 13, false, ((mkRat (835399) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (321167) 500000))⟩,
    ⟨15, 12, true, ((mkRat (579111) 1000000))⟩,
    ⟨24, 13, true, ((mkRat (162901) 250000))⟩,
    ⟨16, 12, false, ((mkRat (705887) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (403113) 500000))⟩,
    ⟨18, 7, true, ((mkRat (654729) 1000000))⟩,
    ⟨25, 13, false, ((mkRat (826891) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (165831) 250000))⟩,
    ⟨20, 2, false, ((mkRat (171641) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (219819) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (56827) 500000))⟩,
    ⟨3, 0, true, ((mkRat (16923) 40000))⟩,
    ⟨3, 3, true, ((mkRat (84453) 500000))⟩,
    ⟨4, 1, false, ((mkRat (80623) 100000))⟩,
    ⟨5, 8, true, ((mkRat (924953) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (379071) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (390367) 500000))⟩,
    ⟨8, 9, false, ((mkRat (65987) 125000))⟩,
    ⟨8, 11, true, ((mkRat (219891) 250000))⟩,
    ⟨9, 0, false, ((mkRat (267691) 500000))⟩,
    ⟨9, 10, true, ((mkRat (661633) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (231537) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (40307) 50000))⟩,
    ⟨14, 13, true, ((mkRat (658897) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (293323) 500000))⟩,
    ⟨24, 13, true, ((mkRat (340997) 500000))⟩,
    ⟨16, 12, false, ((mkRat (347921) 500000))⟩,
    ⟨17, 7, false, ((mkRat (401643) 500000))⟩,
    ⟨18, 7, true, ((mkRat (167773) 250000))⟩,
    ⟨26, 7, false, ((mkRat (802933) 1000000))⟩,
    ⟨25, 13, false, ((mkRat (80993) 100000))⟩,
    ⟨19, 7, true, ((mkRat (677571) 1000000))⟩,
    ⟨20, 2, false, ((mkRat (8317) 50000))⟩,
    ⟨20, 3, false, ((mkRat (54577) 250000))⟩],
    [((mkRat (16923) 40000), (mkRat (267691) 500000)), ((mkRat (35267) 62500), (mkRat (80623) 100000)), ((mkRat (56827) 500000), (mkRat (8317) 50000)), ((mkRat (84453) 500000), (mkRat (54577) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (305301) 1000000)), ((mkRat (677571) 1000000), (mkRat (802933) 1000000)), ((mkRat (924953) 1000000), 1), ((mkRat (379071) 1000000), (mkRat (65987) 125000)), ((mkRat (661633) 1000000), (mkRat (390367) 500000)), ((mkRat (219891) 250000), 1), ((mkRat (293323) 500000), (mkRat (347921) 500000)), ((mkRat (340997) 500000), (mkRat (80993) 100000))]⟩⟩

def ppmp_node_rmmmmpmppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-31339361583) 50000000000)),
    .box (0, 3, 9) true ((mkRat (-14156191043) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-14062575659) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-10245795039) 25000000000)),
    .box (0, 7, 9) true ((mkRat (-5269603757) 20000000000)),
    .box (1, 2, 9) true ((mkRat (-197147999209) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-90777253283) 250000000000)),
    .box (1, 6, 8) false ((mkRat (47771405381) 1000000000000)),
    .box (1, 6, 9) false ((mkRat (202585427) 500000000000)),
    .box (1, 7, 9) true ((mkRat (-17500105149) 125000000000)),
    .box (1, 8, 9) false ((mkRat (8558351419) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-45343819117) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-33791364849) 125000000000)),
    .box (2, 6, 8) false ((mkRat (-11750022351) 40000000000)),
    .box (2, 6, 9) false ((mkRat (-82659666277) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-12281326321) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-56014787189) 200000000000)),
    .box (3, 6, 9) false ((mkRat (-11885756903) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-32150151597) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-3894834021) 100000000000)),
    .box (6, 7, 9) true ((mkRat (1658979399) 250000000000)),
    .box (6, 8, 9) false ((mkRat (3049057931) 500000000000))], ⟨[(.floor (0, 1, 2) false, ((mkRat (596823441) 2500000000))),
    (.floor (0, 1, 3) false, ((mkRat (16923) 40000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (11196815259) 40000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 6) true, ((mkRat (23895896457) 62500000000))),
    (.floor (0, 2, 9) true, ((mkRat (12025941199) 31250000000))),
    (.floor (0, 3, 4) true, ((mkRat (12046083091) 12500000000))),
    (.floor (0, 3, 6) true, ((mkRat (31339361583) 50000000000))),
    (.floor (0, 3, 7) true, ((mkRat (212731) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (14156191043) 25000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (25303408751) 31250000000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (17361050717) 100000000000))),
    (.floor (1, 2, 6) true, ((mkRat (102097006771) 500000000000))),
    (.floor (1, 2, 7) true, ((mkRat (71169429111) 200000000000))),
    (.floor (1, 2, 9) true, ((mkRat (197147999209) 500000000000))),
    (.floor (1, 3, 4) true, ((mkRat (131737852013) 250000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (65147421747) 250000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (170793590231) 500000000000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (267691) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (14609771707) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (670541491) 5000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (80623) 100000))),
    (.cap (0, 2, 8) true .box, ((mkRat (80623) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (245200789369) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (211385695869) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (462401381509) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (467986316837) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (79021295377) 125000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (145162280359) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (749194117057) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (11149897997) 20000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (3977216399) 5000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (161118519917) 250000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (36658214077) 62500000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (93330307979) 250000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (89428918309) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (152957) 250000))),
    (.cap (3, 4, 6) true .box, ((mkRat (3765807527) 15625000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (67786412561) 125000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (70082911407) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (94975437053) 250000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [28, 6, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (57083) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [42, 28, 13], ⟨areaIndex (0, 2, 9), false, ((mkRat (62023) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [32, 10, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (752247) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 15, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (195097) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [28, 17, 23], ⟨areaIndex (1, 2, 8), true, ((mkRat (116059) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [60, 35, 37], ⟨areaIndex (4, 8, 9), false, ((mkRat (96951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [8, 2, 11, 1, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (24887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [64, 22, 65, 19, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (241763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [25, 63, 31, 4, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (92967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [29, 9, 31, 7, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (2517) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 57, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (19071) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 2, 20, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (457451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 2, 21, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (43061) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [24, 71, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (141983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [27, 71, 26, 12, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (133801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [70, 72, 34, 7, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (365991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [27, 21, 35, 64, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (112177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [76, 19, 74, 20, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (114279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [31, 12, 34, 9, 49], ⟨areaIndex (3, 4, 7), true, ((mkRat (44933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [69, 13, 28, 63, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (5411) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [77, 13, 28, 73, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (3069) 31250))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [26, 10, 33, 4, 77, 8, 43], ⟨areaIndex (2, 6, 9), true, ((mkRat (51471) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 76, 67, 63, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (310067) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [67, 76, 22, 7, 3, 74, 52], ⟨areaIndex (0, 6, 8), true, ((mkRat (16079) 62500))⟩⟩,
    ⟨.relation (.six 4 7 0 2 8 9), [61, 35, 28, 12, 13, 27, 60], ⟨areaIndex (0, 2, 9), true, ((mkRat (52697) 125000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 6 8), [8, 34, 84, 79, 63, 75, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (171887) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [9, 81, 31, 73, 63, 35, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (174717) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 78, 7, 22, 2, 86, 52], ⟨areaIndex (0, 6, 8), true, ((mkRat (263691) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 81, 18, 13, 2, 80, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (102589) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [24, 13, 7, 28, 40, 66, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (13621) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 5, 71], ⟨areaIndex (0, 2, 4), true, ((mkRat (570689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 85, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (75947) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [90, 10, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (153643) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [78, 71, 88], ⟨areaIndex (0, 4, 8), true, ((mkRat (18933) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 68, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (427763) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [28, 17, 89], ⟨areaIndex (1, 2, 8), true, ((mkRat (147471) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [78, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (300279) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [77, 28, 81], ⟨areaIndex (2, 4, 8), true, ((mkRat (207781) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [56, 28, 81], ⟨areaIndex (2, 4, 9), false, ((mkRat (21031) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [87, 90, 81], ⟨areaIndex (3, 4, 8), true, ((mkRat (381893) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [24, 99], ⟨areaIndex (2, 3, 9), true, ((mkRat (38361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [41, 26, 71, 5, 10, 101, 87], ⟨areaIndex (3, 6, 9), true, ((mkRat (211149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [42, 28, 13, 85, 4, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (8759) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [42, 28, 13, 85, 7, 24, 58], ⟨areaIndex (3, 4, 9), false, ((mkRat (275961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [42, 28, 13, 85, 9, 25, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (106811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 85, 93, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (55031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 85, 94, 98], ⟨areaIndex (4, 8, 9), true, ((mkRat (51267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [43, 74, 71, 8, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (25141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 106, 13, 10, 108, 83, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (7233) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, true⟩, [50, 26, 19, 68, 38, 4, 43], ⟨areaIndex (0, 3, 6), false, ((mkRat (72737) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, true⟩, [50, 26, 19, 68, 14, 52], ⟨areaIndex (1, 3, 6), false, ((mkRat (200247) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 74, 19, 83, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (21159) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 74, 19, 83, 97, 100], ⟨areaIndex (4, 6, 8), true, ((mkRat (60631) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [54, 113, 22, 19, 0, 91, 92], ⟨areaIndex (0, 2, 6), true, ((mkRat (41331) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [54, 113, 22, 19, 95, 96], ⟨areaIndex (1, 2, 6), true, ((mkRat (253511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 8, true⟩, [54, 113, 22, 19, 51, 56], ⟨areaIndex (2, 6, 8), false, ((mkRat (110309) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 33, 109, 19, 52, 87], ⟨areaIndex (3, 4, 6), false, ((mkRat (222999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 2, 4, false⟩, [116, 36, 28, 82, 26, 56], ⟨areaIndex (2, 4, 9), false, ((mkRat (194909) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [60, 37, 107, 35, 95, 16, 96], ⟨areaIndex (1, 2, 9), true, ((mkRat (53843) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 114, 71], ⟨areaIndex (0, 2, 4), true, ((mkRat (120333) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [106, 10, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (769309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 115, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (439511) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [28, 119, 89], ⟨areaIndex (1, 2, 8), true, ((mkRat (626333) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [113, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (153631) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [33, 19, 109], ⟨areaIndex (1, 4, 9), true, ((mkRat (9429) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [87, 106, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (387313) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [106, 102, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (414211) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 107, 37], ⟨areaIndex (4, 7, 8), true, ((mkRat (144267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [120, 1, 40, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (4871) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [122, 22, 123, 19, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (265517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [25, 121, 31, 4, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (23711) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [87, 9, 105, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (199937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 117, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (98621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [126, 2, 124, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (515341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [87, 2, 125, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (119097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [24, 133, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (143039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [132, 134, 128, 7, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (407161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [132, 135, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (49379) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [24, 125, 138, 122, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (256701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [138, 19, 136, 125, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (95469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [136, 22, 127, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (647) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [131, 13, 28, 121, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (110621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [139, 13, 28, 135, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (54961) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 137, 112, 121, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (80771) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [92, 138, 28, 7, 13, 24, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (431251) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 6), [1, 36, 144, 13, 112, 142, 110], ⟨areaIndex (1, 8, 9), true, ((mkRat (111491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 114, 133], ⟨areaIndex (0, 2, 4), true, ((mkRat (604931) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 145, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (617251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [132, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (227651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [138, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (580553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [142, 150, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (392087) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 130, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (451517) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [28, 119, 146], ⟨areaIndex (1, 2, 8), true, ((mkRat (127047) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [136, 144, 19], ⟨areaIndex (1, 3, 4), true, ((mkRat (559123) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [141, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (1577) 5000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [140, 19, 109], ⟨areaIndex (1, 4, 9), true, ((mkRat (304197) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [139, 28, 143], ⟨areaIndex (2, 4, 8), true, ((mkRat (459623) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [138, 142, 143], ⟨areaIndex (3, 4, 8), true, ((mkRat (418059) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [24, 118], ⟨areaIndex (2, 3, 9), true, ((mkRat (161291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [41, 26, 133, 114, 150, 159, 138], ⟨areaIndex (3, 6, 9), true, ((mkRat (3566) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 145, 151, 131], ⟨areaIndex (3, 8, 9), true, ((mkRat (7021) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 145, 134, 157], ⟨areaIndex (4, 8, 9), true, ((mkRat (112463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 161, 13, 150, 112, 144, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (117691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 136, 19, 144, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (107673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 136, 19, 144, 155, 158], ⟨areaIndex (4, 6, 8), true, ((mkRat (130329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 136, 19, 144, 156, 138], ⟨areaIndex (4, 6, 9), true, ((mkRat (96017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [54, 165, 22, 19, 129, 147, 148], ⟨areaIndex (0, 2, 6), true, ((mkRat (42667) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [54, 165, 22, 19, 152, 153], ⟨areaIndex (1, 2, 6), true, ((mkRat (135363) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 166, 163, 19, 52, 138], ⟨areaIndex (3, 4, 6), false, ((mkRat (42707) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 162, 28, 139, 25, 132, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (54627) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [60, 37, 162, 35, 152, 16, 153], ⟨areaIndex (1, 2, 9), true, ((mkRat (447661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 167, 133], ⟨areaIndex (0, 2, 4), true, ((mkRat (618291) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [161, 150, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (785889) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 168, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (228363) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [28, 171, 146], ⟨areaIndex (1, 2, 8), true, ((mkRat (81519) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [165, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (316329) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [166, 19, 163], ⟨areaIndex (1, 4, 9), true, ((mkRat (76677) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [139, 28, 162], ⟨areaIndex (2, 4, 8), true, ((mkRat (115541) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [138, 161, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (84463) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [161, 160, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (10839) 25000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 162, 37], ⟨areaIndex (4, 7, 8), true, ((mkRat (298463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [172, 1, 40, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (125361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [174, 22, 175, 19, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (138119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [25, 173, 31, 4, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (38667) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [138, 149, 170, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (26803) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 169, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (50169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [179, 2, 176, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (10679) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [138, 2, 177, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (121781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [24, 186, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (71797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [185, 187, 181, 7, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (53703) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [185, 188, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (4147) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [24, 177, 191, 174, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (3387) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [191, 19, 189, 177, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (49129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [189, 22, 180, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (67011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [184, 13, 28, 173, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (22591) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [178, 13, 28, 187, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (114903) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 190, 164, 173, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (165279) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [148, 191, 28, 7, 13, 24, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (27873) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 196, 154, 13, 2, 195, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (11329) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 167, 186], ⟨areaIndex (0, 2, 4), true, ((mkRat (77501) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 198, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (19749) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [185, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (121069) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [191, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (590387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [195, 203, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (398171) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 183, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (231119) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [28, 171, 199], ⟨areaIndex (1, 2, 8), true, ((mkRat (653951) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [189, 197, 19], ⟨areaIndex (1, 3, 4), true, ((mkRat (35447) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [194, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (160011) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [193, 19, 163], ⟨areaIndex (1, 4, 9), true, ((mkRat (308949) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [192, 28, 196], ⟨areaIndex (2, 4, 8), true, ((mkRat (478863) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [191, 195, 196], ⟨areaIndex (3, 4, 8), true, ((mkRat (54401) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [41, 26, 186, 167, 203, 159, 191], ⟨areaIndex (3, 6, 9), true, ((mkRat (235163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 198, 204, 184], ⟨areaIndex (3, 8, 9), true, ((mkRat (1427) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 198, 187, 210], ⟨areaIndex (4, 8, 9), true, ((mkRat (116829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 213, 13, 203, 164, 197, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (1187) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 189, 19, 197, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (6797) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 189, 19, 197, 208, 211], ⟨areaIndex (4, 6, 8), true, ((mkRat (26821) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 189, 19, 197, 209, 191], ⟨areaIndex (4, 6, 9), true, ((mkRat (98757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [54, 217, 22, 19, 182, 200, 201], ⟨areaIndex (0, 2, 6), true, ((mkRat (43769) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [54, 217, 22, 19, 205, 206], ⟨areaIndex (1, 2, 6), true, ((mkRat (278059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 218, 215, 19, 52, 191], ⟨areaIndex (3, 4, 6), false, ((mkRat (5229) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 214, 28, 192, 25, 185, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (3483) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [60, 37, 214, 35, 205, 16, 206], ⟨areaIndex (1, 2, 9), true, ((mkRat (454867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 219, 186], ⟨areaIndex (0, 2, 4), true, ((mkRat (157757) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [213, 203, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (797547) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 220, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (464059) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [28, 223, 199], ⟨areaIndex (1, 2, 8), true, ((mkRat (661157) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [217, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (64021) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [218, 19, 215], ⟨areaIndex (1, 4, 9), true, ((mkRat (310457) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [192, 28, 214], ⟨areaIndex (2, 4, 8), true, ((mkRat (480789) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [191, 213, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (438339) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [213, 212, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (442323) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 214, 37], ⟨areaIndex (4, 7, 8), true, ((mkRat (302829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [224, 1, 40, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (32027) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [226, 22, 227, 19, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (70077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [25, 225, 31, 4, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (195899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [191, 202, 222, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (112467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 221, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (101131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [231, 2, 228, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (541909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [191, 2, 229, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (494149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [24, 238, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (2877) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [237, 239, 233, 7, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (442027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [237, 240, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (53627) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [24, 229, 243, 226, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (279989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [243, 19, 241, 229, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (100249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [241, 22, 232, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (136117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [236, 13, 28, 225, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (22919) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [230, 13, 28, 239, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (117969) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 242, 216, 225, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (16757) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [201, 243, 28, 7, 13, 24, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (459937) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 248, 207, 13, 2, 247, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (11553) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 219, 238], ⟨areaIndex (0, 2, 4), true, ((mkRat (631821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 250, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (645937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [237, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (31581) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [243, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (119509) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [247, 255, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (40257) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 235, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (116577) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [28, 223, 251], ⟨areaIndex (1, 2, 8), true, ((mkRat (663397) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [241, 249, 19], ⟨areaIndex (1, 3, 4), true, ((mkRat (57199) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [246, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (322117) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [245, 19, 215], ⟨areaIndex (1, 4, 9), true, ((mkRat (311949) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [244, 28, 248], ⟨areaIndex (2, 4, 8), true, ((mkRat (245479) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [243, 247, 248], ⟨areaIndex (3, 4, 8), true, ((mkRat (13971) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [41, 26, 238, 219, 255, 159, 243], ⟨areaIndex (3, 6, 9), true, ((mkRat (30063) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 250, 256, 236], ⟨areaIndex (3, 8, 9), true, ((mkRat (115471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 250, 239, 262], ⟨areaIndex (4, 8, 9), true, ((mkRat (59571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 265, 13, 255, 216, 249, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (29829) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 241, 19, 249, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (109413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 241, 19, 249, 260, 263], ⟨areaIndex (4, 6, 8), true, ((mkRat (34103) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 241, 19, 249, 261, 243], ⟨areaIndex (4, 6, 9), true, ((mkRat (50291) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [54, 269, 22, 19, 234, 252, 253], ⟨areaIndex (0, 2, 6), true, ((mkRat (44687) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [54, 269, 22, 19, 257, 258], ⟨areaIndex (1, 2, 6), true, ((mkRat (140713) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 270, 267, 19, 52, 243], ⟨areaIndex (3, 4, 6), false, ((mkRat (20619) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 266, 28, 244, 25, 237, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (56527) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [60, 37, 266, 35, 257, 16, 258], ⟨areaIndex (1, 2, 9), true, ((mkRat (7159) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 271, 238], ⟨areaIndex (0, 2, 4), true, ((mkRat (641001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [265, 255, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (12594) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 272, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (233713) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [28, 275, 251], ⟨areaIndex (1, 2, 8), true, ((mkRat (333353) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [269, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (80603) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [270, 19, 267], ⟨areaIndex (1, 4, 9), true, ((mkRat (156449) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [244, 28, 266], ⟨areaIndex (2, 4, 8), true, ((mkRat (492131) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [243, 265, 266], ⟨areaIndex (3, 4, 8), true, ((mkRat (449121) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [265, 264, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (17959) 40000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 266, 37], ⟨areaIndex (4, 7, 8), true, ((mkRat (152571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [276, 1, 40, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (130259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [278, 22, 279, 19, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (282529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 7, 237, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (261469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [25, 277, 31, 4, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (98881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [243, 254, 274, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (116411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 273, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (10167) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [283, 2, 280, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (273457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [243, 2, 281, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (31177) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [288, 291, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (28827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [290, 292, 285, 7, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (450221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [290, 293, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (219837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [288, 281, 296, 278, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (286389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [296, 19, 294, 281, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (50851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [294, 22, 284, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (137727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [289, 13, 28, 277, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (115787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [282, 13, 28, 292, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (23971) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 295, 268, 277, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (338267) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [253, 296, 28, 7, 13, 288, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (11799) 25000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [25, 301, 31, 297, 289, 35, 104], ⟨areaIndex (2, 7, 8), true, ((mkRat (6361) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 37, 292, 274, 277, 35, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (52189) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 301, 259, 13, 2, 300, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (23383) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 271, 291], ⟨areaIndex (0, 2, 4), true, ((mkRat (32077) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 303, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (16449) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [290, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (32567) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [296, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (301437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [300, 310, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (811661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [305, 13, 37], ⟨areaIndex (0, 7, 8), true, ((mkRat (75439) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 287, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (468529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [28, 275, 306], ⟨areaIndex (1, 2, 8), true, ((mkRat (668091) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [294, 302, 19], ⟨areaIndex (1, 3, 4), true, ((mkRat (287701) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [299, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (323727) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [298, 19, 267], ⟨areaIndex (1, 4, 9), true, ((mkRat (157009) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [297, 28, 301], ⟨areaIndex (2, 4, 8), true, ((mkRat (124811) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [296, 300, 301], ⟨areaIndex (3, 4, 8), true, ((mkRat (455479) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [288, 118], ⟨areaIndex (2, 3, 9), true, ((mkRat (32367) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [41, 26, 291, 271, 310, 320, 296], ⟨areaIndex (3, 6, 9), true, ((mkRat (122429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [42, 28, 13, 303, 7, 288, 58], ⟨areaIndex (3, 4, 9), false, ((mkRat (13793) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 303, 311, 289], ⟨areaIndex (3, 8, 9), true, ((mkRat (58219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 303, 292, 318], ⟨areaIndex (4, 8, 9), true, ((mkRat (30169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 7, 8, false⟩, [42, 28, 13, 303, 312, 304], ⟨areaIndex (7, 8, 9), true, ((mkRat (11637) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 323, 13, 310, 268, 302, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (119731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 294, 19, 302, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (13733) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 294, 19, 302, 316, 319], ⟨areaIndex (4, 6, 8), true, ((mkRat (8633) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 294, 19, 302, 317, 296], ⟨areaIndex (4, 6, 9), true, ((mkRat (1593) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [54, 328, 22, 19, 286, 307, 308], ⟨areaIndex (0, 2, 6), true, ((mkRat (90889) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [54, 328, 22, 19, 313, 314], ⟨areaIndex (1, 2, 6), true, ((mkRat (283149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 329, 326, 19, 52, 296], ⟨areaIndex (3, 4, 6), false, ((mkRat (25507) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 324, 28, 297, 25, 290, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (114253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [60, 325, 324, 35, 313, 16, 314], ⟨areaIndex (1, 2, 9), true, ((mkRat (459897) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 330, 291], ⟨areaIndex (0, 2, 4), true, ((mkRat (129823) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [323, 310, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (101539) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [305, 13, 325], ⟨areaIndex (0, 7, 8), true, ((mkRat (75451) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 331, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (469149) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [28, 334, 306], ⟨areaIndex (1, 2, 8), true, ((mkRat (167453) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [328, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (10129) 31250))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [329, 19, 326], ⟨areaIndex (1, 4, 9), true, ((mkRat (314683) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [297, 28, 324], ⟨areaIndex (2, 4, 8), true, ((mkRat (100013) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [296, 323, 324], ⟨areaIndex (3, 4, 8), true, ((mkRat (456951) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [323, 321, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (56787) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [335, 1, 40, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (132009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [338, 22, 339, 19, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (70933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 7, 290, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (65801) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [25, 336, 31, 4, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (199147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [296, 309, 333, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (238867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 332, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (102057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [343, 2, 340, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (55061) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [296, 2, 341, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (502271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [347, 350, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (903) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [349, 352, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (3499) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [322, 46, 35, 7, 352], ⟨areaIndex (3, 4, 7), false, ((mkRat (537) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [347, 341, 354, 338, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (72883) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [354, 19, 353, 341, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (102861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [353, 22, 344, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (139043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [348, 13, 28, 336, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (116673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [342, 13, 28, 351, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (121197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [304, 13, 28, 337, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (93107) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 343, 327, 336, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (85171) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [308, 354, 28, 7, 13, 347, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (96421) 200000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [25, 360, 31, 356, 348, 35, 322], ⟨areaIndex (2, 7, 8), true, ((mkRat (5157) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 361, 351, 333, 336, 35, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (420769) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 360, 315, 13, 2, 359, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (117901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 330, 350], ⟨areaIndex (0, 2, 4), true, ((mkRat (324751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 363, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (133621) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [349, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (266581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [354, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (606973) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [359, 370, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (408323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [365, 13, 361], ⟨areaIndex (0, 7, 8), true, ((mkRat (151719) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 346, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (117433) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [28, 334, 366], ⟨areaIndex (1, 2, 8), true, ((mkRat (335399) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [353, 362, 19], ⟨areaIndex (1, 3, 4), true, ((mkRat (144541) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [358, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (325043) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [357, 19, 326], ⟨areaIndex (1, 4, 9), true, ((mkRat (39449) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [356, 28, 360], ⟨areaIndex (2, 4, 8), true, ((mkRat (505729) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [354, 359, 360], ⟨areaIndex (3, 4, 8), true, ((mkRat (230903) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [347, 118], ⟨areaIndex (2, 3, 9), true, ((mkRat (162909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [41, 26, 350, 330, 370, 380, 354], ⟨areaIndex (3, 6, 9), true, ((mkRat (248531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [42, 28, 13, 363, 7, 347, 58], ⟨areaIndex (3, 4, 9), false, ((mkRat (275659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 363, 371, 348], ⟨areaIndex (3, 8, 9), true, ((mkRat (117173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 363, 351, 378], ⟨areaIndex (4, 8, 9), true, ((mkRat (2437) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 7, 8, false⟩, [42, 28, 13, 363, 372, 364], ⟨areaIndex (7, 8, 9), true, ((mkRat (46899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 383, 13, 370, 327, 362, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (30011) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 353, 19, 362, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (110213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 353, 19, 362, 376, 379], ⟨areaIndex (4, 6, 8), true, ((mkRat (139509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 353, 19, 362, 377, 354], ⟨areaIndex (4, 6, 9), true, ((mkRat (20613) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [54, 388, 22, 19, 345, 367, 368], ⟨areaIndex (0, 2, 6), true, ((mkRat (57589) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [54, 388, 22, 19, 1, 7, 371], ⟨areaIndex (0, 3, 6), true, ((mkRat (327897) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [54, 388, 22, 19, 373, 374], ⟨areaIndex (1, 2, 6), true, ((mkRat (284123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 389, 386, 19, 52, 354], ⟨areaIndex (3, 4, 6), false, ((mkRat (202427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 384, 28, 356, 25, 349, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (28793) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [60, 385, 384, 35, 373, 16, 374], ⟨areaIndex (1, 2, 9), true, ((mkRat (92213) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 390, 350], ⟨areaIndex (0, 2, 4), true, ((mkRat (655769) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [383, 370, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (408573) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [365, 13, 385], ⟨areaIndex (0, 7, 8), true, ((mkRat (607567) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 392, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (470123) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [28, 395, 366], ⟨areaIndex (1, 2, 8), true, ((mkRat (335983) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [388, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (325509) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [389, 19, 386], ⟨areaIndex (1, 4, 9), true, ((mkRat (316109) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [356, 28, 384], ⟨areaIndex (2, 4, 8), true, ((mkRat (253191) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [354, 383, 384], ⟨areaIndex (3, 4, 8), true, ((mkRat (462959) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [383, 381, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (28669) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [396, 1, 40, 39, 43], ⟨areaIndex (0, 1, 2), true, ((mkRat (33361) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 6, 8⟩), [399, 22, 400, 19, 54], ⟨areaIndex (1, 2, 6), true, ((mkRat (284511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 7, 349, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (132267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [354, 369, 394, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (243587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [408, 31, 25, 404, 355], ⟨areaIndex (2, 3, 8), true, ((mkRat (12599) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 393, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (6397) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [404, 2, 401, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (276771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [354, 2, 402, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (252497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [408, 411, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (28949) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [409, 413, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (113589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [382, 46, 35, 7, 413], ⟨areaIndex (3, 4, 7), false, ((mkRat (333443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [408, 402, 415, 399, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (29547) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [415, 19, 414, 402, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (51889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [414, 22, 405, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (4379) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [410, 13, 28, 397, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (14689) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [403, 13, 28, 412, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (15283) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [364, 13, 28, 398, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (46939) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 404, 387, 397, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (171347) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [368, 415, 28, 7, 13, 408, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (490517) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [25, 421, 31, 417, 410, 35, 382], ⟨areaIndex (2, 7, 8), true, ((mkRat (208941) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 422, 412, 394, 397, 35, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (106131) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 421, 375, 13, 2, 420, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (118703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [26, 390, 411], ⟨areaIndex (0, 2, 4), true, ((mkRat (10251) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 424, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (676517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [409, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (271301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [415, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (122043) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [420, 431, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (820727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [426, 13, 422], ⟨areaIndex (0, 7, 8), true, ((mkRat (305701) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 407, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (470511) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [28, 395, 427], ⟨areaIndex (1, 2, 8), true, ((mkRat (10512) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [419, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (20383) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [418, 19, 386], ⟨areaIndex (1, 4, 9), true, ((mkRat (158411) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [417, 28, 421], ⟨areaIndex (2, 4, 8), true, ((mkRat (255367) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [415, 420, 421], ⟨areaIndex (3, 4, 8), true, ((mkRat (233477) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [408, 118], ⟨areaIndex (2, 3, 9), true, ((mkRat (40933) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [41, 26, 411, 390, 431, 440, 415], ⟨areaIndex (3, 6, 9), true, ((mkRat (25149) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [42, 28, 13, 424, 7, 408, 58], ⟨areaIndex (3, 4, 9), false, ((mkRat (137753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 424, 432, 410], ⟨areaIndex (3, 8, 9), true, ((mkRat (4717) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 424, 412, 438], ⟨areaIndex (4, 8, 9), true, ((mkRat (61383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 7, 8, false⟩, [42, 28, 13, 424, 433, 425], ⟨areaIndex (7, 8, 9), true, ((mkRat (94627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [43, 414, 411, 391, 426, 394, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (144239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 443, 13, 431, 387, 423, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (7519) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 414, 19, 423, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (110503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 414, 19, 423, 436, 439], ⟨areaIndex (4, 6, 8), true, ((mkRat (140629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 414, 19, 423, 437, 415], ⟨areaIndex (4, 6, 9), true, ((mkRat (51969) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [54, 449, 22, 19, 406, 428, 429], ⟨areaIndex (0, 2, 6), true, ((mkRat (232941) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [54, 449, 22, 19, 1, 7, 432], ⟨areaIndex (0, 3, 6), true, ((mkRat (65681) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 1, 2, false⟩, [54, 449, 22, 19, 434, 435], ⟨areaIndex (1, 2, 6), true, ((mkRat (35601) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 450, 447, 19, 52, 415], ⟨areaIndex (3, 4, 6), false, ((mkRat (50279) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 444, 28, 417, 25, 409, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (115889) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [26, 451, 411], ⟨areaIndex (0, 2, 4), true, ((mkRat (330617) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [443, 431, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (41057) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [426, 13, 445], ⟨areaIndex (0, 7, 8), true, ((mkRat (612151) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [26, 453, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (58851) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [449, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (326629) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [450, 19, 447], ⟨areaIndex (1, 4, 9), true, ((mkRat (158621) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [417, 28, 444], ⟨areaIndex (2, 4, 8), true, ((mkRat (127809) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [415, 443, 444], ⟨areaIndex (3, 4, 8), true, ((mkRat (467869) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [443, 441, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (92483) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 7, 409, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (66393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [415, 430, 455, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (247337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [465, 31, 25, 463, 416], ⟨areaIndex (2, 3, 8), true, ((mkRat (102281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 454, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (10259) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [463, 2, 460, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (22237) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [415, 2, 461, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (126789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [465, 468, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (36239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [466, 470, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (229773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [442, 46, 35, 7, 470], ⟨areaIndex (3, 4, 7), false, ((mkRat (331739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [465, 461, 472, 459, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (298583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [472, 19, 471, 461, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (104511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [471, 22, 464, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (141039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [467, 13, 28, 457, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (29579) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [462, 13, 28, 469, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (61549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [425, 13, 28, 458, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (47357) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [456, 22, 462, 448, 429, 19, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (286163) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 463, 448, 457, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (344353) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [429, 472, 28, 7, 13, 465, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (31091) 62500))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 475, 7, 447, 2, 441, 52], ⟨areaIndex (0, 6, 9), true, ((mkRat (28479) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 446, 466, 483, 430, 475, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (254061) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 479, 469, 455, 457, 35, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (13373) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 482, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (10679) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [466, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (275051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [472, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (61281) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [477, 488, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (412063) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [26, 480, 19], ⟨areaIndex (1, 2, 4), true, ((mkRat (472163) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [476, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (327039) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [475, 19, 447], ⟨areaIndex (1, 4, 9), true, ((mkRat (63563) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [474, 28, 478], ⟨areaIndex (2, 4, 8), true, ((mkRat (514681) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [472, 477, 478], ⟨areaIndex (3, 4, 8), true, ((mkRat (471187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [42, 28, 13, 482, 7, 465, 58], ⟨areaIndex (3, 4, 9), false, ((mkRat (137693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 482, 489, 467], ⟨areaIndex (3, 8, 9), true, ((mkRat (5933) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 482, 469, 493], ⟨areaIndex (4, 8, 9), true, ((mkRat (15437) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [43, 471, 468, 452, 485, 455, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (28979) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 496, 13, 488, 448, 481, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (60261) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [52, 471, 19, 481, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (55371) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [52, 471, 19, 481, 491, 494], ⟨areaIndex (4, 6, 8), true, ((mkRat (8847) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 471, 19, 481, 492, 472], ⟨areaIndex (4, 6, 9), true, ((mkRat (327) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 502, 499, 19, 52, 472], ⟨areaIndex (3, 4, 6), false, ((mkRat (12503) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 497, 28, 474, 25, 466, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (116459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [496, 488, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (82447) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [501, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (5118) 15625))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [502, 19, 499], ⟨areaIndex (1, 4, 9), true, ((mkRat (159081) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [474, 28, 497], ⟨areaIndex (2, 4, 8), true, ((mkRat (515079) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [472, 496, 497], ⟨areaIndex (3, 4, 8), true, ((mkRat (471929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 7, 466, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (266397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [472, 487, 504, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (50071) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [510, 31, 25, 509, 473], ⟨areaIndex (2, 3, 8), true, ((mkRat (103491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 503, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (102783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [509, 2, 506, 7, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (557891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [472, 2, 507, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (254453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [510, 513, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (36281) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [511, 515, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (57969) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [495, 46, 35, 7, 515], ⟨areaIndex (3, 4, 7), false, ((mkRat (165189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [510, 507, 517, 490, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (150697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [517, 19, 516, 507, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (6569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [512, 13, 28, 505, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (118979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [508, 13, 28, 514, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (15471) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 22, 509, 500, 505, 19, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (345731) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [103, 56, 7, 28, 517, 486, 515], ⟨areaIndex (2, 3, 8), false, ((mkRat (354919) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [486, 517, 28, 7, 13, 510, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (125797) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 520, 7, 499, 2, 484, 52], ⟨areaIndex (0, 6, 9), true, ((mkRat (71469) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 498, 511, 526, 487, 520, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (128269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [28, 525, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (172297) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [511, 7, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (278069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [517, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (614913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [521, 530, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (206723) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [520, 19, 499], ⟨areaIndex (1, 4, 9), true, ((mkRat (159313) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [519, 28, 522], ⟨areaIndex (2, 4, 8), true, ((mkRat (259081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [42, 28, 13, 525, 7, 510, 58], ⟨areaIndex (3, 4, 9), false, ((mkRat (275291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 525, 531, 512], ⟨areaIndex (3, 8, 9), true, ((mkRat (119259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [42, 28, 13, 525, 514, 533], ⟨areaIndex (4, 8, 9), true, ((mkRat (31031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [45, 535, 13, 530, 500, 523, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (120703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 9, true⟩, [52, 516, 19, 523, 532, 517], ⟨areaIndex (4, 6, 9), true, ((mkRat (105209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 4, true⟩, [55, 538, 537, 19, 52, 517], ⟨areaIndex (3, 4, 6), false, ((mkRat (7967) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 536, 28, 519, 25, 511, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (58459) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [535, 530, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (206793) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [538, 19, 537], ⟨areaIndex (1, 4, 9), true, ((mkRat (4983) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [517, 535, 536], ⟨areaIndex (3, 4, 8), true, ((mkRat (475259) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [535, 527, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (468797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 7, 511, 4, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (267061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [524, 44, 31, 4, 541], ⟨areaIndex (2, 3, 7), false, ((mkRat (34189) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [517, 529, 540, 7, 103], ⟨areaIndex (3, 4, 7), true, ((mkRat (252811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [545, 31, 25, 543, 518], ⟨areaIndex (2, 3, 8), true, ((mkRat (208959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [19, 7, 539, 39, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (51471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [517, 2, 542, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (510331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [545, 549, 26, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (72631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [547, 550, 35, 7, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (58399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [534, 46, 547, 550, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (16687) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [551, 22, 544, 19, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (2228) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [548, 13, 28, 541, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (119519) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [62, 58, 528, 552, 13, 545, 7], ⟨areaIndex (2, 8, 9), false, ((mkRat (156189) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [528, 552, 28, 7, 13, 545, 58], ⟨areaIndex (0, 2, 9), true, ((mkRat (507939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [552, 7, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (616633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [555, 558, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (25911) 31250))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [554, 19, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (20537) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [42, 28, 13, 557, 559, 548], ⟨areaIndex (3, 8, 9), true, ((mkRat (119747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 8, false⟩, [45, 561, 13, 558, 45], ⟨areaIndex (0, 8, 9), false, ((mkRat (188423) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 false true,
    .rectangle 1 9 false false,
    .rectangle 2 8 false false,
    .rectangle 1 11 true false,
    .rectangle 2 10 true false,
    .rectangle 1 13 false false,
    .rectangle 3 9 true false,
    .rectangle 3 9 false true,
    .rectangle 3 11 false false,
    .rectangle 3 13 false false,
    .rectangle 8 11 false true,
    .rectangle 9 10 false false,
    .rectangle 8 13 false true,
    .rectangle 9 12 false false,
    .rectangle 10 13 false true,
    .rectangle 11 12 false false,
    .rectangle 0 3 true false,
    .rectangle 0 10 false false,
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.coordinate 1, .coordinate 9]), (-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 9]), (-1, [.area (2, 3, 7) true])],
    .identity [(1, [.coordinate 1, .coordinate 11]), (-1, [.coordinate 1, .coordinate 13]), (1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (2, 8, 9) true])],
    .identity [(-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.coordinate 11]), (-1, [.area (3, 7, 8) true])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 3, .coordinate 13]), (-1, [.coordinate 8]), (1, [.coordinate 8, .coordinate 13]), (-1, [.coordinate 9, .coordinate 12]), (1, [.coordinate 12]), (-1, [.area (4, 7, 9) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 10]), (-1, [.area (1, 4, 8) false])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(-1, [.coordinate 10, .coordinate 13]), (1, [.coordinate 11, .coordinate 12]), (-1, [.area (0, 8, 9) false])]], [58, 33, 96, 57, 63, 57, 20, 20, 28, 40, 50, 63, 40, 40, 19, 19, 100, 28, 33, 57, 63, 40, 28, 25, 72, 38], [((mkRat (2221273119421) 250000000000), []), ((mkRat (-3719) 125000), [0]), ((mkRat (2677) 500000), [1]), ((mkRat (-26209) 500000), [2]), ((mkRat (1241) 25000), [3]), ((mkRat (382233) 25000), [8]), (13, [8, 11]), ((mkRat (7423) 62500), [9]), ((mkRat (-16257) 125000), [10]), ((mkRat (-85059) 500000), [11]), ((mkRat (-362) 3125), [12]), ((mkRat (36629) 250000), [13]), (-72, [28]), (-25, [37]), (-38, [103]), (-28, [162]), (-33, [251]), (-57, [303]), (-63, [392]), (-40, [493])], [2, 4, 13, 25, 28, 31, 35, 39, 40, 54, 59, 546, 553, 556, 560, 562]⟩⟩

def ppmp_node_rmmmmpmppStage0Input : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]

def ppmp_node_rmmmmpmppStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmpmppStage0SignData1 : List SignStep := (ppmp_node_rmmmmpmppStage0.signs.drop 0).take 8
def ppmp_node_rmmmmpmppStage0Facts1 : List SFact := ppmp_node_rmmmmpmppStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppStage0Facts0
theorem ppmp_node_rmmmmpmppStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts0 ppmp_node_rmmmmpmppStage0SignData1 = some ppmp_node_rmmmmpmppStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0SignData2 : List SignStep := (ppmp_node_rmmmmpmppStage0.signs.drop 8).take 8
def ppmp_node_rmmmmpmppStage0Facts2 : List SFact := ppmp_node_rmmmmpmppStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppStage0Facts1
theorem ppmp_node_rmmmmpmppStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts1 ppmp_node_rmmmmpmppStage0SignData2 = some ppmp_node_rmmmmpmppStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0SignData3 : List SignStep := (ppmp_node_rmmmmpmppStage0.signs.drop 16).take 6
def ppmp_node_rmmmmpmppStage0Facts3 : List SFact := ppmp_node_rmmmmpmppStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppStage0Facts2
theorem ppmp_node_rmmmmpmppStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts2 ppmp_node_rmmmmpmppStage0SignData3 = some ppmp_node_rmmmmpmppStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts0 ppmp_node_rmmmmpmppStage0.signs = some ppmp_node_rmmmmpmppStage0Facts3 := by
  let chunks := ppmp_node_rmmmmpmppStage0SignData1 ++ (ppmp_node_rmmmmpmppStage0SignData2 ++ (ppmp_node_rmmmmpmppStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmmpmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts0 steps = some ppmp_node_rmmmmpmppStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpmppStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmmpmppStage0Signs2_checked (ppmp_node_rmmmmpmppStage0Signs3_checked)))

theorem ppmp_node_rmmmmpmppStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds5_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds6_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds7_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.area.seeds (56,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Seeds_checked : ppmp_node_rmmmmpmppStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppStage0Seeds0_checked, ppmp_node_rmmmmpmppStage0Seeds1_checked, ppmp_node_rmmmmpmppStage0Seeds2_checked, ppmp_node_rmmmmpmppStage0Seeds3_checked, ppmp_node_rmmmmpmppStage0Seeds4_checked, ppmp_node_rmmmmpmppStage0Seeds5_checked, ppmp_node_rmmmmpmppStage0Seeds6_checked, ppmp_node_rmmmmpmppStage0Seeds7_checked]

def ppmp_node_rmmmmpmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (21074238653) 125000000000))⟩,
    ⟨13, true, ((mkRat (103051) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (3251362101) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204503) 500000))⟩,
    ⟨29, true, ((mkRat (912696889) 5000000000))⟩,
    ⟨34, true, ((mkRat (948735756037) 1000000000000))⟩,
    ⟨38, true, ((mkRat (501767976913) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (65168566861) 100000000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (5666533801) 40000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨127, true, ((mkRat (17188849069) 100000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (46824527973) 250000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (25376983441) 125000000000))⟩,
    ⟨24, false, ((mkRat (176383) 200000))⟩,
    ⟨28, false, ((mkRat (176383) 200000))⟩,
    ⟨34, false, ((mkRat (989109943763) 1000000000000))⟩,
    ⟨37, false, ((mkRat (20992094111) 40000000000))⟩,
    ⟨38, false, ((mkRat (189535495567) 200000000000))⟩,
    ⟨47, false, ((mkRat (97004896283) 100000000000))⟩,
    ⟨48, false, ((mkRat (744002518133) 1000000000000))⟩,
    ⟨49, false, ((mkRat (7688417971) 10000000000))⟩,
    ⟨124, false, ((mkRat (38208297043) 62500000000))⟩,
    ⟨128, false, ((mkRat (26697409931) 31250000000))⟩,
    ⟨134, false, ((mkRat (131393503911) 200000000000))⟩,
    ⟨137, false, ((mkRat (502531) 1000000))⟩,
    ⟨138, false, ((mkRat (167559624939) 200000000000))⟩,
    ⟨147, false, ((mkRat (307676834109) 500000000000))⟩,
    ⟨148, false, ((mkRat (450645175413) 1000000000000))⟩,
    ⟨234, false, ((mkRat (660499818327) 1000000000000))⟩,
    ⟨248, false, ((mkRat (2224) 3125))⟩,
    ⟨347, false, ((mkRat (450628090727) 1000000000000))⟩,
    ⟨348, false, ((mkRat (124343979) 195312500))⟩,
    ⟨478, false, ((mkRat (9869139) 19531250))⟩,
    ⟨28, true, ((mkRat (368539) 1000000))⟩,
    ⟨37, true, ((mkRat (73339) 500000))⟩,
    ⟨347, true, ((mkRat (68143) 500000))⟩,
    ⟨48, true, ((mkRat (221201) 500000))⟩,
    ⟨49, true, ((mkRat (52009) 125000))⟩,
    ⟨346, true, ((mkRat (119797) 1000000))⟩,
    ⟨247, true, ((mkRat (89879) 500000))⟩,
    ⟨348, true, ((mkRat (20939) 62500))⟩,
    ⟨349, true, ((mkRat (37353) 250000))⟩,
    ⟨249, true, ((mkRat (142993) 1000000))⟩,
    ⟨468, true, ((mkRat (98301) 1000000))⟩,
    ⟨278, true, ((mkRat (94677) 1000000))⟩,
    ⟨26, true, ((mkRat (98619) 500000))⟩,
    ⟨36, true, ((mkRat (389257) 1000000))⟩,
    ⟨39, true, ((mkRat (293959) 1000000))⟩,
    ⟨129, true, ((mkRat (6719) 40000))⟩,
    ⟨126, true, ((mkRat (132067) 1000000))⟩,
    ⟨136, true, ((mkRat (22319) 100000))⟩,
    ⟨79, true, ((mkRat (18867) 100000))⟩,
    ⟨29, true, ((mkRat (126221) 500000))⟩,
    ⟨369, true, ((mkRat (25127) 250000))⟩,
    ⟨68, true, ((mkRat (9419) 40000))⟩,
    ⟨368, true, ((mkRat (20051) 62500))⟩,
    ⟨69, true, ((mkRat (206881) 1000000))⟩,
    ⟨79, true, ((mkRat (138257) 500000))⟩,
    ⟨28, true, ((mkRat (219221) 500000))⟩,
    ⟨38, true, ((mkRat (539757) 1000000))⟩,
    ⟨39, true, ((mkRat (65861) 200000))⟩,
    ⟨124, true, ((mkRat (318067) 1000000))⟩,
    ⟨128, true, ((mkRat (14159) 40000))⟩,
    ⟨148, true, ((mkRat (284301) 1000000))⟩,
    ⟨248, true, ((mkRat (328993) 1000000))⟩,
    ⟨348, true, ((mkRat (83853) 250000))⟩,
    ⟨36, false, ((mkRat (154139) 200000))⟩,
    ⟨39, false, ((mkRat (738001) 1000000))⟩,
    ⟨49, false, ((mkRat (749439) 1000000))⟩,
    ⟨139, false, ((mkRat (75337) 125000))⟩,
    ⟨379, true, ((mkRat (4933) 50000))⟩,
    ⟨679, true, ((mkRat (57879) 500000))⟩,
    ⟨169, true, ((mkRat (6611) 62500))⟩,
    ⟨367, true, ((mkRat (23001) 200000))⟩,
    ⟨136, false, ((mkRat (435533) 1000000))⟩,
    ⟨468, true, ((mkRat (49661) 500000))⟩,
    ⟨26, true, ((mkRat (34237) 125000))⟩,
    ⟨36, true, ((mkRat (549251) 1000000))⟩,
    ⟨126, true, ((mkRat (138689) 1000000))⟩,
    ⟨49, false, ((mkRat (9237) 12500))⟩,
    ⟨39, true, ((mkRat (366641) 1000000))⟩,
    ⟨129, true, ((mkRat (46461) 200000))⟩,
    ⟨369, true, ((mkRat (76883) 500000))⟩,
    ⟨47, true, ((mkRat (679543) 1000000))⟩,
    ⟨24, true, ((mkRat (57487) 125000))⟩,
    ⟨38, true, ((mkRat (552641) 1000000))⟩,
    ⟨124, true, ((mkRat (324689) 1000000))⟩,
    ⟨128, true, ((mkRat (83661) 200000))⟩,
    ⟨148, true, ((mkRat (142661) 500000))⟩,
    ⟨149, true, ((mkRat (4559) 15625))⟩,
    ⟨234, true, ((mkRat (48069) 250000))⟩,
    ⟨37, true, ((mkRat (152773) 1000000))⟩,
    ⟨347, true, ((mkRat (157761) 1000000))⟩,
    ⟨48, true, ((mkRat (229759) 500000))⟩,
    ⟨49, true, ((mkRat (110627) 250000))⟩,
    ⟨346, true, ((mkRat (60161) 500000))⟩,
    ⟨348, true, ((mkRat (173801) 500000))⟩,
    ⟨349, true, ((mkRat (81461) 500000))⟩,
    ⟨249, true, ((mkRat (82957) 500000))⟩,
    ⟨468, true, ((mkRat (50731) 500000))⟩,
    ⟨127, true, ((mkRat (87183) 500000))⟩,
    ⟨126, true, ((mkRat (30683) 200000))⟩,
    ⟨136, true, ((mkRat (231121) 1000000))⟩,
    ⟨29, true, ((mkRat (278879) 1000000))⟩,
    ⟨69, true, ((mkRat (232871) 1000000))⟩,
    ⟨369, true, ((mkRat (165733) 1000000))⟩,
    ⟨79, true, ((mkRat (290531) 1000000))⟩,
    ⟨28, true, ((mkRat (464879) 1000000))⟩,
    ⟨39, true, ((mkRat (372697) 1000000))⟩,
    ⟨38, true, ((mkRat (558697) 1000000))⟩,
    ⟨78, true, ((mkRat (476531) 1000000))⟩,
    ⟨124, true, ((mkRat (67883) 200000))⟩,
    ⟨148, true, ((mkRat (143731) 500000))⟩,
    ⟨248, true, ((mkRat (175957) 500000))⟩,
    ⟨348, true, ((mkRat (174461) 500000))⟩,
    ⟨379, true, ((mkRat (99303) 1000000))⟩,
    ⟨679, true, ((mkRat (117621) 1000000))⟩,
    ⟨169, true, ((mkRat (53277) 500000))⟩,
    ⟨468, true, ((mkRat (102041) 1000000))⟩,
    ⟨26, true, ((mkRat (144927) 500000))⟩,
    ⟨36, true, ((mkRat (13829) 25000))⟩,
    ⟨126, true, ((mkRat (156371) 1000000))⟩,
    ⟨49, false, ((mkRat (367259) 500000))⟩,
    ⟨379, true, ((mkRat (50731) 500000))⟩,
    ⟨39, true, ((mkRat (373979) 1000000))⟩,
    ⟨129, true, ((mkRat (249639) 1000000))⟩,
    ⟨24, true, ((mkRat (237927) 500000))⟩,
    ⟨38, true, ((mkRat (559979) 1000000))⟩,
    ⟨124, true, ((mkRat (342371) 1000000))⟩,
    ⟨128, true, ((mkRat (435639) 1000000))⟩,
    ⟨148, true, ((mkRat (288041) 1000000))⟩,
    ⟨149, true, ((mkRat (146277) 500000))⟩,
    ⟨234, true, ((mkRat (196081) 1000000))⟩,
    ⟨37, true, ((mkRat (155797) 1000000))⟩,
    ⟨347, true, ((mkRat (41207) 250000))⟩,
    ⟨48, true, ((mkRat (465357) 1000000))⟩,
    ⟨49, true, ((mkRat (55693) 125000))⟩,
    ⟨346, true, ((mkRat (120723) 1000000))⟩,
    ⟨467, true, ((mkRat (98437) 1000000))⟩,
    ⟨348, true, ((mkRat (175971) 500000))⟩,
    ⟨349, true, ((mkRat (83331) 500000))⟩,
    ⟨249, true, ((mkRat (17417) 100000))⟩,
    ⟨468, true, ((mkRat (411) 4000))⟩,
    ⟨247, true, ((mkRat (1407) 6250))⟩,
    ⟨127, true, ((mkRat (44837) 250000))⟩,
    ⟨126, true, ((mkRat (8079) 50000))⟩,
    ⟨136, true, ((mkRat (232581) 1000000))⟩,
    ⟨167, true, ((mkRat (179383) 1000000))⟩,
    ⟨29, true, ((mkRat (288931) 1000000))⟩,
    ⟨69, true, ((mkRat (29461) 125000))⟩,
    ⟨369, true, ((mkRat (8501) 50000))⟩,
    ⟨79, true, ((mkRat (73639) 250000))⟩,
    ⟨28, true, ((mkRat (474931) 1000000))⟩,
    ⟨39, true, ((mkRat (380879) 1000000))⟩,
    ⟨38, true, ((mkRat (566879) 1000000))⟩,
    ⟨78, true, ((mkRat (120139) 250000))⟩,
    ⟨124, true, ((mkRat (17379) 50000))⟩,
    ⟨147, true, ((mkRat (18541) 50000))⟩,
    ⟨148, true, ((mkRat (231) 800))⟩,
    ⟨248, true, ((mkRat (36017) 100000))⟩,
    ⟨348, true, ((mkRat (176331) 500000))⟩,
    ⟨234, false, ((mkRat (32621) 50000))⟩,
    ⟨679, true, ((mkRat (23679) 200000))⟩,
    ⟨169, true, ((mkRat (106697) 1000000))⟩,
    ⟨468, true, ((mkRat (51491) 500000))⟩,
    ⟨26, true, ((mkRat (147611) 500000))⟩,
    ⟨36, true, ((mkRat (17339) 31250))⟩,
    ⟨126, true, ((mkRat (161633) 1000000))⟩,
    ⟨49, false, ((mkRat (366459) 500000))⟩,
    ⟨379, true, ((mkRat (51193) 500000))⟩,
    ⟨129, true, ((mkRat (257481) 1000000))⟩,
    ⟨24, true, ((mkRat (240611) 500000))⟩,
    ⟨124, true, ((mkRat (347633) 1000000))⟩,
    ⟨128, true, ((mkRat (443481) 1000000))⟩,
    ⟨148, true, ((mkRat (144491) 500000))⟩,
    ⟨149, true, ((mkRat (292697) 1000000))⟩,
    ⟨234, true, ((mkRat (98667) 500000))⟩,
    ⟨37, true, ((mkRat (79367) 500000))⟩,
    ⟨347, true, ((mkRat (41867) 250000))⟩,
    ⟨48, true, ((mkRat (93449) 200000))⟩,
    ⟨49, true, ((mkRat (11157) 25000))⟩,
    ⟨346, true, ((mkRat (24171) 200000))⟩,
    ⟨467, true, ((mkRat (12347) 125000))⟩,
    ⟨348, true, ((mkRat (176767) 500000))⟩,
    ⟨349, true, ((mkRat (168001) 1000000))⟩,
    ⟨249, true, ((mkRat (35363) 200000))⟩,
    ⟨468, true, ((mkRat (51603) 500000))⟩,
    ⟨127, true, ((mkRat (184471) 1000000))⟩,
    ⟨247, true, ((mkRat (45969) 200000))⟩,
    ⟨126, true, ((mkRat (164539) 1000000))⟩,
    ⟨136, true, ((mkRat (116821) 500000))⟩,
    ⟨167, true, ((mkRat (89943) 500000))⟩,
    ⟨29, true, ((mkRat (36593) 125000))⟩,
    ⟨69, true, ((mkRat (236501) 1000000))⟩,
    ⟨369, true, ((mkRat (537) 3125))⟩,
    ⟨79, true, ((mkRat (296543) 1000000))⟩,
    ⟨28, true, ((mkRat (59843) 125000))⟩,
    ⟨39, true, ((mkRat (191909) 500000))⟩,
    ⟨38, true, ((mkRat (284909) 500000))⟩,
    ⟨78, true, ((mkRat (482543) 1000000))⟩,
    ⟨124, true, ((mkRat (350539) 1000000))⟩,
    ⟨147, true, ((mkRat (185831) 500000))⟩,
    ⟨148, true, ((mkRat (144603) 500000))⟩,
    ⟨248, true, ((mkRat (72563) 200000))⟩,
    ⟨348, true, ((mkRat (354001) 1000000))⟩,
    ⟨234, false, ((mkRat (649461) 1000000))⟩,
    ⟨679, true, ((mkRat (3711) 31250))⟩,
    ⟨169, true, ((mkRat (106801) 1000000))⟩,
    ⟨468, true, ((mkRat (51657) 500000))⟩,
    ⟨26, true, ((mkRat (297117) 1000000))⟩,
    ⟨36, true, ((mkRat (111091) 200000))⟩,
    ⟨49, false, ((mkRat (366203) 500000))⟩,
    ⟨379, true, ((mkRat (102731) 1000000))⟩,
    ⟨129, true, ((mkRat (131353) 500000))⟩,
    ⟨24, true, ((mkRat (483117) 1000000))⟩,
    ⟨128, true, ((mkRat (224353) 500000))⟩,
    ⟨148, true, ((mkRat (144657) 500000))⟩,
    ⟨149, true, ((mkRat (292801) 1000000))⟩,
    ⟨234, true, ((mkRat (197801) 1000000))⟩,
    ⟨37, true, ((mkRat (31967) 200000))⟩,
    ⟨347, true, ((mkRat (168451) 1000000))⟩,
    ⟨48, true, ((mkRat (233957) 500000))⟩,
    ⟨49, true, ((mkRat (22331) 50000))⟩,
    ⟨346, true, ((mkRat (15113) 125000))⟩,
    ⟨467, true, ((mkRat (49451) 500000))⟩,
    ⟨348, true, ((mkRat (88531) 250000))⟩,
    ⟨349, true, ((mkRat (168513) 1000000))⟩,
    ⟨249, true, ((mkRat (17807) 100000))⟩,
    ⟨468, true, ((mkRat (103373) 1000000))⟩,
    ⟨127, true, ((mkRat (11711) 62500))⟩,
    ⟨247, true, ((mkRat (231733) 1000000))⟩,
    ⟨126, true, ((mkRat (165583) 1000000))⟩,
    ⟨136, true, ((mkRat (234083) 1000000))⟩,
    ⟨167, true, ((mkRat (36027) 200000))⟩,
    ⟨29, true, ((mkRat (73551) 250000))⟩,
    ⟨69, true, ((mkRat (236909) 1000000))⟩,
    ⟨369, true, ((mkRat (86303) 500000))⟩,
    ⟨79, true, ((mkRat (297333) 1000000))⟩,
    ⟨28, true, ((mkRat (120051) 250000))⟩,
    ⟨39, true, ((mkRat (192421) 500000))⟩,
    ⟨38, true, ((mkRat (285421) 500000))⟩,
    ⟨78, true, ((mkRat (483333) 1000000))⟩,
    ⟨124, true, ((mkRat (351583) 1000000))⟩,
    ⟨147, true, ((mkRat (372037) 1000000))⟩,
    ⟨148, true, ((mkRat (289373) 1000000))⟩,
    ⟨248, true, ((mkRat (36407) 100000))⟩,
    ⟨348, true, ((mkRat (354513) 1000000))⟩,
    ⟨234, false, ((mkRat (648417) 1000000))⟩,
    ⟨679, true, ((mkRat (118891) 1000000))⟩,
    ⟨169, true, ((mkRat (21369) 200000))⟩,
    ⟨468, true, ((mkRat (51719) 500000))⟩,
    ⟨26, true, ((mkRat (297809) 1000000))⟩,
    ⟨36, true, ((mkRat (277833) 500000))⟩,
    ⟨49, false, ((mkRat (732163) 1000000))⟩,
    ⟨379, true, ((mkRat (102859) 1000000))⟩,
    ⟨129, true, ((mkRat (53139) 200000))⟩,
    ⟨24, true, ((mkRat (483809) 1000000))⟩,
    ⟨128, true, ((mkRat (90339) 200000))⟩,
    ⟨148, true, ((mkRat (144719) 500000))⟩,
    ⟨149, true, ((mkRat (58569) 200000))⟩,
    ⟨234, true, ((mkRat (24747) 125000))⟩,
    ⟨37, true, ((mkRat (160233) 1000000))⟩,
    ⟨347, true, ((mkRat (168817) 1000000))⟩,
    ⟨48, true, ((mkRat (234083) 500000))⟩,
    ⟨49, true, ((mkRat (111689) 250000))⟩,
    ⟨346, true, ((mkRat (120923) 1000000))⟩,
    ⟨467, true, ((mkRat (98949) 1000000))⟩,
    ⟨349, true, ((mkRat (33741) 200000))⟩,
    ⟨249, true, ((mkRat (44633) 250000))⟩,
    ⟨468, true, ((mkRat (103459) 1000000))⟩,
    ⟨127, true, ((mkRat (47127) 250000))⟩,
    ⟨247, true, ((mkRat (232457) 1000000))⟩,
    ⟨126, true, ((mkRat (166009) 1000000))⟩,
    ⟨136, true, ((mkRat (11713) 50000))⟩,
    ⟨167, true, ((mkRat (180233) 1000000))⟩,
    ⟨29, true, ((mkRat (294761) 1000000))⟩,
    ⟨69, true, ((mkRat (237081) 1000000))⟩,
    ⟨369, true, ((mkRat (172899) 1000000))⟩,
    ⟨79, true, ((mkRat (297617) 1000000))⟩,
    ⟨28, true, ((mkRat (480761) 1000000))⟩,
    ⟨39, true, ((mkRat (385277) 1000000))⟩,
    ⟨38, true, ((mkRat (571277) 1000000))⟩,
    ⟨78, true, ((mkRat (483617) 1000000))⟩,
    ⟨124, true, ((mkRat (352009) 1000000))⟩,
    ⟨147, true, ((mkRat (186091) 500000))⟩,
    ⟨148, true, ((mkRat (289459) 1000000))⟩,
    ⟨248, true, ((mkRat (91133) 250000))⟩,
    ⟨348, true, ((mkRat (70941) 200000))⟩,
    ⟨234, false, ((mkRat (647991) 1000000))⟩,
    ⟨679, true, ((mkRat (59471) 500000))⟩,
    ⟨169, true, ((mkRat (53431) 500000))⟩,
    ⟨468, true, ((mkRat (10349) 100000))⟩,
    ⟨26, true, ((mkRat (298067) 1000000))⟩,
    ⟨36, true, ((mkRat (138939) 250000))⟩,
    ⟨49, false, ((mkRat (732073) 1000000))⟩,
    ⟨379, true, ((mkRat (102907) 1000000))⟩,
    ⟨129, true, ((mkRat (267039) 1000000))⟩,
    ⟨24, true, ((mkRat (484067) 1000000))⟩,
    ⟨128, true, ((mkRat (453039) 1000000))⟩,
    ⟨148, true, ((mkRat (28949) 100000))⟩,
    ⟨149, true, ((mkRat (146431) 500000))⟩,
    ⟨234, true, ((mkRat (198041) 1000000))⟩,
    ⟨37, true, ((mkRat (160391) 1000000))⟩,
    ⟨347, true, ((mkRat (42239) 250000))⟩,
    ⟨48, true, ((mkRat (117067) 250000))⟩,
    ⟨49, true, ((mkRat (446807) 1000000))⟩,
    ⟨346, true, ((mkRat (12093) 100000))⟩,
    ⟨467, true, ((mkRat (98967) 1000000))⟩,
    ⟨349, true, ((mkRat (84389) 500000))⟩,
    ⟨249, true, ((mkRat (35743) 200000))⟩,
    ⟨468, true, ((mkRat (103499) 1000000))⟩,
    ⟨127, true, ((mkRat (188949) 1000000))⟩,
    ⟨247, true, ((mkRat (232729) 1000000))⟩,
    ⟨126, true, ((mkRat (166169) 1000000))⟩,
    ⟨136, true, ((mkRat (117169) 500000))⟩,
    ⟨167, true, ((mkRat (180269) 1000000))⟩,
    ⟨29, true, ((mkRat (294973) 1000000))⟩,
    ⟨69, true, ((mkRat (237147) 1000000))⟩,
    ⟨369, true, ((mkRat (17301) 100000))⟩,
    ⟨79, true, ((mkRat (297733) 1000000))⟩,
    ⟨28, true, ((mkRat (480973) 1000000))⟩,
    ⟨39, true, ((mkRat (2409) 6250))⟩,
    ⟨38, true, ((mkRat (7143) 12500))⟩,
    ⟨78, true, ((mkRat (483733) 1000000))⟩,
    ⟨124, true, ((mkRat (352169) 1000000))⟩,
    ⟨147, true, ((mkRat (93059) 250000))⟩,
    ⟨148, true, ((mkRat (289499) 1000000))⟩,
    ⟨348, true, ((mkRat (177389) 500000))⟩,
    ⟨234, false, ((mkRat (647831) 1000000))⟩,
    ⟨679, true, ((mkRat (59481) 500000))⟩,
    ⟨169, true, ((mkRat (10687) 100000))⟩,
    ⟨468, true, ((mkRat (103511) 1000000))⟩,
    ⟨26, true, ((mkRat (74541) 250000))⟩,
    ⟨36, true, ((mkRat (55579) 100000))⟩,
    ⟨126, true, ((mkRat (166171) 1000000))⟩,
    ⟨49, false, ((mkRat (366019) 500000))⟩,
    ⟨379, true, ((mkRat (4117) 40000))⟩,
    ⟨129, true, ((mkRat (53519) 200000))⟩,
    ⟨24, true, ((mkRat (121041) 250000))⟩,
    ⟨124, true, ((mkRat (352171) 1000000))⟩,
    ⟨128, true, ((mkRat (90719) 200000))⟩,
    ⟨148, true, ((mkRat (289511) 1000000))⟩,
    ⟨149, true, ((mkRat (29287) 100000))⟩,
    ⟨126, true, ((mkRat (83143) 500000))⟩,
    ⟨234, true, ((mkRat (39613) 200000))⟩,
    ⟨37, true, ((mkRat (160451) 1000000))⟩,
    ⟨347, true, ((mkRat (169009) 1000000))⟩,
    ⟨48, true, ((mkRat (117077) 250000))⟩,
    ⟨49, true, ((mkRat (446829) 1000000))⟩,
    ⟨346, true, ((mkRat (30233) 250000))⟩,
    ⟨467, true, ((mkRat (49487) 500000))⟩,
    ⟨349, true, ((mkRat (84403) 500000))⟩,
    ⟨249, true, ((mkRat (5587) 31250))⟩,
    ⟨468, true, ((mkRat (51757) 500000))⟩,
    ⟨127, true, ((mkRat (37823) 200000))⟩,
    ⟨247, true, ((mkRat (116417) 500000))⟩,
    ⟨136, true, ((mkRat (3662) 15625))⟩,
    ⟨167, true, ((mkRat (180283) 1000000))⟩,
    ⟨29, true, ((mkRat (147527) 500000))⟩,
    ⟨69, true, ((mkRat (9487) 40000))⟩,
    ⟨369, true, ((mkRat (173053) 1000000))⟩,
    ⟨79, true, ((mkRat (18611) 62500))⟩,
    ⟨28, true, ((mkRat (240527) 500000))⟩,
    ⟨39, true, ((mkRat (385503) 1000000))⟩,
    ⟨38, true, ((mkRat (571503) 1000000))⟩,
    ⟨124, true, ((mkRat (176143) 500000))⟩,
    ⟨134, true, ((mkRat (4483) 10000))⟩,
    ⟨147, true, ((mkRat (372257) 1000000))⟩,
    ⟨148, true, ((mkRat (144757) 500000))⟩,
    ⟨348, true, ((mkRat (177403) 500000))⟩,
    ⟨234, false, ((mkRat (323857) 500000))⟩,
    ⟨679, true, ((mkRat (118969) 1000000))⟩,
    ⟨169, true, ((mkRat (106873) 1000000))⟩,
    ⟨468, true, ((mkRat (51759) 500000))⟩,
    ⟨367, false, ((mkRat (25711) 62500))⟩,
    ⟨26, true, ((mkRat (1491) 5000))⟩,
    ⟨36, true, ((mkRat (555803) 1000000))⟩,
    ⟨126, true, ((mkRat (16631) 100000))⟩,
    ⟨49, false, ((mkRat (91503) 125000))⟩,
    ⟨379, true, ((mkRat (25733) 250000))⟩,
    ⟨129, true, ((mkRat (267823) 1000000))⟩,
    ⟨24, true, ((mkRat (2421) 5000))⟩,
    ⟨124, true, ((mkRat (35231) 100000))⟩,
    ⟨128, true, ((mkRat (453823) 1000000))⟩,
    ⟨148, true, ((mkRat (144759) 500000))⟩,
    ⟨149, true, ((mkRat (292873) 1000000))⟩,
    ⟨126, true, ((mkRat (83181) 500000))⟩,
    ⟨234, true, ((mkRat (7923) 40000))⟩,
    ⟨37, true, ((mkRat (160487) 1000000))⟩,
    ⟨347, true, ((mkRat (21129) 125000))⟩,
    ⟨48, true, ((mkRat (468323) 1000000))⟩,
    ⟨49, true, ((mkRat (446837) 1000000))⟩,
    ⟨346, true, ((mkRat (120933) 1000000))⟩,
    ⟨349, true, ((mkRat (84409) 500000))⟩,
    ⟨249, true, ((mkRat (11177) 62500))⟩,
    ⟨468, true, ((mkRat (103519) 1000000))⟩,
    ⟨127, true, ((mkRat (47299) 250000))⟩,
    ⟨136, true, ((mkRat (234379) 1000000))⟩,
    ⟨29, true, ((mkRat (147543) 500000))⟩,
    ⟨69, true, ((mkRat (47437) 200000))⟩,
    ⟨369, true, ((mkRat (17307) 100000))⟩,
    ⟨79, true, ((mkRat (297793) 1000000))⟩,
    ⟨13, false, ((mkRat (371913) 500000))⟩,
    ⟨28, true, ((mkRat (240543) 500000))⟩,
    ⟨39, true, ((mkRat (385529) 1000000))⟩,
    ⟨38, true, ((mkRat (571529) 1000000))⟩,
    ⟨78, true, ((mkRat (483793) 1000000))⟩,
    ⟨124, true, ((mkRat (176181) 500000))⟩,
    ⟨134, true, ((mkRat (56039) 125000))⟩,
    ⟨148, true, ((mkRat (289519) 1000000))⟩,
    ⟨348, true, ((mkRat (177409) 500000))⟩,
    ⟨368, true, ((mkRat (35907) 100000))⟩,
    ⟨234, false, ((mkRat (323819) 500000))⟩,
    ⟨349, false, ((mkRat (381437) 1000000))⟩,
    ⟨679, true, ((mkRat (29743) 250000))⟩,
    ⟨169, true, ((mkRat (53437) 500000))⟩,
    ⟨468, true, ((mkRat (103521) 1000000))⟩,
    ⟨26, true, ((mkRat (59643) 200000))⟩,
    ⟨36, true, ((mkRat (17369) 31250))⟩,
    ⟨126, true, ((mkRat (166373) 1000000))⟩,
    ⟨49, false, ((mkRat (146403) 200000))⟩,
    ⟨379, true, ((mkRat (20587) 200000))⟩,
    ⟨129, true, ((mkRat (26793) 100000))⟩,
    ⟨24, true, ((mkRat (96843) 200000))⟩,
    ⟨124, true, ((mkRat (352373) 1000000))⟩,
    ⟨148, true, ((mkRat (289521) 1000000))⟩,
    ⟨149, true, ((mkRat (146437) 500000))⟩,
    ⟨678, true, ((mkRat (76243) 250000))⟩,
    ⟨12, false, ((mkRat (682321) 1000000))⟩,
    ⟨137, true, ((mkRat (143183) 1000000))⟩,
    ⟨234, true, ((mkRat (198079) 1000000))⟩,
    ⟨37, true, ((mkRat (16051) 100000))⟩,
    ⟨347, true, ((mkRat (42261) 250000))⟩,
    ⟨48, true, ((mkRat (468329) 1000000))⟩,
    ⟨49, true, ((mkRat (446841) 1000000))⟩,
    ⟨346, true, ((mkRat (60467) 500000))⟩,
    ⟨349, true, ((mkRat (21103) 125000))⟩,
    ⟨249, true, ((mkRat (178853) 1000000))⟩,
    ⟨468, true, ((mkRat (51761) 500000))⟩,
    ⟨136, true, ((mkRat (14649) 62500))⟩,
    ⟨167, true, ((mkRat (180291) 1000000))⟩,
    ⟨29, true, ((mkRat (295099) 1000000))⟩,
    ⟨68, true, ((mkRat (50017) 200000))⟩,
    ⟨79, true, ((mkRat (1489) 5000))⟩,
    ⟨13, false, ((mkRat (371907) 500000))⟩,
    ⟨18, false, ((mkRat (328749) 500000))⟩,
    ⟨28, true, ((mkRat (481099) 1000000))⟩,
    ⟨39, true, ((mkRat (48193) 125000))⟩,
    ⟨38, true, ((mkRat (71443) 125000))⟩,
    ⟨78, true, ((mkRat (2419) 5000))⟩,
    ⟨134, true, ((mkRat (224159) 500000))⟩,
    ⟨148, true, ((mkRat (144761) 500000))⟩,
    ⟨348, true, ((mkRat (44353) 125000))⟩,
    ⟨67, false, ((mkRat (372573) 500000))⟩,
    ⟨679, true, ((mkRat (59487) 500000))⟩,
    ⟨19, false, ((mkRat (30013) 50000))⟩,
    ⟨167, false, ((mkRat (197351) 500000))⟩,
    ⟨468, true, ((mkRat (103523) 1000000))⟩,
    ⟨26, true, ((mkRat (14911) 50000))⟩,
    ⟨36, true, ((mkRat (555811) 1000000))⟩,
    ⟨67, true, ((mkRat (215509) 500000))⟩,
    ⟨379, true, ((mkRat (102937) 1000000))⟩]
theorem ppmp_node_rmmmmpmppStage0Records_eq : ppmp_node_rmmmmpmppStage0Records = ppmp_node_rmmmmpmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpmppStage0Area0_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area1_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area2_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area3_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area4_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area5_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area6_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area7_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area8_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area9_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area10_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area11_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area12_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area13_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area14_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area15_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area16_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area17_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area18_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area19_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area20_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area21_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area22_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area23_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area24_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area25_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area26_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area27_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area28_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area29_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area30_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area31_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area32_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area33_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area34_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area35_checked :
    ppmp_node_rmmmmpmppStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records (420,9) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Area_checked :
    ppmp_node_rmmmmpmppStage0.area.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 9)] ppmp_node_rmmmmpmppStage0Records_eq (by decide +kernel) ppmp_node_rmmmmpmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppStage0Area0_checked, ppmp_node_rmmmmpmppStage0Area1_checked, ppmp_node_rmmmmpmppStage0Area2_checked, ppmp_node_rmmmmpmppStage0Area3_checked, ppmp_node_rmmmmpmppStage0Area4_checked, ppmp_node_rmmmmpmppStage0Area5_checked, ppmp_node_rmmmmpmppStage0Area6_checked, ppmp_node_rmmmmpmppStage0Area7_checked, ppmp_node_rmmmmpmppStage0Area8_checked, ppmp_node_rmmmmpmppStage0Area9_checked, ppmp_node_rmmmmpmppStage0Area10_checked, ppmp_node_rmmmmpmppStage0Area11_checked, ppmp_node_rmmmmpmppStage0Area12_checked, ppmp_node_rmmmmpmppStage0Area13_checked, ppmp_node_rmmmmpmppStage0Area14_checked, ppmp_node_rmmmmpmppStage0Area15_checked, ppmp_node_rmmmmpmppStage0Area16_checked, ppmp_node_rmmmmpmppStage0Area17_checked, ppmp_node_rmmmmpmppStage0Area18_checked, ppmp_node_rmmmmpmppStage0Area19_checked, ppmp_node_rmmmmpmppStage0Area20_checked, ppmp_node_rmmmmpmppStage0Area21_checked, ppmp_node_rmmmmpmppStage0Area22_checked, ppmp_node_rmmmmpmppStage0Area23_checked, ppmp_node_rmmmmpmppStage0Area24_checked, ppmp_node_rmmmmpmppStage0Area25_checked, ppmp_node_rmmmmpmppStage0Area26_checked, ppmp_node_rmmmmpmppStage0Area27_checked, ppmp_node_rmmmmpmppStage0Area28_checked, ppmp_node_rmmmmpmppStage0Area29_checked, ppmp_node_rmmmmpmppStage0Area30_checked, ppmp_node_rmmmmpmppStage0Area31_checked, ppmp_node_rmmmmpmppStage0Area32_checked, ppmp_node_rmmmmpmppStage0Area33_checked, ppmp_node_rmmmmpmppStage0Area34_checked, ppmp_node_rmmmmpmppStage0Area35_checked]

theorem ppmp_node_rmmmmpmppStage0Factors0_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Factors1_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Factors2_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Factors3_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Factors4_checked :
    (listSlice ppmp_node_rmmmmpmppStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Factors_checked : ppmp_node_rmmmmpmppStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppStage0Factors0_checked, ppmp_node_rmmmmpmppStage0Factors1_checked, ppmp_node_rmmmmpmppStage0Factors2_checked, ppmp_node_rmmmmpmppStage0Factors3_checked, ppmp_node_rmmmmpmppStage0Factors4_checked]

def ppmp_node_rmmmmpmppStage0CutData1 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmpmppStage0CutBox1 : Box := [((mkRat (103051) 250000), (mkRat (371907) 500000)), ((mkRat (96843) 200000), (mkRat (176383) 200000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmppStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0CutData1 = some ppmp_node_rmmmmpmppStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData2 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmpmppStage0CutBox2 : Box := [((mkRat (10311) 25000), (mkRat (371907) 500000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (125031) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (307313) 1000000), (mkRat (60797) 100000)), ((mkRat (539289) 1000000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmppStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox1 ppmp_node_rmmmmpmppStage0CutData2 = some ppmp_node_rmmmmpmppStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData3 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmpmppStage0CutBox3 : Box := [((mkRat (10311) 25000), (mkRat (136319) 200000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (125031) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (307313) 1000000), (mkRat (119119) 200000)), ((mkRat (539289) 1000000), (mkRat (814933) 1000000)), ((mkRat (700357) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmppStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox2 ppmp_node_rmmmmpmppStage0CutData3 = some ppmp_node_rmmmmpmppStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData4 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmpmppStage0CutBox4 : Box := [((mkRat (10311) 25000), (mkRat (79331) 125000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (125031) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (551479) 1000000)), ((mkRat (338183) 1000000), (mkRat (174949) 200000)), ((mkRat (31551) 40000), 1), ((mkRat (307313) 1000000), (mkRat (119119) 200000)), ((mkRat (27701) 50000), (mkRat (814933) 1000000)), ((mkRat (700357) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmppStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox3 ppmp_node_rmmmmpmppStage0CutData4 = some ppmp_node_rmmmmpmppStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData5 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmpmppStage0CutBox5 : Box := [((mkRat (10311) 25000), (mkRat (79331) 125000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (125031) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146537) 1000000), (mkRat (551479) 1000000)), ((mkRat (338183) 1000000), (mkRat (174949) 200000)), ((mkRat (31551) 40000), 1), ((mkRat (307313) 1000000), (mkRat (119119) 200000)), ((mkRat (27701) 50000), (mkRat (814933) 1000000)), ((mkRat (700357) 1000000), 1), ((mkRat (445607) 1000000), (mkRat (394993) 500000)), ((mkRat (513113) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox4 ppmp_node_rmmmmpmppStage0CutData5 = some ppmp_node_rmmmmpmppStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData6 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmmpmppStage0CutBox6 : Box := [((mkRat (10311) 25000), (mkRat (79331) 125000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (125031) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146537) 1000000), (mkRat (54731) 125000)), ((mkRat (106951) 200000), (mkRat (174949) 200000)), ((mkRat (31551) 40000), 1), ((mkRat (307313) 1000000), (mkRat (119119) 200000)), ((mkRat (27701) 50000), (mkRat (814933) 1000000)), ((mkRat (700357) 1000000), 1), ((mkRat (12997) 25000), (mkRat (394993) 500000)), ((mkRat (513113) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox5 ppmp_node_rmmmmpmppStage0CutData6 = some ppmp_node_rmmmmpmppStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData7 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmmpmppStage0CutBox7 : Box := [((mkRat (10311) 25000), (mkRat (79331) 125000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (125031) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6577) 40000), (mkRat (54731) 125000)), ((mkRat (584651) 1000000), (mkRat (5439) 6250)), ((mkRat (31551) 40000), 1), ((mkRat (307313) 1000000), (mkRat (119119) 200000)), ((mkRat (27701) 50000), (mkRat (814933) 1000000)), ((mkRat (700357) 1000000), 1), ((mkRat (12997) 25000), (mkRat (151997) 200000)), ((mkRat (513113) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut7_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox6 ppmp_node_rmmmmpmppStage0CutData7 = some ppmp_node_rmmmmpmppStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData8 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmmpmppStage0CutBox8 : Box := [((mkRat (10311) 25000), (mkRat (79331) 125000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (26363) 250000), (mkRat (13009) 62500)), ((mkRat (125031) 1000000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6577) 40000), (mkRat (54731) 125000)), ((mkRat (584651) 1000000), (mkRat (5439) 6250)), ((mkRat (790403) 1000000), 1), ((mkRat (307313) 1000000), (mkRat (119119) 200000)), ((mkRat (27701) 50000), (mkRat (814933) 1000000)), ((mkRat (704149) 1000000), 1), ((mkRat (66597) 125000), (mkRat (151997) 200000)), ((mkRat (513113) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut8_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox7 ppmp_node_rmmmmpmppStage0CutData8 = some ppmp_node_rmmmmpmppStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData9 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmmpmppStage0CutBox9 : Box := [((mkRat (10311) 25000), (mkRat (79331) 125000)), ((mkRat (96843) 200000), (mkRat (88183) 100000)), ((mkRat (52731) 500000), (mkRat (13009) 62500)), ((mkRat (125031) 1000000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6577) 40000), (mkRat (322559) 1000000)), ((mkRat (584651) 1000000), (mkRat (5439) 6250)), ((mkRat (210911) 250000), 1), ((mkRat (307313) 1000000), (mkRat (119119) 200000)), ((mkRat (27701) 50000), (mkRat (814933) 1000000)), ((mkRat (704149) 1000000), 1), ((mkRat (66597) 125000), (mkRat (151997) 200000)), ((mkRat (523479) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut9_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox8 ppmp_node_rmmmmpmppStage0CutData9 = some ppmp_node_rmmmmpmppStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData10 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmmpmppStage0CutBox10 : Box := [((mkRat (206231) 500000), (mkRat (79331) 125000)), ((mkRat (96843) 200000), (mkRat (843967) 1000000)), ((mkRat (52731) 500000), (mkRat (13009) 62500)), ((mkRat (146537) 1000000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6577) 40000), (mkRat (322559) 1000000)), ((mkRat (584651) 1000000), (mkRat (5439) 6250)), ((mkRat (210911) 250000), 1), ((mkRat (63019) 200000), (mkRat (119119) 200000)), ((mkRat (556369) 1000000), (mkRat (814933) 1000000)), ((mkRat (704149) 1000000), 1), ((mkRat (66597) 125000), (mkRat (151997) 200000)), ((mkRat (523479) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut10_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox9 ppmp_node_rmmmmpmppStage0CutData10 = some ppmp_node_rmmmmpmppStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData11 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmmpmppStage0CutBox11 : Box := [((mkRat (206231) 500000), (mkRat (309699) 500000)), ((mkRat (96843) 200000), (mkRat (843967) 1000000)), ((mkRat (52731) 500000), (mkRat (13009) 62500)), ((mkRat (146537) 1000000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6577) 40000), (mkRat (322559) 1000000)), ((mkRat (584651) 1000000), (mkRat (5439) 6250)), ((mkRat (210911) 250000), 1), ((mkRat (63019) 200000), (mkRat (289821) 500000)), ((mkRat (556369) 1000000), (mkRat (50641) 62500)), ((mkRat (187031) 250000), 1), ((mkRat (66597) 125000), (mkRat (151997) 200000)), ((mkRat (523479) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut11_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox10 ppmp_node_rmmmmpmppStage0CutData11 = some ppmp_node_rmmmmpmppStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData12 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmmmmpmppStage0CutBox12 : Box := [((mkRat (206231) 500000), (mkRat (309699) 500000)), ((mkRat (96843) 200000), (mkRat (843967) 1000000)), ((mkRat (52731) 500000), (mkRat (13009) 62500)), ((mkRat (146537) 1000000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (201233) 1000000), (mkRat (322559) 1000000)), ((mkRat (584651) 1000000), (mkRat (422013) 500000)), ((mkRat (210911) 250000), 1), ((mkRat (162889) 500000), (mkRat (289821) 500000)), ((mkRat (72061) 125000), (mkRat (50641) 62500)), ((mkRat (76093) 100000), 1), ((mkRat (66597) 125000), (mkRat (151997) 200000)), ((mkRat (523479) 1000000), (mkRat (865199) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut12_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox11 ppmp_node_rmmmmpmppStage0CutData12 = some ppmp_node_rmmmmpmppStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData13 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmmmmpmppStage0CutBox13 : Box := [((mkRat (206231) 500000), (mkRat (309699) 500000)), ((mkRat (96843) 200000), (mkRat (843967) 1000000)), ((mkRat (52731) 500000), (mkRat (13009) 62500)), ((mkRat (146537) 1000000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (201233) 1000000), (mkRat (322559) 1000000)), ((mkRat (584651) 1000000), (mkRat (418917) 500000)), ((mkRat (210911) 250000), 1), ((mkRat (162889) 500000), (mkRat (289821) 500000)), ((mkRat (72061) 125000), (mkRat (50641) 62500)), ((mkRat (76093) 100000), 1), ((mkRat (266993) 500000), (mkRat (732263) 1000000)), ((mkRat (277419) 500000), (mkRat (859881) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut13_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox12 ppmp_node_rmmmmpmppStage0CutData13 = some ppmp_node_rmmmmpmppStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData14 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmmmmpmppStage0CutBox14 : Box := [((mkRat (206231) 500000), (mkRat (309699) 500000)), ((mkRat (96843) 200000), (mkRat (843967) 1000000)), ((mkRat (52731) 500000), (mkRat (18819) 100000)), ((mkRat (146537) 1000000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (201233) 1000000), (mkRat (322559) 1000000)), ((mkRat (122757) 200000), (mkRat (418893) 500000)), ((mkRat (859417) 1000000), 1), ((mkRat (162889) 500000), (mkRat (289821) 500000)), ((mkRat (72061) 125000), (mkRat (50641) 62500)), ((mkRat (76093) 100000), 1), ((mkRat (266993) 500000), (mkRat (732263) 1000000)), ((mkRat (27793) 50000), (mkRat (859881) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut14_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox13 ppmp_node_rmmmmpmppStage0CutData14 = some ppmp_node_rmmmmpmppStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData15 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rmmmmpmppStage0CutBox15 : Box := [((mkRat (206231) 500000), (mkRat (309699) 500000)), ((mkRat (494181) 1000000), (mkRat (166979) 200000)), ((mkRat (110193) 1000000), (mkRat (18819) 100000)), ((mkRat (30029) 200000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (201233) 1000000), (mkRat (322559) 1000000)), ((mkRat (122757) 200000), (mkRat (418893) 500000)), ((mkRat (859417) 1000000), 1), ((mkRat (162889) 500000), (mkRat (289821) 500000)), ((mkRat (579833) 1000000), (mkRat (50641) 62500)), ((mkRat (76093) 100000), 1), ((mkRat (266993) 500000), (mkRat (732263) 1000000)), ((mkRat (27793) 50000), (mkRat (859881) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut15_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox14 ppmp_node_rmmmmpmppStage0CutData15 = some ppmp_node_rmmmmpmppStage0CutBox15 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData16 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rmmmmpmppStage0CutBox16 : Box := [((mkRat (206231) 500000), (mkRat (606667) 1000000)), ((mkRat (494181) 1000000), (mkRat (166979) 200000)), ((mkRat (110193) 1000000), (mkRat (18819) 100000)), ((mkRat (30029) 200000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (201233) 1000000), (mkRat (322559) 1000000)), ((mkRat (122757) 200000), (mkRat (418893) 500000)), ((mkRat (859417) 1000000), 1), ((mkRat (331533) 1000000), (mkRat (571923) 1000000)), ((mkRat (579833) 1000000), (mkRat (100237) 125000)), ((mkRat (155821) 200000), 1), ((mkRat (266993) 500000), (mkRat (732263) 1000000)), ((mkRat (27793) 50000), (mkRat (859881) 1000000))]
theorem ppmp_node_rmmmmpmppStage0Cut16_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox15 ppmp_node_rmmmmpmppStage0CutData16 = some ppmp_node_rmmmmpmppStage0CutBox16 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData17 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 80).take 5
def ppmp_node_rmmmmpmppStage0CutBox17 : Box := [((mkRat (206231) 500000), (mkRat (606667) 1000000)), ((mkRat (494181) 1000000), (mkRat (166979) 200000)), ((mkRat (110193) 1000000), (mkRat (18819) 100000)), ((mkRat (30029) 200000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (122757) 200000), (mkRat (418893) 500000)), ((mkRat (859417) 1000000), 1), ((mkRat (331533) 1000000), (mkRat (571923) 1000000)), ((mkRat (293233) 500000), (mkRat (100237) 125000)), ((mkRat (788199) 1000000), 1), ((mkRat (266993) 500000), (mkRat (732263) 1000000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]
theorem ppmp_node_rmmmmpmppStage0Cut17_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox16 ppmp_node_rmmmmpmppStage0CutData17 = some ppmp_node_rmmmmpmppStage0CutBox17 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData18 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 85).take 5
def ppmp_node_rmmmmpmppStage0CutBox18 : Box := [((mkRat (206231) 500000), (mkRat (302441) 500000)), ((mkRat (494181) 1000000), (mkRat (166979) 200000)), ((mkRat (110193) 1000000), (mkRat (18819) 100000)), ((mkRat (30029) 200000), (mkRat (9019) 40000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (122757) 200000), (mkRat (412941) 500000)), ((mkRat (859417) 1000000), 1), ((mkRat (331533) 1000000), (mkRat (571923) 1000000)), ((mkRat (293233) 500000), (mkRat (100237) 125000)), ((mkRat (788199) 1000000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]
theorem ppmp_node_rmmmmpmppStage0Cut18_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox17 ppmp_node_rmmmmpmppStage0CutData18 = some ppmp_node_rmmmmpmppStage0CutBox18 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage0CutData19 : List Cut := (ppmp_node_rmmmmpmppStage0.coordinate.updates.drop 90).take 4
def ppmp_node_rmmmmpmppStage0CutBox19 : Box := [((mkRat (206231) 500000), (mkRat (302441) 500000)), ((mkRat (494181) 1000000), (mkRat (166979) 200000)), ((mkRat (110193) 1000000), (mkRat (23093) 125000)), ((mkRat (30029) 200000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (62671) 100000), (mkRat (412941) 500000)), ((mkRat (172913) 200000), 1), ((mkRat (331533) 1000000), (mkRat (571923) 1000000)), ((mkRat (293233) 500000), (mkRat (100237) 125000)), ((mkRat (788199) 1000000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]
theorem ppmp_node_rmmmmpmppStage0Cut19_checked : fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0CutBox18 ppmp_node_rmmmmpmppStage0CutData19 = some ppmp_node_rmmmmpmppStage0CutBox19 := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0.coordinate.updates = some ppmp_node_rmmmmpmppStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmmpmppStage0CutData1 ++ (ppmp_node_rmmmmpmppStage0CutData2 ++ (ppmp_node_rmmmmpmppStage0CutData3 ++ (ppmp_node_rmmmmpmppStage0CutData4 ++ (ppmp_node_rmmmmpmppStage0CutData5 ++ (ppmp_node_rmmmmpmppStage0CutData6 ++ (ppmp_node_rmmmmpmppStage0CutData7 ++ (ppmp_node_rmmmmpmppStage0CutData8 ++ (ppmp_node_rmmmmpmppStage0CutData9 ++ (ppmp_node_rmmmmpmppStage0CutData10 ++ (ppmp_node_rmmmmpmppStage0CutData11 ++ (ppmp_node_rmmmmpmppStage0CutData12 ++ (ppmp_node_rmmmmpmppStage0CutData13 ++ (ppmp_node_rmmmmpmppStage0CutData14 ++ (ppmp_node_rmmmmpmppStage0CutData15 ++ (ppmp_node_rmmmmpmppStage0CutData16 ++ (ppmp_node_rmmmmpmppStage0CutData17 ++ (ppmp_node_rmmmmpmppStage0CutData18 ++ (ppmp_node_rmmmmpmppStage0CutData19))))))))))))))))))
  have hUpdates : chunks = ppmp_node_rmmmmpmppStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmpmppStage0CutBox19 = ppmp_node_rmmmmpmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0Input updates = some ppmp_node_rmmmmpmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmpmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut14_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut15_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut16_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut17_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage0Cut18_checked (ppmp_node_rmmmmpmppStage0Cut19_checked))))))))))))))))))))

theorem ppmp_node_rmmmmpmppStage0Coordinate_checked :
    ppmp_node_rmmmmpmppStage0.coordinate.check .ppmp ppmp_node_rmmmmpmppStage0Input ppmp_node_rmmmmpmppStage0Facts3 ppmp_node_rmmmmpmppStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmpmppStage0Factors_checked ppmp_node_rmmmmpmppStage0Cuts_checked

theorem ppmp_node_rmmmmpmppStage0_checked : ppmp_node_rmmmmpmppStage0.check .ppmp ppmp_node_rmmmmpmppStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmpmppStage0Signs_checked ppmp_node_rmmmmpmppStage0Area_checked (ppmp_node_rmmmmpmppStage0Records_eq ▸ ppmp_node_rmmmmpmppStage0Coordinate_checked)

def ppmp_node_rmmmmpmppStage1Input : Box := [((mkRat (206231) 500000), (mkRat (302441) 500000)), ((mkRat (494181) 1000000), (mkRat (166979) 200000)), ((mkRat (110193) 1000000), (mkRat (23093) 125000)), ((mkRat (30029) 200000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (62671) 100000), (mkRat (412941) 500000)), ((mkRat (172913) 200000), 1), ((mkRat (331533) 1000000), (mkRat (571923) 1000000)), ((mkRat (293233) 500000), (mkRat (100237) 125000)), ((mkRat (788199) 1000000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]

def ppmp_node_rmmmmpmppStage1Facts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmpmppStage1SignData1 : List SignStep := (ppmp_node_rmmmmpmppStage1.signs.drop 0).take 8
def ppmp_node_rmmmmpmppStage1Facts1 : List SFact := ppmp_node_rmmmmpmppStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppStage1Facts0
theorem ppmp_node_rmmmmpmppStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts0 ppmp_node_rmmmmpmppStage1SignData1 = some ppmp_node_rmmmmpmppStage1Facts1 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1SignData2 : List SignStep := (ppmp_node_rmmmmpmppStage1.signs.drop 8).take 8
def ppmp_node_rmmmmpmppStage1Facts2 : List SFact := ppmp_node_rmmmmpmppStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppStage1Facts1
theorem ppmp_node_rmmmmpmppStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts1 ppmp_node_rmmmmpmppStage1SignData2 = some ppmp_node_rmmmmpmppStage1Facts2 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1SignData3 : List SignStep := (ppmp_node_rmmmmpmppStage1.signs.drop 16).take 6
def ppmp_node_rmmmmpmppStage1Facts3 : List SFact := ppmp_node_rmmmmpmppStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppStage1Facts2
theorem ppmp_node_rmmmmpmppStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts2 ppmp_node_rmmmmpmppStage1SignData3 = some ppmp_node_rmmmmpmppStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts0 ppmp_node_rmmmmpmppStage1.signs = some ppmp_node_rmmmmpmppStage1Facts3 := by
  let chunks := ppmp_node_rmmmmpmppStage1SignData1 ++ (ppmp_node_rmmmmpmppStage1SignData2 ++ (ppmp_node_rmmmmpmppStage1SignData3))
  have hSteps : chunks = ppmp_node_rmmmmpmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts0 steps = some ppmp_node_rmmmmpmppStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpmppStage1Signs1_checked (replaySigns_compose ppmp_node_rmmmmpmppStage1Signs2_checked (ppmp_node_rmmmmpmppStage1Signs3_checked)))

theorem ppmp_node_rmmmmpmppStage1Seeds0_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Seeds1_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Seeds2_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Seeds3_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Seeds4_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Seeds5_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Seeds6_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.area.seeds (48,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Seeds_checked : ppmp_node_rmmmmpmppStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppStage1Seeds0_checked, ppmp_node_rmmmmpmppStage1Seeds1_checked, ppmp_node_rmmmmpmppStage1Seeds2_checked, ppmp_node_rmmmmpmppStage1Seeds3_checked, ppmp_node_rmmmmpmppStage1Seeds4_checked, ppmp_node_rmmmmpmppStage1Seeds5_checked, ppmp_node_rmmmmpmppStage1Seeds6_checked]

def ppmp_node_rmmmmpmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (206231) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (30970817451) 100000000000))⟩,
    ⟨29, true, ((mkRat (145577321523) 500000000000))⟩,
    ⟨34, true, ((mkRat (119888387543) 125000000000))⟩,
    ⟨36, true, ((mkRat (70889895013) 125000000000))⟩,
    ⟨39, true, ((mkRat (28481059889) 62500000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (32019824649) 200000000000))⟩,
    ⟨126, true, ((mkRat (68825954569) 500000000000))⟩,
    ⟨127, true, ((mkRat (11561319663) 40000000000))⟩,
    ⟨129, true, ((mkRat (31155171387) 100000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (116356737189) 500000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (302441) 500000))⟩,
    ⟨24, false, ((mkRat (166979) 200000))⟩,
    ⟨28, false, ((mkRat (166979) 200000))⟩,
    ⟨34, false, ((mkRat (196691014403) 200000000000))⟩,
    ⟨37, false, ((mkRat (95330797791) 200000000000))⟩,
    ⟨38, false, ((mkRat (467687776031) 500000000000))⟩,
    ⟨47, false, ((mkRat (190044395543) 200000000000))⟩,
    ⟨48, false, ((mkRat (136710372229) 200000000000))⟩,
    ⟨49, false, ((mkRat (63399367093) 100000000000))⟩,
    ⟨124, false, ((mkRat (145457647437) 250000000000))⟩,
    ⟨134, false, ((mkRat (654444940881) 1000000000000))⟩,
    ⟨147, false, ((mkRat (605451553221) 1000000000000))⟩,
    ⟨148, false, ((mkRat (414729340183) 1000000000000))⟩,
    ⟨234, false, ((mkRat (17793049587) 31250000000))⟩,
    ⟨248, false, ((mkRat (651751) 1000000))⟩,
    ⟨347, false, ((mkRat (7848070983) 20000000000))⟩,
    ⟨348, false, ((mkRat (579932602057) 1000000000000))⟩,
    ⟨367, false, ((mkRat (7297781169) 20000000000))⟩,
    ⟨478, false, ((mkRat (435674035717) 1000000000000))⟩,
    ⟨28, true, ((mkRat (238577) 500000))⟩,
    ⟨29, false, ((mkRat (129779) 200000))⟩,
    ⟨38, true, ((mkRat (20053) 31250))⟩,
    ⟨124, true, ((mkRat (323651) 1000000))⟩,
    ⟨128, true, ((mkRat (497551) 1000000))⟩,
    ⟨249, false, ((mkRat (465751) 1000000))⟩,
    ⟨126, true, ((mkRat (46037) 250000))⟩,
    ⟨37, true, ((mkRat (171847) 1000000))⟩,
    ⟨347, true, ((mkRat (146617) 1000000))⟩,
    ⟨48, true, ((mkRat (448529) 1000000))⟩,
    ⟨49, true, ((mkRat (422097) 1000000))⟩,
    ⟨346, true, ((mkRat (66379) 500000))⟩,
    ⟨348, true, ((mkRat (70163) 200000))⟩,
    ⟨349, true, ((mkRat (79499) 500000))⟩,
    ⟨468, true, ((mkRat (106449) 1000000))⟩,
    ⟨136, true, ((mkRat (10621) 40000))⟩,
    ⟨29, true, ((mkRat (40243) 125000))⟩,
    ⟨79, true, ((mkRat (328637) 1000000))⟩,
    ⟨28, true, ((mkRat (63493) 125000))⟩,
    ⟨39, true, ((mkRat (484111) 1000000))⟩,
    ⟨38, true, ((mkRat (670111) 1000000))⟩,
    ⟨124, true, ((mkRat (92537) 250000))⟩,
    ⟨148, true, ((mkRat (292449) 1000000))⟩,
    ⟨239, true, ((mkRat (126763) 1000000))⟩,
    ⟨369, true, ((mkRat (89263) 500000))⟩,
    ⟨39, false, ((mkRat (716631) 1000000))⟩,
    ⟨349, false, ((mkRat (39747) 125000))⟩,
    ⟨379, true, ((mkRat (50891) 500000))⟩,
    ⟨679, true, ((mkRat (125639) 1000000))⟩,
    ⟨169, true, ((mkRat (110153) 1000000))⟩,
    ⟨36, false, ((mkRat (750883) 1000000))⟩,
    ⟨136, false, ((mkRat (209821) 500000))⟩,
    ⟨167, false, ((mkRat (182851) 500000))⟩,
    ⟨16, true, ((mkRat (19269) 200000))⟩,
    ⟨468, true, ((mkRat (109177) 1000000))⟩,
    ⟨36, true, ((mkRat (592819) 1000000))⟩,
    ⟨126, true, ((mkRat (7783) 40000))⟩,
    ⟨129, true, ((mkRat (175429) 500000))⟩,
    ⟨124, true, ((mkRat (15223) 40000))⟩,
    ⟨128, true, ((mkRat (268429) 500000))⟩,
    ⟨148, true, ((mkRat (295177) 1000000))⟩,
    ⟨149, true, ((mkRat (296153) 1000000))⟩,
    ⟨368, true, ((mkRat (182263) 500000))⟩,
    ⟨678, true, ((mkRat (311639) 1000000))⟩,
    ⟨126, true, ((mkRat (205727) 1000000))⟩,
    ⟨37, true, ((mkRat (45151) 250000))⟩,
    ⟨238, true, ((mkRat (14889) 100000))⟩,
    ⟨347, true, ((mkRat (17629) 100000))⟩,
    ⟨48, true, ((mkRat (241221) 500000))⟩,
    ⟨49, true, ((mkRat (228307) 500000))⟩,
    ⟨348, true, ((mkRat (371113) 1000000))⟩,
    ⟨349, true, ((mkRat (89291) 500000))⟩,
    ⟨249, true, ((mkRat (104579) 500000))⟩,
    ⟨468, true, ((mkRat (22523) 200000))⟩,
    ⟨489, true, ((mkRat (47709) 500000))⟩,
    ⟨136, true, ((mkRat (273969) 1000000))⟩,
    ⟨29, true, ((mkRat (173769) 500000))⟩,
    ⟨68, true, ((mkRat (25907) 100000))⟩,
    ⟨368, true, ((mkRat (384021) 1000000))⟩,
    ⟨79, true, ((mkRat (172969) 500000))⟩,
    ⟨189, true, ((mkRat (1939) 20000))⟩,
    ⟨28, true, ((mkRat (266769) 500000))⟩,
    ⟨37, true, ((mkRat (7407) 40000))⟩,
    ⟨39, true, ((mkRat (100739) 200000))⟩,
    ⟨38, true, ((mkRat (137939) 200000))⟩,
    ⟨124, true, ((mkRat (391727) 1000000))⟩,
    ⟨128, true, ((mkRat (67601) 125000))⟩,
    ⟨148, true, ((mkRat (59723) 200000))⟩,
    ⟨248, true, ((mkRat (49697) 125000))⟩,
    ⟨379, true, ((mkRat (103267) 1000000))⟩,
    ⟨389, true, ((mkRat (93411) 1000000))⟩,
    ⟨489, true, ((mkRat (49013) 500000))⟩,
    ⟨679, true, ((mkRat (25623) 200000))⟩,
    ⟨169, true, ((mkRat (55663) 500000))⟩,
    ⟨16, true, ((mkRat (19509) 200000))⟩,
    ⟨468, true, ((mkRat (3541) 31250))⟩,
    ⟨36, true, ((mkRat (59721) 100000))⟩,
    ⟨126, true, ((mkRat (104557) 500000))⟩,
    ⟨379, true, ((mkRat (26221) 250000))⟩,
    ⟨129, true, ((mkRat (182349) 500000))⟩,
    ⟨38, true, ((mkRat (345053) 500000))⟩,
    ⟨124, true, ((mkRat (197557) 500000))⟩,
    ⟨128, true, ((mkRat (69331) 125000))⟩,
    ⟨148, true, ((mkRat (18707) 62500))⟩,
    ⟨149, true, ((mkRat (148663) 500000))⟩,
    ⟨248, true, ((mkRat (50023) 125000))⟩,
    ⟨478, true, ((mkRat (142013) 500000))⟩,
    ⟨678, true, ((mkRat (62823) 200000))⟩,
    ⟨126, true, ((mkRat (212977) 1000000))⟩,
    ⟨37, true, ((mkRat (185451) 1000000))⟩,
    ⟨238, true, ((mkRat (152791) 1000000))⟩,
    ⟨347, true, ((mkRat (37317) 200000))⟩,
    ⟨48, true, ((mkRat (491387) 1000000))⟩,
    ⟨49, true, ((mkRat (115279) 250000))⟩,
    ⟨348, true, ((mkRat (38317) 100000))⟩,
    ⟨349, true, ((mkRat (92207) 500000))⟩,
    ⟨249, true, ((mkRat (217063) 1000000))⟩,
    ⟨468, true, ((mkRat (115167) 1000000))⟩,
    ⟨389, true, ((mkRat (93891) 1000000))⟩,
    ⟨489, true, ((mkRat (99313) 1000000))⟩,
    ⟨136, true, ((mkRat (279061) 1000000))⟩,
    ⟨29, true, ((mkRat (72157) 200000))⟩,
    ⟨68, true, ((mkRat (263449) 1000000))⟩,
    ⟨368, true, ((mkRat (391259) 1000000))⟩,
    ⟨79, true, ((mkRat (353343) 1000000))⟩,
    ⟨189, true, ((mkRat (19569) 200000))⟩,
    ⟨28, true, ((mkRat (109357) 200000))⟩,
    ⟨37, true, ((mkRat (19547) 100000))⟩,
    ⟨39, true, ((mkRat (509527) 1000000))⟩,
    ⟨38, true, ((mkRat (348209) 500000))⟩,
    ⟨124, true, ((mkRat (398977) 1000000))⟩,
    ⟨128, true, ((mkRat (555543) 1000000))⟩,
    ⟨134, true, ((mkRat (504819) 1000000))⟩,
    ⟨148, true, ((mkRat (301167) 1000000))⟩,
    ⟨248, true, ((mkRat (12793) 31250))⟩,
    ⟨389, true, ((mkRat (47297) 500000))⟩,
    ⟨489, true, ((mkRat (100337) 1000000))⟩,
    ⟨679, true, ((mkRat (129267) 1000000))⟩,
    ⟨169, true, ((mkRat (55979) 500000))⟩,
    ⟨16, true, ((mkRat (24567) 250000))⟩,
    ⟨468, true, ((mkRat (115543) 1000000))⟩,
    ⟨36, true, ((mkRat (299359) 500000))⟩,
    ⟨126, true, ((mkRat (53511) 250000))⟩,
    ⟨379, true, ((mkRat (106353) 1000000))⟩,
    ⟨129, true, ((mkRat (369391) 1000000))⟩,
    ⟨38, true, ((mkRat (697121) 1000000))⟩,
    ⟨124, true, ((mkRat (100011) 250000))⟩,
    ⟨128, true, ((mkRat (140059) 250000))⟩,
    ⟨148, true, ((mkRat (301543) 1000000))⟩,
    ⟨149, true, ((mkRat (148979) 500000))⟩,
    ⟨248, true, ((mkRat (513) 1250))⟩,
    ⟨478, true, ((mkRat (286337) 1000000))⟩,
    ⟨678, true, ((mkRat (315267) 1000000))⟩,
    ⟨126, true, ((mkRat (43067) 200000))⟩,
    ⟨238, true, ((mkRat (1927) 12500))⟩,
    ⟨347, true, ((mkRat (192639) 1000000))⟩,
    ⟨48, true, ((mkRat (49637) 100000))⟩,
    ⟨49, true, ((mkRat (462871) 1000000))⟩,
    ⟨348, true, ((mkRat (389643) 1000000))⟩,
    ⟨349, true, ((mkRat (187707) 1000000))⟩,
    ⟨249, true, ((mkRat (22069) 100000))⟩,
    ⟨468, true, ((mkRat (5827) 50000))⟩,
    ⟨389, true, ((mkRat (3793) 40000))⟩,
    ⟨489, true, ((mkRat (50503) 500000))⟩,
    ⟨136, true, ((mkRat (281351) 1000000))⟩,
    ⟨29, true, ((mkRat (184051) 500000))⟩,
    ⟨68, true, ((mkRat (132671) 500000))⟩,
    ⟨368, true, ((mkRat (395981) 1000000))⟩,
    ⟨79, true, ((mkRat (356627) 1000000))⟩,
    ⟨189, true, ((mkRat (99067) 1000000))⟩,
    ⟨28, true, ((mkRat (277051) 500000))⟩,
    ⟨37, true, ((mkRat (50381) 250000))⟩,
    ⟨39, true, ((mkRat (25641) 50000))⟩,
    ⟨38, true, ((mkRat (140129) 200000))⟩,
    ⟨124, true, ((mkRat (80267) 200000))⟩,
    ⟨128, true, ((mkRat (280729) 500000))⟩,
    ⟨134, true, ((mkRat (507109) 1000000))⟩,
    ⟨148, true, ((mkRat (15127) 50000))⟩,
    ⟨248, true, ((mkRat (51837) 125000))⟩,
    ⟨389, true, ((mkRat (95217) 1000000))⟩,
    ⟨489, true, ((mkRat (25371) 250000))⟩,
    ⟨679, true, ((mkRat (2597) 20000))⟩,
    ⟨169, true, ((mkRat (112263) 1000000))⟩,
    ⟨16, true, ((mkRat (49297) 500000))⟩,
    ⟨468, true, ((mkRat (58371) 500000))⟩,
    ⟨36, true, ((mkRat (299833) 500000))⟩,
    ⟨126, true, ((mkRat (215899) 1000000))⟩,
    ⟨379, true, ((mkRat (107217) 1000000))⟩,
    ⟨129, true, ((mkRat (371157) 1000000))⟩,
    ⟨38, true, ((mkRat (701037) 1000000))⟩,
    ⟨124, true, ((mkRat (401899) 1000000))⟩,
    ⟨128, true, ((mkRat (70403) 125000))⟩,
    ⟨148, true, ((mkRat (151371) 500000))⟩,
    ⟨149, true, ((mkRat (298263) 1000000))⟩,
    ⟨248, true, ((mkRat (207587) 500000))⟩,
    ⟨478, true, ((mkRat (71871) 250000))⟩,
    ⟨678, true, ((mkRat (6317) 20000))⟩,
    ⟨126, true, ((mkRat (216421) 1000000))⟩,
    ⟨238, true, ((mkRat (38731) 250000))⟩,
    ⟨347, true, ((mkRat (196279) 1000000))⟩,
    ⟨48, true, ((mkRat (499047) 1000000))⟩,
    ⟨49, true, ((mkRat (231893) 500000))⟩,
    ⟨348, true, ((mkRat (78651) 200000))⟩,
    ⟨349, true, ((mkRat (189669) 1000000))⟩,
    ⟨249, true, ((mkRat (27817) 125000))⟩,
    ⟨468, true, ((mkRat (7331) 62500))⟩,
    ⟨389, true, ((mkRat (47673) 500000))⟩,
    ⟨489, true, ((mkRat (25459) 250000))⟩,
    ⟨136, true, ((mkRat (282591) 1000000))⟩,
    ⟨29, true, ((mkRat (74469) 200000))⟩,
    ⟨68, true, ((mkRat (26649) 100000))⟩,
    ⟨368, true, ((mkRat (199363) 500000))⟩,
    ⟨79, true, ((mkRat (358489) 1000000))⟩,
    ⟨189, true, ((mkRat (99681) 1000000))⟩,
    ⟨28, true, ((mkRat (111669) 200000))⟩,
    ⟨37, true, ((mkRat (51291) 250000))⟩,
    ⟨39, true, ((mkRat (257391) 500000))⟩,
    ⟨38, true, ((mkRat (87891) 125000))⟩,
    ⟨124, true, ((mkRat (402421) 1000000))⟩,
    ⟨128, true, ((mkRat (281919) 500000))⟩,
    ⟨134, true, ((mkRat (508349) 1000000))⟩,
    ⟨148, true, ((mkRat (4739) 15625))⟩,
    ⟨248, true, ((mkRat (104343) 250000))⟩,
    ⟨389, true, ((mkRat (95579) 1000000))⟩,
    ⟨489, true, ((mkRat (102081) 1000000))⟩,
    ⟨679, true, ((mkRat (130183) 1000000))⟩,
    ⟨169, true, ((mkRat (112421) 1000000))⟩,
    ⟨16, true, ((mkRat (9877) 100000))⟩,
    ⟨468, true, ((mkRat (3669) 31250))⟩,
    ⟨36, true, ((mkRat (300111) 500000))⟩,
    ⟨126, true, ((mkRat (54169) 250000))⟩,
    ⟨379, true, ((mkRat (107737) 1000000))⟩,
    ⟨129, true, ((mkRat (371897) 1000000))⟩,
    ⟨38, true, ((mkRat (703361) 1000000))⟩,
    ⟨124, true, ((mkRat (100669) 250000))⟩,
    ⟨128, true, ((mkRat (282289) 500000))⟩,
    ⟨148, true, ((mkRat (18963) 62500))⟩,
    ⟨149, true, ((mkRat (298421) 1000000))⟩,
    ⟨248, true, ((mkRat (417617) 1000000))⟩,
    ⟨478, true, ((mkRat (288081) 1000000))⟩,
    ⟨678, true, ((mkRat (316183) 1000000))⟩,
    ⟨126, true, ((mkRat (216899) 1000000))⟩,
    ⟨238, true, ((mkRat (77689) 500000))⟩,
    ⟨347, true, ((mkRat (19849) 100000))⟩,
    ⟨48, true, ((mkRat (62567) 125000))⟩,
    ⟨49, true, ((mkRat (464297) 1000000))⟩,
    ⟨348, true, ((mkRat (39533) 100000))⟩,
    ⟨349, true, ((mkRat (38171) 200000))⟩,
    ⟨249, true, ((mkRat (223547) 1000000))⟩,
    ⟨468, true, ((mkRat (58893) 500000))⟩,
    ⟨389, true, ((mkRat (11957) 125000))⟩,
    ⟨489, true, ((mkRat (51137) 500000))⟩,
    ⟨136, true, ((mkRat (70827) 250000))⟩,
    ⟨29, true, ((mkRat (2999) 8000))⟩,
    ⟨68, true, ((mkRat (267189) 1000000))⟩,
    ⟨368, true, ((mkRat (400383) 1000000))⟩,
    ⟨79, true, ((mkRat (179793) 500000))⟩,
    ⟨189, true, ((mkRat (100011) 1000000))⟩,
    ⟨28, true, ((mkRat (4487) 8000))⟩,
    ⟨37, true, ((mkRat (1659) 8000))⟩,
    ⟨39, true, ((mkRat (8062) 15625))⟩,
    ⟨38, true, ((mkRat (44039) 62500))⟩,
    ⟨124, true, ((mkRat (402899) 1000000))⟩,
    ⟨128, true, ((mkRat (141227) 250000))⟩,
    ⟨134, true, ((mkRat (254533) 500000))⟩,
    ⟨148, true, ((mkRat (151893) 500000))⟩,
    ⟨248, true, ((mkRat (418821) 1000000))⟩,
    ⟨389, true, ((mkRat (23949) 250000))⟩,
    ⟨489, true, ((mkRat (12801) 125000))⟩,
    ⟨679, true, ((mkRat (6519) 50000))⟩,
    ⟨169, true, ((mkRat (1758) 15625))⟩,
    ⟨16, true, ((mkRat (12359) 125000))⟩,
    ⟨468, true, ((mkRat (117803) 1000000))⟩,
    ⟨36, true, ((mkRat (300279) 500000))⟩,
    ⟨126, true, ((mkRat (217023) 1000000))⟩,
    ⟨379, true, ((mkRat (27013) 250000))⟩,
    ⟨129, true, ((mkRat (93057) 250000))⟩,
    ⟨38, true, ((mkRat (176191) 250000))⟩,
    ⟨124, true, ((mkRat (403023) 1000000))⟩,
    ⟨128, true, ((mkRat (565239) 1000000))⟩,
    ⟨148, true, ((mkRat (303803) 1000000))⟩,
    ⟨149, true, ((mkRat (18657) 62500))⟩,
    ⟨248, true, ((mkRat (83791) 200000))⟩,
    ⟨478, true, ((mkRat (36051) 125000))⟩,
    ⟨678, true, ((mkRat (15819) 50000))⟩,
    ⟨126, true, ((mkRat (1737) 8000))⟩,
    ⟨238, true, ((mkRat (155651) 1000000))⟩,
    ⟨347, true, ((mkRat (1249) 6250))⟩,
    ⟨48, true, ((mkRat (50141) 100000))⟩,
    ⟨49, true, ((mkRat (464599) 1000000))⟩,
    ⟨348, true, ((mkRat (79311) 200000))⟩,
    ⟨349, true, ((mkRat (95789) 500000))⟩,
    ⟨249, true, ((mkRat (1793) 8000))⟩,
    ⟨468, true, ((mkRat (118153) 1000000))⟩,
    ⟨389, true, ((mkRat (47921) 500000))⟩,
    ⟨489, true, ((mkRat (2563) 25000))⟩,
    ⟨136, true, ((mkRat (56747) 200000))⟩,
    ⟨29, true, ((mkRat (188203) 500000))⟩,
    ⟨68, true, ((mkRat (33457) 125000))⟩,
    ⟨368, true, ((mkRat (200707) 500000))⟩,
    ⟨79, true, ((mkRat (72049) 200000))⟩,
    ⟨189, true, ((mkRat (100199) 1000000))⟩,
    ⟨28, true, ((mkRat (281203) 500000))⟩,
    ⟨37, true, ((mkRat (8349) 40000))⟩,
    ⟨39, true, ((mkRat (516691) 1000000))⟩,
    ⟨38, true, ((mkRat (705533) 1000000))⟩,
    ⟨124, true, ((mkRat (129) 320))⟩,
    ⟨128, true, ((mkRat (565427) 1000000))⟩,
    ⟨134, true, ((mkRat (509493) 1000000))⟩,
    ⟨148, true, ((mkRat (304153) 1000000))⟩,
    ⟨248, true, ((mkRat (83929) 200000))⟩,
    ⟨389, true, ((mkRat (11991) 125000))⟩,
    ⟨489, true, ((mkRat (102597) 1000000))⟩,
    ⟨679, true, ((mkRat (130499) 1000000))⟩,
    ⟨169, true, ((mkRat (56283) 500000))⟩,
    ⟨16, true, ((mkRat (98933) 1000000))⟩,
    ⟨36, true, ((mkRat (300381) 500000))⟩,
    ⟨126, true, ((mkRat (21719) 100000))⟩,
    ⟨379, true, ((mkRat (21649) 200000))⟩,
    ⟨129, true, ((mkRat (372387) 1000000))⟩,
    ⟨38, true, ((mkRat (705619) 1000000))⟩,
    ⟨124, true, ((mkRat (40319) 100000))⟩,
    ⟨128, true, ((mkRat (282793) 500000))⟩,
    ⟨149, true, ((mkRat (149283) 500000))⟩,
    ⟨248, true, ((mkRat (209861) 500000))⟩,
    ⟨478, true, ((mkRat (288597) 1000000))⟩,
    ⟨678, true, ((mkRat (316499) 1000000))⟩,
    ⟨126, true, ((mkRat (5431) 25000))⟩,
    ⟨238, true, ((mkRat (77909) 500000))⟩,
    ⟨347, true, ((mkRat (200669) 1000000))⟩,
    ⟨48, true, ((mkRat (502097) 1000000))⟩,
    ⟨49, true, ((mkRat (23239) 50000))⟩,
    ⟨348, true, ((mkRat (24833) 62500))⟩,
    ⟨349, true, ((mkRat (96011) 500000))⟩,
    ⟨249, true, ((mkRat (224467) 1000000))⟩,
    ⟨468, true, ((mkRat (118381) 1000000))⟩,
    ⟨389, true, ((mkRat (23989) 250000))⟩,
    ⟨489, true, ((mkRat (51341) 500000))⟩,
    ⟨136, true, ((mkRat (283999) 1000000))⟩,
    ⟨29, true, ((mkRat (377343) 1000000))⟩,
    ⟨68, true, ((mkRat (133973) 500000))⟩,
    ⟨368, true, ((mkRat (402047) 1000000))⟩,
    ⟨79, true, ((mkRat (180339) 500000))⟩,
    ⟨189, true, ((mkRat (50159) 500000))⟩,
    ⟨28, true, ((mkRat (563343) 1000000))⟩,
    ⟨37, true, ((mkRat (104777) 500000))⟩,
    ⟨39, true, ((mkRat (103427) 200000))⟩,
    ⟨38, true, ((mkRat (706091) 1000000))⟩,
    ⟨124, true, ((mkRat (10081) 25000))⟩,
    ⟨128, true, ((mkRat (113141) 200000))⟩,
    ⟨134, true, ((mkRat (509757) 1000000))⟩,
    ⟨148, true, ((mkRat (304381) 1000000))⟩,
    ⟨248, true, ((mkRat (420149) 1000000))⟩,
    ⟨389, true, ((mkRat (96009) 1000000))⟩,
    ⟨489, true, ((mkRat (10273) 100000))⟩,
    ⟨679, true, ((mkRat (5223) 40000))⟩,
    ⟨169, true, ((mkRat (112599) 1000000))⟩,
    ⟨16, true, ((mkRat (9897) 100000))⟩,
    ⟨36, true, ((mkRat (600887) 1000000))⟩,
    ⟨126, true, ((mkRat (108639) 500000))⟩,
    ⟨379, true, ((mkRat (108363) 1000000))⟩,
    ⟨129, true, ((mkRat (37247) 100000))⟩,
    ⟨38, true, ((mkRat (22067) 31250))⟩,
    ⟨124, true, ((mkRat (201639) 500000))⟩,
    ⟨128, true, ((mkRat (141447) 250000))⟩,
    ⟨149, true, ((mkRat (298599) 1000000))⟩,
    ⟨248, true, ((mkRat (420197) 1000000))⟩,
    ⟨478, true, ((mkRat (28873) 100000))⟩,
    ⟨678, true, ((mkRat (12663) 40000))⟩,
    ⟨126, true, ((mkRat (43461) 200000))⟩,
    ⟨238, true, ((mkRat (155921) 1000000))⟩,
    ⟨347, true, ((mkRat (100589) 500000))⟩,
    ⟨48, true, ((mkRat (502541) 1000000))⟩,
    ⟨49, true, ((mkRat (116223) 250000))⟩,
    ⟨348, true, ((mkRat (198913) 500000))⟩,
    ⟨349, true, ((mkRat (38459) 200000))⟩,
    ⟨249, true, ((mkRat (224673) 1000000))⟩,
    ⟨468, true, ((mkRat (59261) 500000))⟩,
    ⟨389, true, ((mkRat (48013) 500000))⟩,
    ⟨489, true, ((mkRat (1606) 15625))⟩,
    ⟨136, true, ((mkRat (71041) 250000))⟩,
    ⟨29, true, ((mkRat (188959) 500000))⟩,
    ⟨68, true, ((mkRat (429) 1600))⟩,
    ⟨368, true, ((mkRat (402439) 1000000))⟩,
    ⟨79, true, ((mkRat (360947) 1000000))⟩,
    ⟨189, true, ((mkRat (100393) 1000000))⟩,
    ⟨28, true, ((mkRat (281959) 500000))⟩,
    ⟨37, true, ((mkRat (210063) 1000000))⟩,
    ⟨39, true, ((mkRat (16169) 31250))⟩,
    ⟨38, true, ((mkRat (353217) 500000))⟩,
    ⟨124, true, ((mkRat (80661) 200000))⟩,
    ⟨128, true, ((mkRat (565863) 1000000))⟩,
    ⟨134, true, ((mkRat (254961) 500000))⟩,
    ⟨148, true, ((mkRat (152261) 500000))⟩,
    ⟨248, true, ((mkRat (420457) 1000000))⟩,
    ⟨389, true, ((mkRat (48029) 500000))⟩,
    ⟨489, true, ((mkRat (102813) 1000000))⟩,
    ⟨679, true, ((mkRat (130623) 1000000))⟩,
    ⟨169, true, ((mkRat (112619) 1000000))⟩,
    ⟨16, true, ((mkRat (49497) 500000))⟩,
    ⟨126, true, ((mkRat (13583) 62500))⟩,
    ⟨379, true, ((mkRat (27109) 250000))⟩,
    ⟨38, true, ((mkRat (353233) 500000))⟩,
    ⟨124, true, ((mkRat (6302) 15625))⟩,
    ⟨149, true, ((mkRat (298619) 1000000))⟩,
    ⟨248, true, ((mkRat (210243) 500000))⟩,
    ⟨478, true, ((mkRat (288813) 1000000))⟩,
    ⟨678, true, ((mkRat (316623) 1000000))⟩,
    ⟨137, true, ((mkRat (48323) 250000))⟩,
    ⟨238, true, ((mkRat (155983) 1000000))⟩,
    ⟨347, true, ((mkRat (50373) 250000))⟩,
    ⟨48, true, ((mkRat (251409) 500000))⟩,
    ⟨49, true, ((mkRat (1453) 3125))⟩,
    ⟨348, true, ((mkRat (199067) 500000))⟩,
    ⟨349, true, ((mkRat (192463) 1000000))⟩,
    ⟨249, true, ((mkRat (112399) 500000))⟩,
    ⟨468, true, ((mkRat (118609) 1000000))⟩,
    ⟨389, true, ((mkRat (96069) 1000000))⟩,
    ⟨489, true, ((mkRat (102847) 1000000))⟩,
    ⟨136, true, ((mkRat (142133) 500000))⟩,
    ⟨29, true, ((mkRat (11821) 31250))⟩,
    ⟨28, true, ((mkRat (35267) 62500))⟩,
    ⟨37, true, ((mkRat (210377) 1000000))⟩,
    ⟨39, true, ((mkRat (64697) 125000))⟩,
    ⟨38, true, ((mkRat (141329) 200000))⟩,
    ⟨134, true, ((mkRat (63753) 125000))⟩,
    ⟨148, true, ((mkRat (304609) 1000000))⟩,
    ⟨248, true, ((mkRat (84129) 200000))⟩,
    ⟨478, true, ((mkRat (288847) 1000000))⟩,
    ⟨389, true, ((mkRat (96089) 1000000))⟩,
    ⟨489, true, ((mkRat (20573) 200000))⟩,
    ⟨169, true, ((mkRat (14079) 125000))⟩,
    ⟨379, true, ((mkRat (339) 3125))⟩]
theorem ppmp_node_rmmmmpmppStage1Records_eq : ppmp_node_rmmmmpmppStage1Records = ppmp_node_rmmmmpmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpmppStage1Area0_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area1_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area2_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area3_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area4_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area5_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area6_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area7_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area8_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area9_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area10_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area11_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area12_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area13_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area14_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area15_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area16_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area17_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area18_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area19_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area20_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area21_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area22_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area23_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area24_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area25_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area26_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area27_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area28_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area29_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area30_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area31_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area32_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area33_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area34_checked :
    ppmp_node_rmmmmpmppStage1.area.checkSlice .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records (408,5) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Area_checked :
    ppmp_node_rmmmmpmppStage1.area.check .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 5)] ppmp_node_rmmmmpmppStage1Records_eq (by decide +kernel) ppmp_node_rmmmmpmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppStage1Area0_checked, ppmp_node_rmmmmpmppStage1Area1_checked, ppmp_node_rmmmmpmppStage1Area2_checked, ppmp_node_rmmmmpmppStage1Area3_checked, ppmp_node_rmmmmpmppStage1Area4_checked, ppmp_node_rmmmmpmppStage1Area5_checked, ppmp_node_rmmmmpmppStage1Area6_checked, ppmp_node_rmmmmpmppStage1Area7_checked, ppmp_node_rmmmmpmppStage1Area8_checked, ppmp_node_rmmmmpmppStage1Area9_checked, ppmp_node_rmmmmpmppStage1Area10_checked, ppmp_node_rmmmmpmppStage1Area11_checked, ppmp_node_rmmmmpmppStage1Area12_checked, ppmp_node_rmmmmpmppStage1Area13_checked, ppmp_node_rmmmmpmppStage1Area14_checked, ppmp_node_rmmmmpmppStage1Area15_checked, ppmp_node_rmmmmpmppStage1Area16_checked, ppmp_node_rmmmmpmppStage1Area17_checked, ppmp_node_rmmmmpmppStage1Area18_checked, ppmp_node_rmmmmpmppStage1Area19_checked, ppmp_node_rmmmmpmppStage1Area20_checked, ppmp_node_rmmmmpmppStage1Area21_checked, ppmp_node_rmmmmpmppStage1Area22_checked, ppmp_node_rmmmmpmppStage1Area23_checked, ppmp_node_rmmmmpmppStage1Area24_checked, ppmp_node_rmmmmpmppStage1Area25_checked, ppmp_node_rmmmmpmppStage1Area26_checked, ppmp_node_rmmmmpmppStage1Area27_checked, ppmp_node_rmmmmpmppStage1Area28_checked, ppmp_node_rmmmmpmppStage1Area29_checked, ppmp_node_rmmmmpmppStage1Area30_checked, ppmp_node_rmmmmpmppStage1Area31_checked, ppmp_node_rmmmmpmppStage1Area32_checked, ppmp_node_rmmmmpmppStage1Area33_checked, ppmp_node_rmmmmpmppStage1Area34_checked]

theorem ppmp_node_rmmmmpmppStage1Factors0_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Factors1_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Factors2_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Factors3_checked :
    (listSlice ppmp_node_rmmmmpmppStage1.coordinate.factors (24,3)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Factors_checked : ppmp_node_rmmmmpmppStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppStage1Factors0_checked, ppmp_node_rmmmmpmppStage1Factors1_checked, ppmp_node_rmmmmpmppStage1Factors2_checked, ppmp_node_rmmmmpmppStage1Factors3_checked]

def ppmp_node_rmmmmpmppStage1CutData1 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmpmppStage1CutBox1 : Box := [((mkRat (8403) 20000), (mkRat (302441) 500000)), ((mkRat (35267) 62500), (mkRat (166979) 200000)), ((mkRat (111391) 1000000), (mkRat (23093) 125000)), ((mkRat (30029) 200000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (62671) 100000), (mkRat (412941) 500000)), ((mkRat (172913) 200000), 1), ((mkRat (331533) 1000000), (mkRat (571923) 1000000)), ((mkRat (310581) 500000), (mkRat (100237) 125000)), ((mkRat (788199) 1000000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]
theorem ppmp_node_rmmmmpmppStage1Cut1_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1CutData1 = some ppmp_node_rmmmmpmppStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData2 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmpmppStage1CutBox2 : Box := [((mkRat (8403) 20000), (mkRat (302441) 500000)), ((mkRat (35267) 62500), (mkRat (415409) 500000)), ((mkRat (111391) 1000000), (mkRat (23093) 125000)), ((mkRat (38437) 250000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (62671) 100000), (mkRat (412941) 500000)), ((mkRat (87963) 100000), 1), ((mkRat (178439) 500000), (mkRat (571923) 1000000)), ((mkRat (310581) 500000), (mkRat (39903) 50000)), ((mkRat (788199) 1000000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]
theorem ppmp_node_rmmmmpmppStage1Cut2_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox1 ppmp_node_rmmmmpmppStage1CutData2 = some ppmp_node_rmmmmpmppStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData3 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmpmppStage1CutBox3 : Box := [((mkRat (8403) 20000), (mkRat (568499) 1000000)), ((mkRat (35267) 62500), (mkRat (415409) 500000)), ((mkRat (111391) 1000000), (mkRat (23093) 125000)), ((mkRat (38437) 250000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (41947) 200000), (mkRat (322559) 1000000)), ((mkRat (62671) 100000), (mkRat (412941) 500000)), ((mkRat (87963) 100000), 1), ((mkRat (178439) 500000), (mkRat (275849) 500000)), ((mkRat (310581) 500000), (mkRat (39903) 50000)), ((mkRat (827073) 1000000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (214327) 250000))]
theorem ppmp_node_rmmmmpmppStage1Cut3_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox2 ppmp_node_rmmmmpmppStage1CutData3 = some ppmp_node_rmmmmpmppStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData4 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmpmppStage1CutBox4 : Box := [((mkRat (8403) 20000), (mkRat (568499) 1000000)), ((mkRat (35267) 62500), (mkRat (415409) 500000)), ((mkRat (111391) 1000000), (mkRat (23093) 125000)), ((mkRat (38437) 250000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43031) 200000), (mkRat (322559) 1000000)), ((mkRat (62671) 100000), (mkRat (407957) 500000)), ((mkRat (87963) 100000), 1), ((mkRat (178439) 500000), (mkRat (275849) 500000)), ((mkRat (633219) 1000000), (mkRat (39903) 50000)), ((mkRat (414863) 500000), 1), ((mkRat (543633) 1000000), (mkRat (361227) 500000)), ((mkRat (294583) 500000), (mkRat (16807) 20000))]
theorem ppmp_node_rmmmmpmppStage1Cut4_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox3 ppmp_node_rmmmmpmppStage1CutData4 = some ppmp_node_rmmmmpmppStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData5 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmpmppStage1CutBox5 : Box := [((mkRat (8403) 20000), (mkRat (568499) 1000000)), ((mkRat (35267) 62500), (mkRat (415409) 500000)), ((mkRat (111391) 1000000), (mkRat (23093) 125000)), ((mkRat (38437) 250000), (mkRat (221349) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43031) 200000), (mkRat (322559) 1000000)), ((mkRat (640233) 1000000), (mkRat (405237) 500000)), ((mkRat (87963) 100000), 1), ((mkRat (178439) 500000), (mkRat (275849) 500000)), ((mkRat (633219) 1000000), (mkRat (39903) 50000)), ((mkRat (414863) 500000), 1), ((mkRat (570703) 1000000), (mkRat (717173) 1000000)), ((mkRat (315129) 500000), (mkRat (16807) 20000))]
theorem ppmp_node_rmmmmpmppStage1Cut5_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox4 ppmp_node_rmmmmpmppStage1CutData5 = some ppmp_node_rmmmmpmppStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData6 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmmpmppStage1CutBox6 : Box := [((mkRat (8403) 20000), (mkRat (568499) 1000000)), ((mkRat (35267) 62500), (mkRat (415409) 500000)), ((mkRat (111391) 1000000), (mkRat (181273) 1000000)), ((mkRat (38437) 250000), (mkRat (220299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43031) 200000), (mkRat (322559) 1000000)), ((mkRat (647103) 1000000), (mkRat (405237) 500000)), ((mkRat (883121) 1000000), 1), ((mkRat (178439) 500000), (mkRat (275849) 500000)), ((mkRat (633219) 1000000), (mkRat (39903) 50000)), ((mkRat (414863) 500000), 1), ((mkRat (570703) 1000000), (mkRat (717173) 1000000)), ((mkRat (79887) 125000), (mkRat (16807) 20000))]
theorem ppmp_node_rmmmmpmppStage1Cut6_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox5 ppmp_node_rmmmmpmppStage1CutData6 = some ppmp_node_rmmmmpmppStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData7 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmmpmppStage1CutBox7 : Box := [((mkRat (422153) 1000000), (mkRat (568499) 1000000)), ((mkRat (35267) 62500), (mkRat (25571) 31250)), ((mkRat (111937) 1000000), (mkRat (181273) 1000000)), ((mkRat (40897) 250000), (mkRat (220299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43031) 200000), (mkRat (305301) 1000000)), ((mkRat (647103) 1000000), (mkRat (405237) 500000)), ((mkRat (883121) 1000000), 1), ((mkRat (178439) 500000), (mkRat (275849) 500000)), ((mkRat (633219) 1000000), (mkRat (39903) 50000)), ((mkRat (414863) 500000), 1), ((mkRat (570703) 1000000), (mkRat (717173) 1000000)), ((mkRat (79887) 125000), (mkRat (16807) 20000))]
theorem ppmp_node_rmmmmpmppStage1Cut7_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox6 ppmp_node_rmmmmpmppStage1CutData7 = some ppmp_node_rmmmmpmppStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData8 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmmpmppStage1CutBox8 : Box := [((mkRat (422153) 1000000), (mkRat (568499) 1000000)), ((mkRat (35267) 62500), (mkRat (25571) 31250)), ((mkRat (111937) 1000000), (mkRat (181273) 1000000)), ((mkRat (40897) 250000), (mkRat (220299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43031) 200000), (mkRat (305301) 1000000)), ((mkRat (647103) 1000000), (mkRat (405237) 500000)), ((mkRat (226213) 250000), 1), ((mkRat (182747) 500000), (mkRat (134449) 250000)), ((mkRat (633219) 1000000), (mkRat (394261) 500000)), ((mkRat (427369) 500000), 1), ((mkRat (570703) 1000000), (mkRat (717173) 1000000)), ((mkRat (79887) 125000), (mkRat (16807) 20000))]
theorem ppmp_node_rmmmmpmppStage1Cut8_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox7 ppmp_node_rmmmmpmppStage1CutData8 = some ppmp_node_rmmmmpmppStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData9 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmmpmppStage1CutBox9 : Box := [((mkRat (422153) 1000000), (mkRat (2753) 5000)), ((mkRat (35267) 62500), (mkRat (25571) 31250)), ((mkRat (111937) 1000000), (mkRat (181273) 1000000)), ((mkRat (40897) 250000), (mkRat (220299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1797) 8000), (mkRat (305301) 1000000)), ((mkRat (647103) 1000000), (mkRat (405103) 500000)), ((mkRat (226213) 250000), 1), ((mkRat (182747) 500000), (mkRat (134449) 250000)), ((mkRat (649609) 1000000), (mkRat (394261) 500000)), ((mkRat (427369) 500000), 1), ((mkRat (570703) 1000000), (mkRat (717173) 1000000)), ((mkRat (79887) 125000), (mkRat (835399) 1000000))]
theorem ppmp_node_rmmmmpmppStage1Cut9_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox8 ppmp_node_rmmmmpmppStage1CutData9 = some ppmp_node_rmmmmpmppStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData10 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmmpmppStage1CutBox10 : Box := [((mkRat (422153) 1000000), (mkRat (2753) 5000)), ((mkRat (35267) 62500), (mkRat (25571) 31250)), ((mkRat (111937) 1000000), (mkRat (181273) 1000000)), ((mkRat (40897) 250000), (mkRat (220299) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1797) 8000), (mkRat (305301) 1000000)), ((mkRat (647103) 1000000), (mkRat (403113) 500000)), ((mkRat (226213) 250000), 1), ((mkRat (182747) 500000), (mkRat (134449) 250000)), ((mkRat (649609) 1000000), (mkRat (394261) 500000)), ((mkRat (427369) 500000), 1), ((mkRat (579111) 1000000), (mkRat (705887) 1000000)), ((mkRat (162901) 250000), (mkRat (835399) 1000000))]
theorem ppmp_node_rmmmmpmppStage1Cut10_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox9 ppmp_node_rmmmmpmppStage1CutData10 = some ppmp_node_rmmmmpmppStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData11 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmmpmppStage1CutBox11 : Box := [((mkRat (422153) 1000000), (mkRat (2753) 5000)), ((mkRat (35267) 62500), (mkRat (25571) 31250)), ((mkRat (111937) 1000000), (mkRat (171641) 1000000)), ((mkRat (40897) 250000), (mkRat (219819) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1797) 8000), (mkRat (305301) 1000000)), ((mkRat (165831) 250000), (mkRat (403113) 500000)), ((mkRat (226213) 250000), 1), ((mkRat (182747) 500000), (mkRat (134449) 250000)), ((mkRat (649609) 1000000), (mkRat (394261) 500000)), ((mkRat (427369) 500000), 1), ((mkRat (579111) 1000000), (mkRat (705887) 1000000)), ((mkRat (162901) 250000), (mkRat (826891) 1000000))]
theorem ppmp_node_rmmmmpmppStage1Cut11_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox10 ppmp_node_rmmmmpmppStage1CutData11 = some ppmp_node_rmmmmpmppStage1CutBox11 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData12 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rmmmmpmppStage1CutBox12 : Box := [((mkRat (16923) 40000), (mkRat (2753) 5000)), ((mkRat (35267) 62500), (mkRat (80623) 100000)), ((mkRat (56827) 500000), (mkRat (171641) 1000000)), ((mkRat (84453) 500000), (mkRat (219819) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1797) 8000), (mkRat (305301) 1000000)), ((mkRat (165831) 250000), (mkRat (403113) 500000)), ((mkRat (924953) 1000000), 1), ((mkRat (182747) 500000), (mkRat (134449) 250000)), ((mkRat (649609) 1000000), (mkRat (394261) 500000)), ((mkRat (427369) 500000), 1), ((mkRat (579111) 1000000), (mkRat (705887) 1000000)), ((mkRat (162901) 250000), (mkRat (826891) 1000000))]
theorem ppmp_node_rmmmmpmppStage1Cut12_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox11 ppmp_node_rmmmmpmppStage1CutData12 = some ppmp_node_rmmmmpmppStage1CutBox12 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData13 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rmmmmpmppStage1CutBox13 : Box := [((mkRat (16923) 40000), (mkRat (267691) 500000)), ((mkRat (35267) 62500), (mkRat (80623) 100000)), ((mkRat (56827) 500000), (mkRat (171641) 1000000)), ((mkRat (84453) 500000), (mkRat (219819) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1797) 8000), (mkRat (305301) 1000000)), ((mkRat (165831) 250000), (mkRat (403113) 500000)), ((mkRat (924953) 1000000), 1), ((mkRat (379071) 1000000), (mkRat (65987) 125000)), ((mkRat (649609) 1000000), (mkRat (390367) 500000)), ((mkRat (219891) 250000), 1), ((mkRat (579111) 1000000), (mkRat (705887) 1000000)), ((mkRat (162901) 250000), (mkRat (826891) 1000000))]
theorem ppmp_node_rmmmmpmppStage1Cut13_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox12 ppmp_node_rmmmmpmppStage1CutData13 = some ppmp_node_rmmmmpmppStage1CutBox13 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData14 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 65).take 5
def ppmp_node_rmmmmpmppStage1CutBox14 : Box := [((mkRat (16923) 40000), (mkRat (267691) 500000)), ((mkRat (35267) 62500), (mkRat (80623) 100000)), ((mkRat (56827) 500000), (mkRat (171641) 1000000)), ((mkRat (84453) 500000), (mkRat (219819) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (305301) 1000000)), ((mkRat (165831) 250000), (mkRat (40307) 50000)), ((mkRat (924953) 1000000), 1), ((mkRat (379071) 1000000), (mkRat (65987) 125000)), ((mkRat (661633) 1000000), (mkRat (390367) 500000)), ((mkRat (219891) 250000), 1), ((mkRat (293323) 500000), (mkRat (705887) 1000000)), ((mkRat (658897) 1000000), (mkRat (826891) 1000000))]
theorem ppmp_node_rmmmmpmppStage1Cut14_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox13 ppmp_node_rmmmmpmppStage1CutData14 = some ppmp_node_rmmmmpmppStage1CutBox14 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData15 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 70).take 5
def ppmp_node_rmmmmpmppStage1CutBox15 : Box := [((mkRat (16923) 40000), (mkRat (267691) 500000)), ((mkRat (35267) 62500), (mkRat (80623) 100000)), ((mkRat (56827) 500000), (mkRat (171641) 1000000)), ((mkRat (84453) 500000), (mkRat (219819) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (305301) 1000000)), ((mkRat (167773) 250000), (mkRat (802933) 1000000)), ((mkRat (924953) 1000000), 1), ((mkRat (379071) 1000000), (mkRat (65987) 125000)), ((mkRat (661633) 1000000), (mkRat (390367) 500000)), ((mkRat (219891) 250000), 1), ((mkRat (293323) 500000), (mkRat (347921) 500000)), ((mkRat (340997) 500000), (mkRat (826891) 1000000))]
theorem ppmp_node_rmmmmpmppStage1Cut15_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox14 ppmp_node_rmmmmpmppStage1CutData15 = some ppmp_node_rmmmmpmppStage1CutBox15 := by
  decide +kernel

def ppmp_node_rmmmmpmppStage1CutData16 : List Cut := (ppmp_node_rmmmmpmppStage1.coordinate.updates.drop 75).take 4
def ppmp_node_rmmmmpmppStage1CutBox16 : Box := [((mkRat (16923) 40000), (mkRat (267691) 500000)), ((mkRat (35267) 62500), (mkRat (80623) 100000)), ((mkRat (56827) 500000), (mkRat (8317) 50000)), ((mkRat (84453) 500000), (mkRat (54577) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (305301) 1000000)), ((mkRat (677571) 1000000), (mkRat (802933) 1000000)), ((mkRat (924953) 1000000), 1), ((mkRat (379071) 1000000), (mkRat (65987) 125000)), ((mkRat (661633) 1000000), (mkRat (390367) 500000)), ((mkRat (219891) 250000), 1), ((mkRat (293323) 500000), (mkRat (347921) 500000)), ((mkRat (340997) 500000), (mkRat (80993) 100000))]
theorem ppmp_node_rmmmmpmppStage1Cut16_checked : fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1CutBox15 ppmp_node_rmmmmpmppStage1CutData16 = some ppmp_node_rmmmmpmppStage1CutBox16 := by
  decide +kernel

theorem ppmp_node_rmmmmpmppStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1.coordinate.updates = some ppmp_node_rmmmmpmppStage1.coordinate.final := by
  let chunks := ppmp_node_rmmmmpmppStage1CutData1 ++ (ppmp_node_rmmmmpmppStage1CutData2 ++ (ppmp_node_rmmmmpmppStage1CutData3 ++ (ppmp_node_rmmmmpmppStage1CutData4 ++ (ppmp_node_rmmmmpmppStage1CutData5 ++ (ppmp_node_rmmmmpmppStage1CutData6 ++ (ppmp_node_rmmmmpmppStage1CutData7 ++ (ppmp_node_rmmmmpmppStage1CutData8 ++ (ppmp_node_rmmmmpmppStage1CutData9 ++ (ppmp_node_rmmmmpmppStage1CutData10 ++ (ppmp_node_rmmmmpmppStage1CutData11 ++ (ppmp_node_rmmmmpmppStage1CutData12 ++ (ppmp_node_rmmmmpmppStage1CutData13 ++ (ppmp_node_rmmmmpmppStage1CutData14 ++ (ppmp_node_rmmmmpmppStage1CutData15 ++ (ppmp_node_rmmmmpmppStage1CutData16)))))))))))))))
  have hUpdates : chunks = ppmp_node_rmmmmpmppStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmpmppStage1CutBox16 = ppmp_node_rmmmmpmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1Input updates = some ppmp_node_rmmmmpmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmpmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut10_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut11_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut12_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut13_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut14_checked (fastRefineBox_compose ppmp_node_rmmmmpmppStage1Cut15_checked (ppmp_node_rmmmmpmppStage1Cut16_checked)))))))))))))))))

theorem ppmp_node_rmmmmpmppStage1Coordinate_checked :
    ppmp_node_rmmmmpmppStage1.coordinate.check .ppmp ppmp_node_rmmmmpmppStage1Input ppmp_node_rmmmmpmppStage1Facts3 ppmp_node_rmmmmpmppStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmpmppStage1Factors_checked ppmp_node_rmmmmpmppStage1Cuts_checked

theorem ppmp_node_rmmmmpmppStage1_checked : ppmp_node_rmmmmpmppStage1.check .ppmp ppmp_node_rmmmmpmppStage1Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmpmppStage1Signs_checked ppmp_node_rmmmmpmppStage1Area_checked (ppmp_node_rmmmmpmppStage1Records_eq ▸ ppmp_node_rmmmmpmppStage1Coordinate_checked)

def ppmp_node_rmmmmpmppEndInput : Box := [((mkRat (16923) 40000), (mkRat (267691) 500000)), ((mkRat (35267) 62500), (mkRat (80623) 100000)), ((mkRat (56827) 500000), (mkRat (8317) 50000)), ((mkRat (84453) 500000), (mkRat (54577) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (305301) 1000000)), ((mkRat (677571) 1000000), (mkRat (802933) 1000000)), ((mkRat (924953) 1000000), 1), ((mkRat (379071) 1000000), (mkRat (65987) 125000)), ((mkRat (661633) 1000000), (mkRat (390367) 500000)), ((mkRat (219891) 250000), 1), ((mkRat (293323) 500000), (mkRat (347921) 500000)), ((mkRat (340997) 500000), (mkRat (80993) 100000))]

def ppmp_node_rmmmmpmppEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmpmppEndSignData1 : List SignStep := (ppmp_node_rmmmmpmppEnd.signs.drop 0).take 8
def ppmp_node_rmmmmpmppEndFacts1 : List SFact := ppmp_node_rmmmmpmppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppEndFacts0
theorem ppmp_node_rmmmmpmppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts0 ppmp_node_rmmmmpmppEndSignData1 = some ppmp_node_rmmmmpmppEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmmpmppEndSignData2 : List SignStep := (ppmp_node_rmmmmpmppEnd.signs.drop 8).take 8
def ppmp_node_rmmmmpmppEndFacts2 : List SFact := ppmp_node_rmmmmpmppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppEndFacts1
theorem ppmp_node_rmmmmpmppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts1 ppmp_node_rmmmmpmppEndSignData2 = some ppmp_node_rmmmmpmppEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmmpmppEndSignData3 : List SignStep := (ppmp_node_rmmmmpmppEnd.signs.drop 16).take 6
def ppmp_node_rmmmmpmppEndFacts3 : List SFact := ppmp_node_rmmmmpmppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmppEndFacts2
theorem ppmp_node_rmmmmpmppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts2 ppmp_node_rmmmmpmppEndSignData3 = some ppmp_node_rmmmmpmppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts0 ppmp_node_rmmmmpmppEnd.signs = some ppmp_node_rmmmmpmppEndFacts3 := by
  let chunks := ppmp_node_rmmmmpmppEndSignData1 ++ (ppmp_node_rmmmmpmppEndSignData2 ++ (ppmp_node_rmmmmpmppEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmmpmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts0 steps = some ppmp_node_rmmmmpmppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpmppEndSigns1_checked (replaySigns_compose ppmp_node_rmmmmpmppEndSigns2_checked (ppmp_node_rmmmmpmppEndSigns3_checked)))

theorem ppmp_node_rmmmmpmppEndSeeds0_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds1_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds2_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds3_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds4_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds5_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds6_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds7_checked :
    (listSlice ppmp_node_rmmmmpmppEnd.area.seeds (56,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndSeeds_checked : ppmp_node_rmmmmpmppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppEndSeeds0_checked, ppmp_node_rmmmmpmppEndSeeds1_checked, ppmp_node_rmmmmpmppEndSeeds2_checked, ppmp_node_rmmmmpmppEndSeeds3_checked, ppmp_node_rmmmmpmppEndSeeds4_checked, ppmp_node_rmmmmpmppEndSeeds5_checked, ppmp_node_rmmmmpmppEndSeeds6_checked, ppmp_node_rmmmmpmppEndSeeds7_checked]

def ppmp_node_rmmmmpmppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (596823441) 2500000000))⟩,
    ⟨13, true, ((mkRat (16923) 40000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (11196815259) 40000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (23895896457) 62500000000))⟩,
    ⟨29, true, ((mkRat (12025941199) 31250000000))⟩,
    ⟨34, true, ((mkRat (12046083091) 12500000000))⟩,
    ⟨36, true, ((mkRat (31339361583) 50000000000))⟩,
    ⟨37, true, ((mkRat (212731) 1000000))⟩,
    ⟨39, true, ((mkRat (14156191043) 25000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (25303408751) 31250000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (17361050717) 100000000000))⟩,
    ⟨126, true, ((mkRat (102097006771) 500000000000))⟩,
    ⟨127, true, ((mkRat (71169429111) 200000000000))⟩,
    ⟨129, true, ((mkRat (197147999209) 500000000000))⟩,
    ⟨134, true, ((mkRat (131737852013) 250000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (65147421747) 250000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (170793590231) 500000000000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (267691) 500000))⟩,
    ⟨14, false, ((mkRat (14609771707) 125000000000))⟩,
    ⟨23, false, ((mkRat (670541491) 5000000000))⟩,
    ⟨24, false, ((mkRat (80623) 100000))⟩,
    ⟨28, false, ((mkRat (80623) 100000))⟩,
    ⟨34, false, ((mkRat (245200789369) 250000000000))⟩,
    ⟨37, false, ((mkRat (211385695869) 500000000000))⟩,
    ⟨38, false, ((mkRat (462401381509) 500000000000))⟩,
    ⟨47, false, ((mkRat (467986316837) 500000000000))⟩,
    ⟨48, false, ((mkRat (79021295377) 125000000000))⟩,
    ⟨49, false, ((mkRat (145162280359) 250000000000))⟩,
    ⟨78, false, ((mkRat (749194117057) 1000000000000))⟩,
    ⟨124, false, ((mkRat (11149897997) 20000000000))⟩,
    ⟨128, false, ((mkRat (3977216399) 5000000000))⟩,
    ⟨134, false, ((mkRat (161118519917) 250000000000))⟩,
    ⟨147, false, ((mkRat (36658214077) 62500000000))⟩,
    ⟨148, false, ((mkRat (93330307979) 250000000000))⟩,
    ⟨149, false, ((mkRat (89428918309) 250000000000))⟩,
    ⟨248, false, ((mkRat (152957) 250000))⟩,
    ⟨346, false, ((mkRat (3765807527) 15625000000))⟩,
    ⟨348, false, ((mkRat (67786412561) 125000000000))⟩,
    ⟨378, false, ((mkRat (70082911407) 500000000000))⟩,
    ⟨478, false, ((mkRat (94975437053) 250000000000))⟩,
    ⟨28, true, ((mkRat (57083) 100000))⟩,
    ⟨29, false, ((mkRat (62023) 100000))⟩,
    ⟨38, true, ((mkRat (752247) 1000000))⟩,
    ⟨124, true, ((mkRat (195097) 500000))⟩,
    ⟨128, true, ((mkRat (116059) 200000))⟩,
    ⟨489, false, ((mkRat (96951) 500000))⟩,
    ⟨16, true, ((mkRat (24887) 250000))⟩,
    ⟨126, true, ((mkRat (241763) 1000000))⟩,
    ⟨238, true, ((mkRat (92967) 500000))⟩,
    ⟨347, true, ((mkRat (2517) 15625))⟩,
    ⟨46, true, ((mkRat (19071) 200000))⟩,
    ⟨48, true, ((mkRat (457451) 1000000))⟩,
    ⟨49, true, ((mkRat (43061) 100000))⟩,
    ⟨346, true, ((mkRat (141983) 1000000))⟩,
    ⟨467, true, ((mkRat (133801) 1000000))⟩,
    ⟨348, true, ((mkRat (365991) 1000000))⟩,
    ⟨249, true, ((mkRat (112177) 500000))⟩,
    ⟨468, true, ((mkRat (114279) 1000000))⟩,
    ⟨347, true, ((mkRat (44933) 250000))⟩,
    ⟨389, true, ((mkRat (5411) 50000))⟩,
    ⟨489, true, ((mkRat (3069) 31250))⟩,
    ⟨269, true, ((mkRat (51471) 250000))⟩,
    ⟨136, true, ((mkRat (310067) 1000000))⟩,
    ⟨68, true, ((mkRat (16079) 62500))⟩,
    ⟨29, true, ((mkRat (52697) 125000))⟩,
    ⟨368, true, ((mkRat (171887) 500000))⟩,
    ⟨349, true, ((mkRat (174717) 1000000))⟩,
    ⟨68, true, ((mkRat (263691) 1000000))⟩,
    ⟨189, true, ((mkRat (102589) 1000000))⟩,
    ⟨389, true, ((mkRat (13621) 125000))⟩,
    ⟨24, true, ((mkRat (570689) 1000000))⟩,
    ⟨28, true, ((mkRat (75947) 125000))⟩,
    ⟨38, true, ((mkRat (153643) 200000))⟩,
    ⟨48, true, ((mkRat (18933) 40000))⟩,
    ⟨124, true, ((mkRat (427763) 1000000))⟩,
    ⟨128, true, ((mkRat (147471) 250000))⟩,
    ⟨148, true, ((mkRat (300279) 1000000))⟩,
    ⟨248, true, ((mkRat (207781) 500000))⟩,
    ⟨249, false, ((mkRat (21031) 50000))⟩,
    ⟨348, true, ((mkRat (381893) 1000000))⟩,
    ⟨239, true, ((mkRat (38361) 250000))⟩,
    ⟨369, true, ((mkRat (211149) 1000000))⟩,
    ⟨39, false, ((mkRat (8759) 12500))⟩,
    ⟨349, false, ((mkRat (275961) 1000000))⟩,
    ⟨379, true, ((mkRat (106811) 1000000))⟩,
    ⟨389, true, ((mkRat (55031) 500000))⟩,
    ⟨489, true, ((mkRat (51267) 500000))⟩,
    ⟨16, true, ((mkRat (25141) 250000))⟩,
    ⟨169, true, ((mkRat (7233) 62500))⟩,
    ⟨36, false, ((mkRat (72737) 100000))⟩,
    ⟨136, false, ((mkRat (200247) 500000))⟩,
    ⟨16, true, ((mkRat (21159) 200000))⟩,
    ⟨468, true, ((mkRat (60631) 500000))⟩,
    ⟨26, true, ((mkRat (41331) 100000))⟩,
    ⟨126, true, ((mkRat (253511) 1000000))⟩,
    ⟨268, false, ((mkRat (110309) 200000))⟩,
    ⟨346, false, ((mkRat (222999) 1000000))⟩,
    ⟨249, false, ((mkRat (194909) 500000))⟩,
    ⟨129, true, ((mkRat (53843) 125000))⟩,
    ⟨24, true, ((mkRat (120333) 200000))⟩,
    ⟨38, true, ((mkRat (769309) 1000000))⟩,
    ⟨124, true, ((mkRat (439511) 1000000))⟩,
    ⟨128, true, ((mkRat (626333) 1000000))⟩,
    ⟨148, true, ((mkRat (153631) 500000))⟩,
    ⟨149, true, ((mkRat (9429) 31250))⟩,
    ⟨348, true, ((mkRat (387313) 1000000))⟩,
    ⟨368, true, ((mkRat (414211) 1000000))⟩,
    ⟨478, true, ((mkRat (144267) 500000))⟩,
    ⟨12, true, ((mkRat (4871) 20000))⟩,
    ⟨126, true, ((mkRat (265517) 1000000))⟩,
    ⟨238, true, ((mkRat (23711) 125000))⟩,
    ⟨347, true, ((mkRat (199937) 1000000))⟩,
    ⟨46, true, ((mkRat (98621) 1000000))⟩,
    ⟨48, true, ((mkRat (515341) 1000000))⟩,
    ⟨49, true, ((mkRat (119097) 250000))⟩,
    ⟨346, true, ((mkRat (143039) 1000000))⟩,
    ⟨348, true, ((mkRat (407161) 1000000))⟩,
    ⟨349, true, ((mkRat (49379) 250000))⟩,
    ⟨249, true, ((mkRat (256701) 1000000))⟩,
    ⟨469, true, ((mkRat (95469) 1000000))⟩,
    ⟨468, true, ((mkRat (647) 5000))⟩,
    ⟨389, true, ((mkRat (110621) 1000000))⟩,
    ⟨489, true, ((mkRat (54961) 500000))⟩,
    ⟨136, true, ((mkRat (80771) 250000))⟩,
    ⟨29, true, ((mkRat (431251) 1000000))⟩,
    ⟨189, true, ((mkRat (111491) 1000000))⟩,
    ⟨24, true, ((mkRat (604931) 1000000))⟩,
    ⟨28, true, ((mkRat (617251) 1000000))⟩,
    ⟨37, true, ((mkRat (227651) 1000000))⟩,
    ⟨39, true, ((mkRat (580553) 1000000))⟩,
    ⟨38, true, ((mkRat (392087) 500000))⟩,
    ⟨124, true, ((mkRat (451517) 1000000))⟩,
    ⟨128, true, ((mkRat (127047) 200000))⟩,
    ⟨134, true, ((mkRat (559123) 1000000))⟩,
    ⟨148, true, ((mkRat (1577) 5000))⟩,
    ⟨149, true, ((mkRat (304197) 1000000))⟩,
    ⟨248, true, ((mkRat (459623) 1000000))⟩,
    ⟨348, true, ((mkRat (418059) 1000000))⟩,
    ⟨239, true, ((mkRat (161291) 1000000))⟩,
    ⟨369, true, ((mkRat (3566) 15625))⟩,
    ⟨389, true, ((mkRat (7021) 62500))⟩,
    ⟨489, true, ((mkRat (112463) 1000000))⟩,
    ⟨169, true, ((mkRat (117691) 1000000))⟩,
    ⟨16, true, ((mkRat (107673) 1000000))⟩,
    ⟨468, true, ((mkRat (130329) 1000000))⟩,
    ⟨469, true, ((mkRat (96017) 1000000))⟩,
    ⟨26, true, ((mkRat (42667) 100000))⟩,
    ⟨126, true, ((mkRat (135363) 500000))⟩,
    ⟨346, false, ((mkRat (42707) 200000))⟩,
    ⟨379, true, ((mkRat (54627) 500000))⟩,
    ⟨129, true, ((mkRat (447661) 1000000))⟩,
    ⟨24, true, ((mkRat (618291) 1000000))⟩,
    ⟨38, true, ((mkRat (785889) 1000000))⟩,
    ⟨124, true, ((mkRat (228363) 500000))⟩,
    ⟨128, true, ((mkRat (81519) 125000))⟩,
    ⟨148, true, ((mkRat (316329) 1000000))⟩,
    ⟨149, true, ((mkRat (76677) 250000))⟩,
    ⟨248, true, ((mkRat (115541) 250000))⟩,
    ⟨348, true, ((mkRat (84463) 200000))⟩,
    ⟨368, true, ((mkRat (10839) 25000))⟩,
    ⟨478, true, ((mkRat (298463) 1000000))⟩,
    ⟨12, true, ((mkRat (125361) 500000))⟩,
    ⟨126, true, ((mkRat (138119) 500000))⟩,
    ⟨238, true, ((mkRat (38667) 200000))⟩,
    ⟨347, true, ((mkRat (26803) 125000))⟩,
    ⟨46, true, ((mkRat (50169) 500000))⟩,
    ⟨48, true, ((mkRat (10679) 20000))⟩,
    ⟨49, true, ((mkRat (121781) 250000))⟩,
    ⟨346, true, ((mkRat (71797) 500000))⟩,
    ⟨348, true, ((mkRat (53703) 125000))⟩,
    ⟨349, true, ((mkRat (4147) 20000))⟩,
    ⟨249, true, ((mkRat (3387) 12500))⟩,
    ⟨469, true, ((mkRat (49129) 500000))⟩,
    ⟨468, true, ((mkRat (67011) 500000))⟩,
    ⟨389, true, ((mkRat (22591) 200000))⟩,
    ⟨489, true, ((mkRat (114903) 1000000))⟩,
    ⟨136, true, ((mkRat (165279) 500000))⟩,
    ⟨29, true, ((mkRat (27873) 62500))⟩,
    ⟨189, true, ((mkRat (11329) 100000))⟩,
    ⟨24, true, ((mkRat (77501) 125000))⟩,
    ⟨28, true, ((mkRat (19749) 31250))⟩,
    ⟨37, true, ((mkRat (121069) 500000))⟩,
    ⟨39, true, ((mkRat (590387) 1000000))⟩,
    ⟨38, true, ((mkRat (398171) 500000))⟩,
    ⟨124, true, ((mkRat (231119) 500000))⟩,
    ⟨128, true, ((mkRat (653951) 1000000))⟩,
    ⟨134, true, ((mkRat (35447) 62500))⟩,
    ⟨148, true, ((mkRat (160011) 500000))⟩,
    ⟨149, true, ((mkRat (308949) 1000000))⟩,
    ⟨248, true, ((mkRat (478863) 1000000))⟩,
    ⟨348, true, ((mkRat (54401) 125000))⟩,
    ⟨369, true, ((mkRat (235163) 1000000))⟩,
    ⟨389, true, ((mkRat (1427) 12500))⟩,
    ⟨489, true, ((mkRat (116829) 1000000))⟩,
    ⟨169, true, ((mkRat (1187) 10000))⟩,
    ⟨16, true, ((mkRat (6797) 62500))⟩,
    ⟨468, true, ((mkRat (26821) 200000))⟩,
    ⟨469, true, ((mkRat (98757) 1000000))⟩,
    ⟨26, true, ((mkRat (43769) 100000))⟩,
    ⟨126, true, ((mkRat (278059) 1000000))⟩,
    ⟨346, false, ((mkRat (5229) 25000))⟩,
    ⟨379, true, ((mkRat (3483) 31250))⟩,
    ⟨129, true, ((mkRat (454867) 1000000))⟩,
    ⟨24, true, ((mkRat (157757) 250000))⟩,
    ⟨38, true, ((mkRat (797547) 1000000))⟩,
    ⟨124, true, ((mkRat (464059) 1000000))⟩,
    ⟨128, true, ((mkRat (661157) 1000000))⟩,
    ⟨148, true, ((mkRat (64021) 200000))⟩,
    ⟨149, true, ((mkRat (310457) 1000000))⟩,
    ⟨248, true, ((mkRat (480789) 1000000))⟩,
    ⟨348, true, ((mkRat (438339) 1000000))⟩,
    ⟨368, true, ((mkRat (442323) 1000000))⟩,
    ⟨478, true, ((mkRat (302829) 1000000))⟩,
    ⟨12, true, ((mkRat (32027) 125000))⟩,
    ⟨126, true, ((mkRat (70077) 250000))⟩,
    ⟨238, true, ((mkRat (195899) 1000000))⟩,
    ⟨347, true, ((mkRat (112467) 500000))⟩,
    ⟨46, true, ((mkRat (101131) 1000000))⟩,
    ⟨48, true, ((mkRat (541909) 1000000))⟩,
    ⟨49, true, ((mkRat (494149) 1000000))⟩,
    ⟨346, true, ((mkRat (2877) 20000))⟩,
    ⟨348, true, ((mkRat (442027) 1000000))⟩,
    ⟨349, true, ((mkRat (53627) 250000))⟩,
    ⟨249, true, ((mkRat (279989) 1000000))⟩,
    ⟨469, true, ((mkRat (100249) 1000000))⟩,
    ⟨468, true, ((mkRat (136117) 1000000))⟩,
    ⟨389, true, ((mkRat (22919) 200000))⟩,
    ⟨489, true, ((mkRat (117969) 1000000))⟩,
    ⟨136, true, ((mkRat (16757) 50000))⟩,
    ⟨29, true, ((mkRat (459937) 1000000))⟩,
    ⟨189, true, ((mkRat (11553) 100000))⟩,
    ⟨24, true, ((mkRat (631821) 1000000))⟩,
    ⟨28, true, ((mkRat (645937) 1000000))⟩,
    ⟨37, true, ((mkRat (31581) 125000))⟩,
    ⟨39, true, ((mkRat (119509) 200000))⟩,
    ⟨38, true, ((mkRat (40257) 50000))⟩,
    ⟨124, true, ((mkRat (116577) 250000))⟩,
    ⟨128, true, ((mkRat (663397) 1000000))⟩,
    ⟨134, true, ((mkRat (57199) 100000))⟩,
    ⟨148, true, ((mkRat (322117) 1000000))⟩,
    ⟨149, true, ((mkRat (311949) 1000000))⟩,
    ⟨248, true, ((mkRat (245479) 500000))⟩,
    ⟨348, true, ((mkRat (13971) 31250))⟩,
    ⟨369, true, ((mkRat (30063) 125000))⟩,
    ⟨389, true, ((mkRat (115471) 1000000))⟩,
    ⟨489, true, ((mkRat (59571) 500000))⟩,
    ⟨169, true, ((mkRat (29829) 250000))⟩,
    ⟨16, true, ((mkRat (109413) 1000000))⟩,
    ⟨468, true, ((mkRat (34103) 250000))⟩,
    ⟨469, true, ((mkRat (50291) 500000))⟩,
    ⟨26, true, ((mkRat (44687) 100000))⟩,
    ⟨126, true, ((mkRat (140713) 500000))⟩,
    ⟨346, false, ((mkRat (20619) 100000))⟩,
    ⟨379, true, ((mkRat (56527) 500000))⟩,
    ⟨129, true, ((mkRat (7159) 15625))⟩,
    ⟨24, true, ((mkRat (641001) 1000000))⟩,
    ⟨38, true, ((mkRat (12594) 15625))⟩,
    ⟨124, true, ((mkRat (233713) 500000))⟩,
    ⟨128, true, ((mkRat (333353) 500000))⟩,
    ⟨148, true, ((mkRat (80603) 250000))⟩,
    ⟨149, true, ((mkRat (156449) 500000))⟩,
    ⟨248, true, ((mkRat (492131) 1000000))⟩,
    ⟨348, true, ((mkRat (449121) 1000000))⟩,
    ⟨368, true, ((mkRat (17959) 40000))⟩,
    ⟨478, true, ((mkRat (152571) 500000))⟩,
    ⟨12, true, ((mkRat (130259) 500000))⟩,
    ⟨126, true, ((mkRat (282529) 1000000))⟩,
    ⟨234, true, ((mkRat (261469) 1000000))⟩,
    ⟨238, true, ((mkRat (98881) 500000))⟩,
    ⟨347, true, ((mkRat (116411) 500000))⟩,
    ⟨46, true, ((mkRat (10167) 100000))⟩,
    ⟨48, true, ((mkRat (273457) 500000))⟩,
    ⟨49, true, ((mkRat (31177) 62500))⟩,
    ⟨346, true, ((mkRat (28827) 200000))⟩,
    ⟨348, true, ((mkRat (450221) 1000000))⟩,
    ⟨349, true, ((mkRat (219837) 1000000))⟩,
    ⟨249, true, ((mkRat (286389) 1000000))⟩,
    ⟨469, true, ((mkRat (50851) 500000))⟩,
    ⟨468, true, ((mkRat (137727) 1000000))⟩,
    ⟨389, true, ((mkRat (115787) 1000000))⟩,
    ⟨489, true, ((mkRat (23971) 200000))⟩,
    ⟨136, true, ((mkRat (338267) 1000000))⟩,
    ⟨29, true, ((mkRat (11799) 25000))⟩,
    ⟨278, true, ((mkRat (6361) 31250))⟩,
    ⟨79, true, ((mkRat (52189) 125000))⟩,
    ⟨189, true, ((mkRat (23383) 200000))⟩,
    ⟨24, true, ((mkRat (32077) 50000))⟩,
    ⟨28, true, ((mkRat (16449) 25000))⟩,
    ⟨37, true, ((mkRat (32567) 125000))⟩,
    ⟨39, true, ((mkRat (301437) 500000))⟩,
    ⟨38, true, ((mkRat (811661) 1000000))⟩,
    ⟨78, true, ((mkRat (75439) 125000))⟩,
    ⟨124, true, ((mkRat (468529) 1000000))⟩,
    ⟨128, true, ((mkRat (668091) 1000000))⟩,
    ⟨134, true, ((mkRat (287701) 500000))⟩,
    ⟨148, true, ((mkRat (323727) 1000000))⟩,
    ⟨149, true, ((mkRat (157009) 500000))⟩,
    ⟨248, true, ((mkRat (124811) 250000))⟩,
    ⟨348, true, ((mkRat (455479) 1000000))⟩,
    ⟨239, true, ((mkRat (32367) 200000))⟩,
    ⟨369, true, ((mkRat (122429) 500000))⟩,
    ⟨349, false, ((mkRat (13793) 50000))⟩,
    ⟨389, true, ((mkRat (58219) 500000))⟩,
    ⟨489, true, ((mkRat (30169) 250000))⟩,
    ⟨789, true, ((mkRat (11637) 125000))⟩,
    ⟨169, true, ((mkRat (119731) 1000000))⟩,
    ⟨16, true, ((mkRat (13733) 125000))⟩,
    ⟨468, true, ((mkRat (8633) 62500))⟩,
    ⟨469, true, ((mkRat (1593) 15625))⟩,
    ⟨26, true, ((mkRat (90889) 200000))⟩,
    ⟨126, true, ((mkRat (283149) 1000000))⟩,
    ⟨346, false, ((mkRat (25507) 125000))⟩,
    ⟨379, true, ((mkRat (114253) 1000000))⟩,
    ⟨129, true, ((mkRat (459897) 1000000))⟩,
    ⟨24, true, ((mkRat (129823) 200000))⟩,
    ⟨38, true, ((mkRat (101539) 125000))⟩,
    ⟨78, true, ((mkRat (75451) 125000))⟩,
    ⟨124, true, ((mkRat (469149) 1000000))⟩,
    ⟨128, true, ((mkRat (167453) 250000))⟩,
    ⟨148, true, ((mkRat (10129) 31250))⟩,
    ⟨149, true, ((mkRat (314683) 1000000))⟩,
    ⟨248, true, ((mkRat (100013) 200000))⟩,
    ⟨348, true, ((mkRat (456951) 1000000))⟩,
    ⟨368, true, ((mkRat (56787) 125000))⟩,
    ⟨12, true, ((mkRat (132009) 500000))⟩,
    ⟨126, true, ((mkRat (70933) 250000))⟩,
    ⟨234, true, ((mkRat (65801) 250000))⟩,
    ⟨238, true, ((mkRat (199147) 1000000))⟩,
    ⟨347, true, ((mkRat (238867) 1000000))⟩,
    ⟨46, true, ((mkRat (102057) 1000000))⟩,
    ⟨48, true, ((mkRat (55061) 100000))⟩,
    ⟨49, true, ((mkRat (502271) 1000000))⟩,
    ⟨346, true, ((mkRat (903) 6250))⟩,
    ⟨349, true, ((mkRat (3499) 15625))⟩,
    ⟨347, false, ((mkRat (537) 1600))⟩,
    ⟨249, true, ((mkRat (72883) 250000))⟩,
    ⟨469, true, ((mkRat (102861) 1000000))⟩,
    ⟨468, true, ((mkRat (139043) 1000000))⟩,
    ⟨389, true, ((mkRat (116673) 1000000))⟩,
    ⟨489, true, ((mkRat (121197) 1000000))⟩,
    ⟨789, true, ((mkRat (93107) 1000000))⟩,
    ⟨136, true, ((mkRat (85171) 250000))⟩,
    ⟨29, true, ((mkRat (96421) 200000))⟩,
    ⟨278, true, ((mkRat (5157) 25000))⟩,
    ⟨79, true, ((mkRat (420769) 1000000))⟩,
    ⟨189, true, ((mkRat (117901) 1000000))⟩,
    ⟨24, true, ((mkRat (324751) 500000))⟩,
    ⟨28, true, ((mkRat (133621) 200000))⟩,
    ⟨37, true, ((mkRat (266581) 1000000))⟩,
    ⟨39, true, ((mkRat (606973) 1000000))⟩,
    ⟨38, true, ((mkRat (408323) 500000))⟩,
    ⟨78, true, ((mkRat (151719) 250000))⟩,
    ⟨124, true, ((mkRat (117433) 250000))⟩,
    ⟨128, true, ((mkRat (335399) 500000))⟩,
    ⟨134, true, ((mkRat (144541) 250000))⟩,
    ⟨148, true, ((mkRat (325043) 1000000))⟩,
    ⟨149, true, ((mkRat (39449) 125000))⟩,
    ⟨248, true, ((mkRat (505729) 1000000))⟩,
    ⟨348, true, ((mkRat (230903) 500000))⟩,
    ⟨239, true, ((mkRat (162909) 1000000))⟩,
    ⟨369, true, ((mkRat (248531) 1000000))⟩,
    ⟨349, false, ((mkRat (275659) 1000000))⟩,
    ⟨389, true, ((mkRat (117173) 1000000))⟩,
    ⟨489, true, ((mkRat (2437) 20000))⟩,
    ⟨789, true, ((mkRat (46899) 500000))⟩,
    ⟨169, true, ((mkRat (30011) 250000))⟩,
    ⟨16, true, ((mkRat (110213) 1000000))⟩,
    ⟨468, true, ((mkRat (139509) 1000000))⟩,
    ⟨469, true, ((mkRat (20613) 200000))⟩,
    ⟨26, true, ((mkRat (57589) 125000))⟩,
    ⟨36, true, ((mkRat (327897) 500000))⟩,
    ⟨126, true, ((mkRat (284123) 1000000))⟩,
    ⟨346, false, ((mkRat (202427) 1000000))⟩,
    ⟨379, true, ((mkRat (28793) 250000))⟩,
    ⟨129, true, ((mkRat (92213) 200000))⟩,
    ⟨24, true, ((mkRat (655769) 1000000))⟩,
    ⟨38, true, ((mkRat (408573) 500000))⟩,
    ⟨78, true, ((mkRat (607567) 1000000))⟩,
    ⟨124, true, ((mkRat (470123) 1000000))⟩,
    ⟨128, true, ((mkRat (335983) 500000))⟩,
    ⟨148, true, ((mkRat (325509) 1000000))⟩,
    ⟨149, true, ((mkRat (316109) 1000000))⟩,
    ⟨248, true, ((mkRat (253191) 500000))⟩,
    ⟨348, true, ((mkRat (462959) 1000000))⟩,
    ⟨368, true, ((mkRat (28669) 62500))⟩,
    ⟨12, true, ((mkRat (33361) 125000))⟩,
    ⟨126, true, ((mkRat (284511) 1000000))⟩,
    ⟨234, true, ((mkRat (132267) 500000))⟩,
    ⟨347, true, ((mkRat (243587) 1000000))⟩,
    ⟨238, true, ((mkRat (12599) 62500))⟩,
    ⟨46, true, ((mkRat (6397) 62500))⟩,
    ⟨48, true, ((mkRat (276771) 500000))⟩,
    ⟨49, true, ((mkRat (252497) 500000))⟩,
    ⟨346, true, ((mkRat (28949) 200000))⟩,
    ⟨349, true, ((mkRat (113589) 500000))⟩,
    ⟨347, false, ((mkRat (333443) 1000000))⟩,
    ⟨249, true, ((mkRat (29547) 100000))⟩,
    ⟨469, true, ((mkRat (51889) 500000))⟩,
    ⟨468, true, ((mkRat (4379) 31250))⟩,
    ⟨389, true, ((mkRat (14689) 125000))⟩,
    ⟨489, true, ((mkRat (15283) 125000))⟩,
    ⟨789, true, ((mkRat (46939) 500000))⟩,
    ⟨136, true, ((mkRat (171347) 500000))⟩,
    ⟨29, true, ((mkRat (490517) 1000000))⟩,
    ⟨278, true, ((mkRat (208941) 1000000))⟩,
    ⟨79, true, ((mkRat (106131) 250000))⟩,
    ⟨189, true, ((mkRat (118703) 1000000))⟩,
    ⟨24, true, ((mkRat (10251) 15625))⟩,
    ⟨28, true, ((mkRat (676517) 1000000))⟩,
    ⟨37, true, ((mkRat (271301) 1000000))⟩,
    ⟨39, true, ((mkRat (122043) 200000))⟩,
    ⟨38, true, ((mkRat (820727) 1000000))⟩,
    ⟨78, true, ((mkRat (305701) 500000))⟩,
    ⟨124, true, ((mkRat (470511) 1000000))⟩,
    ⟨128, true, ((mkRat (10512) 15625))⟩,
    ⟨148, true, ((mkRat (20383) 62500))⟩,
    ⟨149, true, ((mkRat (158411) 500000))⟩,
    ⟨248, true, ((mkRat (255367) 500000))⟩,
    ⟨348, true, ((mkRat (233477) 500000))⟩,
    ⟨239, true, ((mkRat (40933) 250000))⟩,
    ⟨369, true, ((mkRat (25149) 100000))⟩,
    ⟨349, false, ((mkRat (137753) 500000))⟩,
    ⟨389, true, ((mkRat (4717) 40000))⟩,
    ⟨489, true, ((mkRat (61383) 500000))⟩,
    ⟨789, true, ((mkRat (94627) 1000000))⟩,
    ⟨679, true, ((mkRat (144239) 1000000))⟩,
    ⟨169, true, ((mkRat (7519) 62500))⟩,
    ⟨16, true, ((mkRat (110503) 1000000))⟩,
    ⟨468, true, ((mkRat (140629) 1000000))⟩,
    ⟨469, true, ((mkRat (51969) 500000))⟩,
    ⟨26, true, ((mkRat (232941) 500000))⟩,
    ⟨36, true, ((mkRat (65681) 100000))⟩,
    ⟨126, true, ((mkRat (35601) 125000))⟩,
    ⟨346, false, ((mkRat (50279) 250000))⟩,
    ⟨379, true, ((mkRat (115889) 1000000))⟩,
    ⟨24, true, ((mkRat (330617) 500000))⟩,
    ⟨38, true, ((mkRat (41057) 50000))⟩,
    ⟨78, true, ((mkRat (612151) 1000000))⟩,
    ⟨124, true, ((mkRat (58851) 125000))⟩,
    ⟨148, true, ((mkRat (326629) 1000000))⟩,
    ⟨149, true, ((mkRat (158621) 500000))⟩,
    ⟨248, true, ((mkRat (127809) 250000))⟩,
    ⟨348, true, ((mkRat (467869) 1000000))⟩,
    ⟨368, true, ((mkRat (92483) 200000))⟩,
    ⟨234, true, ((mkRat (66393) 250000))⟩,
    ⟨347, true, ((mkRat (247337) 1000000))⟩,
    ⟨238, true, ((mkRat (102281) 500000))⟩,
    ⟨46, true, ((mkRat (10259) 100000))⟩,
    ⟨48, true, ((mkRat (22237) 40000))⟩,
    ⟨49, true, ((mkRat (126789) 250000))⟩,
    ⟨346, true, ((mkRat (36239) 250000))⟩,
    ⟨349, true, ((mkRat (229773) 1000000))⟩,
    ⟨347, false, ((mkRat (331739) 1000000))⟩,
    ⟨249, true, ((mkRat (298583) 1000000))⟩,
    ⟨469, true, ((mkRat (104511) 1000000))⟩,
    ⟨468, true, ((mkRat (141039) 1000000))⟩,
    ⟨389, true, ((mkRat (29579) 250000))⟩,
    ⟨489, true, ((mkRat (61549) 500000))⟩,
    ⟨789, true, ((mkRat (47357) 500000))⟩,
    ⟨126, true, ((mkRat (286163) 1000000))⟩,
    ⟨136, true, ((mkRat (344353) 1000000))⟩,
    ⟨29, true, ((mkRat (31091) 62500))⟩,
    ⟨69, true, ((mkRat (28479) 100000))⟩,
    ⟨369, true, ((mkRat (254061) 1000000))⟩,
    ⟨79, true, ((mkRat (13373) 31250))⟩,
    ⟨28, true, ((mkRat (10679) 15625))⟩,
    ⟨37, true, ((mkRat (275051) 1000000))⟩,
    ⟨39, true, ((mkRat (61281) 100000))⟩,
    ⟨38, true, ((mkRat (412063) 500000))⟩,
    ⟨124, true, ((mkRat (472163) 1000000))⟩,
    ⟨148, true, ((mkRat (327039) 1000000))⟩,
    ⟨149, true, ((mkRat (63563) 200000))⟩,
    ⟨248, true, ((mkRat (514681) 1000000))⟩,
    ⟨348, true, ((mkRat (471187) 1000000))⟩,
    ⟨349, false, ((mkRat (137693) 500000))⟩,
    ⟨389, true, ((mkRat (5933) 50000))⟩,
    ⟨489, true, ((mkRat (15437) 125000))⟩,
    ⟨679, true, ((mkRat (28979) 200000))⟩,
    ⟨169, true, ((mkRat (60261) 500000))⟩,
    ⟨16, true, ((mkRat (55371) 500000))⟩,
    ⟨468, true, ((mkRat (8847) 62500))⟩,
    ⟨469, true, ((mkRat (327) 3125))⟩,
    ⟨346, false, ((mkRat (12503) 62500))⟩,
    ⟨379, true, ((mkRat (116459) 1000000))⟩,
    ⟨38, true, ((mkRat (82447) 100000))⟩,
    ⟨148, true, ((mkRat (5118) 15625))⟩,
    ⟨149, true, ((mkRat (159081) 500000))⟩,
    ⟨248, true, ((mkRat (515079) 1000000))⟩,
    ⟨348, true, ((mkRat (471929) 1000000))⟩,
    ⟨234, true, ((mkRat (266397) 1000000))⟩,
    ⟨347, true, ((mkRat (50071) 200000))⟩,
    ⟨238, true, ((mkRat (103491) 500000))⟩,
    ⟨46, true, ((mkRat (102783) 1000000))⟩,
    ⟨48, true, ((mkRat (557891) 1000000))⟩,
    ⟨49, true, ((mkRat (254453) 500000))⟩,
    ⟨346, true, ((mkRat (36281) 250000))⟩,
    ⟨349, true, ((mkRat (57969) 250000))⟩,
    ⟨347, false, ((mkRat (165189) 500000))⟩,
    ⟨249, true, ((mkRat (150697) 500000))⟩,
    ⟨469, true, ((mkRat (6569) 62500))⟩,
    ⟨389, true, ((mkRat (118979) 1000000))⟩,
    ⟨489, true, ((mkRat (15471) 125000))⟩,
    ⟨136, true, ((mkRat (345731) 1000000))⟩,
    ⟨238, false, ((mkRat (354919) 1000000))⟩,
    ⟨29, true, ((mkRat (125797) 250000))⟩,
    ⟨69, true, ((mkRat (71469) 250000))⟩,
    ⟨369, true, ((mkRat (128269) 500000))⟩,
    ⟨28, true, ((mkRat (172297) 250000))⟩,
    ⟨37, true, ((mkRat (278069) 1000000))⟩,
    ⟨39, true, ((mkRat (614913) 1000000))⟩,
    ⟨38, true, ((mkRat (206723) 250000))⟩,
    ⟨149, true, ((mkRat (159313) 500000))⟩,
    ⟨248, true, ((mkRat (259081) 500000))⟩,
    ⟨349, false, ((mkRat (275291) 1000000))⟩,
    ⟨389, true, ((mkRat (119259) 1000000))⟩,
    ⟨489, true, ((mkRat (31031) 250000))⟩,
    ⟨169, true, ((mkRat (120703) 1000000))⟩,
    ⟨469, true, ((mkRat (105209) 1000000))⟩,
    ⟨346, false, ((mkRat (7967) 40000))⟩,
    ⟨379, true, ((mkRat (58459) 500000))⟩,
    ⟨38, true, ((mkRat (206793) 250000))⟩,
    ⟨149, true, ((mkRat (4983) 15625))⟩,
    ⟨348, true, ((mkRat (475259) 1000000))⟩,
    ⟨368, true, ((mkRat (468797) 1000000))⟩,
    ⟨234, true, ((mkRat (267061) 1000000))⟩,
    ⟨237, false, ((mkRat (34189) 200000))⟩,
    ⟨347, true, ((mkRat (252811) 1000000))⟩,
    ⟨238, true, ((mkRat (208959) 1000000))⟩,
    ⟨46, true, ((mkRat (51471) 500000))⟩,
    ⟨49, true, ((mkRat (510331) 1000000))⟩,
    ⟨346, true, ((mkRat (72631) 500000))⟩,
    ⟨349, true, ((mkRat (58399) 250000))⟩,
    ⟨479, false, ((mkRat (16687) 125000))⟩,
    ⟨468, true, ((mkRat (2228) 15625))⟩,
    ⟨389, true, ((mkRat (119519) 1000000))⟩,
    ⟨289, false, ((mkRat (156189) 1000000))⟩,
    ⟨29, true, ((mkRat (507939) 1000000))⟩,
    ⟨39, true, ((mkRat (616633) 1000000))⟩,
    ⟨38, true, ((mkRat (25911) 31250))⟩,
    ⟨148, true, ((mkRat (20537) 62500))⟩,
    ⟨389, true, ((mkRat (119747) 1000000))⟩,
    ⟨89, false, ((mkRat (188423) 1000000))⟩]
theorem ppmp_node_rmmmmpmppEndRecords_eq : ppmp_node_rmmmmpmppEndRecords = ppmp_node_rmmmmpmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpmppEndArea0_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea1_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea2_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea3_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea4_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea5_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea6_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea7_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea8_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea9_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea10_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea11_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea12_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea13_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea14_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea15_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea16_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea17_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea18_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea19_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea20_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea21_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea22_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea23_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea24_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea25_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea26_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea27_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea28_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea29_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea30_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea31_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea32_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea33_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea34_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea35_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea36_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea37_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (444,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea38_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (456,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea39_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (468,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea40_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (480,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea41_checked :
    ppmp_node_rmmmmpmppEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 ppmp_node_rmmmmpmppEndRecords (492,10) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmppEndArea_checked :
    ppmp_node_rmmmmpmppEnd.area.check .ppmp ppmp_node_rmmmmpmppEndInput ppmp_node_rmmmmpmppEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 10)] ppmp_node_rmmmmpmppEndRecords_eq (by decide +kernel) ppmp_node_rmmmmpmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmppEndArea0_checked, ppmp_node_rmmmmpmppEndArea1_checked, ppmp_node_rmmmmpmppEndArea2_checked, ppmp_node_rmmmmpmppEndArea3_checked, ppmp_node_rmmmmpmppEndArea4_checked, ppmp_node_rmmmmpmppEndArea5_checked, ppmp_node_rmmmmpmppEndArea6_checked, ppmp_node_rmmmmpmppEndArea7_checked, ppmp_node_rmmmmpmppEndArea8_checked, ppmp_node_rmmmmpmppEndArea9_checked, ppmp_node_rmmmmpmppEndArea10_checked, ppmp_node_rmmmmpmppEndArea11_checked, ppmp_node_rmmmmpmppEndArea12_checked, ppmp_node_rmmmmpmppEndArea13_checked, ppmp_node_rmmmmpmppEndArea14_checked, ppmp_node_rmmmmpmppEndArea15_checked, ppmp_node_rmmmmpmppEndArea16_checked, ppmp_node_rmmmmpmppEndArea17_checked, ppmp_node_rmmmmpmppEndArea18_checked, ppmp_node_rmmmmpmppEndArea19_checked, ppmp_node_rmmmmpmppEndArea20_checked, ppmp_node_rmmmmpmppEndArea21_checked, ppmp_node_rmmmmpmppEndArea22_checked, ppmp_node_rmmmmpmppEndArea23_checked, ppmp_node_rmmmmpmppEndArea24_checked, ppmp_node_rmmmmpmppEndArea25_checked, ppmp_node_rmmmmpmppEndArea26_checked, ppmp_node_rmmmmpmppEndArea27_checked, ppmp_node_rmmmmpmppEndArea28_checked, ppmp_node_rmmmmpmppEndArea29_checked, ppmp_node_rmmmmpmppEndArea30_checked, ppmp_node_rmmmmpmppEndArea31_checked, ppmp_node_rmmmmpmppEndArea32_checked, ppmp_node_rmmmmpmppEndArea33_checked, ppmp_node_rmmmmpmppEndArea34_checked, ppmp_node_rmmmmpmppEndArea35_checked, ppmp_node_rmmmmpmppEndArea36_checked, ppmp_node_rmmmmpmppEndArea37_checked, ppmp_node_rmmmmpmppEndArea38_checked, ppmp_node_rmmmmpmppEndArea39_checked, ppmp_node_rmmmmpmppEndArea40_checked, ppmp_node_rmmmmpmppEndArea41_checked]

theorem ppmp_node_rmmmmpmppEnd_checked : ppmp_node_rmmmmpmppEnd.check .ppmp ppmp_node_rmmmmpmppEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply WeightedLeaf.check_of_parts ppmp_node_rmmmmpmppEndSigns_checked ppmp_node_rmmmmpmppEndArea_checked
  rw [← ppmp_node_rmmmmpmppEndRecords_eq]
  decide +kernel

def ppmp_node_rmmmmpmpp : Branch :=
  .refine ppmp_node_rmmmmpmppStage0 (.refine ppmp_node_rmmmmpmppStage1 (.weighted ppmp_node_rmmmmpmppEnd))

theorem ppmp_node_rmmmmpmpp_checked : ppmp_node_rmmmmpmpp.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmmmmpmppStage0.check .ppmp ppmp_node_rmmmmpmppStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) && (ppmp_node_rmmmmpmppStage1.check .ppmp ppmp_node_rmmmmpmppStage1Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) && (ppmp_node_rmmmmpmppEnd.check .ppmp ppmp_node_rmmmmpmppEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))))) = true
  rw [ppmp_node_rmmmmpmppStage0_checked, ppmp_node_rmmmmpmppStage1_checked, ppmp_node_rmmmmpmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
