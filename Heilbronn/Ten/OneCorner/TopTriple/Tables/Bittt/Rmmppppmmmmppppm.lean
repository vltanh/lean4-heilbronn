module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmppppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmppppmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (130971171) 12500000000)),
    .box (0, 3, 9) true ((mkRat (-2053718397) 12500000000)),
    .box (0, 4, 6) false ((mkRat (-22332642113) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3054094193) 25000000000)),
    .box (1, 6, 8) true ((mkRat (17673617143) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-61625359779) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (26640798447) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-3425682897) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (689701331139) 1000000000000)),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (6987561283) 7812500000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (22213337953) 62500000000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (5040231189) 50000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (486913) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (75835239011) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990199939961) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (395560305167) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (827994360071) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (952948999069) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (162594185549) 200000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (704064360153) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (176134521879) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (689701331139) 1000000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [49, 40, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (626971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [7, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (256303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 9, 10, 53], ⟨areaIndex (0, 3, 5), true, ((mkRat (87027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [11, 15, 10, 18, 53], ⟨areaIndex (0, 5, 7), true, ((mkRat (116737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [12, 15, 10, 19, 53], ⟨areaIndex (0, 5, 8), true, ((mkRat (116737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [24, 1, 27, 0, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (96513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [58, 6, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (11829) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [59, 55, 32, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (4423) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 5, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (4577) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 13, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (23739) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 8, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (34631) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [22, 16, 32, 54, 23, 56, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (5339) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [29, 16, 32, 11, 59, 56, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (16043) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [63, 31, 42, 5, 19, 30, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (21647) 125000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [62, 7, 19, 30, 13, 36, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (4821) 50000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 5), [22, 13, 55, 27, 2, 31, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (26359) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 30, 19, 7, 62, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (28463) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [64, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (14639) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [31, 5, 53], ⟨areaIndex (0, 3, 9), true, ((mkRat (90109) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [34, 60, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (20471) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [68, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (72859) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 64], ⟨areaIndex (1, 3, 5), true, ((mkRat (14639) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 67, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (14121) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 69, 62], ⟨areaIndex (3, 4, 8), true, ((mkRat (330271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 74, 55, 2, 12, 26, 76], ⟨areaIndex (4, 5, 8), true, ((mkRat (296349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 74, 55, 2, 73, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (152659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 23, 60, 70, 5, 61], ⟨areaIndex (3, 4, 6), true, ((mkRat (53351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 60, 70, 73, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (2239) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 34, 16, 60, 15, 33, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (22973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [47, 35, 17, 60, 63, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (98113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 8, true⟩, [48, 39, 66, 73, 12, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (9617) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 77, 57, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (696461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [49, 83, 19, 73, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (623801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 83, 19, 73, 72, 75, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (142413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 83, 19, 73, 16, 37, 82], ⟨areaIndex (6, 7, 9), true, ((mkRat (11611) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [85, 78, 15, 10, 5, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (187079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [85, 78, 15, 10, 11, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (129283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [85, 78, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (11733) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [85, 78, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (340543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [85, 78, 15, 10, 16, 37, 87], ⟨areaIndex (5, 6, 7), true, ((mkRat (4967) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [91, 65, 32, 79, 5, 88], ⟨areaIndex (0, 3, 6), true, ((mkRat (151437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 92, 34, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (159163) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [84, 41, 39, 78, 94, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (7693) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [34, 93, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (337437) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 93, 95], ⟨areaIndex (0, 3, 9), true, ((mkRat (14701) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [78, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (338659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [79, 32, 65], ⟨areaIndex (3, 4, 5), true, ((mkRat (164023) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 86, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (328413) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 69, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (66297) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 34, 92], ⟨areaIndex (3, 5, 7), true, ((mkRat (12407) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [32, 35, 81], ⟨areaIndex (3, 5, 9), true, ((mkRat (60173) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 80, 87], ⟨areaIndex (4, 6, 7), true, ((mkRat (16053) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [96, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (103619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 97, 10, 85], ⟨areaIndex (0, 3, 5), true, ((mkRat (23517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [5, 63, 96, 12, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (187879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [61, 93, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (108191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [108, 106, 32, 5, 91], ⟨areaIndex (0, 3, 6), true, ((mkRat (152013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [100, 32, 108, 102, 91], ⟨areaIndex (3, 6, 7), true, ((mkRat (18823) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 5, 85], ⟨areaIndex (1, 3, 4), true, ((mkRat (18401) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 98, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (100779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 107, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (141209) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [74, 16, 32, 105, 23, 89, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (2763) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [99, 16, 32, 11, 108, 89, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (68913) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [113, 31, 42, 5, 19, 100, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (180053) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 100, 19, 96, 112, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (77511) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [114, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (7413) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [101, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (412921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [110, 109, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (42391) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [35, 109, 95], ⟨areaIndex (0, 3, 9), true, ((mkRat (368101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [112, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (77399) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 114], ⟨areaIndex (1, 3, 5), true, ((mkRat (7413) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 117, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (348801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 110, 92], ⟨areaIndex (3, 5, 7), true, ((mkRat (31129) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 123, 106, 2, 12, 26, 124], ⟨areaIndex (4, 5, 8), true, ((mkRat (300427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 123, 106, 2, 98, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (839) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 23, 109, 118, 5, 111], ⟨areaIndex (3, 4, 6), true, ((mkRat (54197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 109, 118, 98, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (5823) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 110, 16, 109, 15, 103, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (23487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [47, 35, 95, 109, 113, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (49207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [48, 39, 116, 98, 45, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (25713) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 126, 90, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (347883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 112, 19, 98, 120, 100, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (150441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 112, 19, 98, 16, 104, 131], ⟨areaIndex (6, 7, 9), true, ((mkRat (1896) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [122, 127, 15, 10, 5, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (189623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [122, 127, 15, 10, 11, 116], ⟨areaIndex (0, 5, 7), true, ((mkRat (131279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [122, 127, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (29551) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [122, 127, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (135757) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [122, 127, 15, 10, 16, 104, 135], ⟨areaIndex (5, 6, 7), true, ((mkRat (13151) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [139, 115, 32, 128, 5, 136], ⟨areaIndex (0, 3, 6), true, ((mkRat (76411) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [139, 115, 32, 128, 100, 125], ⟨areaIndex (3, 6, 7), true, ((mkRat (18941) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 140, 142, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (326849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [133, 41, 39, 127, 143, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (124257) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [142, 141, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (340527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 141, 144], ⟨areaIndex (0, 3, 9), true, ((mkRat (370079) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [127, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (1769) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [128, 32, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (16961) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 134, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (336441) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 142, 140], ⟨areaIndex (3, 5, 7), true, ((mkRat (63843) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [32, 35, 130], ⟨areaIndex (3, 5, 9), true, ((mkRat (60687) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 129, 135], ⟨areaIndex (4, 6, 7), true, ((mkRat (82701) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [145, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (103677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 146, 10, 122], ⟨areaIndex (0, 3, 5), true, ((mkRat (1187) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [111, 141, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (27129) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [155, 154, 32, 5, 139], ⟨areaIndex (0, 3, 6), true, ((mkRat (19113) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [149, 32, 155, 150, 139], ⟨areaIndex (3, 6, 7), true, ((mkRat (97127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 5, 122], ⟨areaIndex (1, 3, 4), true, ((mkRat (9269) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 147, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (6391) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 119, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (29223) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [123, 16, 32, 153, 23, 137, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (27807) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [148, 16, 32, 11, 155, 137, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (139467) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [160, 31, 42, 5, 19, 149, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (181761) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 149, 19, 145, 159, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (7833) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [161, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (74307) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [124, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (430237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [157, 156, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (343031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [35, 156, 144], ⟨areaIndex (0, 3, 9), true, ((mkRat (370161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [159, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (123543) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 161], ⟨areaIndex (1, 3, 5), true, ((mkRat (74307) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 164, 159], ⟨areaIndex (3, 4, 8), true, ((mkRat (87979) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 157, 140], ⟨areaIndex (3, 5, 7), true, ((mkRat (321637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 170, 154, 2, 12, 26, 171], ⟨areaIndex (4, 5, 8), true, ((mkRat (301161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 170, 154, 2, 147, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (863) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 23, 156, 165, 5, 158], ⟨areaIndex (3, 4, 6), true, ((mkRat (108701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 156, 165, 147, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (58953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 157, 16, 156, 15, 151, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (117737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [132, 35, 144, 156, 160, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (99003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [48, 39, 163, 147, 45, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (819653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 173, 138, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (694741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 159, 19, 147, 167, 149, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (152297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 159, 19, 147, 16, 152, 178], ⟨areaIndex (6, 7, 9), true, ((mkRat (1919) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [169, 174, 15, 10, 5, 168], ⟨areaIndex (0, 3, 5), true, ((mkRat (95193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [169, 174, 15, 10, 11, 163], ⟨areaIndex (0, 5, 7), true, ((mkRat (2637) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [169, 174, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (59243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [169, 174, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (16951) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [169, 174, 15, 10, 16, 152, 182], ⟨areaIndex (5, 6, 7), true, ((mkRat (133291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [186, 162, 32, 175, 5, 183], ⟨areaIndex (0, 3, 6), true, ((mkRat (153199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [186, 162, 32, 175, 149, 172], ⟨areaIndex (3, 6, 7), true, ((mkRat (97709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 187, 189, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (164459) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [180, 41, 39, 174, 190, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (6229) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [189, 188, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (85977) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 188, 191], ⟨areaIndex (0, 3, 9), true, ((mkRat (370779) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [174, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (1793) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [175, 32, 162], ⟨areaIndex (3, 4, 5), true, ((mkRat (21323) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 181, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (338297) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 189, 187], ⟨areaIndex (3, 5, 7), true, ((mkRat (81) 250))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [32, 35, 177], ⟨areaIndex (3, 5, 9), true, ((mkRat (303737) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 176, 182], ⟨areaIndex (4, 6, 7), true, ((mkRat (166861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [192, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (259351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 193, 10, 169], ⟨areaIndex (0, 3, 5), true, ((mkRat (2381) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [158, 188, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (54373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [202, 201, 32, 5, 186], ⟨areaIndex (0, 3, 6), true, ((mkRat (76613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [196, 32, 202, 197, 186], ⟨areaIndex (3, 6, 7), true, ((mkRat (24591) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 5, 169], ⟨areaIndex (1, 3, 4), true, ((mkRat (148659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 194, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (4109) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 166, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (371) 2500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [170, 16, 32, 200, 23, 184, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (13927) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [195, 16, 32, 11, 202, 184, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (34953) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [207, 31, 42, 5, 19, 196, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (182307) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 196, 19, 192, 206, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (78687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [208, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (37177) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [171, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (54169) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [204, 203, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (34459) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [35, 203, 191], ⟨areaIndex (0, 3, 9), true, ((mkRat (185403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [206, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (308623) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 208], ⟨areaIndex (1, 3, 5), true, ((mkRat (37177) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 211, 206], ⟨areaIndex (3, 4, 8), true, ((mkRat (353099) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 204, 187], ⟨areaIndex (3, 5, 7), true, ((mkRat (64931) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 217, 201, 2, 12, 26, 218], ⟨areaIndex (4, 5, 8), true, ((mkRat (30139) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 217, 201, 2, 194, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (43529) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 23, 203, 212, 5, 205], ⟨areaIndex (3, 4, 6), true, ((mkRat (54403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 203, 212, 194, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (29591) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 204, 16, 203, 15, 198, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (117773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [179, 35, 191, 203, 207, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (19857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [48, 39, 210, 194, 45, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (16373) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 220, 185, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (694411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 206, 19, 194, 214, 196, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (152851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 206, 19, 194, 16, 199, 225], ⟨areaIndex (6, 7, 9), true, ((mkRat (123309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [216, 221, 15, 10, 5, 215], ⟨areaIndex (0, 3, 5), true, ((mkRat (47657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [216, 221, 15, 10, 11, 210], ⟨areaIndex (0, 5, 7), true, ((mkRat (2063) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [216, 221, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (7411) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [216, 221, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (677803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [216, 221, 15, 10, 16, 199, 229], ⟨areaIndex (5, 6, 7), true, ((mkRat (33459) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [233, 209, 32, 222, 5, 230], ⟨areaIndex (0, 3, 6), true, ((mkRat (3833) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [233, 209, 32, 222, 196, 219], ⟨areaIndex (3, 6, 7), true, ((mkRat (98533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 234, 236, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (329551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [227, 41, 39, 221, 237, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (3117) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [236, 235, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (344853) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 235, 238], ⟨areaIndex (0, 3, 9), true, ((mkRat (371) 1000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [221, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (90029) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [222, 32, 209], ⟨areaIndex (3, 4, 5), true, ((mkRat (170809) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 228, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (338851) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 236, 234], ⟨areaIndex (3, 5, 7), true, ((mkRat (325369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [32, 35, 224], ⟨areaIndex (3, 5, 9), true, ((mkRat (303773) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 223, 229], ⟨areaIndex (4, 6, 7), true, ((mkRat (334673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [239, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (518791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 240, 10, 216], ⟨areaIndex (0, 3, 5), true, ((mkRat (95329) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [205, 235, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (5441) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [249, 248, 32, 5, 233], ⟨areaIndex (0, 3, 6), true, ((mkRat (153329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [243, 32, 249, 244, 233], ⟨areaIndex (3, 6, 7), true, ((mkRat (9873) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 5, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (37193) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 241, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (102873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 213, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (37203) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [217, 16, 32, 247, 23, 231, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (11147) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [242, 16, 32, 11, 249, 231, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (139903) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [254, 31, 42, 5, 19, 243, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (36487) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 243, 19, 239, 253, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (157583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [255, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (29747) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [218, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (86907) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [251, 250, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [35, 250, 238], ⟨areaIndex (0, 3, 9), true, ((mkRat (371009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [253, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (308549) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 255], ⟨areaIndex (1, 3, 5), true, ((mkRat (29747) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 258, 253], ⟨areaIndex (3, 4, 8), true, ((mkRat (22091) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 251, 234], ⟨areaIndex (3, 5, 7), true, ((mkRat (162783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 264, 248, 2, 12, 26, 265], ⟨areaIndex (4, 5, 8), true, ((mkRat (150729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 264, 248, 2, 241, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (87297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 23, 250, 259, 5, 252], ⟨areaIndex (3, 4, 6), true, ((mkRat (108839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 250, 259, 241, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (118509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [46, 251, 16, 250, 15, 245, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (117777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [226, 35, 238, 250, 254, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (4967) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [48, 39, 257, 241, 45, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (409167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 267, 232, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (138861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 253, 19, 241, 261, 243, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (153019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 253, 19, 241, 16, 246, 272], ⟨areaIndex (6, 7, 9), true, ((mkRat (61727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [263, 268, 15, 10, 5, 262], ⟨areaIndex (0, 3, 5), true, ((mkRat (38141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [263, 268, 15, 10, 11, 257], ⟨areaIndex (0, 5, 7), true, ((mkRat (132083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [263, 268, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (23721) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [263, 268, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (21179) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [263, 268, 15, 10, 16, 246, 276], ⟨areaIndex (5, 6, 7), true, ((mkRat (134011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [280, 256, 32, 269, 5, 277], ⟨areaIndex (0, 3, 6), true, ((mkRat (153359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [280, 256, 32, 269, 243, 266], ⟨areaIndex (3, 6, 7), true, ((mkRat (49391) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 281, 283, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (65951) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [274, 41, 39, 268, 284, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (15589) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [283, 282, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 282, 285], ⟨areaIndex (0, 3, 9), true, ((mkRat (371071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [268, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (180297) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [269, 32, 256], ⟨areaIndex (3, 4, 5), true, ((mkRat (170871) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 275, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (339019) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 283, 281], ⟨areaIndex (3, 5, 7), true, ((mkRat (325793) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [32, 35, 271], ⟨areaIndex (3, 5, 9), true, ((mkRat (303777) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 270, 276], ⟨areaIndex (4, 6, 7), true, ((mkRat (334963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [286, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (259409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 287, 10, 263], ⟨areaIndex (0, 3, 5), true, ((mkRat (95357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [252, 282, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (27211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [296, 295, 32, 5, 280], ⟨areaIndex (0, 3, 6), true, ((mkRat (76681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [290, 32, 296, 291, 280], ⟨areaIndex (3, 6, 7), true, ((mkRat (24711) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 5, 263], ⟨areaIndex (1, 3, 4), true, ((mkRat (148807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 288, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (102919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 260, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (18621) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [264, 16, 32, 294, 23, 278, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (22297) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [289, 16, 32, 11, 296, 278, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (17491) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [301, 31, 42, 5, 19, 290, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (91239) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 290, 19, 286, 300, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (157647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [302, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (59497) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [265, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (108723) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [298, 297, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172603) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [35, 297, 285], ⟨areaIndex (0, 3, 9), true, ((mkRat (185537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [300, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (154263) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 302], ⟨areaIndex (1, 3, 5), true, ((mkRat (59497) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 305, 300], ⟨areaIndex (3, 4, 8), true, ((mkRat (176783) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 298, 281], ⟨areaIndex (3, 5, 7), true, ((mkRat (65171) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 311, 295, 2, 12, 26, 312], ⟨areaIndex (4, 5, 8), true, ((mkRat (301477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 311, 295, 2, 288, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (21843) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 23, 297, 306, 5, 299], ⟨areaIndex (3, 4, 6), true, ((mkRat (2177) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 297, 306, 288, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (23711) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [273, 35, 285, 297, 301, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (621) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [48, 39, 304, 288, 45, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (409117) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 314, 279, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (694271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 300, 19, 288, 308, 290, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (153071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 300, 19, 288, 16, 293, 318], ⟨areaIndex (6, 7, 9), true, ((mkRat (247) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [310, 315, 15, 10, 5, 309], ⟨areaIndex (0, 3, 5), true, ((mkRat (190729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [310, 315, 15, 10, 11, 304], ⟨areaIndex (0, 5, 7), true, ((mkRat (132099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [310, 315, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (118613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [310, 315, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (135541) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [310, 315, 15, 10, 16, 293, 322], ⟨areaIndex (5, 6, 7), true, ((mkRat (8379) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [326, 303, 32, 316, 5, 323], ⟨areaIndex (0, 3, 6), true, ((mkRat (153371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [326, 303, 32, 316, 290, 313], ⟨areaIndex (3, 6, 7), true, ((mkRat (4943) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 327, 329, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (41227) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [320, 41, 39, 315, 330, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (62361) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [329, 328, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 328, 331], ⟨areaIndex (0, 3, 9), true, ((mkRat (371093) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [315, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (45093) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [316, 32, 303], ⟨areaIndex (3, 4, 5), true, ((mkRat (170889) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 321, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (339071) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 329, 327], ⟨areaIndex (3, 5, 7), true, ((mkRat (81481) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 317, 322], ⟨areaIndex (4, 6, 7), true, ((mkRat (67011) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [332, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (518827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 333, 10, 310], ⟨areaIndex (0, 3, 5), true, ((mkRat (47683) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [299, 328, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (108851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [341, 340, 32, 5, 326], ⟨areaIndex (0, 3, 6), true, ((mkRat (38343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [336, 32, 341, 337, 326], ⟨areaIndex (3, 6, 7), true, ((mkRat (49439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 5, 310], ⟨areaIndex (1, 3, 4), true, ((mkRat (74409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 334, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (51467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 307, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (29803) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [311, 16, 32, 339, 23, 324, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (11149) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [335, 16, 32, 11, 341, 324, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (4373) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [346, 31, 42, 5, 19, 336, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (182491) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 336, 19, 332, 345, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (157667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [347, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (29749) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [312, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (217501) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [343, 342, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (1381) 4000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [35, 342, 331], ⟨areaIndex (0, 3, 9), true, ((mkRat (185547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [345, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (617037) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 347], ⟨areaIndex (1, 3, 5), true, ((mkRat (29749) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 350, 345], ⟨areaIndex (3, 4, 8), true, ((mkRat (353601) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 343, 327], ⟨areaIndex (3, 5, 7), true, ((mkRat (162971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 356, 340, 2, 12, 26, 357], ⟨areaIndex (4, 5, 8), true, ((mkRat (75371) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 356, 340, 2, 334, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (174791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [43, 23, 342, 351, 5, 344], ⟨areaIndex (3, 4, 6), true, ((mkRat (108853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 342, 351, 334, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (118569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [319, 35, 331, 342, 346, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (49683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [48, 39, 349, 334, 45, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (409101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 359, 325, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (347131) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 345, 19, 334, 353, 336, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (153087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 345, 19, 334, 16, 338, 363], ⟨areaIndex (6, 7, 9), true, ((mkRat (61757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [355, 360, 15, 10, 5, 354], ⟨areaIndex (0, 3, 5), true, ((mkRat (11921) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [355, 360, 15, 10, 11, 349], ⟨areaIndex (0, 5, 7), true, ((mkRat (16513) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [355, 360, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (14827) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [355, 360, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (677697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [355, 360, 15, 10, 16, 338, 367], ⟨areaIndex (5, 6, 7), true, ((mkRat (134081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [371, 348, 32, 361, 5, 368], ⟨areaIndex (0, 3, 6), true, ((mkRat (1227) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [371, 348, 32, 361, 336, 358], ⟨areaIndex (3, 6, 7), true, ((mkRat (98883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 372, 374, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (82459) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [365, 41, 39, 360, 375, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (4989) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [374, 373, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (172629) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 373, 376], ⟨areaIndex (0, 3, 9), true, ((mkRat (3711) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [360, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (360791) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [361, 32, 348], ⟨areaIndex (3, 4, 5), true, ((mkRat (341789) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 366, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (339087) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 374, 372], ⟨areaIndex (3, 5, 7), true, ((mkRat (81491) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 362, 367], ⟨areaIndex (4, 6, 7), true, ((mkRat (335083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [377, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (518829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 378, 10, 355], ⟨areaIndex (0, 3, 5), true, ((mkRat (190737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [344, 373, 23, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (54427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [381, 32, 386, 382, 371], ⟨areaIndex (3, 6, 7), true, ((mkRat (9889) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 379, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (51469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 352, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (149029) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [20, 385, 25, 3, 21, 5, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (114041) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [356, 16, 32, 384, 23, 369, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (111491) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [380, 16, 32, 11, 386, 369, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (69969) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [389, 31, 42, 5, 19, 381, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (36499) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 381, 19, 377, 388, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (157673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [391, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (297491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [390, 4, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (300041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [357, 5, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (435037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [387, 373, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (69053) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [388, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (617033) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 391], ⟨areaIndex (1, 3, 5), true, ((mkRat (297491) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 394, 388], ⟨areaIndex (3, 4, 8), true, ((mkRat (353611) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 387, 372], ⟨areaIndex (3, 5, 7), true, ((mkRat (325971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 400, 385, 2, 12, 26, 401], ⟨areaIndex (4, 5, 8), true, ((mkRat (60297) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 400, 385, 2, 379, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (87403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 373, 395, 379, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (118573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [46, 387, 16, 373, 19, 394, 42], ⟨areaIndex (6, 8, 9), true, ((mkRat (50301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [364, 35, 376, 373, 389, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (12421) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [48, 39, 393, 379, 45, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (818193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [49, 403, 370, 10, 48, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (694259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 388, 19, 379, 398, 381, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (38273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 388, 19, 379, 16, 383, 407], ⟨areaIndex (6, 7, 9), true, ((mkRat (123519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [399, 404, 15, 10, 5, 378], ⟨areaIndex (0, 3, 5), true, ((mkRat (95369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [399, 404, 15, 10, 11, 393], ⟨areaIndex (0, 5, 7), true, ((mkRat (66053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [399, 404, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (135539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [399, 404, 15, 10, 16, 383, 411], ⟨areaIndex (5, 6, 7), true, ((mkRat (67043) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [414, 392, 32, 386, 5, 412], ⟨areaIndex (0, 3, 6), true, ((mkRat (4793) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [414, 392, 32, 386, 381, 402], ⟨areaIndex (3, 6, 7), true, ((mkRat (98891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 415, 417, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (164921) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [409, 41, 39, 404, 418, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (62363) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [417, 416, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345267) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 416, 419], ⟨areaIndex (0, 3, 9), true, ((mkRat (185551) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [404, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (180403) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 410, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (84773) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 417, 415], ⟨areaIndex (3, 5, 7), true, ((mkRat (325977) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 405, 411], ⟨areaIndex (4, 6, 7), true, ((mkRat (83773) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [420, 1, 11, 0, 45], ⟨areaIndex (0, 1, 7), true, ((mkRat (51883) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 421, 10, 399], ⟨areaIndex (0, 3, 5), true, ((mkRat (190739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [423, 32, 386, 424, 414], ⟨areaIndex (3, 6, 7), true, ((mkRat (98893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 422, 39, 12, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (5147) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [36, 12, 38, 397, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (74517) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [400, 16, 32, 426, 23, 413, 46], ⟨areaIndex (1, 5, 6), true, ((mkRat (27873) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 42, 423, 19, 420, 429, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (39419) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [431, 2, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (74373) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [428, 416, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (345269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [429, 49, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (617031) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 23, 431], ⟨areaIndex (1, 3, 5), true, ((mkRat (74373) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 432, 429], ⟨areaIndex (3, 4, 8), true, ((mkRat (22101) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 436, 427, 2, 12, 26, 437], ⟨areaIndex (4, 5, 8), true, ((mkRat (150743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 436, 427, 2, 422, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (174811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [43, 23, 416, 433, 422, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (4743) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [408, 35, 419, 416, 430, 36, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (99369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [49, 429, 19, 422, 434, 423, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (76547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 429, 19, 422, 16, 425, 441], ⟨areaIndex (6, 7, 9), true, ((mkRat (386) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [435, 439, 15, 10, 12, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (59309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [435, 439, 15, 10, 45, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (338847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [435, 439, 15, 10, 16, 425, 443], ⟨areaIndex (5, 6, 7), true, ((mkRat (16761) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [439, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (360811) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 442, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (169547) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 428, 446], ⟨areaIndex (3, 5, 7), true, ((mkRat (325981) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [39, 439, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (360811) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 440, 443], ⟨areaIndex (4, 6, 7), true, ((mkRat (67019) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [429, 440, 406], ⟨areaIndex (4, 6, 8), true, ((mkRat (322117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [448, 32, 386, 449, 445], ⟨areaIndex (3, 6, 7), true, ((mkRat (49447) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 453, 446], ⟨areaIndex (3, 5, 7), true, ((mkRat (162991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 436, 427, 2, 447, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (174813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [49, 429, 19, 447, 16, 451, 441], ⟨areaIndex (6, 7, 9), true, ((mkRat (123521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [435, 455, 15, 10, 435], ⟨areaIndex (0, 4, 5), false, ((mkRat (174609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [435, 455, 15, 10, 16, 451, 456], ⟨areaIndex (5, 6, 7), true, ((mkRat (134089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 458, 453, 32, 5, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (65969) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 396 (0, 2, 4) true, [((mkRat (-300041) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 12 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 36 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 454 (3, 5, 7) false, [((mkRat (-162991) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 438 (4, 5, 8) true, [((mkRat (-150743) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 453 (3, 6, 7) false, [((mkRat (-49447) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 452 (4, 6, 8) true, [((mkRat (-322117) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 432 (3, 8, 9) true, [((mkRat (-39419) 250000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 32 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 457 (0, 4, 5) false, [((mkRat (174609) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 444 (0, 5, 8) false, [((mkRat (-59309) 500000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 459 (0, 4, 6) false, [((mkRat (-65969) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 447 (0, 4, 9) false, [((mkRat (-360811) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 450 (4, 5, 7) true, [((mkRat (-360811) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 436 (1, 3, 5) false, [((mkRat (-74373) 250000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 292 (3, 5, 9) false, [((mkRat (-303777) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 2, true, ((mkRat (51327) 500000))⟩,
    ⟨1, 1, true, ((mkRat (300041) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 3, false, ((mkRat (65859) 250000))⟩,
    ⟨4, 3, true, ((mkRat (95499) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (45287) 50000))⟩,
    ⟨6, 9, true, ((mkRat (246401) 500000))⟩,
    ⟨7, 0, false, ((mkRat (243451) 250000))⟩,
    ⟨8, 4, false, ((mkRat (290741) 500000))⟩,
    ⟨9, 5, false, ((mkRat (615993) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (436517) 500000))⟩,
    ⟨11, 7, false, ((mkRat (117943) 200000))⟩,
    ⟨12, 13, false, ((mkRat (863883) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (774557) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (225303) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (114539) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (511493) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (113417) 500000))⟩,
    ⟨18, 6, true, ((mkRat (351361) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (203153) 500000))⟩,
    ⟨20, 5, false, ((mkRat (306337) 500000))⟩,
    ⟨21, 5, false, ((mkRat (610679) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (477343) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (400771) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (354179) 500000))⟩,
    ⟨0, 2, true, ((mkRat (51339) 500000))⟩,
    ⟨3, 10, true, ((mkRat (761647) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (98571) 200000))⟩,
    ⟨12, 13, false, ((mkRat (856479) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (774429) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (22551) 100000))⟩,
    ⟨15, 4, true, ((mkRat (57331) 500000))⟩,
    ⟨16, 4, false, ((mkRat (510093) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (45387) 200000))⟩,
    ⟨18, 6, true, ((mkRat (17569) 50000))⟩,
    ⟨19, 12, true, ((mkRat (101599) 250000))⟩,
    ⟨21, 5, false, ((mkRat (610607) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (29841) 62500))⟩,
    ⟨25, 8, true, ((mkRat (17621) 20000))⟩,
    ⟨24, 11, true, ((mkRat (177093) 250000))⟩,
    ⟨3, 3, false, ((mkRat (131713) 500000))⟩,
    ⟨5, 1, false, ((mkRat (22643) 25000))⟩,
    ⟨7, 0, false, ((mkRat (243447) 250000))⟩,
    ⟨12, 13, false, ((mkRat (856467) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (387207) 500000))⟩,
    ⟨14, 7, true, ((mkRat (112771) 500000))⟩,
    ⟨15, 4, true, ((mkRat (7167) 62500))⟩,
    ⟨16, 4, false, ((mkRat (127517) 250000))⟩,
    ⟨19, 12, true, ((mkRat (406407) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (610587) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (243447) 250000)), ((mkRat (300041) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (7167) 62500), (mkRat (127517) 250000)), ((mkRat (45387) 200000), (mkRat (610587) 1000000)), ((mkRat (17569) 50000), (mkRat (436517) 500000)), ((mkRat (112771) 500000), (mkRat (117943) 200000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (406407) 1000000), (mkRat (387207) 500000)), ((mkRat (29841) 62500), (mkRat (856467) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmppppmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-5628634393) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-83546663403) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-19603373641) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-90395662029) 500000000000)),
    .box (1, 2, 9) true ((mkRat (13445889831) 250000000000)),
    .box (1, 5, 7) true ((mkRat (2910660421) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-13035865439) 200000000000)),
    .box (1, 6, 7) true ((mkRat (2093153117) 25000000000)),
    .box (1, 6, 8) true ((mkRat (-60810856087) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (10659604887) 200000000000)),
    .box (3, 4, 5) true ((mkRat (3955487261) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-25173325021) 250000000000)),
    .box (3, 6, 8) false ((mkRat (39184185657) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-47828588029) 500000000000)),
    .box (4, 6, 7) true ((mkRat (3601159777) 50000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (67023001593) 250000000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (5387165547) 7812500000)),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (6114487) 10000000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (141023229) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (447213249277) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (355451855087) 1000000000000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (12607556863) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (243447) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (214380158541) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495097176839) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7910855481) 10000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (407368971027) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (190586568071) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203238545593) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (351449908049) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (22015346609) 31250000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (5387165547) 7812500000)))], #[⟨.relation (.fan (0, 1, 8) 9), [47, 31, 22], ⟨areaIndex (0, 1, 9), false, ((mkRat (671521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [52, 43, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (125391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 7, 8, 9⟩), [3, 22, 5, 21, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (96901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 12, 13, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (174061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [14, 18, 13, 58, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (117319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 18, 13, 22, 57], ⟨areaIndex (0, 5, 8), true, ((mkRat (5837) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [27, 1, 30, 0, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (1703) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [62, 9, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (95829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [63, 59, 35, 8, 53], ⟨areaIndex (0, 3, 6), true, ((mkRat (142071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (14647) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 16, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (47479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 11, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (69269) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [25, 19, 35, 3, 26, 60, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (118473) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [32, 19, 35, 14, 63, 60, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (128597) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [65, 22, 34, 4, 30, 11, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (13681) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [13, 70, 18, 65, 16, 25, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (10699) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [67, 34, 45, 8, 22, 33, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (21649) 125000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [66, 10, 22, 33, 16, 39, 52], ⟨areaIndex (3, 7, 9), true, ((mkRat (48211) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 33, 22, 10, 66, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (1779) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [68, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (304473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 8, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (360471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [37, 64, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (328071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [71, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (29299) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 68], ⟨areaIndex (1, 3, 5), true, ((mkRat (304473) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 73, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (141211) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 74, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (165139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 79, 59, 2, 15, 29, 81], ⟨areaIndex (4, 5, 8), true, ((mkRat (151787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 79, 59, 2, 78, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (15553) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 64, 75, 8, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (106789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 64, 75, 78, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (112099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [49, 37, 19, 64, 18, 36, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (57433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 20, 64, 67, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (49099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 8, true⟩, [51, 42, 72, 78, 15, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (96323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 82, 61, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (17411) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [52, 88, 22, 78, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (38977) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 88, 22, 78, 77, 80, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (142521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 88, 22, 78, 19, 40, 87], ⟨areaIndex (6, 7, 9), true, ((mkRat (116151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [90, 83, 18, 13, 8, 76], ⟨areaIndex (0, 3, 5), true, ((mkRat (93569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [90, 83, 18, 13, 14, 72], ⟨areaIndex (0, 5, 7), true, ((mkRat (129321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [90, 83, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (58681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [90, 83, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (340499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [90, 83, 18, 13, 19, 40, 92], ⟨areaIndex (5, 6, 7), true, ((mkRat (124189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [96, 69, 35, 84, 8, 93], ⟨areaIndex (0, 3, 6), true, ((mkRat (37873) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 97, 37, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (39799) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [89, 44, 42, 83, 99, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (61549) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [37, 98, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (84373) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 98, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (36759) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [83, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (34153) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [84, 35, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (164193) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 91, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (328521) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 74, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (331643) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 37, 97], ⟨areaIndex (3, 5, 7), true, ((mkRat (310189) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 38, 86], ⟨areaIndex (3, 5, 9), true, ((mkRat (150433) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 85, 92], ⟨areaIndex (4, 6, 7), true, ((mkRat (257) 800))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 102, 13, 90], ⟨areaIndex (0, 3, 5), true, ((mkRat (188199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 67, 101, 15, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (18791) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [65, 98, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (108207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [112, 110, 35, 8, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (3041) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [105, 35, 112, 107, 96], ⟨areaIndex (3, 6, 7), true, ((mkRat (94151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 90], ⟨areaIndex (1, 3, 4), true, ((mkRat (147251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 103, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (5053) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 111, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (141227) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [79, 19, 35, 3, 26, 94, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (61439) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [104, 19, 35, 14, 112, 94, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (3447) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [117, 34, 45, 8, 22, 105, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (45021) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 105, 22, 101, 116, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (155143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [118, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (154439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [106, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (82623) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [114, 113, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (339201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [38, 113, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (92037) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [116, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (123779) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 118], ⟨areaIndex (1, 3, 5), true, ((mkRat (154439) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 121, 116], ⟨areaIndex (3, 4, 8), true, ((mkRat (349203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 114, 97], ⟨areaIndex (3, 5, 7), true, ((mkRat (15567) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 127, 110, 2, 15, 29, 128], ⟨areaIndex (4, 5, 8), true, ((mkRat (3081) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 127, 110, 2, 103, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (171831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 113, 122, 8, 115], ⟨areaIndex (3, 4, 6), true, ((mkRat (27103) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 113, 122, 103, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (23347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [49, 114, 19, 113, 18, 108, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (29359) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 100, 113, 117, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (12313) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 130, 95, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (695711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 116, 22, 103, 124, 105, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (37637) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 116, 22, 103, 19, 109, 135], ⟨areaIndex (6, 7, 9), true, ((mkRat (121423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [126, 131, 18, 13, 8, 125], ⟨areaIndex (0, 3, 5), true, ((mkRat (47431) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [126, 131, 18, 13, 14, 120], ⟨areaIndex (0, 5, 7), true, ((mkRat (65673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [126, 131, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (5913) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [126, 131, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (678631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [126, 131, 18, 13, 19, 109, 138], ⟨areaIndex (5, 6, 7), true, ((mkRat (131569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [142, 119, 35, 132, 8, 139], ⟨areaIndex (0, 3, 6), true, ((mkRat (152881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [142, 119, 35, 132, 105, 129], ⟨areaIndex (3, 6, 7), true, ((mkRat (94757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 143, 145, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (32697) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [136, 44, 42, 131, 146, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (31069) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [145, 144, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (170319) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 144, 147], ⟨areaIndex (0, 3, 9), true, ((mkRat (370157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [131, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (357831) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [132, 35, 119], ⟨areaIndex (3, 4, 5), true, ((mkRat (84823) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 137, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (84137) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 145, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (159663) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 38, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (75859) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 133, 138], ⟨areaIndex (4, 6, 7), true, ((mkRat (165579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 149, 13, 126], ⟨areaIndex (0, 3, 5), true, ((mkRat (95013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [115, 144, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (54269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [157, 156, 35, 8, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (38241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [152, 35, 157, 153, 142], ⟨areaIndex (3, 6, 7), true, ((mkRat (12149) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 126], ⟨areaIndex (1, 3, 4), true, ((mkRat (74189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 150, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (102651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 123, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (2923) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [127, 19, 35, 3, 26, 140, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (61817) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [151, 19, 35, 14, 157, 140, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (69747) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [162, 34, 45, 8, 22, 152, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (90897) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 152, 22, 148, 161, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (39207) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [163, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (154817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [128, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (17227) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [159, 158, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (85789) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [38, 158, 147], ⟨areaIndex (0, 3, 9), true, ((mkRat (1157) 3125))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [161, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (77163) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 163], ⟨areaIndex (1, 3, 5), true, ((mkRat (154817) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 166, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (352479) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 159, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (321761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 172, 156, 2, 15, 29, 173], ⟨areaIndex (4, 5, 8), true, ((mkRat (3861) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 172, 156, 2, 150, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (177207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 158, 167, 8, 160], ⟨areaIndex (3, 4, 6), true, ((mkRat (13591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 158, 167, 150, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (29573) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [49, 159, 19, 158, 18, 154, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (58869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 147, 158, 162, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (49533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 175, 141, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (694659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 161, 22, 150, 169, 152, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (2382) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 161, 22, 150, 19, 155, 180], ⟨areaIndex (6, 7, 9), true, ((mkRat (61457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [171, 176, 18, 13, 8, 170], ⟨areaIndex (0, 3, 5), true, ((mkRat (2977) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [171, 176, 18, 13, 14, 165], ⟨areaIndex (0, 5, 7), true, ((mkRat (65971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [171, 176, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (23713) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [171, 176, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (169457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [171, 176, 18, 13, 19, 155, 183], ⟨areaIndex (5, 6, 7), true, ((mkRat (66693) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [187, 164, 35, 177, 8, 184], ⟨areaIndex (0, 3, 6), true, ((mkRat (153279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [187, 164, 35, 177, 152, 174], ⟨areaIndex (3, 6, 7), true, ((mkRat (97787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 188, 190, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (164541) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [181, 44, 42, 176, 191, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (62303) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [190, 189, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172033) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 189, 192], ⟨areaIndex (0, 3, 9), true, ((mkRat (74177) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [176, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (363207) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [177, 35, 164], ⟨areaIndex (3, 4, 5), true, ((mkRat (170611) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 182, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (21153) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 190, 188], ⟨areaIndex (3, 5, 7), true, ((mkRat (324173) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 38, 179], ⟨areaIndex (3, 5, 9), true, ((mkRat (151869) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 178, 183], ⟨areaIndex (4, 6, 7), true, ((mkRat (167103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 194, 13, 171], ⟨areaIndex (0, 3, 5), true, ((mkRat (61) 320))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [160, 189, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (13597) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [202, 201, 35, 8, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (38327) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [197, 35, 202, 198, 187], ⟨areaIndex (3, 6, 7), true, ((mkRat (49229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 171], ⟨areaIndex (1, 3, 4), true, ((mkRat (3719) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 195, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (12897) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 168, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (37117) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [172, 19, 35, 3, 26, 185, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (123793) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [196, 19, 35, 14, 202, 185, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (69921) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [207, 34, 45, 8, 22, 197, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (182351) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 197, 22, 193, 206, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (157573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [208, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (309793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [173, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (433951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [204, 203, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [38, 203, 192], ⟨areaIndex (0, 3, 9), true, ((mkRat (185457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [206, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (616779) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 208], ⟨areaIndex (1, 3, 5), true, ((mkRat (309793) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 211, 206], ⟨areaIndex (3, 4, 8), true, ((mkRat (353749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 204, 188], ⟨areaIndex (3, 5, 7), true, ((mkRat (81211) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 217, 201, 2, 15, 29, 218], ⟨areaIndex (4, 5, 8), true, ((mkRat (309099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 217, 201, 2, 195, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (178961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 203, 212, 8, 205], ⟨areaIndex (3, 4, 6), true, ((mkRat (2721) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 203, 212, 195, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (23761) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [49, 204, 19, 203, 18, 199, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (58887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 192, 203, 207, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (99331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 220, 186, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (694301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 206, 22, 195, 214, 197, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (153031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 206, 22, 195, 19, 200, 225], ⟨areaIndex (6, 7, 9), true, ((mkRat (123421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [216, 221, 18, 13, 8, 215], ⟨areaIndex (0, 3, 5), true, ((mkRat (23849) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [216, 221, 18, 13, 14, 210], ⟨areaIndex (0, 5, 7), true, ((mkRat (132139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [216, 221, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (59333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [216, 221, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (338781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [216, 221, 18, 13, 19, 200, 228], ⟨areaIndex (5, 6, 7), true, ((mkRat (33489) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [232, 209, 35, 222, 8, 229], ⟨areaIndex (0, 3, 6), true, ((mkRat (153413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [232, 209, 35, 222, 197, 219], ⟨areaIndex (3, 6, 7), true, ((mkRat (19727) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 233, 235, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (20609) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [226, 44, 42, 221, 236, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (124711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [235, 234, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (43131) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 234, 237], ⟨areaIndex (0, 3, 9), true, ((mkRat (92781) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [221, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (364961) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [222, 35, 209], ⟨areaIndex (3, 4, 5), true, ((mkRat (170841) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 227, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (339031) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 235, 233], ⟨areaIndex (3, 5, 7), true, ((mkRat (325591) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 38, 224], ⟨areaIndex (3, 5, 9), true, ((mkRat (151887) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 223, 228], ⟨areaIndex (4, 6, 7), true, ((mkRat (167613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 239, 13, 216], ⟨areaIndex (0, 3, 5), true, ((mkRat (190823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [205, 234, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (13607) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [247, 246, 35, 8, 232], ⟨areaIndex (0, 3, 6), true, ((mkRat (153423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [242, 35, 247, 243, 232], ⟨areaIndex (3, 6, 7), true, ((mkRat (98843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (148887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 240, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (103347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 213, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (148901) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [217, 19, 35, 3, 26, 230, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (24767) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [241, 19, 35, 14, 247, 230, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (139937) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [252, 34, 45, 8, 22, 242, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (36497) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 242, 22, 238, 251, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (78899) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [253, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (61967) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [218, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (435221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [249, 248, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [38, 248, 237], ⟨areaIndex (0, 3, 9), true, ((mkRat (185567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [251, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (19269) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 253], ⟨areaIndex (1, 3, 5), true, ((mkRat (61967) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 256, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (70829) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 249, 233], ⟨areaIndex (3, 5, 7), true, ((mkRat (325799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 262, 246, 2, 15, 29, 263], ⟨areaIndex (4, 5, 8), true, ((mkRat (309163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 262, 246, 2, 240, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (179531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 248, 257, 8, 250], ⟨areaIndex (3, 4, 6), true, ((mkRat (54439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 248, 257, 240, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (118973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [49, 249, 19, 248, 18, 244, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (58889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 237, 248, 252, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (4969) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 265, 231, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (694183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 251, 22, 240, 259, 242, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (76607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 251, 22, 240, 19, 245, 270], ⟨areaIndex (6, 7, 9), true, ((mkRat (61787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [261, 266, 18, 13, 8, 260], ⟨areaIndex (0, 3, 5), true, ((mkRat (95439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [261, 266, 18, 13, 14, 255], ⟨areaIndex (0, 5, 7), true, ((mkRat (26439) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [261, 266, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (118699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [261, 266, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (169369) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [261, 266, 18, 13, 19, 245, 273], ⟨areaIndex (5, 6, 7), true, ((mkRat (26829) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [277, 254, 35, 267, 8, 274], ⟨areaIndex (0, 3, 6), true, ((mkRat (153457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [277, 254, 35, 267, 242, 264], ⟨areaIndex (3, 6, 7), true, ((mkRat (98899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 278, 280, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (82491) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [271, 44, 42, 266, 281, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (62373) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [280, 279, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (86339) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 279, 282], ⟨areaIndex (0, 3, 9), true, ((mkRat (371203) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [266, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (365531) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [267, 35, 254], ⟨areaIndex (3, 4, 5), true, ((mkRat (68363) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 272, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (169607) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 280, 278], ⟨areaIndex (3, 5, 7), true, ((mkRat (81511) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 38, 269], ⟨areaIndex (3, 5, 9), true, ((mkRat (151889) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 268, 273], ⟨areaIndex (4, 6, 7), true, ((mkRat (335547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 284, 13, 261], ⟨areaIndex (0, 3, 5), true, ((mkRat (23861) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [250, 279, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (108883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [292, 291, 35, 8, 277], ⟨areaIndex (0, 3, 6), true, ((mkRat (7673) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [287, 35, 292, 288, 277], ⟨areaIndex (3, 6, 7), true, ((mkRat (49483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 261], ⟨areaIndex (1, 3, 4), true, ((mkRat (2327) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 285, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (103403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 258, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (37267) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [262, 19, 35, 3, 26, 275, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (61923) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [286, 19, 35, 14, 292, 275, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (27993) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [297, 34, 45, 8, 22, 287, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (182531) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 287, 22, 283, 296, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (157869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [298, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (154923) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [263, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (435617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [294, 293, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172713) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [38, 293, 282], ⟨areaIndex (0, 3, 9), true, ((mkRat (185603) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [296, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (77069) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 298], ⟨areaIndex (1, 3, 5), true, ((mkRat (154923) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 301, 296], ⟨areaIndex (3, 4, 8), true, ((mkRat (11071) 31250))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 294, 278], ⟨areaIndex (3, 5, 7), true, ((mkRat (326111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 307, 291, 2, 15, 29, 308], ⟨areaIndex (4, 5, 8), true, ((mkRat (154591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 307, 291, 2, 285, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (35943) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 293, 302, 8, 295], ⟨areaIndex (3, 4, 6), true, ((mkRat (10889) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 293, 302, 285, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (119027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [49, 294, 19, 293, 18, 289, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (117779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 282, 293, 297, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (497) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 310, 276, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (10846) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 296, 22, 285, 304, 287, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (153273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 296, 22, 285, 19, 290, 315], ⟨areaIndex (6, 7, 9), true, ((mkRat (15453) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [306, 311, 18, 13, 8, 305], ⟨areaIndex (0, 3, 5), true, ((mkRat (95453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [306, 311, 18, 13, 14, 300], ⟨areaIndex (0, 5, 7), true, ((mkRat (66107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [306, 311, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (11871) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [306, 311, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (677447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [306, 311, 18, 13, 19, 290, 318], ⟨areaIndex (5, 6, 7), true, ((mkRat (33551) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [322, 299, 35, 312, 8, 319], ⟨areaIndex (0, 3, 6), true, ((mkRat (2398) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [322, 299, 35, 312, 287, 309], ⟨areaIndex (3, 6, 7), true, ((mkRat (19797) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 323, 325, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (20627) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [316, 44, 42, 311, 326, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (124757) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [325, 324, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345457) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 324, 327], ⟨areaIndex (0, 3, 9), true, ((mkRat (371229) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [311, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (73143) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [312, 35, 299], ⟨areaIndex (3, 4, 5), true, ((mkRat (68371) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 317, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (339273) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 325, 323], ⟨areaIndex (3, 5, 7), true, ((mkRat (326189) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [35, 38, 314], ⟨areaIndex (3, 5, 9), true, ((mkRat (303779) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 313, 318], ⟨areaIndex (4, 6, 7), true, ((mkRat (335651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 329, 13, 306], ⟨areaIndex (0, 3, 5), true, ((mkRat (19091) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [295, 324, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (27223) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [337, 336, 35, 8, 322], ⟨areaIndex (0, 3, 6), true, ((mkRat (153473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [332, 35, 337, 333, 322], ⟨areaIndex (3, 6, 7), true, ((mkRat (49503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 306], ⟨areaIndex (1, 3, 4), true, ((mkRat (74471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 330, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (103421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 303, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (466) 3125))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [307, 19, 35, 3, 26, 320, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (2477) 20000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [331, 19, 35, 14, 337, 320, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (69987) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [342, 34, 45, 8, 22, 332, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (91273) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 332, 22, 328, 341, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (157893) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [343, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (6197) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [308, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (13617) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [339, 338, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [38, 338, 327], ⟨areaIndex (0, 3, 9), true, ((mkRat (37123) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [341, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (308267) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 343], ⟨areaIndex (1, 3, 5), true, ((mkRat (6197) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 346, 341], ⟨areaIndex (3, 4, 8), true, ((mkRat (177157) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 339, 323], ⟨areaIndex (3, 5, 7), true, ((mkRat (32621) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 352, 336, 2, 15, 29, 353], ⟨areaIndex (4, 5, 8), true, ((mkRat (77297) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 352, 336, 2, 330, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (7191) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 338, 347, 8, 340], ⟨areaIndex (3, 4, 6), true, ((mkRat (54447) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 338, 347, 330, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (23809) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 327, 338, 342, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (19881) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 355, 321, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (694131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 341, 22, 330, 349, 332, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (38323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 341, 22, 330, 19, 335, 359], ⟨areaIndex (6, 7, 9), true, ((mkRat (3091) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [351, 356, 18, 13, 8, 350], ⟨areaIndex (0, 3, 5), true, ((mkRat (38183) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [351, 356, 18, 13, 14, 345], ⟨areaIndex (0, 5, 7), true, ((mkRat (132221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [351, 356, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (118713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [351, 356, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (338719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [351, 356, 18, 13, 19, 335, 362], ⟨areaIndex (5, 6, 7), true, ((mkRat (8389) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [366, 344, 35, 357, 8, 363], ⟨areaIndex (0, 3, 6), true, ((mkRat (153477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [366, 344, 35, 357, 332, 354], ⟨areaIndex (3, 6, 7), true, ((mkRat (24753) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 367, 369, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (41257) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [360, 44, 42, 356, 370, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (3119) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [369, 368, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 368, 371], ⟨areaIndex (0, 3, 9), true, ((mkRat (371237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [356, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (14631) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [357, 35, 344], ⟨areaIndex (3, 4, 5), true, ((mkRat (85467) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 361, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (84823) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 369, 367], ⟨areaIndex (3, 5, 7), true, ((mkRat (81559) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 358, 362], ⟨areaIndex (4, 6, 7), true, ((mkRat (67137) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 373, 13, 351], ⟨areaIndex (0, 3, 5), true, ((mkRat (47729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [340, 368, 26, 8, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (21779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [376, 35, 380, 377, 366], ⟨areaIndex (3, 6, 7), true, ((mkRat (99019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 374, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (103427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 348, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (149137) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [352, 19, 35, 3, 26, 364, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (123851) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [375, 19, 35, 14, 380, 364, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (139977) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [383, 34, 45, 8, 22, 376, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (182551) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 376, 22, 372, 382, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (1579) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [384, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (309851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [353, 8, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (217893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [381, 368, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (43187) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [382, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (38533) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 384], ⟨areaIndex (1, 3, 5), true, ((mkRat (309851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 387, 382], ⟨areaIndex (3, 4, 8), true, ((mkRat (354327) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 381, 367], ⟨areaIndex (3, 5, 7), true, ((mkRat (326243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 392, 379, 2, 15, 29, 393], ⟨areaIndex (4, 5, 8), true, ((mkRat (30919) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 392, 379, 2, 374, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (89897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 368, 388, 374, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (2381) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [49, 381, 19, 368, 22, 387, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (100629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 371, 368, 383, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (99407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [52, 395, 365, 13, 51, 41], ⟨areaIndex (4, 5, 7), false, ((mkRat (43383) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 382, 22, 374, 390, 376, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (76649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 382, 22, 374, 19, 378, 399], ⟨areaIndex (6, 7, 9), true, ((mkRat (24729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [391, 396, 18, 13, 8, 373], ⟨areaIndex (0, 3, 5), true, ((mkRat (95459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [391, 396, 18, 13, 14, 386], ⟨areaIndex (0, 5, 7), true, ((mkRat (132223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [391, 396, 18, 13, 48, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (135487) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [391, 396, 18, 13, 19, 378, 402], ⟨areaIndex (5, 6, 7), true, ((mkRat (13423) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [405, 385, 35, 380, 8, 403], ⟨areaIndex (0, 3, 6), true, ((mkRat (76739) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [405, 385, 35, 380, 376, 394], ⟨areaIndex (3, 6, 7), true, ((mkRat (99021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 406, 408, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (165031) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [400, 44, 42, 396, 409, 17, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (124761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [408, 407, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345499) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 407, 410], ⟨areaIndex (0, 3, 9), true, ((mkRat (371239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [396, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (182897) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 401, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (169649) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [35, 408, 406], ⟨areaIndex (3, 5, 7), true, ((mkRat (326251) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 397, 402], ⟨areaIndex (4, 6, 7), true, ((mkRat (67139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [414, 35, 380, 415, 405], ⟨areaIndex (3, 6, 7), true, ((mkRat (99023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [34, 1, 30, 8, 391], ⟨areaIndex (1, 3, 4), true, ((mkRat (37237) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 413, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (25857) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 15, 41, 389, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (149143) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [392, 19, 35, 3, 26, 404, 49], ⟨areaIndex (1, 5, 6), true, ((mkRat (30963) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 414, 22, 411, 419, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (78951) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [421, 2, 17], ⟨areaIndex (0, 1, 6), true, ((mkRat (77463) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [417, 407, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (345501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [419, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (616527) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [35, 26, 421], ⟨areaIndex (1, 3, 5), true, ((mkRat (77463) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 422, 419], ⟨areaIndex (3, 4, 8), true, ((mkRat (35433) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [35, 417, 406], ⟨areaIndex (3, 5, 7), true, ((mkRat (326253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [46, 426, 403, 2, 15, 29, 427], ⟨areaIndex (4, 5, 8), true, ((mkRat (309191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 426, 403, 2, 413, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (899) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [46, 26, 407, 423, 8, 418], ⟨areaIndex (3, 4, 6), true, ((mkRat (3403) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [46, 26, 407, 423, 413, 30, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (29763) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [50, 38, 410, 407, 420, 39, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (6213) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [52, 419, 22, 413, 424, 414, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (1533) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [52, 419, 22, 413, 19, 416, 433], ⟨areaIndex (6, 7, 9), true, ((mkRat (123647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [425, 430, 18, 13, 8, 412], ⟨areaIndex (0, 3, 5), true, ((mkRat (190919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [425, 430, 18, 13, 19, 416, 435], ⟨areaIndex (5, 6, 7), true, ((mkRat (16779) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [405, 385, 35, 431, 414, 428], ⟨areaIndex (3, 6, 7), true, ((mkRat (6189) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [55, 437, 438, 35, 8, 13, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (66013) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [438, 407, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (172751) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [430, 13, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (1829) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 434, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (3393) 10000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [42, 430, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (1829) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [41, 441, 42, 15, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (103429) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [23, 436, 28, 6, 24, 8, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (114077) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 45, 442, 22, 440, 444, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (157903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [445, 7, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (300077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [444, 52, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (308263) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [444, 432, 398], ⟨areaIndex (4, 6, 8), true, ((mkRat (32311) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [46, 426, 436, 2, 441, 30, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (89901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [448, 450, 18, 13, 448], ⟨areaIndex (0, 4, 5), false, ((mkRat (85931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [448, 450, 18, 13, 15, 22], ⟨areaIndex (0, 5, 8), true, ((mkRat (23743) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 447 (0, 2, 4) true, [((mkRat (-300077) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 429 (4, 5, 8) true, [((mkRat (-309191) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 438 (3, 6, 7) false, [((mkRat (-6189) 62500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 449 (4, 6, 8) true, [((mkRat (-32311) 100000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 446 (3, 8, 9) true, [((mkRat (-157903) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 451 (0, 4, 5) false, [((mkRat (85931) 250000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 452 (0, 5, 8) false, [((mkRat (-23743) 200000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 439 (0, 4, 6) false, [((mkRat (-66013) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 441 (0, 4, 9) false, [((mkRat (-1829) 5000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 443 (4, 5, 7) true, [((mkRat (-1829) 5000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 426 (1, 3, 5) false, [((mkRat (-77463) 250000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 334 (3, 5, 9) false, [((mkRat (-303779) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 42 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩],
    [⟨0, 1, true, ((mkRat (300077) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (12314) 15625))⟩,
    ⟨2, 5, false, ((mkRat (606179) 1000000))⟩,
    ⟨3, 6, false, ((mkRat (872863) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (11769) 20000))⟩,
    ⟨5, 12, false, ((mkRat (774161) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (225567) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (31463) 62500))⟩,
    ⟨8, 5, true, ((mkRat (45411) 200000))⟩,
    ⟨9, 6, true, ((mkRat (175803) 500000))⟩,
    ⟨10, 12, true, ((mkRat (102849) 250000))⟩,
    ⟨11, 5, false, ((mkRat (605797) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (598227) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (477531) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (855813) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (774151) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (14099) 62500))⟩,
    ⟨15, 4, true, ((mkRat (114683) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (501313) 1000000))⟩],
    [((mkRat (12314) 15625), (mkRat (243447) 250000)), ((mkRat (300077) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (114683) 1000000), (mkRat (501313) 1000000)), ((mkRat (45411) 200000), (mkRat (598227) 1000000)), ((mkRat (175803) 500000), (mkRat (872863) 1000000)), ((mkRat (14099) 62500), (mkRat (11769) 20000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (102849) 250000), (mkRat (774151) 1000000)), ((mkRat (477531) 1000000), (mkRat (855813) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmppppmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-26143287677) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-167273729579) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-1965929703) 10000000000)),
    .box (0, 4, 9) false ((mkRat (-92976302331) 500000000000)),
    .box (1, 2, 9) true ((mkRat (6107175249) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-19275931017) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-104646476631) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (81806836683) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-30909862839) 500000000000)),
    .box (2, 5, 7) false ((mkRat (9097354257) 200000000000)),
    .box (3, 4, 5) true ((mkRat (148349967) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-106332389919) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (19389547719) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-109806640893) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (17021269877) 200000000000)),
    .box (4, 6, 7) true ((mkRat (7094275173) 100000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (25950584067) 125000000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (86193577803) 125000000000)),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)], ⟨[(.floor (0, 1, 3) false, ((mkRat (12314) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (108492497) 156250000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (633241293) 1953125000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (447213249277) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (355451855087) 1000000000000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (243447) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (214380158541) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495097176839) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7910855481) 10000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (101696460189) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (190586568071) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203238545593) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (97359) 125000))),
    (.cap (3, 4, 5) true .box, ((mkRat (175700389169) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (22015346609) 31250000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (86193577803) 125000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [43, 28, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (671521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [48, 39, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (125391) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 7, 8, 9⟩), [3, 21, 5, 20, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (55233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 11, 12, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (174061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [13, 17, 12, 55, 54], ⟨areaIndex (0, 5, 7), true, ((mkRat (119331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 17, 12, 21, 54], ⟨areaIndex (0, 5, 8), true, ((mkRat (5837) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [25, 1, 27, 0, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (15253) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [59, 8, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (48537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [60, 56, 32, 7, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (142399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (14647) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 15, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (47479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 10, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (69269) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [23, 18, 32, 3, 24, 57, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (25691) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [29, 18, 32, 13, 60, 57, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (32257) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [62, 21, 31, 4, 27, 10, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (13681) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [12, 67, 17, 62, 15, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (10699) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [64, 31, 41, 7, 21, 30, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (21649) 125000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [63, 9, 21, 30, 15, 35, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (48211) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 30, 21, 9, 63, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (1779) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [65, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (62891) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [31, 7, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (360471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 61, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (328399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [68, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (29299) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 65], ⟨areaIndex (1, 3, 5), true, ((mkRat (62891) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 70, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (141211) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 71, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (165139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 76, 56, 2, 14, 26, 78], ⟨areaIndex (4, 5, 8), true, ((mkRat (61947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 76, 56, 2, 75, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (7879) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 61, 72, 7, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (106839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 61, 72, 75, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (112099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 19, 61, 64, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (19641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 8, true⟩, [47, 38, 69, 75, 14, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (96323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 79, 58, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (17411) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [48, 84, 21, 75, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (38977) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 84, 21, 75, 74, 77, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (891) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 84, 21, 75, 18, 36, 83], ⟨areaIndex (6, 7, 9), true, ((mkRat (116153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [86, 80, 17, 12, 7, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (93569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [86, 80, 17, 12, 13, 69], ⟨areaIndex (0, 5, 7), true, ((mkRat (129321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [86, 80, 17, 12, 14, 21], ⟨areaIndex (0, 5, 8), true, ((mkRat (58681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [86, 80, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (340499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [86, 80, 17, 12, 18, 36, 88], ⟨areaIndex (5, 6, 7), true, ((mkRat (12419) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [92, 66, 32, 81, 7, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (75753) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 93, 33, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (79599) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [85, 40, 38, 80, 95, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (61549) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [33, 94, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (168753) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 94, 96], ⟨areaIndex (0, 3, 9), true, ((mkRat (91901) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [80, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (17179) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [81, 32, 66], ⟨areaIndex (3, 4, 5), true, ((mkRat (328867) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 87, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (4107) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 71, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (331643) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 33, 93], ⟨areaIndex (3, 5, 7), true, ((mkRat (31019) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 82, 88], ⟨areaIndex (4, 6, 7), true, ((mkRat (80313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 98, 12, 86], ⟨areaIndex (0, 3, 5), true, ((mkRat (94101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 64, 97, 14, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (37583) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [62, 94, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (108209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [107, 105, 32, 7, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (152051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [101, 32, 107, 103, 92], ⟨areaIndex (3, 6, 7), true, ((mkRat (47079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 86], ⟨areaIndex (1, 3, 4), true, ((mkRat (147251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 99, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (101261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 106, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (35307) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [76, 18, 32, 3, 24, 90, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (66899) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [100, 18, 32, 13, 107, 90, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (137937) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [112, 31, 41, 7, 21, 101, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (18009) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 101, 21, 97, 111, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (155219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [113, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (159899) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [102, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (82623) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [109, 108, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (339209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 108, 96], ⟨areaIndex (0, 3, 9), true, ((mkRat (368149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [111, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (309347) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 113], ⟨areaIndex (1, 3, 5), true, ((mkRat (159899) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 116, 111], ⟨areaIndex (3, 4, 8), true, ((mkRat (8737) 25000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 109, 93], ⟨areaIndex (3, 5, 7), true, ((mkRat (77837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 122, 105, 2, 14, 26, 123], ⟨areaIndex (4, 5, 8), true, ((mkRat (157433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 122, 105, 2, 99, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (43823) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 108, 117, 7, 110], ⟨areaIndex (3, 4, 6), true, ((mkRat (108413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 108, 117, 99, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (116931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 96, 108, 112, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (6157) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 125, 91, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (695711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 111, 21, 99, 119, 101, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (30123) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 111, 21, 99, 18, 104, 129], ⟨areaIndex (6, 7, 9), true, ((mkRat (121441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [121, 126, 17, 12, 7, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (94893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [121, 126, 17, 12, 13, 115], ⟨areaIndex (0, 5, 7), true, ((mkRat (13139) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [121, 126, 17, 12, 14, 21], ⟨areaIndex (0, 5, 8), true, ((mkRat (118299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [121, 126, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (67853) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [121, 126, 17, 12, 18, 104, 132], ⟨areaIndex (5, 6, 7), true, ((mkRat (26317) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [136, 114, 32, 127, 7, 133], ⟨areaIndex (0, 3, 6), true, ((mkRat (76457) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [136, 114, 32, 127, 101, 124], ⟨areaIndex (3, 6, 7), true, ((mkRat (47389) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 137, 139, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (326991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [130, 40, 38, 126, 140, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (124279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [139, 138, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (85173) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 138, 141], ⟨areaIndex (0, 3, 9), true, ((mkRat (370193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [126, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (90323) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [127, 32, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (6787) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 131, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (67323) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 139, 137], ⟨areaIndex (3, 5, 7), true, ((mkRat (319363) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 128, 132], ⟨areaIndex (4, 6, 7), true, ((mkRat (82843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 143, 12, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (190093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [110, 138, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (108543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [150, 149, 32, 7, 136], ⟨areaIndex (0, 3, 6), true, ((mkRat (152999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [146, 32, 150, 147, 136], ⟨areaIndex (3, 6, 7), true, ((mkRat (12153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 121], ⟨areaIndex (1, 3, 4), true, ((mkRat (74213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 144, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (102989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 118, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (2923) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [122, 18, 32, 3, 24, 134, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (134669) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [145, 18, 32, 13, 150, 134, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (34877) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [155, 31, 41, 7, 21, 146, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (181803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 146, 21, 142, 154, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (78481) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [156, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (320669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [123, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (53869) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [152, 151, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (343223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 151, 141], ⟨areaIndex (0, 3, 9), true, ((mkRat (185139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [154, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (308483) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 156], ⟨areaIndex (1, 3, 5), true, ((mkRat (320669) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 159, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (352951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 152, 137], ⟨areaIndex (3, 5, 7), true, ((mkRat (321809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 165, 149, 2, 14, 26, 166], ⟨areaIndex (4, 5, 8), true, ((mkRat (63147) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 165, 149, 2, 144, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (45337) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 151, 160, 7, 153], ⟨areaIndex (3, 4, 6), true, ((mkRat (108741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 151, 160, 144, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (59311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 141, 151, 155, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (3963) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 168, 135, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (694613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 154, 21, 144, 162, 146, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (19071) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 154, 21, 144, 18, 148, 172], ⟨areaIndex (6, 7, 9), true, ((mkRat (122969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [164, 169, 17, 12, 7, 163], ⟨areaIndex (0, 3, 5), true, ((mkRat (95319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [164, 169, 17, 12, 13, 158], ⟨areaIndex (0, 5, 7), true, ((mkRat (8251) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [164, 169, 17, 12, 14, 21], ⟨areaIndex (0, 5, 8), true, ((mkRat (11863) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [164, 169, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (677657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [164, 169, 17, 12, 18, 148, 175], ⟨areaIndex (5, 6, 7), true, ((mkRat (133449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [179, 157, 32, 170, 7, 176], ⟨areaIndex (0, 3, 6), true, ((mkRat (153339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [179, 157, 32, 170, 146, 167], ⟨areaIndex (3, 6, 7), true, ((mkRat (19567) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 180, 182, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (164579) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [173, 40, 38, 169, 183, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (62309) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [182, 181, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (172087) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 181, 184], ⟨areaIndex (0, 3, 9), true, ((mkRat (370957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [169, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (91837) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [170, 32, 157], ⟨areaIndex (3, 4, 5), true, ((mkRat (341249) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 174, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (42321) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 182, 180], ⟨areaIndex (3, 5, 7), true, ((mkRat (81071) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 171, 175], ⟨areaIndex (4, 6, 7), true, ((mkRat (334591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 186, 12, 164], ⟨areaIndex (0, 3, 5), true, ((mkRat (9537) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [153, 181, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (13599) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [193, 192, 32, 7, 179], ⟨areaIndex (0, 3, 6), true, ((mkRat (15337) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [189, 32, 193, 190, 179], ⟨areaIndex (3, 6, 7), true, ((mkRat (3941) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 164], ⟨areaIndex (1, 3, 4), true, ((mkRat (74421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 187, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (5179) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 161, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (29701) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [165, 18, 32, 3, 24, 177, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (26969) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [188, 18, 32, 13, 193, 177, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (139859) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [198, 31, 41, 7, 21, 189, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (45593) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 189, 21, 185, 197, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (78871) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [199, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (64169) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [166, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (434423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [195, 194, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (68979) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 194, 184], ⟨areaIndex (0, 3, 9), true, ((mkRat (92747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [197, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (4931) 8000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 199], ⟨areaIndex (1, 3, 5), true, ((mkRat (64169) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 202, 197], ⟨areaIndex (3, 4, 8), true, ((mkRat (177161) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 195, 180], ⟨areaIndex (3, 5, 7), true, ((mkRat (162487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 208, 192, 2, 14, 26, 209], ⟨areaIndex (4, 5, 8), true, ((mkRat (12639) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 208, 192, 2, 187, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (5731) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 194, 203, 7, 196], ⟨areaIndex (3, 4, 6), true, ((mkRat (108863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 194, 203, 187, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (119201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 184, 194, 198, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (6209) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 211, 178, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (27769) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 197, 21, 187, 205, 189, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (76593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 197, 21, 187, 18, 191, 215], ⟨areaIndex (6, 7, 9), true, ((mkRat (7719) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [207, 212, 17, 12, 7, 206], ⟨areaIndex (0, 3, 5), true, ((mkRat (11933) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [207, 212, 17, 12, 13, 201], ⟨areaIndex (0, 5, 7), true, ((mkRat (33057) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [207, 212, 17, 12, 14, 21], ⟨areaIndex (0, 5, 8), true, ((mkRat (14843) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [207, 212, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (677357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [207, 212, 17, 12, 18, 191, 218], ⟨areaIndex (5, 6, 7), true, ((mkRat (67027) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [222, 200, 32, 213, 7, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (9593) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [222, 200, 32, 213, 189, 210], ⟨areaIndex (3, 6, 7), true, ((mkRat (98713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 223, 225, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (329861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [216, 40, 38, 212, 226, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (12473) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [225, 224, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (345201) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 224, 227], ⟨areaIndex (0, 3, 9), true, ((mkRat (185609) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [212, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (23087) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [213, 32, 200], ⟨areaIndex (3, 4, 5), true, ((mkRat (170861) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 217, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (169593) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 225, 223], ⟨areaIndex (3, 5, 7), true, ((mkRat (325767) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 214, 218], ⟨areaIndex (4, 6, 7), true, ((mkRat (67141) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 229, 12, 207], ⟨areaIndex (0, 3, 5), true, ((mkRat (190963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [196, 224, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (108881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [236, 235, 32, 7, 222], ⟨areaIndex (0, 3, 6), true, ((mkRat (153499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [232, 32, 236, 233, 222], ⟨areaIndex (3, 6, 7), true, ((mkRat (49467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 207], ⟨areaIndex (1, 3, 4), true, ((mkRat (29797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 230, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (5189) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 204, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (148963) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [208, 18, 32, 3, 24, 220, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (134891) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [231, 18, 32, 13, 236, 220, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (69979) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [241, 31, 41, 7, 21, 232, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (91257) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 232, 21, 228, 240, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (78993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [242, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (320891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [209, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (217897) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [238, 237, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (345433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 237, 227], ⟨areaIndex (0, 3, 9), true, ((mkRat (371229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [240, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (24647) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 242], ⟨areaIndex (1, 3, 5), true, ((mkRat (320891) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 245, 240], ⟨areaIndex (3, 4, 8), true, ((mkRat (177383) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 238, 223], ⟨areaIndex (3, 5, 7), true, ((mkRat (81497) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 251, 235, 2, 14, 26, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (158023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 251, 235, 2, 230, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (184079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 237, 246, 7, 239], ⟨areaIndex (3, 4, 6), true, ((mkRat (21781) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 237, 246, 230, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (29849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 227, 237, 241, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (99397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 254, 221, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (694091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 240, 21, 230, 248, 232, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (38347) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 240, 21, 230, 18, 234, 258], ⟨areaIndex (6, 7, 9), true, ((mkRat (123671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [250, 255, 17, 12, 7, 249], ⟨areaIndex (0, 3, 5), true, ((mkRat (95513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [250, 255, 17, 12, 13, 244], ⟨areaIndex (0, 5, 7), true, ((mkRat (132293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [250, 255, 17, 12, 14, 21], ⟨areaIndex (0, 5, 8), true, ((mkRat (59391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [250, 255, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (84657) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [250, 255, 17, 12, 18, 234, 261], ⟨areaIndex (5, 6, 7), true, ((mkRat (6713) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [265, 243, 32, 256, 7, 262], ⟨areaIndex (0, 3, 6), true, ((mkRat (153539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [265, 243, 32, 256, 232, 253], ⟨areaIndex (3, 6, 7), true, ((mkRat (24749) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 266, 268, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (3301) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [259, 40, 38, 255, 269, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (3899) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [268, 267, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (69107) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 267, 270], ⟨areaIndex (0, 3, 9), true, ((mkRat (371307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [255, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (370079) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [256, 32, 243], ⟨areaIndex (3, 4, 5), true, ((mkRat (341863) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 260, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (84847) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 268, 266], ⟨areaIndex (3, 5, 7), true, ((mkRat (20391) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 257, 261], ⟨areaIndex (4, 6, 7), true, ((mkRat (336067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 272, 12, 250], ⟨areaIndex (0, 3, 5), true, ((mkRat (95519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [239, 267, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (108911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [279, 278, 32, 7, 265], ⟨areaIndex (0, 3, 6), true, ((mkRat (76771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [275, 32, 279, 276, 265], ⟨areaIndex (3, 6, 7), true, ((mkRat (9907) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 250], ⟨areaIndex (1, 3, 4), true, ((mkRat (149033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 273, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (103847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 247, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (18643) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [251, 18, 32, 3, 24, 263, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (16863) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [274, 18, 32, 13, 279, 263, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (139989) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [284, 31, 41, 7, 21, 275, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (45641) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 275, 21, 271, 283, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (158067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [285, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (40113) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [252, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (218119) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [281, 280, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (86403) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 280, 270], ⟨areaIndex (0, 3, 9), true, ((mkRat (37131) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [283, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (154027) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 285], ⟨areaIndex (1, 3, 5), true, ((mkRat (40113) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 288, 283], ⟨areaIndex (3, 4, 8), true, ((mkRat (177457) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 281, 266], ⟨areaIndex (3, 5, 7), true, ((mkRat (32633) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 294, 278, 2, 14, 26, 295], ⟨areaIndex (4, 5, 8), true, ((mkRat (79017) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 294, 278, 2, 273, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (184309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 280, 289, 7, 282], ⟨areaIndex (3, 4, 6), true, ((mkRat (108919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 280, 289, 273, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (119461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 270, 280, 284, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (99417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 297, 264, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (694047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 283, 21, 273, 291, 275, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (76727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 283, 21, 273, 18, 277, 301], ⟨areaIndex (6, 7, 9), true, ((mkRat (123727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [293, 298, 17, 12, 7, 292], ⟨areaIndex (0, 3, 5), true, ((mkRat (191059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [293, 298, 17, 12, 13, 287], ⟨areaIndex (0, 5, 7), true, ((mkRat (26463) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [293, 298, 17, 12, 14, 21], ⟨areaIndex (0, 5, 8), true, ((mkRat (23759) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [293, 298, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (338611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [293, 298, 17, 12, 18, 277, 304], ⟨areaIndex (5, 6, 7), true, ((mkRat (16791) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [308, 286, 32, 299, 7, 305], ⟨areaIndex (0, 3, 6), true, ((mkRat (38389) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [308, 286, 32, 299, 275, 296], ⟨areaIndex (3, 6, 7), true, ((mkRat (99091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 309, 311, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (330179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [302, 40, 38, 298, 312, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (124781) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [311, 310, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (345647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 310, 313], ⟨areaIndex (0, 3, 9), true, ((mkRat (371337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [298, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (370309) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [299, 32, 286], ⟨areaIndex (3, 4, 5), true, ((mkRat (85477) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 303, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (169727) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 311, 309], ⟨areaIndex (3, 5, 7), true, ((mkRat (326419) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 300, 304], ⟨areaIndex (4, 6, 7), true, ((mkRat (84047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 315, 12, 293], ⟨areaIndex (0, 3, 5), true, ((mkRat (191063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [282, 310, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (108921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [322, 321, 32, 7, 308], ⟨areaIndex (0, 3, 6), true, ((mkRat (153557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [318, 32, 322, 319, 308], ⟨areaIndex (3, 6, 7), true, ((mkRat (19823) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 293], ⟨areaIndex (1, 3, 4), true, ((mkRat (149049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 316, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (103869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 290, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (74601) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [294, 18, 32, 3, 24, 306, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (33727) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [317, 18, 32, 13, 322, 306, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (139999) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [327, 31, 41, 7, 21, 318, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (9129) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 318, 21, 314, 326, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (158093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [328, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (80227) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [295, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (218193) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [324, 323, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (43209) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 323, 313], ⟨areaIndex (0, 3, 9), true, ((mkRat (185669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [326, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (308043) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 328], ⟨areaIndex (1, 3, 5), true, ((mkRat (80227) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 331, 326], ⟨areaIndex (3, 4, 8), true, ((mkRat (177481) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 324, 309], ⟨areaIndex (3, 5, 7), true, ((mkRat (326443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 337, 321, 2, 14, 26, 338], ⟨areaIndex (4, 5, 8), true, ((mkRat (12643) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 337, 321, 2, 316, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (92193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 323, 332, 7, 325], ⟨areaIndex (3, 4, 6), true, ((mkRat (27231) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 323, 332, 316, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (119483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 313, 323, 327, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (3107) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 340, 307, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (694031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 326, 21, 316, 334, 318, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (38369) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 326, 21, 316, 18, 320, 344], ⟨areaIndex (6, 7, 9), true, ((mkRat (61873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [336, 341, 17, 12, 7, 335], ⟨areaIndex (0, 3, 5), true, ((mkRat (19107) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [336, 341, 17, 12, 13, 330], ⟨areaIndex (0, 5, 7), true, ((mkRat (66161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [336, 341, 17, 12, 14, 21], ⟨areaIndex (0, 5, 8), true, ((mkRat (118799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [336, 341, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (677211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [336, 341, 17, 12, 18, 320, 347], ⟨areaIndex (5, 6, 7), true, ((mkRat (134351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [351, 329, 32, 342, 7, 348], ⟨areaIndex (0, 3, 6), true, ((mkRat (153561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [351, 329, 32, 342, 318, 339], ⟨areaIndex (3, 6, 7), true, ((mkRat (49561) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 352, 354, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (165103) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [345, 40, 38, 341, 355, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (24957) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [354, 353, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (345683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 353, 356], ⟨areaIndex (0, 3, 9), true, ((mkRat (185673) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [341, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (185193) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [342, 32, 329], ⟨areaIndex (3, 4, 5), true, ((mkRat (341923) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 346, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (84869) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 354, 352], ⟨areaIndex (3, 5, 7), true, ((mkRat (326473) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 343, 347], ⟨areaIndex (4, 6, 7), true, ((mkRat (336229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 358, 12, 336], ⟨areaIndex (0, 3, 5), true, ((mkRat (5971) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [342, 364, 32, 7, 351], ⟨areaIndex (0, 3, 6), true, ((mkRat (76781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [361, 32, 342, 362, 351], ⟨areaIndex (3, 6, 7), true, ((mkRat (9913) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [31, 1, 27, 7, 336], ⟨areaIndex (1, 3, 4), true, ((mkRat (74527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 359, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (103877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 333, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (74611) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [337, 18, 32, 3, 24, 349, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (134909) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [360, 18, 32, 13, 342, 349, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (70001) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [369, 31, 41, 7, 21, 361, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (91293) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 41, 361, 21, 357, 368, 47], ⟨areaIndex (3, 8, 9), true, ((mkRat (79051) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [370, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (320909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [338, 7, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (218217) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [366, 365, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (86423) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 365, 356], ⟨areaIndex (0, 3, 9), true, ((mkRat (371347) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [368, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (308039) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 370], ⟨areaIndex (1, 3, 5), true, ((mkRat (320909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 373, 368], ⟨areaIndex (3, 4, 8), true, ((mkRat (354979) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 366, 352], ⟨areaIndex (3, 5, 7), true, ((mkRat (326481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 379, 364, 2, 14, 26, 380], ⟨areaIndex (4, 5, 8), true, ((mkRat (316077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 379, 364, 2, 359, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (184411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [42, 24, 365, 374, 7, 367], ⟨areaIndex (3, 4, 6), true, ((mkRat (4357) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [42, 24, 365, 374, 359, 27, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (119491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 356, 365, 369, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (49713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [48, 382, 350, 12, 47, 37], ⟨areaIndex (4, 5, 7), false, ((mkRat (694027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 368, 21, 359, 376, 361, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (38371) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 368, 21, 359, 18, 363, 386], ⟨areaIndex (6, 7, 9), true, ((mkRat (15469) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [378, 383, 17, 12, 7, 377], ⟨areaIndex (0, 3, 5), true, ((mkRat (95537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [378, 383, 17, 12, 13, 372], ⟨areaIndex (0, 5, 7), true, ((mkRat (33081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [378, 383, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (677207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [378, 383, 17, 12, 18, 363, 389], ⟨areaIndex (5, 6, 7), true, ((mkRat (67179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [392, 371, 32, 384, 7, 390], ⟨areaIndex (0, 3, 6), true, ((mkRat (153563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [392, 371, 32, 384, 361, 381], ⟨areaIndex (3, 6, 7), true, ((mkRat (24783) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [52, 393, 395, 32, 7, 12, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (165107) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [387, 40, 38, 383, 396, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (62393) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 394, 397], ⟨areaIndex (0, 3, 9), true, ((mkRat (371349) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [383, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (370411) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [384, 32, 371], ⟨areaIndex (3, 4, 5), true, ((mkRat (341927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 388, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (84871) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 395, 393], ⟨areaIndex (3, 5, 7), true, ((mkRat (32649) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [38, 385, 389], ⟨areaIndex (4, 6, 7), true, ((mkRat (336243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 398, 12, 378], ⟨areaIndex (0, 3, 5), true, ((mkRat (7643) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [367, 394, 24, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (54463) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [405, 404, 32, 7, 392], ⟨areaIndex (0, 3, 6), true, ((mkRat (38391) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [401, 32, 405, 402, 392], ⟨areaIndex (3, 6, 7), true, ((mkRat (19827) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [37, 399, 38, 14, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (103879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 14, 37, 375, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (37307) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [379, 18, 32, 3, 24, 391, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (13491) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [400, 18, 32, 13, 405, 391, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (140003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [407, 406, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (345699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [408, 48, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (154019) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 24, 410], ⟨areaIndex (1, 3, 5), true, ((mkRat (32091) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 407, 393], ⟨areaIndex (3, 5, 7), true, ((mkRat (326493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 414, 404, 2, 399, 27, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (9221) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [46, 34, 397, 406, 409, 35, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (99427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [48, 408, 21, 399, 412, 401, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (76743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [48, 408, 21, 399, 18, 403, 417], ⟨areaIndex (6, 7, 9), true, ((mkRat (61877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [413, 416, 17, 12, 44, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (338603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [413, 416, 17, 12, 18, 403, 419], ⟨areaIndex (5, 6, 7), true, ((mkRat (134361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [420, 411, 32, 405, 401, 415], ⟨areaIndex (3, 6, 7), true, ((mkRat (1549) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 418, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (169743) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 422, 421], ⟨areaIndex (3, 5, 7), true, ((mkRat (326497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [423, 32, 405, 424, 420], ⟨areaIndex (3, 6, 7), true, ((mkRat (99137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [425, 406, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (345701) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.top .budgetP, [((mkRat (-279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8, 9])]⟩,
    .endpoint 8 false,
    .physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .endpoint 3 false,
    .endpoint 8 true,
    .endpoint 10 true,
    .endpoint 12 false,
    .physical ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    .endpoint 0 true,
    .physical ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-12314) 15625), []), (1, [0])]⟩,
    .endpoint 10 false,
    .physical ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 2 false,
    .physical ⟨.endpoint 426 (0, 3, 7) true, [((mkRat (-345701) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    .physical ⟨.endpoint 45 (0, 3, 7) true, [((mkRat (7910855481) 10000000000), []), (1, [2, 8]), (-1, [9])]⟩,
    .physical ⟨.endpoint 14 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 11 false,
    .physical ⟨.endpoint 22 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    .endpoint 0 false,
    .endpoint 2 true,
    .physical ⟨.endpoint 49 (1, 3, 7) true, [((mkRat (97359) 125000), []), (1, [0]), (-1, [0, 8]), (1, [2, 8]), (-1, [9])]⟩,
    .physical ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 3 true,
    .physical ⟨.endpoint 31 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 37 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .endpoint 12 true,
    .physical ⟨.endpoint 41 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 3, 8, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (1, 3, 8, 4) [9] true), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (1, 3, 7, 8) [9] false), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    .endpoint 1 false,
    .endpoint 9 true,
    .endpoint 11 true,
    .endpoint 9 false,
    .endpoint 13 false,
    .envelope ⟨[⟨1, (0, 4, 8), (0, 1, 8), false, false, 14, 43⟩], [((mkRat (-897) 1000), [.area (0, 4, 8) false]), ((mkRat (897) 1000), [.area (1, 4, 8) false])], some (.supportQuad (8, 0, 1, 4) [5, 9] false 2)⟩,
    .envelope ⟨[⟨1, (0, 1, 8), (0, 4, 8), false, false, 4, 48⟩], [((mkRat (-897) 1000), [.area (0, 1, 8) false]), ((mkRat (897) 1000), [.area (0, 1, 4) false])], some (.supportQuad (0, 8, 4, 1) [5, 9] true 2)⟩], [(47, [0, 1]), (1000, [2]), (65, [2, 3]), (197, [2, 4]), (61, [2, 5]), (143, [2, 6]), (11, [7, 8]), (34, [9, 10]), (4, [11, 8]), (170, [11, 12]), (15, [11, 3]), (14, [11, 4]), (17, [11, 10]), (110, [13, 1]), (34, [14, 10]), (138, [15, 8]), (190, [15, 16]), (19, [17]), (7, [17, 18]), (46, [17, 19]), (2, [17, 3]), (2, [17, 4]), (2, [17, 10]), (107, [20, 10]), (101, [21, 22]), (47, [23, 4]), (47, [23, 10]), (51, [24, 22]), (61, [24, 10]), (143, [24, 25]), (244, [26]), (66, [26, 3]), (47, [26, 4]), (5, [27, 1]), (1, [28, 1]), (1, [29, 1]), (46, [30, 1]), (1, [8, 8, 31]), (6, [18, 31, 19]), (2, [8, 3, 3]), (1, [18, 3, 1]), (2, [18, 22, 32]), (1, [8, 22, 10]), (8, [18, 22, 33]), (2, [8, 4, 10]), (1, [8, 10, 16]), (3, [31, 19, 3]), (3, [31, 19, 4]), (3, [31, 19, 10]), (5, [19, 3, 10]), (2, [19, 5, 10]), (3, [22, 22, 34]), (2, [3, 16, 16]), (7, [4, 1, 32]), (2, [4, 1, 35]), (6, [4, 34, 10]), (2, [1, 10, 33]), (2, [1, 10, 35]), (3, [4, 16, 16]), (3, [1, 33, 33]), (705, [36]), (41, [36, 4]), (177, [36, 3]), (541, [37, 33]), (8, [36, 18]), (78, [36, 5]), (206, [37, 32]), (167, [36, 34])]⟩⟩

def bittt_node_rmmppppmmmmppppmStage0Input : Box := [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]

def bittt_node_rmmppppmmmmppppmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmppppmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmppppmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppppmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmppppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage0Facts0
theorem bittt_node_rmmppppmmmmppppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts0 bittt_node_rmmppppmmmmppppmStage0SignData1 = some bittt_node_rmmppppmmmmppppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmppppmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppppmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmppppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage0Facts1
theorem bittt_node_rmmppppmmmmppppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts1 bittt_node_rmmppppmmmmppppmStage0SignData2 = some bittt_node_rmmppppmmmmppppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmppppmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppppmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmppppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage0Facts2
theorem bittt_node_rmmppppmmmmppppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts2 bittt_node_rmmppppmmmmppppmStage0SignData3 = some bittt_node_rmmppppmmmmppppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmppppmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmppppmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmppppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage0Facts3
theorem bittt_node_rmmppppmmmmppppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts3 bittt_node_rmmppppmmmmppppmStage0SignData4 = some bittt_node_rmmppppmmmmppppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmppppmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmppppmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmppppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage0Facts4
theorem bittt_node_rmmppppmmmmppppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts4 bittt_node_rmmppppmmmmppppmStage0SignData5 = some bittt_node_rmmppppmmmmppppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts0 bittt_node_rmmppppmmmmppppmStage0.signs = some bittt_node_rmmppppmmmmppppmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmppppmStage0SignData1 ++ (bittt_node_rmmppppmmmmppppmStage0SignData2 ++ (bittt_node_rmmppppmmmmppppmStage0SignData3 ++ (bittt_node_rmmppppmmmmppppmStage0SignData4 ++ (bittt_node_rmmppppmmmmppppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts0 steps = some bittt_node_rmmppppmmmmppppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppppmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmStage0Signs4_checked (bittt_node_rmmppppmmmmppppmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmppppmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Seeds_checked : bittt_node_rmmppppmmmmppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmStage0Seeds0_checked, bittt_node_rmmppppmmmmppppmStage0Seeds1_checked, bittt_node_rmmppppmmmmppppmStage0Seeds2_checked, bittt_node_rmmppppmmmmppppmStage0Seeds3_checked, bittt_node_rmmppppmmmmppppmStage0Seeds4_checked, bittt_node_rmmppppmmmmppppmStage0Seeds5_checked, bittt_node_rmmppppmmmmppppmStage0Seeds6_checked]

def bittt_node_rmmppppmmmmppppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (6987561283) 7812500000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (22213337953) 62500000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (5040231189) 50000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (486913) 500000))⟩,
    ⟨19, false, ((mkRat (75835239011) 100000000000))⟩,
    ⟨34, false, ((mkRat (990199939961) 1000000000000))⟩,
    ⟨37, false, ((mkRat (395560305167) 500000000000))⟩,
    ⟨39, false, ((mkRat (827994360071) 1000000000000))⟩,
    ⟨47, false, ((mkRat (952948999069) 1000000000000))⟩,
    ⟨48, false, ((mkRat (162594185549) 200000000000))⟩,
    ⟨345, false, ((mkRat (704064360153) 1000000000000))⟩,
    ⟨348, false, ((mkRat (176134521879) 250000000000))⟩,
    ⟨357, false, ((mkRat (689701331139) 1000000000000))⟩,
    ⟨49, false, ((mkRat (626971) 1000000))⟩,
    ⟨17, true, ((mkRat (256303) 500000))⟩,
    ⟨35, true, ((mkRat (87027) 500000))⟩,
    ⟨57, true, ((mkRat (116737) 1000000))⟩,
    ⟨58, true, ((mkRat (116737) 1000000))⟩,
    ⟨134, true, ((mkRat (96513) 1000000))⟩,
    ⟨346, true, ((mkRat (11829) 125000))⟩,
    ⟨36, true, ((mkRat (4423) 31250))⟩,
    ⟨134, true, ((mkRat (4577) 31250))⟩,
    ⟨489, true, ((mkRat (23739) 250000))⟩,
    ⟨78, true, ((mkRat (34631) 250000))⟩,
    ⟨156, true, ((mkRat (5339) 50000))⟩,
    ⟨456, true, ((mkRat (16043) 125000))⟩,
    ⟨79, true, ((mkRat (21647) 125000))⟩,
    ⟨379, true, ((mkRat (4821) 50000))⟩,
    ⟨459, true, ((mkRat (26359) 250000))⟩,
    ⟨389, true, ((mkRat (28463) 200000))⟩,
    ⟨16, true, ((mkRat (14639) 50000))⟩,
    ⟨39, true, ((mkRat (90109) 250000))⟩,
    ⟨37, true, ((mkRat (20471) 62500))⟩,
    ⟨49, true, ((mkRat (72859) 250000))⟩,
    ⟨135, true, ((mkRat (14639) 50000))⟩,
    ⟨347, true, ((mkRat (14121) 50000))⟩,
    ⟨348, true, ((mkRat (330271) 1000000))⟩,
    ⟨458, true, ((mkRat (296349) 1000000))⟩,
    ⟨459, true, ((mkRat (152659) 1000000))⟩,
    ⟨346, true, ((mkRat (53351) 500000))⟩,
    ⟨469, true, ((mkRat (2239) 20000))⟩,
    ⟨569, true, ((mkRat (22973) 200000))⟩,
    ⟨678, true, ((mkRat (98113) 1000000))⟩,
    ⟨489, true, ((mkRat (9617) 100000))⟩,
    ⟨457, false, ((mkRat (696461) 1000000))⟩,
    ⟨49, false, ((mkRat (623801) 1000000))⟩,
    ⟨379, true, ((mkRat (142413) 1000000))⟩,
    ⟨679, true, ((mkRat (11611) 100000))⟩,
    ⟨35, true, ((mkRat (187079) 1000000))⟩,
    ⟨57, true, ((mkRat (129283) 1000000))⟩,
    ⟨58, true, ((mkRat (11733) 100000))⟩,
    ⟨345, false, ((mkRat (340543) 500000))⟩,
    ⟨567, true, ((mkRat (4967) 40000))⟩,
    ⟨36, true, ((mkRat (151437) 1000000))⟩,
    ⟨46, true, ((mkRat (159163) 500000))⟩,
    ⟨69, true, ((mkRat (7693) 62500))⟩,
    ⟨37, true, ((mkRat (337437) 1000000))⟩,
    ⟨39, true, ((mkRat (14701) 40000))⟩,
    ⟨49, true, ((mkRat (338659) 1000000))⟩,
    ⟨345, true, ((mkRat (164023) 500000))⟩,
    ⟨347, true, ((mkRat (328413) 1000000))⟩,
    ⟨348, true, ((mkRat (66297) 200000))⟩,
    ⟨357, true, ((mkRat (12407) 40000))⟩,
    ⟨359, true, ((mkRat (60173) 200000))⟩,
    ⟨467, true, ((mkRat (16053) 50000))⟩,
    ⟨17, true, ((mkRat (103619) 200000))⟩,
    ⟨35, true, ((mkRat (23517) 125000))⟩,
    ⟨38, true, ((mkRat (187879) 500000))⟩,
    ⟨346, true, ((mkRat (108191) 1000000))⟩,
    ⟨36, true, ((mkRat (152013) 1000000))⟩,
    ⟨367, true, ((mkRat (18823) 200000))⟩,
    ⟨134, true, ((mkRat (18401) 125000))⟩,
    ⟨489, true, ((mkRat (100779) 1000000))⟩,
    ⟨78, true, ((mkRat (141209) 1000000))⟩,
    ⟨156, true, ((mkRat (2763) 25000))⟩,
    ⟨456, true, ((mkRat (68913) 500000))⟩,
    ⟨79, true, ((mkRat (180053) 1000000))⟩,
    ⟨389, true, ((mkRat (77511) 500000))⟩,
    ⟨16, true, ((mkRat (7413) 25000))⟩,
    ⟨38, true, ((mkRat (412921) 1000000))⟩,
    ⟨37, true, ((mkRat (42391) 125000))⟩,
    ⟨39, true, ((mkRat (368101) 1000000))⟩,
    ⟨49, false, ((mkRat (77399) 125000))⟩,
    ⟨135, true, ((mkRat (7413) 25000))⟩,
    ⟨348, true, ((mkRat (348801) 1000000))⟩,
    ⟨357, true, ((mkRat (31129) 100000))⟩,
    ⟨458, true, ((mkRat (300427) 1000000))⟩,
    ⟨459, true, ((mkRat (839) 5000))⟩,
    ⟨346, true, ((mkRat (54197) 500000))⟩,
    ⟨469, true, ((mkRat (5823) 50000))⟩,
    ⟨569, true, ((mkRat (23487) 200000))⟩,
    ⟨678, true, ((mkRat (49207) 500000))⟩,
    ⟨39, false, ((mkRat (25713) 31250))⟩,
    ⟨457, false, ((mkRat (347883) 500000))⟩,
    ⟨379, true, ((mkRat (150441) 1000000))⟩,
    ⟨679, true, ((mkRat (1896) 15625))⟩,
    ⟨35, true, ((mkRat (189623) 1000000))⟩,
    ⟨57, true, ((mkRat (131279) 1000000))⟩,
    ⟨58, true, ((mkRat (29551) 250000))⟩,
    ⟨345, false, ((mkRat (135757) 200000))⟩,
    ⟨567, true, ((mkRat (13151) 100000))⟩,
    ⟨36, true, ((mkRat (76411) 500000))⟩,
    ⟨367, true, ((mkRat (18941) 200000))⟩,
    ⟨46, true, ((mkRat (326849) 1000000))⟩,
    ⟨69, true, ((mkRat (124257) 1000000))⟩,
    ⟨37, true, ((mkRat (340527) 1000000))⟩,
    ⟨39, true, ((mkRat (370079) 1000000))⟩,
    ⟨49, true, ((mkRat (1769) 5000))⟩,
    ⟨345, true, ((mkRat (16961) 50000))⟩,
    ⟨347, true, ((mkRat (336441) 1000000))⟩,
    ⟨357, true, ((mkRat (63843) 200000))⟩,
    ⟨359, true, ((mkRat (60687) 200000))⟩,
    ⟨467, true, ((mkRat (82701) 250000))⟩,
    ⟨17, true, ((mkRat (103677) 200000))⟩,
    ⟨35, true, ((mkRat (1187) 6250))⟩,
    ⟨346, true, ((mkRat (27129) 250000))⟩,
    ⟨36, true, ((mkRat (19113) 125000))⟩,
    ⟨367, true, ((mkRat (97127) 1000000))⟩,
    ⟨134, true, ((mkRat (9269) 62500))⟩,
    ⟨489, true, ((mkRat (6391) 62500))⟩,
    ⟨78, true, ((mkRat (29223) 200000))⟩,
    ⟨156, true, ((mkRat (27807) 250000))⟩,
    ⟨456, true, ((mkRat (139467) 1000000))⟩,
    ⟨79, true, ((mkRat (181761) 1000000))⟩,
    ⟨389, true, ((mkRat (7833) 50000))⟩,
    ⟨16, true, ((mkRat (74307) 250000))⟩,
    ⟨38, true, ((mkRat (430237) 1000000))⟩,
    ⟨37, true, ((mkRat (343031) 1000000))⟩,
    ⟨39, true, ((mkRat (370161) 1000000))⟩,
    ⟨49, false, ((mkRat (123543) 200000))⟩,
    ⟨135, true, ((mkRat (74307) 250000))⟩,
    ⟨348, true, ((mkRat (87979) 250000))⟩,
    ⟨357, true, ((mkRat (321637) 1000000))⟩,
    ⟨458, true, ((mkRat (301161) 1000000))⟩,
    ⟨459, true, ((mkRat (863) 5000))⟩,
    ⟨346, true, ((mkRat (108701) 1000000))⟩,
    ⟨469, true, ((mkRat (58953) 500000))⟩,
    ⟨569, true, ((mkRat (117737) 1000000))⟩,
    ⟨678, true, ((mkRat (99003) 1000000))⟩,
    ⟨39, false, ((mkRat (819653) 1000000))⟩,
    ⟨457, false, ((mkRat (694741) 1000000))⟩,
    ⟨379, true, ((mkRat (152297) 1000000))⟩,
    ⟨679, true, ((mkRat (1919) 15625))⟩,
    ⟨35, true, ((mkRat (95193) 500000))⟩,
    ⟨57, true, ((mkRat (2637) 20000))⟩,
    ⟨58, true, ((mkRat (59243) 500000))⟩,
    ⟨345, false, ((mkRat (16951) 25000))⟩,
    ⟨567, true, ((mkRat (133291) 1000000))⟩,
    ⟨36, true, ((mkRat (153199) 1000000))⟩,
    ⟨367, true, ((mkRat (97709) 1000000))⟩,
    ⟨46, true, ((mkRat (164459) 500000))⟩,
    ⟨69, true, ((mkRat (6229) 50000))⟩,
    ⟨37, true, ((mkRat (85977) 250000))⟩,
    ⟨39, true, ((mkRat (370779) 1000000))⟩,
    ⟨49, true, ((mkRat (1793) 5000))⟩,
    ⟨345, true, ((mkRat (21323) 62500))⟩,
    ⟨347, true, ((mkRat (338297) 1000000))⟩,
    ⟨357, true, ((mkRat (81) 250))⟩,
    ⟨359, true, ((mkRat (303737) 1000000))⟩,
    ⟨467, true, ((mkRat (166861) 500000))⟩,
    ⟨17, true, ((mkRat (259351) 500000))⟩,
    ⟨35, true, ((mkRat (2381) 12500))⟩,
    ⟨346, true, ((mkRat (54373) 500000))⟩,
    ⟨36, true, ((mkRat (76613) 500000))⟩,
    ⟨367, true, ((mkRat (24591) 250000))⟩,
    ⟨134, true, ((mkRat (148659) 1000000))⟩,
    ⟨489, true, ((mkRat (4109) 40000))⟩,
    ⟨78, true, ((mkRat (371) 2500))⟩,
    ⟨156, true, ((mkRat (13927) 125000))⟩,
    ⟨456, true, ((mkRat (34953) 250000))⟩,
    ⟨79, true, ((mkRat (182307) 1000000))⟩,
    ⟨389, true, ((mkRat (78687) 500000))⟩,
    ⟨16, true, ((mkRat (37177) 125000))⟩,
    ⟨38, true, ((mkRat (54169) 125000))⟩,
    ⟨37, true, ((mkRat (34459) 100000))⟩,
    ⟨39, true, ((mkRat (185403) 500000))⟩,
    ⟨49, false, ((mkRat (308623) 500000))⟩,
    ⟨135, true, ((mkRat (37177) 125000))⟩,
    ⟨348, true, ((mkRat (353099) 1000000))⟩,
    ⟨357, true, ((mkRat (64931) 200000))⟩,
    ⟨458, true, ((mkRat (30139) 100000))⟩,
    ⟨459, true, ((mkRat (43529) 250000))⟩,
    ⟨346, true, ((mkRat (54403) 500000))⟩,
    ⟨469, true, ((mkRat (29591) 250000))⟩,
    ⟨569, true, ((mkRat (117773) 1000000))⟩,
    ⟨678, true, ((mkRat (19857) 200000))⟩,
    ⟨39, false, ((mkRat (16373) 20000))⟩,
    ⟨457, false, ((mkRat (694411) 1000000))⟩,
    ⟨379, true, ((mkRat (152851) 1000000))⟩,
    ⟨679, true, ((mkRat (123309) 1000000))⟩,
    ⟨35, true, ((mkRat (47657) 250000))⟩,
    ⟨57, true, ((mkRat (2063) 15625))⟩,
    ⟨58, true, ((mkRat (7411) 62500))⟩,
    ⟨345, false, ((mkRat (677803) 1000000))⟩,
    ⟨567, true, ((mkRat (33459) 250000))⟩,
    ⟨36, true, ((mkRat (3833) 25000))⟩,
    ⟨367, true, ((mkRat (98533) 1000000))⟩,
    ⟨46, true, ((mkRat (329551) 1000000))⟩,
    ⟨69, true, ((mkRat (3117) 25000))⟩,
    ⟨37, true, ((mkRat (344853) 1000000))⟩,
    ⟨39, true, ((mkRat (371) 1000))⟩,
    ⟨49, true, ((mkRat (90029) 250000))⟩,
    ⟨345, true, ((mkRat (170809) 500000))⟩,
    ⟨347, true, ((mkRat (338851) 1000000))⟩,
    ⟨357, true, ((mkRat (325369) 1000000))⟩,
    ⟨359, true, ((mkRat (303773) 1000000))⟩,
    ⟨467, true, ((mkRat (334673) 1000000))⟩,
    ⟨17, true, ((mkRat (518791) 1000000))⟩,
    ⟨35, true, ((mkRat (95329) 500000))⟩,
    ⟨346, true, ((mkRat (5441) 50000))⟩,
    ⟨36, true, ((mkRat (153329) 1000000))⟩,
    ⟨367, true, ((mkRat (9873) 100000))⟩,
    ⟨134, true, ((mkRat (37193) 250000))⟩,
    ⟨489, true, ((mkRat (102873) 1000000))⟩,
    ⟨78, true, ((mkRat (37203) 250000))⟩,
    ⟨156, true, ((mkRat (11147) 100000))⟩,
    ⟨456, true, ((mkRat (139903) 1000000))⟩,
    ⟨79, true, ((mkRat (36487) 200000))⟩,
    ⟨389, true, ((mkRat (157583) 1000000))⟩,
    ⟨16, true, ((mkRat (29747) 100000))⟩,
    ⟨38, true, ((mkRat (86907) 200000))⟩,
    ⟨37, true, ((mkRat (345059) 1000000))⟩,
    ⟨39, true, ((mkRat (371009) 1000000))⟩,
    ⟨49, false, ((mkRat (308549) 500000))⟩,
    ⟨135, true, ((mkRat (29747) 100000))⟩,
    ⟨348, true, ((mkRat (22091) 62500))⟩,
    ⟨357, true, ((mkRat (162783) 500000))⟩,
    ⟨458, true, ((mkRat (150729) 500000))⟩,
    ⟨459, true, ((mkRat (87297) 500000))⟩,
    ⟨346, true, ((mkRat (108839) 1000000))⟩,
    ⟨469, true, ((mkRat (118509) 1000000))⟩,
    ⟨569, true, ((mkRat (117777) 1000000))⟩,
    ⟨678, true, ((mkRat (4967) 50000))⟩,
    ⟨39, false, ((mkRat (409167) 500000))⟩,
    ⟨457, false, ((mkRat (138861) 200000))⟩,
    ⟨379, true, ((mkRat (153019) 1000000))⟩,
    ⟨679, true, ((mkRat (61727) 500000))⟩,
    ⟨35, true, ((mkRat (38141) 200000))⟩,
    ⟨57, true, ((mkRat (132083) 1000000))⟩,
    ⟨58, true, ((mkRat (23721) 200000))⟩,
    ⟨345, false, ((mkRat (21179) 31250))⟩,
    ⟨567, true, ((mkRat (134011) 1000000))⟩,
    ⟨36, true, ((mkRat (153359) 1000000))⟩,
    ⟨367, true, ((mkRat (49391) 500000))⟩,
    ⟨46, true, ((mkRat (65951) 200000))⟩,
    ⟨69, true, ((mkRat (15589) 125000))⟩,
    ⟨37, true, ((mkRat (345141) 1000000))⟩,
    ⟨39, true, ((mkRat (371071) 1000000))⟩,
    ⟨49, true, ((mkRat (180297) 500000))⟩,
    ⟨345, true, ((mkRat (170871) 500000))⟩,
    ⟨347, true, ((mkRat (339019) 1000000))⟩,
    ⟨357, true, ((mkRat (325793) 1000000))⟩,
    ⟨359, true, ((mkRat (303777) 1000000))⟩,
    ⟨467, true, ((mkRat (334963) 1000000))⟩,
    ⟨17, true, ((mkRat (259409) 500000))⟩,
    ⟨35, true, ((mkRat (95357) 500000))⟩,
    ⟨346, true, ((mkRat (27211) 250000))⟩,
    ⟨36, true, ((mkRat (76681) 500000))⟩,
    ⟨367, true, ((mkRat (24711) 250000))⟩,
    ⟨134, true, ((mkRat (148807) 1000000))⟩,
    ⟨489, true, ((mkRat (102919) 1000000))⟩,
    ⟨78, true, ((mkRat (18621) 125000))⟩,
    ⟨156, true, ((mkRat (22297) 200000))⟩,
    ⟨456, true, ((mkRat (17491) 125000))⟩,
    ⟨79, true, ((mkRat (91239) 500000))⟩,
    ⟨389, true, ((mkRat (157647) 1000000))⟩,
    ⟨16, true, ((mkRat (59497) 200000))⟩,
    ⟨38, true, ((mkRat (108723) 250000))⟩,
    ⟨37, true, ((mkRat (172603) 500000))⟩,
    ⟨39, true, ((mkRat (185537) 500000))⟩,
    ⟨49, false, ((mkRat (154263) 250000))⟩,
    ⟨135, true, ((mkRat (59497) 200000))⟩,
    ⟨348, true, ((mkRat (176783) 500000))⟩,
    ⟨357, true, ((mkRat (65171) 200000))⟩,
    ⟨458, true, ((mkRat (301477) 1000000))⟩,
    ⟨459, true, ((mkRat (21843) 125000))⟩,
    ⟨346, true, ((mkRat (2177) 20000))⟩,
    ⟨469, true, ((mkRat (23711) 200000))⟩,
    ⟨678, true, ((mkRat (621) 6250))⟩,
    ⟨39, false, ((mkRat (409117) 500000))⟩,
    ⟨457, false, ((mkRat (694271) 1000000))⟩,
    ⟨379, true, ((mkRat (153071) 1000000))⟩,
    ⟨679, true, ((mkRat (247) 2000))⟩,
    ⟨35, true, ((mkRat (190729) 1000000))⟩,
    ⟨57, true, ((mkRat (132099) 1000000))⟩,
    ⟨58, true, ((mkRat (118613) 1000000))⟩,
    ⟨345, false, ((mkRat (135541) 200000))⟩,
    ⟨567, true, ((mkRat (8379) 62500))⟩,
    ⟨36, true, ((mkRat (153371) 1000000))⟩,
    ⟨367, true, ((mkRat (4943) 50000))⟩,
    ⟨46, true, ((mkRat (41227) 125000))⟩,
    ⟨69, true, ((mkRat (62361) 500000))⟩,
    ⟨37, true, ((mkRat (345231) 1000000))⟩,
    ⟨39, true, ((mkRat (371093) 1000000))⟩,
    ⟨49, true, ((mkRat (45093) 125000))⟩,
    ⟨345, true, ((mkRat (170889) 500000))⟩,
    ⟨347, true, ((mkRat (339071) 1000000))⟩,
    ⟨357, true, ((mkRat (81481) 250000))⟩,
    ⟨467, true, ((mkRat (67011) 200000))⟩,
    ⟨17, true, ((mkRat (518827) 1000000))⟩,
    ⟨35, true, ((mkRat (47683) 250000))⟩,
    ⟨346, true, ((mkRat (108851) 1000000))⟩,
    ⟨36, true, ((mkRat (38343) 250000))⟩,
    ⟨367, true, ((mkRat (49439) 500000))⟩,
    ⟨134, true, ((mkRat (74409) 500000))⟩,
    ⟨489, true, ((mkRat (51467) 500000))⟩,
    ⟨78, true, ((mkRat (29803) 200000))⟩,
    ⟨156, true, ((mkRat (11149) 100000))⟩,
    ⟨456, true, ((mkRat (4373) 31250))⟩,
    ⟨79, true, ((mkRat (182491) 1000000))⟩,
    ⟨389, true, ((mkRat (157667) 1000000))⟩,
    ⟨16, true, ((mkRat (29749) 100000))⟩,
    ⟨38, true, ((mkRat (217501) 500000))⟩,
    ⟨37, true, ((mkRat (1381) 4000))⟩,
    ⟨39, true, ((mkRat (185547) 500000))⟩,
    ⟨49, false, ((mkRat (617037) 1000000))⟩,
    ⟨135, true, ((mkRat (29749) 100000))⟩,
    ⟨348, true, ((mkRat (353601) 1000000))⟩,
    ⟨357, true, ((mkRat (162971) 500000))⟩,
    ⟨458, true, ((mkRat (75371) 250000))⟩,
    ⟨459, true, ((mkRat (174791) 1000000))⟩,
    ⟨346, true, ((mkRat (108853) 1000000))⟩,
    ⟨469, true, ((mkRat (118569) 1000000))⟩,
    ⟨678, true, ((mkRat (49683) 500000))⟩,
    ⟨39, false, ((mkRat (409101) 500000))⟩,
    ⟨457, false, ((mkRat (347131) 500000))⟩,
    ⟨379, true, ((mkRat (153087) 1000000))⟩,
    ⟨679, true, ((mkRat (61757) 500000))⟩,
    ⟨35, true, ((mkRat (11921) 62500))⟩,
    ⟨57, true, ((mkRat (16513) 125000))⟩,
    ⟨58, true, ((mkRat (14827) 125000))⟩,
    ⟨345, false, ((mkRat (677697) 1000000))⟩,
    ⟨567, true, ((mkRat (134081) 1000000))⟩,
    ⟨36, true, ((mkRat (1227) 8000))⟩,
    ⟨367, true, ((mkRat (98883) 1000000))⟩,
    ⟨46, true, ((mkRat (82459) 250000))⟩,
    ⟨69, true, ((mkRat (4989) 40000))⟩,
    ⟨37, true, ((mkRat (172629) 500000))⟩,
    ⟨39, true, ((mkRat (3711) 10000))⟩,
    ⟨49, true, ((mkRat (360791) 1000000))⟩,
    ⟨345, true, ((mkRat (341789) 1000000))⟩,
    ⟨347, true, ((mkRat (339087) 1000000))⟩,
    ⟨357, true, ((mkRat (81491) 250000))⟩,
    ⟨467, true, ((mkRat (335083) 1000000))⟩,
    ⟨17, true, ((mkRat (518829) 1000000))⟩,
    ⟨35, true, ((mkRat (190737) 1000000))⟩,
    ⟨346, true, ((mkRat (54427) 500000))⟩,
    ⟨367, true, ((mkRat (9889) 100000))⟩,
    ⟨489, true, ((mkRat (51469) 500000))⟩,
    ⟨78, true, ((mkRat (149029) 1000000))⟩,
    ⟨245, true, ((mkRat (114041) 1000000))⟩,
    ⟨156, true, ((mkRat (111491) 1000000))⟩,
    ⟨456, true, ((mkRat (69969) 500000))⟩,
    ⟨79, true, ((mkRat (36499) 200000))⟩,
    ⟨389, true, ((mkRat (157673) 1000000))⟩,
    ⟨16, true, ((mkRat (297491) 1000000))⟩,
    ⟨24, true, ((mkRat (300041) 1000000))⟩,
    ⟨38, true, ((mkRat (435037) 1000000))⟩,
    ⟨37, true, ((mkRat (69053) 200000))⟩,
    ⟨49, false, ((mkRat (617033) 1000000))⟩,
    ⟨135, true, ((mkRat (297491) 1000000))⟩,
    ⟨348, true, ((mkRat (353611) 1000000))⟩,
    ⟨357, true, ((mkRat (325971) 1000000))⟩,
    ⟨458, true, ((mkRat (60297) 200000))⟩,
    ⟨459, true, ((mkRat (87403) 500000))⟩,
    ⟨469, true, ((mkRat (118573) 1000000))⟩,
    ⟨689, true, ((mkRat (50301) 500000))⟩,
    ⟨678, true, ((mkRat (12421) 125000))⟩,
    ⟨39, false, ((mkRat (818193) 1000000))⟩,
    ⟨457, false, ((mkRat (694259) 1000000))⟩,
    ⟨379, true, ((mkRat (38273) 250000))⟩,
    ⟨679, true, ((mkRat (123519) 1000000))⟩,
    ⟨35, true, ((mkRat (95369) 500000))⟩,
    ⟨57, true, ((mkRat (66053) 500000))⟩,
    ⟨345, false, ((mkRat (135539) 200000))⟩,
    ⟨567, true, ((mkRat (67043) 500000))⟩,
    ⟨36, true, ((mkRat (4793) 31250))⟩,
    ⟨367, true, ((mkRat (98891) 1000000))⟩,
    ⟨46, true, ((mkRat (164921) 500000))⟩,
    ⟨69, true, ((mkRat (62363) 500000))⟩,
    ⟨37, true, ((mkRat (345267) 1000000))⟩,
    ⟨39, true, ((mkRat (185551) 500000))⟩,
    ⟨49, true, ((mkRat (180403) 500000))⟩,
    ⟨347, true, ((mkRat (84773) 250000))⟩,
    ⟨357, true, ((mkRat (325977) 1000000))⟩,
    ⟨467, true, ((mkRat (83773) 250000))⟩,
    ⟨17, true, ((mkRat (51883) 100000))⟩,
    ⟨35, true, ((mkRat (190739) 1000000))⟩,
    ⟨367, true, ((mkRat (98893) 1000000))⟩,
    ⟨489, true, ((mkRat (5147) 50000))⟩,
    ⟨78, true, ((mkRat (74517) 500000))⟩,
    ⟨156, true, ((mkRat (27873) 250000))⟩,
    ⟨389, true, ((mkRat (39419) 250000))⟩,
    ⟨16, true, ((mkRat (74373) 250000))⟩,
    ⟨37, true, ((mkRat (345269) 1000000))⟩,
    ⟨49, false, ((mkRat (617031) 1000000))⟩,
    ⟨135, true, ((mkRat (74373) 250000))⟩,
    ⟨348, true, ((mkRat (22101) 62500))⟩,
    ⟨458, true, ((mkRat (150743) 500000))⟩,
    ⟨459, true, ((mkRat (174811) 1000000))⟩,
    ⟨469, true, ((mkRat (4743) 40000))⟩,
    ⟨678, true, ((mkRat (99369) 1000000))⟩,
    ⟨379, true, ((mkRat (76547) 500000))⟩,
    ⟨679, true, ((mkRat (386) 3125))⟩,
    ⟨58, true, ((mkRat (59309) 500000))⟩,
    ⟨345, false, ((mkRat (338847) 500000))⟩,
    ⟨567, true, ((mkRat (16761) 125000))⟩,
    ⟨49, true, ((mkRat (360811) 1000000))⟩,
    ⟨347, true, ((mkRat (169547) 500000))⟩,
    ⟨357, true, ((mkRat (325981) 1000000))⟩,
    ⟨457, true, ((mkRat (360811) 1000000))⟩,
    ⟨467, true, ((mkRat (67019) 200000))⟩,
    ⟨468, true, ((mkRat (322117) 1000000))⟩,
    ⟨367, true, ((mkRat (49447) 500000))⟩,
    ⟨357, true, ((mkRat (162991) 500000))⟩,
    ⟨459, true, ((mkRat (174813) 1000000))⟩,
    ⟨679, true, ((mkRat (123521) 1000000))⟩,
    ⟨45, false, ((mkRat (174609) 500000))⟩,
    ⟨567, true, ((mkRat (134089) 1000000))⟩,
    ⟨46, true, ((mkRat (65969) 200000))⟩]
theorem bittt_node_rmmppppmmmmppppmStage0Records_eq : bittt_node_rmmppppmmmmppppmStage0Records = bittt_node_rmmppppmmmmppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmppppmStage0Area0_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area1_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area2_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area3_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area4_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area5_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area6_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area7_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area8_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area9_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area10_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area11_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area12_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area13_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area14_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area15_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area16_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area17_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area18_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area19_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area20_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area21_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area22_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area23_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area24_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area25_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area26_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area27_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area28_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area29_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area30_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area31_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area32_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area33_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records (396,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Area_checked :
    bittt_node_rmmppppmmmmppppmStage0.area.check .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 11)] bittt_node_rmmppppmmmmppppmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmStage0Area0_checked, bittt_node_rmmppppmmmmppppmStage0Area1_checked, bittt_node_rmmppppmmmmppppmStage0Area2_checked, bittt_node_rmmppppmmmmppppmStage0Area3_checked, bittt_node_rmmppppmmmmppppmStage0Area4_checked, bittt_node_rmmppppmmmmppppmStage0Area5_checked, bittt_node_rmmppppmmmmppppmStage0Area6_checked, bittt_node_rmmppppmmmmppppmStage0Area7_checked, bittt_node_rmmppppmmmmppppmStage0Area8_checked, bittt_node_rmmppppmmmmppppmStage0Area9_checked, bittt_node_rmmppppmmmmppppmStage0Area10_checked, bittt_node_rmmppppmmmmppppmStage0Area11_checked, bittt_node_rmmppppmmmmppppmStage0Area12_checked, bittt_node_rmmppppmmmmppppmStage0Area13_checked, bittt_node_rmmppppmmmmppppmStage0Area14_checked, bittt_node_rmmppppmmmmppppmStage0Area15_checked, bittt_node_rmmppppmmmmppppmStage0Area16_checked, bittt_node_rmmppppmmmmppppmStage0Area17_checked, bittt_node_rmmppppmmmmppppmStage0Area18_checked, bittt_node_rmmppppmmmmppppmStage0Area19_checked, bittt_node_rmmppppmmmmppppmStage0Area20_checked, bittt_node_rmmppppmmmmppppmStage0Area21_checked, bittt_node_rmmppppmmmmppppmStage0Area22_checked, bittt_node_rmmppppmmmmppppmStage0Area23_checked, bittt_node_rmmppppmmmmppppmStage0Area24_checked, bittt_node_rmmppppmmmmppppmStage0Area25_checked, bittt_node_rmmppppmmmmppppmStage0Area26_checked, bittt_node_rmmppppmmmmppppmStage0Area27_checked, bittt_node_rmmppppmmmmppppmStage0Area28_checked, bittt_node_rmmppppmmmmppppmStage0Area29_checked, bittt_node_rmmppppmmmmppppmStage0Area30_checked, bittt_node_rmmppppmmmmppppmStage0Area31_checked, bittt_node_rmmppppmmmmppppmStage0Area32_checked, bittt_node_rmmppppmmmmppppmStage0Area33_checked]

theorem bittt_node_rmmppppmmmmppppmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Factors_checked : bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmStage0Factors0_checked, bittt_node_rmmppppmmmmppppmStage0Factors1_checked, bittt_node_rmmppppmmmmppppmStage0Factors2_checked, bittt_node_rmmppppmmmmppppmStage0Factors3_checked]

def bittt_node_rmmppppmmmmppppmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (486913) 500000)), ((mkRat (300041) 1000000), (mkRat (905953) 1000000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0CutData1 = some bittt_node_rmmppppmmmmppppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (243451) 250000)), ((mkRat (300041) 1000000), (mkRat (45287) 50000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (114529) 1000000), (mkRat (290741) 500000)), ((mkRat (112771) 500000), (mkRat (615993) 1000000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox1 bittt_node_rmmppppmmmmppppmStage0CutData2 = some bittt_node_rmmppppmmmmppppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (243451) 250000)), ((mkRat (300041) 1000000), (mkRat (45287) 50000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (114529) 1000000), (mkRat (290741) 500000)), ((mkRat (112771) 500000), (mkRat (615993) 1000000)), ((mkRat (172261) 500000), (mkRat (436517) 500000)), ((mkRat (225303) 1000000), (mkRat (117943) 200000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (774557) 1000000)), ((mkRat (238201) 500000), (mkRat (863883) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox2 bittt_node_rmmppppmmmmppppmStage0CutData3 = some bittt_node_rmmppppmmmmppppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (243451) 250000)), ((mkRat (300041) 1000000), (mkRat (45287) 50000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (114539) 1000000), (mkRat (511493) 1000000)), ((mkRat (113417) 500000), (mkRat (615993) 1000000)), ((mkRat (351361) 1000000), (mkRat (436517) 500000)), ((mkRat (225303) 1000000), (mkRat (117943) 200000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (203153) 500000), (mkRat (774557) 1000000)), ((mkRat (238201) 500000), (mkRat (863883) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox3 bittt_node_rmmppppmmmmppppmStage0CutData4 = some bittt_node_rmmppppmmmmppppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (243451) 250000)), ((mkRat (300041) 1000000), (mkRat (45287) 50000)), ((mkRat (51327) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (114539) 1000000), (mkRat (511493) 1000000)), ((mkRat (113417) 500000), (mkRat (610679) 1000000)), ((mkRat (351361) 1000000), (mkRat (436517) 500000)), ((mkRat (225303) 1000000), (mkRat (117943) 200000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (354179) 500000), 1), ((mkRat (203153) 500000), (mkRat (774557) 1000000)), ((mkRat (477343) 1000000), (mkRat (863883) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox4 bittt_node_rmmppppmmmmppppmStage0CutData5 = some bittt_node_rmmppppmmmmppppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (243451) 250000)), ((mkRat (300041) 1000000), (mkRat (45287) 50000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (114539) 1000000), (mkRat (511493) 1000000)), ((mkRat (113417) 500000), (mkRat (610679) 1000000)), ((mkRat (351361) 1000000), (mkRat (436517) 500000)), ((mkRat (225303) 1000000), (mkRat (117943) 200000)), ((mkRat (440513) 500000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (354179) 500000), 1), ((mkRat (203153) 500000), (mkRat (774429) 1000000)), ((mkRat (477343) 1000000), (mkRat (856479) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox5 bittt_node_rmmppppmmmmppppmStage0CutData6 = some bittt_node_rmmppppmmmmppppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (243451) 250000)), ((mkRat (300041) 1000000), (mkRat (45287) 50000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (57331) 500000), (mkRat (510093) 1000000)), ((mkRat (45387) 200000), (mkRat (610679) 1000000)), ((mkRat (17569) 50000), (mkRat (436517) 500000)), ((mkRat (22551) 100000), (mkRat (117943) 200000)), ((mkRat (440513) 500000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (354179) 500000), 1), ((mkRat (203153) 500000), (mkRat (774429) 1000000)), ((mkRat (477343) 1000000), (mkRat (856479) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox6 bittt_node_rmmppppmmmmppppmStage0CutData7 = some bittt_node_rmmppppmmmmppppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (243451) 250000)), ((mkRat (300041) 1000000), (mkRat (45287) 50000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (65859) 250000)), ((mkRat (57331) 500000), (mkRat (510093) 1000000)), ((mkRat (45387) 200000), (mkRat (610607) 1000000)), ((mkRat (17569) 50000), (mkRat (436517) 500000)), ((mkRat (22551) 100000), (mkRat (117943) 200000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (101599) 250000), (mkRat (774429) 1000000)), ((mkRat (29841) 62500), (mkRat (856479) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox7 bittt_node_rmmppppmmmmppppmStage0CutData8 = some bittt_node_rmmppppmmmmppppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (243447) 250000)), ((mkRat (300041) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (57331) 500000), (mkRat (510093) 1000000)), ((mkRat (45387) 200000), (mkRat (610607) 1000000)), ((mkRat (17569) 50000), (mkRat (436517) 500000)), ((mkRat (22551) 100000), (mkRat (117943) 200000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (101599) 250000), (mkRat (387207) 500000)), ((mkRat (29841) 62500), (mkRat (856467) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox8 bittt_node_rmmppppmmmmppppmStage0CutData9 = some bittt_node_rmmppppmmmmppppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmppppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmppppmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (243447) 250000)), ((mkRat (300041) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (7167) 62500), (mkRat (127517) 250000)), ((mkRat (45387) 200000), (mkRat (610587) 1000000)), ((mkRat (17569) 50000), (mkRat (436517) 500000)), ((mkRat (112771) 500000), (mkRat (117943) 200000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (406407) 1000000), (mkRat (387207) 500000)), ((mkRat (29841) 62500), (mkRat (856467) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0CutBox9 bittt_node_rmmppppmmmmppppmStage0CutData10 = some bittt_node_rmmppppmmmmppppmStage0CutBox10 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0.coordinate.updates = some bittt_node_rmmppppmmmmppppmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmppppmStage0CutData1 ++ (bittt_node_rmmppppmmmmppppmStage0CutData2 ++ (bittt_node_rmmppppmmmmppppmStage0CutData3 ++ (bittt_node_rmmppppmmmmppppmStage0CutData4 ++ (bittt_node_rmmppppmmmmppppmStage0CutData5 ++ (bittt_node_rmmppppmmmmppppmStage0CutData6 ++ (bittt_node_rmmppppmmmmppppmStage0CutData7 ++ (bittt_node_rmmppppmmmmppppmStage0CutData8 ++ (bittt_node_rmmppppmmmmppppmStage0CutData9 ++ (bittt_node_rmmppppmmmmppppmStage0CutData10)))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmppppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmppppmStage0CutBox10 = bittt_node_rmmppppmmmmppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0Input updates = some bittt_node_rmmppppmmmmppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage0Cut9_checked (bittt_node_rmmppppmmmmppppmStage0Cut10_checked)))))))))))

theorem bittt_node_rmmppppmmmmppppmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmppppmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmppppmStage0Input bittt_node_rmmppppmmmmppppmStage0Facts5 bittt_node_rmmppppmmmmppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmppppmStage0Factors_checked bittt_node_rmmppppmmmmppppmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmppppmStage0_checked : bittt_node_rmmppppmmmmppppmStage0.check .bittt bittt_node_rmmppppmmmmppppmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmppppmStage0Signs_checked bittt_node_rmmppppmmmmppppmStage0Area_checked (bittt_node_rmmppppmmmmppppmStage0Records_eq ▸ bittt_node_rmmppppmmmmppppmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmppppmStage1Input : Box := [((mkRat (347) 500), (mkRat (243447) 250000)), ((mkRat (300041) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (7167) 62500), (mkRat (127517) 250000)), ((mkRat (45387) 200000), (mkRat (610587) 1000000)), ((mkRat (17569) 50000), (mkRat (436517) 500000)), ((mkRat (112771) 500000), (mkRat (117943) 200000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (406407) 1000000), (mkRat (387207) 500000)), ((mkRat (29841) 62500), (mkRat (856467) 1000000))]

def bittt_node_rmmppppmmmmppppmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmppppmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmppppmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppppmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmppppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage1Facts0
theorem bittt_node_rmmppppmmmmppppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts0 bittt_node_rmmppppmmmmppppmStage1SignData1 = some bittt_node_rmmppppmmmmppppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmppppmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppppmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmppppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage1Facts1
theorem bittt_node_rmmppppmmmmppppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts1 bittt_node_rmmppppmmmmppppmStage1SignData2 = some bittt_node_rmmppppmmmmppppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmppppmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppppmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmppppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage1Facts2
theorem bittt_node_rmmppppmmmmppppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts2 bittt_node_rmmppppmmmmppppmStage1SignData3 = some bittt_node_rmmppppmmmmppppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmppppmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmppppmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmppppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage1Facts3
theorem bittt_node_rmmppppmmmmppppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts3 bittt_node_rmmppppmmmmppppmStage1SignData4 = some bittt_node_rmmppppmmmmppppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmppppmStage1.signs.drop 32).take 5
def bittt_node_rmmppppmmmmppppmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmppppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmStage1Facts4
theorem bittt_node_rmmppppmmmmppppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts4 bittt_node_rmmppppmmmmppppmStage1SignData5 = some bittt_node_rmmppppmmmmppppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts0 bittt_node_rmmppppmmmmppppmStage1.signs = some bittt_node_rmmppppmmmmppppmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmppppmStage1SignData1 ++ (bittt_node_rmmppppmmmmppppmStage1SignData2 ++ (bittt_node_rmmppppmmmmppppmStage1SignData3 ++ (bittt_node_rmmppppmmmmppppmStage1SignData4 ++ (bittt_node_rmmppppmmmmppppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmppppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts0 steps = some bittt_node_rmmppppmmmmppppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppppmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmStage1Signs4_checked (bittt_node_rmmppppmmmmppppmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmppppmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Seeds_checked : bittt_node_rmmppppmmmmppppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmStage1Seeds0_checked, bittt_node_rmmppppmmmmppppmStage1Seeds1_checked, bittt_node_rmmppppmmmmppppmStage1Seeds2_checked, bittt_node_rmmppppmmmmppppmStage1Seeds3_checked, bittt_node_rmmppppmmmmppppmStage1Seeds4_checked, bittt_node_rmmppppmmmmppppmStage1Seeds5_checked, bittt_node_rmmppppmmmmppppmStage1Seeds6_checked]

def bittt_node_rmmppppmmmmppppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (6114487) 10000000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (141023229) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (447213249277) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (355451855087) 1000000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (12607556863) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (243447) 250000))⟩,
    ⟨18, false, ((mkRat (214380158541) 250000000000))⟩,
    ⟨34, false, ((mkRat (495097176839) 500000000000))⟩,
    ⟨37, false, ((mkRat (7910855481) 10000000000))⟩,
    ⟨39, false, ((mkRat (407368971027) 500000000000))⟩,
    ⟨47, false, ((mkRat (190586568071) 200000000000))⟩,
    ⟨48, false, ((mkRat (203238545593) 250000000000))⟩,
    ⟨345, false, ((mkRat (351449908049) 500000000000))⟩,
    ⟨348, false, ((mkRat (22015346609) 31250000000))⟩,
    ⟨357, false, ((mkRat (5387165547) 7812500000))⟩,
    ⟨19, false, ((mkRat (671521) 1000000))⟩,
    ⟨49, false, ((mkRat (125391) 200000))⟩,
    ⟨79, true, ((mkRat (96901) 1000000))⟩,
    ⟨35, true, ((mkRat (174061) 1000000))⟩,
    ⟨57, true, ((mkRat (117319) 1000000))⟩,
    ⟨58, true, ((mkRat (5837) 50000))⟩,
    ⟨134, true, ((mkRat (1703) 15625))⟩,
    ⟨346, true, ((mkRat (95829) 1000000))⟩,
    ⟨36, true, ((mkRat (142071) 1000000))⟩,
    ⟨134, true, ((mkRat (14647) 100000))⟩,
    ⟨489, true, ((mkRat (47479) 500000))⟩,
    ⟨78, true, ((mkRat (69269) 500000))⟩,
    ⟨156, true, ((mkRat (118473) 1000000))⟩,
    ⟨456, true, ((mkRat (128597) 1000000))⟩,
    ⟨139, true, ((mkRat (13681) 100000))⟩,
    ⟨459, true, ((mkRat (10699) 100000))⟩,
    ⟨79, true, ((mkRat (21649) 125000))⟩,
    ⟨379, true, ((mkRat (48211) 500000))⟩,
    ⟨389, true, ((mkRat (1779) 12500))⟩,
    ⟨16, true, ((mkRat (304473) 1000000))⟩,
    ⟨39, true, ((mkRat (360471) 1000000))⟩,
    ⟨37, true, ((mkRat (328071) 1000000))⟩,
    ⟨49, true, ((mkRat (29299) 100000))⟩,
    ⟨135, true, ((mkRat (304473) 1000000))⟩,
    ⟨347, true, ((mkRat (141211) 500000))⟩,
    ⟨348, true, ((mkRat (165139) 500000))⟩,
    ⟨458, true, ((mkRat (151787) 500000))⟩,
    ⟨459, true, ((mkRat (15553) 100000))⟩,
    ⟨346, true, ((mkRat (106789) 1000000))⟩,
    ⟨469, true, ((mkRat (112099) 1000000))⟩,
    ⟨569, true, ((mkRat (57433) 500000))⟩,
    ⟨678, true, ((mkRat (49099) 500000))⟩,
    ⟨489, true, ((mkRat (96323) 1000000))⟩,
    ⟨457, false, ((mkRat (17411) 25000))⟩,
    ⟨49, false, ((mkRat (38977) 62500))⟩,
    ⟨379, true, ((mkRat (142521) 1000000))⟩,
    ⟨679, true, ((mkRat (116151) 1000000))⟩,
    ⟨35, true, ((mkRat (93569) 500000))⟩,
    ⟨57, true, ((mkRat (129321) 1000000))⟩,
    ⟨58, true, ((mkRat (58681) 500000))⟩,
    ⟨345, false, ((mkRat (340499) 500000))⟩,
    ⟨567, true, ((mkRat (124189) 1000000))⟩,
    ⟨36, true, ((mkRat (37873) 250000))⟩,
    ⟨46, true, ((mkRat (39799) 125000))⟩,
    ⟨69, true, ((mkRat (61549) 500000))⟩,
    ⟨37, true, ((mkRat (84373) 250000))⟩,
    ⟨39, true, ((mkRat (36759) 100000))⟩,
    ⟨49, true, ((mkRat (34153) 100000))⟩,
    ⟨345, true, ((mkRat (164193) 500000))⟩,
    ⟨347, true, ((mkRat (328521) 1000000))⟩,
    ⟨348, true, ((mkRat (331643) 1000000))⟩,
    ⟨357, true, ((mkRat (310189) 1000000))⟩,
    ⟨359, true, ((mkRat (150433) 500000))⟩,
    ⟨467, true, ((mkRat (257) 800))⟩,
    ⟨35, true, ((mkRat (188199) 1000000))⟩,
    ⟨38, true, ((mkRat (18791) 50000))⟩,
    ⟨346, true, ((mkRat (108207) 1000000))⟩,
    ⟨36, true, ((mkRat (3041) 20000))⟩,
    ⟨367, true, ((mkRat (94151) 1000000))⟩,
    ⟨134, true, ((mkRat (147251) 1000000))⟩,
    ⟨489, true, ((mkRat (5053) 50000))⟩,
    ⟨78, true, ((mkRat (141227) 1000000))⟩,
    ⟨156, true, ((mkRat (61439) 500000))⟩,
    ⟨456, true, ((mkRat (3447) 25000))⟩,
    ⟨79, true, ((mkRat (45021) 250000))⟩,
    ⟨389, true, ((mkRat (155143) 1000000))⟩,
    ⟨16, true, ((mkRat (154439) 500000))⟩,
    ⟨38, true, ((mkRat (82623) 200000))⟩,
    ⟨37, true, ((mkRat (339201) 1000000))⟩,
    ⟨39, true, ((mkRat (92037) 250000))⟩,
    ⟨49, false, ((mkRat (123779) 200000))⟩,
    ⟨135, true, ((mkRat (154439) 500000))⟩,
    ⟨348, true, ((mkRat (349203) 1000000))⟩,
    ⟨357, true, ((mkRat (15567) 50000))⟩,
    ⟨458, true, ((mkRat (3081) 10000))⟩,
    ⟨459, true, ((mkRat (171831) 1000000))⟩,
    ⟨346, true, ((mkRat (27103) 250000))⟩,
    ⟨469, true, ((mkRat (23347) 200000))⟩,
    ⟨569, true, ((mkRat (29359) 250000))⟩,
    ⟨678, true, ((mkRat (12313) 125000))⟩,
    ⟨457, false, ((mkRat (695711) 1000000))⟩,
    ⟨379, true, ((mkRat (37637) 250000))⟩,
    ⟨679, true, ((mkRat (121423) 1000000))⟩,
    ⟨35, true, ((mkRat (47431) 250000))⟩,
    ⟨57, true, ((mkRat (65673) 500000))⟩,
    ⟨58, true, ((mkRat (5913) 50000))⟩,
    ⟨345, false, ((mkRat (678631) 1000000))⟩,
    ⟨567, true, ((mkRat (131569) 1000000))⟩,
    ⟨36, true, ((mkRat (152881) 1000000))⟩,
    ⟨367, true, ((mkRat (94757) 1000000))⟩,
    ⟨46, true, ((mkRat (32697) 100000))⟩,
    ⟨69, true, ((mkRat (31069) 250000))⟩,
    ⟨37, true, ((mkRat (170319) 500000))⟩,
    ⟨39, true, ((mkRat (370157) 1000000))⟩,
    ⟨49, true, ((mkRat (357831) 1000000))⟩,
    ⟨345, true, ((mkRat (84823) 250000))⟩,
    ⟨347, true, ((mkRat (84137) 250000))⟩,
    ⟨357, true, ((mkRat (159663) 500000))⟩,
    ⟨359, true, ((mkRat (75859) 250000))⟩,
    ⟨467, true, ((mkRat (165579) 500000))⟩,
    ⟨35, true, ((mkRat (95013) 500000))⟩,
    ⟨346, true, ((mkRat (54269) 500000))⟩,
    ⟨36, true, ((mkRat (38241) 250000))⟩,
    ⟨367, true, ((mkRat (12149) 125000))⟩,
    ⟨134, true, ((mkRat (74189) 500000))⟩,
    ⟨489, true, ((mkRat (102651) 1000000))⟩,
    ⟨78, true, ((mkRat (2923) 20000))⟩,
    ⟨156, true, ((mkRat (61817) 500000))⟩,
    ⟨456, true, ((mkRat (69747) 500000))⟩,
    ⟨79, true, ((mkRat (90897) 500000))⟩,
    ⟨389, true, ((mkRat (39207) 250000))⟩,
    ⟨16, true, ((mkRat (154817) 500000))⟩,
    ⟨38, true, ((mkRat (17227) 40000))⟩,
    ⟨37, true, ((mkRat (85789) 250000))⟩,
    ⟨39, true, ((mkRat (1157) 3125))⟩,
    ⟨49, false, ((mkRat (77163) 125000))⟩,
    ⟨135, true, ((mkRat (154817) 500000))⟩,
    ⟨348, true, ((mkRat (352479) 1000000))⟩,
    ⟨357, true, ((mkRat (321761) 1000000))⟩,
    ⟨458, true, ((mkRat (3861) 12500))⟩,
    ⟨459, true, ((mkRat (177207) 1000000))⟩,
    ⟨346, true, ((mkRat (13591) 125000))⟩,
    ⟨469, true, ((mkRat (29573) 250000))⟩,
    ⟨569, true, ((mkRat (58869) 500000))⟩,
    ⟨678, true, ((mkRat (49533) 500000))⟩,
    ⟨457, false, ((mkRat (694659) 1000000))⟩,
    ⟨379, true, ((mkRat (2382) 15625))⟩,
    ⟨679, true, ((mkRat (61457) 500000))⟩,
    ⟨35, true, ((mkRat (2977) 15625))⟩,
    ⟨57, true, ((mkRat (65971) 500000))⟩,
    ⟨58, true, ((mkRat (23713) 200000))⟩,
    ⟨345, false, ((mkRat (169457) 250000))⟩,
    ⟨567, true, ((mkRat (66693) 500000))⟩,
    ⟨36, true, ((mkRat (153279) 1000000))⟩,
    ⟨367, true, ((mkRat (97787) 1000000))⟩,
    ⟨46, true, ((mkRat (164541) 500000))⟩,
    ⟨69, true, ((mkRat (62303) 500000))⟩,
    ⟨37, true, ((mkRat (172033) 500000))⟩,
    ⟨39, true, ((mkRat (74177) 200000))⟩,
    ⟨49, true, ((mkRat (363207) 1000000))⟩,
    ⟨345, true, ((mkRat (170611) 500000))⟩,
    ⟨347, true, ((mkRat (21153) 62500))⟩,
    ⟨357, true, ((mkRat (324173) 1000000))⟩,
    ⟨359, true, ((mkRat (151869) 500000))⟩,
    ⟨467, true, ((mkRat (167103) 500000))⟩,
    ⟨35, true, ((mkRat (61) 320))⟩,
    ⟨346, true, ((mkRat (13597) 125000))⟩,
    ⟨36, true, ((mkRat (38327) 250000))⟩,
    ⟨367, true, ((mkRat (49229) 500000))⟩,
    ⟨134, true, ((mkRat (3719) 25000))⟩,
    ⟨489, true, ((mkRat (12897) 125000))⟩,
    ⟨78, true, ((mkRat (37117) 250000))⟩,
    ⟨156, true, ((mkRat (123793) 1000000))⟩,
    ⟨456, true, ((mkRat (69921) 500000))⟩,
    ⟨79, true, ((mkRat (182351) 1000000))⟩,
    ⟨389, true, ((mkRat (157573) 1000000))⟩,
    ⟨16, true, ((mkRat (309793) 1000000))⟩,
    ⟨38, true, ((mkRat (433951) 1000000))⟩,
    ⟨37, true, ((mkRat (172383) 500000))⟩,
    ⟨39, true, ((mkRat (185457) 500000))⟩,
    ⟨49, false, ((mkRat (616779) 1000000))⟩,
    ⟨135, true, ((mkRat (309793) 1000000))⟩,
    ⟨348, true, ((mkRat (353749) 1000000))⟩,
    ⟨357, true, ((mkRat (81211) 250000))⟩,
    ⟨458, true, ((mkRat (309099) 1000000))⟩,
    ⟨459, true, ((mkRat (178961) 1000000))⟩,
    ⟨346, true, ((mkRat (2721) 25000))⟩,
    ⟨469, true, ((mkRat (23761) 200000))⟩,
    ⟨569, true, ((mkRat (58887) 500000))⟩,
    ⟨678, true, ((mkRat (99331) 1000000))⟩,
    ⟨457, false, ((mkRat (694301) 1000000))⟩,
    ⟨379, true, ((mkRat (153031) 1000000))⟩,
    ⟨679, true, ((mkRat (123421) 1000000))⟩,
    ⟨35, true, ((mkRat (23849) 125000))⟩,
    ⟨57, true, ((mkRat (132139) 1000000))⟩,
    ⟨58, true, ((mkRat (59333) 500000))⟩,
    ⟨345, false, ((mkRat (338781) 500000))⟩,
    ⟨567, true, ((mkRat (33489) 250000))⟩,
    ⟨36, true, ((mkRat (153413) 1000000))⟩,
    ⟨367, true, ((mkRat (19727) 200000))⟩,
    ⟨46, true, ((mkRat (20609) 62500))⟩,
    ⟨69, true, ((mkRat (124711) 1000000))⟩,
    ⟨37, true, ((mkRat (43131) 125000))⟩,
    ⟨39, true, ((mkRat (92781) 250000))⟩,
    ⟨49, true, ((mkRat (364961) 1000000))⟩,
    ⟨345, true, ((mkRat (170841) 500000))⟩,
    ⟨347, true, ((mkRat (339031) 1000000))⟩,
    ⟨357, true, ((mkRat (325591) 1000000))⟩,
    ⟨359, true, ((mkRat (151887) 500000))⟩,
    ⟨467, true, ((mkRat (167613) 500000))⟩,
    ⟨35, true, ((mkRat (190823) 1000000))⟩,
    ⟨346, true, ((mkRat (13607) 125000))⟩,
    ⟨36, true, ((mkRat (153423) 1000000))⟩,
    ⟨367, true, ((mkRat (98843) 1000000))⟩,
    ⟨134, true, ((mkRat (148887) 1000000))⟩,
    ⟨489, true, ((mkRat (103347) 1000000))⟩,
    ⟨78, true, ((mkRat (148901) 1000000))⟩,
    ⟨156, true, ((mkRat (24767) 200000))⟩,
    ⟨456, true, ((mkRat (139937) 1000000))⟩,
    ⟨79, true, ((mkRat (36497) 200000))⟩,
    ⟨389, true, ((mkRat (78899) 500000))⟩,
    ⟨16, true, ((mkRat (61967) 200000))⟩,
    ⟨38, true, ((mkRat (435221) 1000000))⟩,
    ⟨37, true, ((mkRat (172633) 500000))⟩,
    ⟨39, true, ((mkRat (185567) 500000))⟩,
    ⟨49, false, ((mkRat (19269) 31250))⟩,
    ⟨135, true, ((mkRat (61967) 200000))⟩,
    ⟨348, true, ((mkRat (70829) 200000))⟩,
    ⟨357, true, ((mkRat (325799) 1000000))⟩,
    ⟨458, true, ((mkRat (309163) 1000000))⟩,
    ⟨459, true, ((mkRat (179531) 1000000))⟩,
    ⟨346, true, ((mkRat (54439) 500000))⟩,
    ⟨469, true, ((mkRat (118973) 1000000))⟩,
    ⟨569, true, ((mkRat (58889) 500000))⟩,
    ⟨678, true, ((mkRat (4969) 50000))⟩,
    ⟨457, false, ((mkRat (694183) 1000000))⟩,
    ⟨379, true, ((mkRat (76607) 500000))⟩,
    ⟨679, true, ((mkRat (61787) 500000))⟩,
    ⟨35, true, ((mkRat (95439) 500000))⟩,
    ⟨57, true, ((mkRat (26439) 200000))⟩,
    ⟨58, true, ((mkRat (118699) 1000000))⟩,
    ⟨345, false, ((mkRat (169369) 250000))⟩,
    ⟨567, true, ((mkRat (26829) 200000))⟩,
    ⟨36, true, ((mkRat (153457) 1000000))⟩,
    ⟨367, true, ((mkRat (98899) 1000000))⟩,
    ⟨46, true, ((mkRat (82491) 250000))⟩,
    ⟨69, true, ((mkRat (62373) 500000))⟩,
    ⟨37, true, ((mkRat (86339) 250000))⟩,
    ⟨39, true, ((mkRat (371203) 1000000))⟩,
    ⟨49, true, ((mkRat (365531) 1000000))⟩,
    ⟨345, true, ((mkRat (68363) 200000))⟩,
    ⟨347, true, ((mkRat (169607) 500000))⟩,
    ⟨357, true, ((mkRat (81511) 250000))⟩,
    ⟨359, true, ((mkRat (151889) 500000))⟩,
    ⟨467, true, ((mkRat (335547) 1000000))⟩,
    ⟨35, true, ((mkRat (23861) 125000))⟩,
    ⟨346, true, ((mkRat (108883) 1000000))⟩,
    ⟨36, true, ((mkRat (7673) 50000))⟩,
    ⟨367, true, ((mkRat (49483) 500000))⟩,
    ⟨134, true, ((mkRat (2327) 15625))⟩,
    ⟨489, true, ((mkRat (103403) 1000000))⟩,
    ⟨78, true, ((mkRat (37267) 250000))⟩,
    ⟨156, true, ((mkRat (61923) 500000))⟩,
    ⟨456, true, ((mkRat (27993) 200000))⟩,
    ⟨79, true, ((mkRat (182531) 1000000))⟩,
    ⟨389, true, ((mkRat (157869) 1000000))⟩,
    ⟨16, true, ((mkRat (154923) 500000))⟩,
    ⟨38, true, ((mkRat (435617) 1000000))⟩,
    ⟨37, true, ((mkRat (172713) 500000))⟩,
    ⟨39, true, ((mkRat (185603) 500000))⟩,
    ⟨49, false, ((mkRat (77069) 125000))⟩,
    ⟨135, true, ((mkRat (154923) 500000))⟩,
    ⟨348, true, ((mkRat (11071) 31250))⟩,
    ⟨357, true, ((mkRat (326111) 1000000))⟩,
    ⟨458, true, ((mkRat (154591) 500000))⟩,
    ⟨459, true, ((mkRat (35943) 200000))⟩,
    ⟨346, true, ((mkRat (10889) 100000))⟩,
    ⟨469, true, ((mkRat (119027) 1000000))⟩,
    ⟨569, true, ((mkRat (117779) 1000000))⟩,
    ⟨678, true, ((mkRat (497) 5000))⟩,
    ⟨457, false, ((mkRat (10846) 15625))⟩,
    ⟨379, true, ((mkRat (153273) 1000000))⟩,
    ⟨679, true, ((mkRat (15453) 125000))⟩,
    ⟨35, true, ((mkRat (95453) 500000))⟩,
    ⟨57, true, ((mkRat (66107) 500000))⟩,
    ⟨58, true, ((mkRat (11871) 100000))⟩,
    ⟨345, false, ((mkRat (677447) 1000000))⟩,
    ⟨567, true, ((mkRat (33551) 250000))⟩,
    ⟨36, true, ((mkRat (2398) 15625))⟩,
    ⟨367, true, ((mkRat (19797) 200000))⟩,
    ⟨46, true, ((mkRat (20627) 62500))⟩,
    ⟨69, true, ((mkRat (124757) 1000000))⟩,
    ⟨37, true, ((mkRat (345457) 1000000))⟩,
    ⟨39, true, ((mkRat (371229) 1000000))⟩,
    ⟨49, true, ((mkRat (73143) 200000))⟩,
    ⟨345, true, ((mkRat (68371) 200000))⟩,
    ⟨347, true, ((mkRat (339273) 1000000))⟩,
    ⟨357, true, ((mkRat (326189) 1000000))⟩,
    ⟨359, true, ((mkRat (303779) 1000000))⟩,
    ⟨467, true, ((mkRat (335651) 1000000))⟩,
    ⟨35, true, ((mkRat (19091) 100000))⟩,
    ⟨346, true, ((mkRat (27223) 250000))⟩,
    ⟨36, true, ((mkRat (153473) 1000000))⟩,
    ⟨367, true, ((mkRat (49503) 500000))⟩,
    ⟨134, true, ((mkRat (74471) 500000))⟩,
    ⟨489, true, ((mkRat (103421) 1000000))⟩,
    ⟨78, true, ((mkRat (466) 3125))⟩,
    ⟨156, true, ((mkRat (2477) 20000))⟩,
    ⟨456, true, ((mkRat (69987) 500000))⟩,
    ⟨79, true, ((mkRat (91273) 500000))⟩,
    ⟨389, true, ((mkRat (157893) 1000000))⟩,
    ⟨16, true, ((mkRat (6197) 20000))⟩,
    ⟨38, true, ((mkRat (13617) 31250))⟩,
    ⟨37, true, ((mkRat (345479) 1000000))⟩,
    ⟨39, true, ((mkRat (37123) 100000))⟩,
    ⟨49, false, ((mkRat (308267) 500000))⟩,
    ⟨135, true, ((mkRat (6197) 20000))⟩,
    ⟨348, true, ((mkRat (177157) 500000))⟩,
    ⟨357, true, ((mkRat (32621) 100000))⟩,
    ⟨458, true, ((mkRat (77297) 250000))⟩,
    ⟨459, true, ((mkRat (7191) 40000))⟩,
    ⟨346, true, ((mkRat (54447) 500000))⟩,
    ⟨469, true, ((mkRat (23809) 200000))⟩,
    ⟨678, true, ((mkRat (19881) 200000))⟩,
    ⟨457, false, ((mkRat (694131) 1000000))⟩,
    ⟨379, true, ((mkRat (38323) 250000))⟩,
    ⟨679, true, ((mkRat (3091) 25000))⟩,
    ⟨35, true, ((mkRat (38183) 200000))⟩,
    ⟨57, true, ((mkRat (132221) 1000000))⟩,
    ⟨58, true, ((mkRat (118713) 1000000))⟩,
    ⟨345, false, ((mkRat (338719) 500000))⟩,
    ⟨567, true, ((mkRat (8389) 62500))⟩,
    ⟨36, true, ((mkRat (153477) 1000000))⟩,
    ⟨367, true, ((mkRat (24753) 250000))⟩,
    ⟨46, true, ((mkRat (41257) 125000))⟩,
    ⟨69, true, ((mkRat (3119) 25000))⟩,
    ⟨37, true, ((mkRat (345489) 1000000))⟩,
    ⟨39, true, ((mkRat (371237) 1000000))⟩,
    ⟨49, true, ((mkRat (14631) 40000))⟩,
    ⟨345, true, ((mkRat (85467) 250000))⟩,
    ⟨347, true, ((mkRat (84823) 250000))⟩,
    ⟨357, true, ((mkRat (81559) 250000))⟩,
    ⟨467, true, ((mkRat (67137) 200000))⟩,
    ⟨35, true, ((mkRat (47729) 250000))⟩,
    ⟨346, true, ((mkRat (21779) 200000))⟩,
    ⟨367, true, ((mkRat (99019) 1000000))⟩,
    ⟨489, true, ((mkRat (103427) 1000000))⟩,
    ⟨78, true, ((mkRat (149137) 1000000))⟩,
    ⟨156, true, ((mkRat (123851) 1000000))⟩,
    ⟨456, true, ((mkRat (139977) 1000000))⟩,
    ⟨79, true, ((mkRat (182551) 1000000))⟩,
    ⟨389, true, ((mkRat (1579) 10000))⟩,
    ⟨16, true, ((mkRat (309851) 1000000))⟩,
    ⟨38, true, ((mkRat (217893) 500000))⟩,
    ⟨37, true, ((mkRat (43187) 125000))⟩,
    ⟨49, false, ((mkRat (38533) 62500))⟩,
    ⟨135, true, ((mkRat (309851) 1000000))⟩,
    ⟨348, true, ((mkRat (354327) 1000000))⟩,
    ⟨357, true, ((mkRat (326243) 1000000))⟩,
    ⟨458, true, ((mkRat (30919) 100000))⟩,
    ⟨459, true, ((mkRat (89897) 500000))⟩,
    ⟨469, true, ((mkRat (2381) 20000))⟩,
    ⟨689, true, ((mkRat (100629) 1000000))⟩,
    ⟨678, true, ((mkRat (99407) 1000000))⟩,
    ⟨457, false, ((mkRat (43383) 62500))⟩,
    ⟨379, true, ((mkRat (76649) 500000))⟩,
    ⟨679, true, ((mkRat (24729) 200000))⟩,
    ⟨35, true, ((mkRat (95459) 500000))⟩,
    ⟨57, true, ((mkRat (132223) 1000000))⟩,
    ⟨345, false, ((mkRat (135487) 200000))⟩,
    ⟨567, true, ((mkRat (13423) 100000))⟩,
    ⟨36, true, ((mkRat (76739) 500000))⟩,
    ⟨367, true, ((mkRat (99021) 1000000))⟩,
    ⟨46, true, ((mkRat (165031) 500000))⟩,
    ⟨69, true, ((mkRat (124761) 1000000))⟩,
    ⟨37, true, ((mkRat (345499) 1000000))⟩,
    ⟨39, true, ((mkRat (371239) 1000000))⟩,
    ⟨49, true, ((mkRat (182897) 500000))⟩,
    ⟨347, true, ((mkRat (169649) 500000))⟩,
    ⟨357, true, ((mkRat (326251) 1000000))⟩,
    ⟨467, true, ((mkRat (67139) 200000))⟩,
    ⟨367, true, ((mkRat (99023) 1000000))⟩,
    ⟨134, true, ((mkRat (37237) 250000))⟩,
    ⟨489, true, ((mkRat (25857) 250000))⟩,
    ⟨78, true, ((mkRat (149143) 1000000))⟩,
    ⟨156, true, ((mkRat (30963) 250000))⟩,
    ⟨389, true, ((mkRat (78951) 500000))⟩,
    ⟨16, true, ((mkRat (77463) 250000))⟩,
    ⟨37, true, ((mkRat (345501) 1000000))⟩,
    ⟨49, false, ((mkRat (616527) 1000000))⟩,
    ⟨135, true, ((mkRat (77463) 250000))⟩,
    ⟨348, true, ((mkRat (35433) 100000))⟩,
    ⟨357, true, ((mkRat (326253) 1000000))⟩,
    ⟨458, true, ((mkRat (309191) 1000000))⟩,
    ⟨459, true, ((mkRat (899) 5000))⟩,
    ⟨346, true, ((mkRat (3403) 31250))⟩,
    ⟨469, true, ((mkRat (29763) 250000))⟩,
    ⟨678, true, ((mkRat (6213) 62500))⟩,
    ⟨379, true, ((mkRat (1533) 10000))⟩,
    ⟨679, true, ((mkRat (123647) 1000000))⟩,
    ⟨35, true, ((mkRat (190919) 1000000))⟩,
    ⟨567, true, ((mkRat (16779) 125000))⟩,
    ⟨367, true, ((mkRat (6189) 62500))⟩,
    ⟨46, true, ((mkRat (66013) 200000))⟩,
    ⟨37, true, ((mkRat (172751) 500000))⟩,
    ⟨49, true, ((mkRat (1829) 5000))⟩,
    ⟨347, true, ((mkRat (3393) 10000))⟩,
    ⟨457, true, ((mkRat (1829) 5000))⟩,
    ⟨489, true, ((mkRat (103429) 1000000))⟩,
    ⟨245, true, ((mkRat (114077) 1000000))⟩,
    ⟨389, true, ((mkRat (157903) 1000000))⟩,
    ⟨24, true, ((mkRat (300077) 1000000))⟩,
    ⟨49, false, ((mkRat (308263) 500000))⟩,
    ⟨468, true, ((mkRat (32311) 100000))⟩,
    ⟨459, true, ((mkRat (89901) 500000))⟩,
    ⟨45, false, ((mkRat (85931) 250000))⟩,
    ⟨58, true, ((mkRat (23743) 200000))⟩]
theorem bittt_node_rmmppppmmmmppppmStage1Records_eq : bittt_node_rmmppppmmmmppppmStage1Records = bittt_node_rmmppppmmmmppppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmppppmStage1Area0_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area1_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area2_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area3_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area4_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area5_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area6_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area7_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area8_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area9_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area10_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area11_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area12_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area13_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area14_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area15_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area16_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area17_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area18_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area19_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area20_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area21_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area22_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area23_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area24_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area25_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area26_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area27_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area28_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area29_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area30_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area31_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area32_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area33_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records (396,1) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Area_checked :
    bittt_node_rmmppppmmmmppppmStage1.area.check .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmppppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 1)] bittt_node_rmmppppmmmmppppmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmppppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmStage1Area0_checked, bittt_node_rmmppppmmmmppppmStage1Area1_checked, bittt_node_rmmppppmmmmppppmStage1Area2_checked, bittt_node_rmmppppmmmmppppmStage1Area3_checked, bittt_node_rmmppppmmmmppppmStage1Area4_checked, bittt_node_rmmppppmmmmppppmStage1Area5_checked, bittt_node_rmmppppmmmmppppmStage1Area6_checked, bittt_node_rmmppppmmmmppppmStage1Area7_checked, bittt_node_rmmppppmmmmppppmStage1Area8_checked, bittt_node_rmmppppmmmmppppmStage1Area9_checked, bittt_node_rmmppppmmmmppppmStage1Area10_checked, bittt_node_rmmppppmmmmppppmStage1Area11_checked, bittt_node_rmmppppmmmmppppmStage1Area12_checked, bittt_node_rmmppppmmmmppppmStage1Area13_checked, bittt_node_rmmppppmmmmppppmStage1Area14_checked, bittt_node_rmmppppmmmmppppmStage1Area15_checked, bittt_node_rmmppppmmmmppppmStage1Area16_checked, bittt_node_rmmppppmmmmppppmStage1Area17_checked, bittt_node_rmmppppmmmmppppmStage1Area18_checked, bittt_node_rmmppppmmmmppppmStage1Area19_checked, bittt_node_rmmppppmmmmppppmStage1Area20_checked, bittt_node_rmmppppmmmmppppmStage1Area21_checked, bittt_node_rmmppppmmmmppppmStage1Area22_checked, bittt_node_rmmppppmmmmppppmStage1Area23_checked, bittt_node_rmmppppmmmmppppmStage1Area24_checked, bittt_node_rmmppppmmmmppppmStage1Area25_checked, bittt_node_rmmppppmmmmppppmStage1Area26_checked, bittt_node_rmmppppmmmmppppmStage1Area27_checked, bittt_node_rmmppppmmmmppppmStage1Area28_checked, bittt_node_rmmppppmmmmppppmStage1Area29_checked, bittt_node_rmmppppmmmmppppmStage1Area30_checked, bittt_node_rmmppppmmmmppppmStage1Area31_checked, bittt_node_rmmppppmmmmppppmStage1Area32_checked, bittt_node_rmmppppmmmmppppmStage1Area33_checked]

theorem bittt_node_rmmppppmmmmppppmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmppppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Factors_checked : bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmStage1Factors0_checked, bittt_node_rmmppppmmmmppppmStage1Factors1_checked]

def bittt_node_rmmppppmmmmppppmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmppppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmppppmStage1CutBox1 : Box := [((mkRat (12314) 15625), (mkRat (243447) 250000)), ((mkRat (300077) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (7167) 62500), (mkRat (127517) 250000)), ((mkRat (45387) 200000), (mkRat (606179) 1000000)), ((mkRat (17569) 50000), (mkRat (872863) 1000000)), ((mkRat (112771) 500000), (mkRat (11769) 20000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (406407) 1000000), (mkRat (387207) 500000)), ((mkRat (29841) 62500), (mkRat (856467) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1CutData1 = some bittt_node_rmmppppmmmmppppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmppppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmppppmStage1CutBox2 : Box := [((mkRat (12314) 15625), (mkRat (243447) 250000)), ((mkRat (300077) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (7167) 62500), (mkRat (31463) 62500)), ((mkRat (45411) 200000), (mkRat (606179) 1000000)), ((mkRat (175803) 500000), (mkRat (872863) 1000000)), ((mkRat (225567) 1000000), (mkRat (11769) 20000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (406407) 1000000), (mkRat (774161) 1000000)), ((mkRat (29841) 62500), (mkRat (856467) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage1CutBox1 bittt_node_rmmppppmmmmppppmStage1CutData2 = some bittt_node_rmmppppmmmmppppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmppppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmppppmStage1CutBox3 : Box := [((mkRat (12314) 15625), (mkRat (243447) 250000)), ((mkRat (300077) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (7167) 62500), (mkRat (31463) 62500)), ((mkRat (45411) 200000), (mkRat (598227) 1000000)), ((mkRat (175803) 500000), (mkRat (872863) 1000000)), ((mkRat (225567) 1000000), (mkRat (11769) 20000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (102849) 250000), (mkRat (774161) 1000000)), ((mkRat (477531) 1000000), (mkRat (855813) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage1CutBox2 bittt_node_rmmppppmmmmppppmStage1CutData3 = some bittt_node_rmmppppmmmmppppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmppppmStage1.coordinate.updates.drop 15).take 4
def bittt_node_rmmppppmmmmppppmStage1CutBox4 : Box := [((mkRat (12314) 15625), (mkRat (243447) 250000)), ((mkRat (300077) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (114683) 1000000), (mkRat (501313) 1000000)), ((mkRat (45411) 200000), (mkRat (598227) 1000000)), ((mkRat (175803) 500000), (mkRat (872863) 1000000)), ((mkRat (14099) 62500), (mkRat (11769) 20000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (102849) 250000), (mkRat (774151) 1000000)), ((mkRat (477531) 1000000), (mkRat (855813) 1000000))]
theorem bittt_node_rmmppppmmmmppppmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage1CutBox3 bittt_node_rmmppppmmmmppppmStage1CutData4 = some bittt_node_rmmppppmmmmppppmStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1.coordinate.updates = some bittt_node_rmmppppmmmmppppmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmppppmStage1CutData1 ++ (bittt_node_rmmppppmmmmppppmStage1CutData2 ++ (bittt_node_rmmppppmmmmppppmStage1CutData3 ++ (bittt_node_rmmppppmmmmppppmStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmmppppmmmmppppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmppppmStage1CutBox4 = bittt_node_rmmppppmmmmppppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage1Input updates = some bittt_node_rmmppppmmmmppppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmppppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmppppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmppppmStage1Cut3_checked (bittt_node_rmmppppmmmmppppmStage1Cut4_checked)))))

theorem bittt_node_rmmppppmmmmppppmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmppppmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmppppmStage1Input bittt_node_rmmppppmmmmppppmStage1Facts5 bittt_node_rmmppppmmmmppppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmppppmStage1Factors_checked bittt_node_rmmppppmmmmppppmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmppppmStage1_checked : bittt_node_rmmppppmmmmppppmStage1.check .bittt bittt_node_rmmppppmmmmppppmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmppppmStage1Signs_checked bittt_node_rmmppppmmmmppppmStage1Area_checked (bittt_node_rmmppppmmmmppppmStage1Records_eq ▸ bittt_node_rmmppppmmmmppppmStage1Coordinate_checked)

def bittt_node_rmmppppmmmmppppmEndInput : Box := [((mkRat (12314) 15625), (mkRat (243447) 250000)), ((mkRat (300077) 1000000), (mkRat (22643) 25000)), ((mkRat (51339) 500000), (mkRat (400771) 1000000)), ((mkRat (95499) 1000000), (mkRat (131713) 500000)), ((mkRat (114683) 1000000), (mkRat (501313) 1000000)), ((mkRat (45411) 200000), (mkRat (598227) 1000000)), ((mkRat (175803) 500000), (mkRat (872863) 1000000)), ((mkRat (14099) 62500), (mkRat (11769) 20000)), ((mkRat (17621) 20000), 1), ((mkRat (98571) 200000), (mkRat (17631) 20000)), ((mkRat (761647) 1000000), (mkRat (880603) 1000000)), ((mkRat (177093) 250000), 1), ((mkRat (102849) 250000), (mkRat (774151) 1000000)), ((mkRat (477531) 1000000), (mkRat (855813) 1000000))]

def bittt_node_rmmppppmmmmppppmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmppppmEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmppppmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmppppmEndFacts1 : List SFact := bittt_node_rmmppppmmmmppppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmEndFacts0
theorem bittt_node_rmmppppmmmmppppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts0 bittt_node_rmmppppmmmmppppmEndSignData1 = some bittt_node_rmmppppmmmmppppmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmppppmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmppppmEndFacts2 : List SFact := bittt_node_rmmppppmmmmppppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmEndFacts1
theorem bittt_node_rmmppppmmmmppppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts1 bittt_node_rmmppppmmmmppppmEndSignData2 = some bittt_node_rmmppppmmmmppppmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmppppmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmppppmEndFacts3 : List SFact := bittt_node_rmmppppmmmmppppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmEndFacts2
theorem bittt_node_rmmppppmmmmppppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts2 bittt_node_rmmppppmmmmppppmEndSignData3 = some bittt_node_rmmppppmmmmppppmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmppppmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmppppmEndFacts4 : List SFact := bittt_node_rmmppppmmmmppppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmEndFacts3
theorem bittt_node_rmmppppmmmmppppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts3 bittt_node_rmmppppmmmmppppmEndSignData4 = some bittt_node_rmmppppmmmmppppmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmppppmEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmppppmEnd.signs.drop 32).take 5
def bittt_node_rmmppppmmmmppppmEndFacts5 : List SFact := bittt_node_rmmppppmmmmppppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmppppmEndFacts4
theorem bittt_node_rmmppppmmmmppppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts4 bittt_node_rmmppppmmmmppppmEndSignData5 = some bittt_node_rmmppppmmmmppppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts0 bittt_node_rmmppppmmmmppppmEnd.signs = some bittt_node_rmmppppmmmmppppmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmppppmEndSignData1 ++ (bittt_node_rmmppppmmmmppppmEndSignData2 ++ (bittt_node_rmmppppmmmmppppmEndSignData3 ++ (bittt_node_rmmppppmmmmppppmEndSignData4 ++ (bittt_node_rmmppppmmmmppppmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts0 steps = some bittt_node_rmmppppmmmmppppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmppppmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmppppmEndSigns4_checked (bittt_node_rmmppppmmmmppppmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmppppmEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmppppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmppppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmppppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmppppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmmppppmEnd.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndSeeds_checked : bittt_node_rmmppppmmmmppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmEndSeeds0_checked, bittt_node_rmmppppmmmmppppmEndSeeds1_checked, bittt_node_rmmppppmmmmppppmEndSeeds2_checked, bittt_node_rmmppppmmmmppppmEndSeeds3_checked, bittt_node_rmmppppmmmmppppmEndSeeds4_checked, bittt_node_rmmppppmmmmppppmEndSeeds5_checked, bittt_node_rmmppppmmmmppppmEndSeeds6_checked]

def bittt_node_rmmppppmmmmppppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (12314) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (108492497) 156250000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (633241293) 1953125000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (447213249277) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (355451855087) 1000000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (243447) 250000))⟩,
    ⟨18, false, ((mkRat (214380158541) 250000000000))⟩,
    ⟨34, false, ((mkRat (495097176839) 500000000000))⟩,
    ⟨37, false, ((mkRat (7910855481) 10000000000))⟩,
    ⟨39, false, ((mkRat (101696460189) 125000000000))⟩,
    ⟨47, false, ((mkRat (190586568071) 200000000000))⟩,
    ⟨48, false, ((mkRat (203238545593) 250000000000))⟩,
    ⟨137, false, ((mkRat (97359) 125000))⟩,
    ⟨345, false, ((mkRat (175700389169) 250000000000))⟩,
    ⟨348, false, ((mkRat (22015346609) 31250000000))⟩,
    ⟨357, false, ((mkRat (86193577803) 125000000000))⟩,
    ⟨19, false, ((mkRat (671521) 1000000))⟩,
    ⟨49, false, ((mkRat (125391) 200000))⟩,
    ⟨79, true, ((mkRat (55233) 500000))⟩,
    ⟨35, true, ((mkRat (174061) 1000000))⟩,
    ⟨57, true, ((mkRat (119331) 1000000))⟩,
    ⟨58, true, ((mkRat (5837) 50000))⟩,
    ⟨134, true, ((mkRat (15253) 125000))⟩,
    ⟨346, true, ((mkRat (48537) 500000))⟩,
    ⟨36, true, ((mkRat (142399) 1000000))⟩,
    ⟨134, true, ((mkRat (14647) 100000))⟩,
    ⟨489, true, ((mkRat (47479) 500000))⟩,
    ⟨78, true, ((mkRat (69269) 500000))⟩,
    ⟨156, true, ((mkRat (25691) 200000))⟩,
    ⟨456, true, ((mkRat (32257) 250000))⟩,
    ⟨139, true, ((mkRat (13681) 100000))⟩,
    ⟨459, true, ((mkRat (10699) 100000))⟩,
    ⟨79, true, ((mkRat (21649) 125000))⟩,
    ⟨379, true, ((mkRat (48211) 500000))⟩,
    ⟨389, true, ((mkRat (1779) 12500))⟩,
    ⟨16, true, ((mkRat (62891) 200000))⟩,
    ⟨39, true, ((mkRat (360471) 1000000))⟩,
    ⟨37, true, ((mkRat (328399) 1000000))⟩,
    ⟨49, true, ((mkRat (29299) 100000))⟩,
    ⟨135, true, ((mkRat (62891) 200000))⟩,
    ⟨347, true, ((mkRat (141211) 500000))⟩,
    ⟨348, true, ((mkRat (165139) 500000))⟩,
    ⟨458, true, ((mkRat (61947) 200000))⟩,
    ⟨459, true, ((mkRat (7879) 50000))⟩,
    ⟨346, true, ((mkRat (106839) 1000000))⟩,
    ⟨469, true, ((mkRat (112099) 1000000))⟩,
    ⟨678, true, ((mkRat (19641) 200000))⟩,
    ⟨489, true, ((mkRat (96323) 1000000))⟩,
    ⟨457, false, ((mkRat (17411) 25000))⟩,
    ⟨49, false, ((mkRat (38977) 62500))⟩,
    ⟨379, true, ((mkRat (891) 6250))⟩,
    ⟨679, true, ((mkRat (116153) 1000000))⟩,
    ⟨35, true, ((mkRat (93569) 500000))⟩,
    ⟨57, true, ((mkRat (129321) 1000000))⟩,
    ⟨58, true, ((mkRat (58681) 500000))⟩,
    ⟨345, false, ((mkRat (340499) 500000))⟩,
    ⟨567, true, ((mkRat (12419) 100000))⟩,
    ⟨36, true, ((mkRat (75753) 500000))⟩,
    ⟨46, true, ((mkRat (79599) 250000))⟩,
    ⟨69, true, ((mkRat (61549) 500000))⟩,
    ⟨37, true, ((mkRat (168753) 500000))⟩,
    ⟨39, true, ((mkRat (91901) 250000))⟩,
    ⟨49, true, ((mkRat (17179) 50000))⟩,
    ⟨345, true, ((mkRat (328867) 1000000))⟩,
    ⟨347, true, ((mkRat (4107) 12500))⟩,
    ⟨348, true, ((mkRat (331643) 1000000))⟩,
    ⟨357, true, ((mkRat (31019) 100000))⟩,
    ⟨467, true, ((mkRat (80313) 250000))⟩,
    ⟨35, true, ((mkRat (94101) 500000))⟩,
    ⟨38, true, ((mkRat (37583) 100000))⟩,
    ⟨346, true, ((mkRat (108209) 1000000))⟩,
    ⟨36, true, ((mkRat (152051) 1000000))⟩,
    ⟨367, true, ((mkRat (47079) 500000))⟩,
    ⟨134, true, ((mkRat (147251) 1000000))⟩,
    ⟨489, true, ((mkRat (101261) 1000000))⟩,
    ⟨78, true, ((mkRat (35307) 250000))⟩,
    ⟨156, true, ((mkRat (66899) 500000))⟩,
    ⟨456, true, ((mkRat (137937) 1000000))⟩,
    ⟨79, true, ((mkRat (18009) 100000))⟩,
    ⟨389, true, ((mkRat (155219) 1000000))⟩,
    ⟨16, true, ((mkRat (159899) 500000))⟩,
    ⟨38, true, ((mkRat (82623) 200000))⟩,
    ⟨37, true, ((mkRat (339209) 1000000))⟩,
    ⟨39, true, ((mkRat (368149) 1000000))⟩,
    ⟨49, false, ((mkRat (309347) 500000))⟩,
    ⟨135, true, ((mkRat (159899) 500000))⟩,
    ⟨348, true, ((mkRat (8737) 25000))⟩,
    ⟨357, true, ((mkRat (77837) 250000))⟩,
    ⟨458, true, ((mkRat (157433) 500000))⟩,
    ⟨459, true, ((mkRat (43823) 250000))⟩,
    ⟨346, true, ((mkRat (108413) 1000000))⟩,
    ⟨469, true, ((mkRat (116931) 1000000))⟩,
    ⟨678, true, ((mkRat (6157) 62500))⟩,
    ⟨457, false, ((mkRat (695711) 1000000))⟩,
    ⟨379, true, ((mkRat (30123) 200000))⟩,
    ⟨679, true, ((mkRat (121441) 1000000))⟩,
    ⟨35, true, ((mkRat (94893) 500000))⟩,
    ⟨57, true, ((mkRat (13139) 100000))⟩,
    ⟨58, true, ((mkRat (118299) 1000000))⟩,
    ⟨345, false, ((mkRat (67853) 100000))⟩,
    ⟨567, true, ((mkRat (26317) 200000))⟩,
    ⟨36, true, ((mkRat (76457) 500000))⟩,
    ⟨367, true, ((mkRat (47389) 500000))⟩,
    ⟨46, true, ((mkRat (326991) 1000000))⟩,
    ⟨69, true, ((mkRat (124279) 1000000))⟩,
    ⟨37, true, ((mkRat (85173) 250000))⟩,
    ⟨39, true, ((mkRat (370193) 1000000))⟩,
    ⟨49, true, ((mkRat (90323) 250000))⟩,
    ⟨345, true, ((mkRat (6787) 20000))⟩,
    ⟨347, true, ((mkRat (67323) 200000))⟩,
    ⟨357, true, ((mkRat (319363) 1000000))⟩,
    ⟨467, true, ((mkRat (82843) 250000))⟩,
    ⟨35, true, ((mkRat (190093) 1000000))⟩,
    ⟨346, true, ((mkRat (108543) 1000000))⟩,
    ⟨36, true, ((mkRat (152999) 1000000))⟩,
    ⟨367, true, ((mkRat (12153) 125000))⟩,
    ⟨134, true, ((mkRat (74213) 500000))⟩,
    ⟨489, true, ((mkRat (102989) 1000000))⟩,
    ⟨78, true, ((mkRat (2923) 20000))⟩,
    ⟨156, true, ((mkRat (134669) 1000000))⟩,
    ⟨456, true, ((mkRat (34877) 250000))⟩,
    ⟨79, true, ((mkRat (181803) 1000000))⟩,
    ⟨389, true, ((mkRat (78481) 500000))⟩,
    ⟨16, true, ((mkRat (320669) 1000000))⟩,
    ⟨38, true, ((mkRat (53869) 125000))⟩,
    ⟨37, true, ((mkRat (343223) 1000000))⟩,
    ⟨39, true, ((mkRat (185139) 500000))⟩,
    ⟨49, false, ((mkRat (308483) 500000))⟩,
    ⟨135, true, ((mkRat (320669) 1000000))⟩,
    ⟨348, true, ((mkRat (352951) 1000000))⟩,
    ⟨357, true, ((mkRat (321809) 1000000))⟩,
    ⟨458, true, ((mkRat (63147) 200000))⟩,
    ⟨459, true, ((mkRat (45337) 250000))⟩,
    ⟨346, true, ((mkRat (108741) 1000000))⟩,
    ⟨469, true, ((mkRat (59311) 500000))⟩,
    ⟨678, true, ((mkRat (3963) 40000))⟩,
    ⟨457, false, ((mkRat (694613) 1000000))⟩,
    ⟨379, true, ((mkRat (19071) 125000))⟩,
    ⟨679, true, ((mkRat (122969) 1000000))⟩,
    ⟨35, true, ((mkRat (95319) 500000))⟩,
    ⟨57, true, ((mkRat (8251) 62500))⟩,
    ⟨58, true, ((mkRat (11863) 100000))⟩,
    ⟨345, false, ((mkRat (677657) 1000000))⟩,
    ⟨567, true, ((mkRat (133449) 1000000))⟩,
    ⟨36, true, ((mkRat (153339) 1000000))⟩,
    ⟨367, true, ((mkRat (19567) 200000))⟩,
    ⟨46, true, ((mkRat (164579) 500000))⟩,
    ⟨69, true, ((mkRat (62309) 500000))⟩,
    ⟨37, true, ((mkRat (172087) 500000))⟩,
    ⟨39, true, ((mkRat (370957) 1000000))⟩,
    ⟨49, true, ((mkRat (91837) 250000))⟩,
    ⟨345, true, ((mkRat (341249) 1000000))⟩,
    ⟨347, true, ((mkRat (42321) 125000))⟩,
    ⟨357, true, ((mkRat (81071) 250000))⟩,
    ⟨467, true, ((mkRat (334591) 1000000))⟩,
    ⟨35, true, ((mkRat (9537) 50000))⟩,
    ⟨346, true, ((mkRat (13599) 125000))⟩,
    ⟨36, true, ((mkRat (15337) 100000))⟩,
    ⟨367, true, ((mkRat (3941) 40000))⟩,
    ⟨134, true, ((mkRat (74421) 500000))⟩,
    ⟨489, true, ((mkRat (5179) 50000))⟩,
    ⟨78, true, ((mkRat (29701) 200000))⟩,
    ⟨156, true, ((mkRat (26969) 200000))⟩,
    ⟨456, true, ((mkRat (139859) 1000000))⟩,
    ⟨79, true, ((mkRat (45593) 250000))⟩,
    ⟨389, true, ((mkRat (78871) 500000))⟩,
    ⟨16, true, ((mkRat (64169) 200000))⟩,
    ⟨38, true, ((mkRat (434423) 1000000))⟩,
    ⟨37, true, ((mkRat (68979) 200000))⟩,
    ⟨39, true, ((mkRat (92747) 250000))⟩,
    ⟨49, false, ((mkRat (4931) 8000))⟩,
    ⟨135, true, ((mkRat (64169) 200000))⟩,
    ⟨348, true, ((mkRat (177161) 500000))⟩,
    ⟨357, true, ((mkRat (162487) 500000))⟩,
    ⟨458, true, ((mkRat (12639) 40000))⟩,
    ⟨459, true, ((mkRat (5731) 31250))⟩,
    ⟨346, true, ((mkRat (108863) 1000000))⟩,
    ⟨469, true, ((mkRat (119201) 1000000))⟩,
    ⟨678, true, ((mkRat (6209) 62500))⟩,
    ⟨457, false, ((mkRat (27769) 40000))⟩,
    ⟨379, true, ((mkRat (76593) 500000))⟩,
    ⟨679, true, ((mkRat (7719) 62500))⟩,
    ⟨35, true, ((mkRat (11933) 62500))⟩,
    ⟨57, true, ((mkRat (33057) 250000))⟩,
    ⟨58, true, ((mkRat (14843) 125000))⟩,
    ⟨345, false, ((mkRat (677357) 1000000))⟩,
    ⟨567, true, ((mkRat (67027) 500000))⟩,
    ⟨36, true, ((mkRat (9593) 62500))⟩,
    ⟨367, true, ((mkRat (98713) 1000000))⟩,
    ⟨46, true, ((mkRat (329861) 1000000))⟩,
    ⟨69, true, ((mkRat (12473) 100000))⟩,
    ⟨37, true, ((mkRat (345201) 1000000))⟩,
    ⟨39, true, ((mkRat (185609) 500000))⟩,
    ⟨49, true, ((mkRat (23087) 62500))⟩,
    ⟨345, true, ((mkRat (170861) 500000))⟩,
    ⟨347, true, ((mkRat (169593) 500000))⟩,
    ⟨357, true, ((mkRat (325767) 1000000))⟩,
    ⟨467, true, ((mkRat (67141) 200000))⟩,
    ⟨35, true, ((mkRat (190963) 1000000))⟩,
    ⟨346, true, ((mkRat (108881) 1000000))⟩,
    ⟨36, true, ((mkRat (153499) 1000000))⟩,
    ⟨367, true, ((mkRat (49467) 500000))⟩,
    ⟨134, true, ((mkRat (29797) 200000))⟩,
    ⟨489, true, ((mkRat (5189) 50000))⟩,
    ⟨78, true, ((mkRat (148963) 1000000))⟩,
    ⟨156, true, ((mkRat (134891) 1000000))⟩,
    ⟨456, true, ((mkRat (69979) 500000))⟩,
    ⟨79, true, ((mkRat (91257) 500000))⟩,
    ⟨389, true, ((mkRat (78993) 500000))⟩,
    ⟨16, true, ((mkRat (320891) 1000000))⟩,
    ⟨38, true, ((mkRat (217897) 500000))⟩,
    ⟨37, true, ((mkRat (345433) 1000000))⟩,
    ⟨39, true, ((mkRat (371229) 1000000))⟩,
    ⟨49, false, ((mkRat (24647) 40000))⟩,
    ⟨135, true, ((mkRat (320891) 1000000))⟩,
    ⟨348, true, ((mkRat (177383) 500000))⟩,
    ⟨357, true, ((mkRat (81497) 250000))⟩,
    ⟨458, true, ((mkRat (158023) 500000))⟩,
    ⟨459, true, ((mkRat (184079) 1000000))⟩,
    ⟨346, true, ((mkRat (21781) 200000))⟩,
    ⟨469, true, ((mkRat (29849) 250000))⟩,
    ⟨678, true, ((mkRat (99397) 1000000))⟩,
    ⟨457, false, ((mkRat (694091) 1000000))⟩,
    ⟨379, true, ((mkRat (38347) 250000))⟩,
    ⟨679, true, ((mkRat (123671) 1000000))⟩,
    ⟨35, true, ((mkRat (95513) 500000))⟩,
    ⟨57, true, ((mkRat (132293) 1000000))⟩,
    ⟨58, true, ((mkRat (59391) 500000))⟩,
    ⟨345, false, ((mkRat (84657) 125000))⟩,
    ⟨567, true, ((mkRat (6713) 50000))⟩,
    ⟨36, true, ((mkRat (153539) 1000000))⟩,
    ⟨367, true, ((mkRat (24749) 250000))⟩,
    ⟨46, true, ((mkRat (3301) 10000))⟩,
    ⟨69, true, ((mkRat (3899) 31250))⟩,
    ⟨37, true, ((mkRat (69107) 200000))⟩,
    ⟨39, true, ((mkRat (371307) 1000000))⟩,
    ⟨49, true, ((mkRat (370079) 1000000))⟩,
    ⟨345, true, ((mkRat (341863) 1000000))⟩,
    ⟨347, true, ((mkRat (84847) 250000))⟩,
    ⟨357, true, ((mkRat (20391) 62500))⟩,
    ⟨467, true, ((mkRat (336067) 1000000))⟩,
    ⟨35, true, ((mkRat (95519) 500000))⟩,
    ⟨346, true, ((mkRat (108911) 1000000))⟩,
    ⟨36, true, ((mkRat (76771) 500000))⟩,
    ⟨367, true, ((mkRat (9907) 100000))⟩,
    ⟨134, true, ((mkRat (149033) 1000000))⟩,
    ⟨489, true, ((mkRat (103847) 1000000))⟩,
    ⟨78, true, ((mkRat (18643) 125000))⟩,
    ⟨156, true, ((mkRat (16863) 125000))⟩,
    ⟨456, true, ((mkRat (139989) 1000000))⟩,
    ⟨79, true, ((mkRat (45641) 250000))⟩,
    ⟨389, true, ((mkRat (158067) 1000000))⟩,
    ⟨16, true, ((mkRat (40113) 125000))⟩,
    ⟨38, true, ((mkRat (218119) 500000))⟩,
    ⟨37, true, ((mkRat (86403) 250000))⟩,
    ⟨39, true, ((mkRat (37131) 100000))⟩,
    ⟨49, false, ((mkRat (154027) 250000))⟩,
    ⟨135, true, ((mkRat (40113) 125000))⟩,
    ⟨348, true, ((mkRat (177457) 500000))⟩,
    ⟨357, true, ((mkRat (32633) 100000))⟩,
    ⟨458, true, ((mkRat (79017) 250000))⟩,
    ⟨459, true, ((mkRat (184309) 1000000))⟩,
    ⟨346, true, ((mkRat (108919) 1000000))⟩,
    ⟨469, true, ((mkRat (119461) 1000000))⟩,
    ⟨678, true, ((mkRat (99417) 1000000))⟩,
    ⟨457, false, ((mkRat (694047) 1000000))⟩,
    ⟨379, true, ((mkRat (76727) 500000))⟩,
    ⟨679, true, ((mkRat (123727) 1000000))⟩,
    ⟨35, true, ((mkRat (191059) 1000000))⟩,
    ⟨57, true, ((mkRat (26463) 200000))⟩,
    ⟨58, true, ((mkRat (23759) 200000))⟩,
    ⟨345, false, ((mkRat (338611) 500000))⟩,
    ⟨567, true, ((mkRat (16791) 125000))⟩,
    ⟨36, true, ((mkRat (38389) 250000))⟩,
    ⟨367, true, ((mkRat (99091) 1000000))⟩,
    ⟨46, true, ((mkRat (330179) 1000000))⟩,
    ⟨69, true, ((mkRat (124781) 1000000))⟩,
    ⟨37, true, ((mkRat (345647) 1000000))⟩,
    ⟨39, true, ((mkRat (371337) 1000000))⟩,
    ⟨49, true, ((mkRat (370309) 1000000))⟩,
    ⟨345, true, ((mkRat (85477) 250000))⟩,
    ⟨347, true, ((mkRat (169727) 500000))⟩,
    ⟨357, true, ((mkRat (326419) 1000000))⟩,
    ⟨467, true, ((mkRat (84047) 250000))⟩,
    ⟨35, true, ((mkRat (191063) 1000000))⟩,
    ⟨346, true, ((mkRat (108921) 1000000))⟩,
    ⟨36, true, ((mkRat (153557) 1000000))⟩,
    ⟨367, true, ((mkRat (19823) 200000))⟩,
    ⟨134, true, ((mkRat (149049) 1000000))⟩,
    ⟨489, true, ((mkRat (103869) 1000000))⟩,
    ⟨78, true, ((mkRat (74601) 500000))⟩,
    ⟨156, true, ((mkRat (33727) 250000))⟩,
    ⟨456, true, ((mkRat (139999) 1000000))⟩,
    ⟨79, true, ((mkRat (9129) 50000))⟩,
    ⟨389, true, ((mkRat (158093) 1000000))⟩,
    ⟨16, true, ((mkRat (80227) 250000))⟩,
    ⟨38, true, ((mkRat (218193) 500000))⟩,
    ⟨37, true, ((mkRat (43209) 125000))⟩,
    ⟨39, true, ((mkRat (185669) 500000))⟩,
    ⟨49, false, ((mkRat (308043) 500000))⟩,
    ⟨135, true, ((mkRat (80227) 250000))⟩,
    ⟨348, true, ((mkRat (177481) 500000))⟩,
    ⟨357, true, ((mkRat (326443) 1000000))⟩,
    ⟨458, true, ((mkRat (12643) 40000))⟩,
    ⟨459, true, ((mkRat (92193) 500000))⟩,
    ⟨346, true, ((mkRat (27231) 250000))⟩,
    ⟨469, true, ((mkRat (119483) 1000000))⟩,
    ⟨678, true, ((mkRat (3107) 31250))⟩,
    ⟨457, false, ((mkRat (694031) 1000000))⟩,
    ⟨379, true, ((mkRat (38369) 250000))⟩,
    ⟨679, true, ((mkRat (61873) 500000))⟩,
    ⟨35, true, ((mkRat (19107) 100000))⟩,
    ⟨57, true, ((mkRat (66161) 500000))⟩,
    ⟨58, true, ((mkRat (118799) 1000000))⟩,
    ⟨345, false, ((mkRat (677211) 1000000))⟩,
    ⟨567, true, ((mkRat (134351) 1000000))⟩,
    ⟨36, true, ((mkRat (153561) 1000000))⟩,
    ⟨367, true, ((mkRat (49561) 500000))⟩,
    ⟨46, true, ((mkRat (165103) 500000))⟩,
    ⟨69, true, ((mkRat (24957) 200000))⟩,
    ⟨37, true, ((mkRat (345683) 1000000))⟩,
    ⟨39, true, ((mkRat (185673) 500000))⟩,
    ⟨49, true, ((mkRat (185193) 500000))⟩,
    ⟨345, true, ((mkRat (341923) 1000000))⟩,
    ⟨347, true, ((mkRat (84869) 250000))⟩,
    ⟨357, true, ((mkRat (326473) 1000000))⟩,
    ⟨467, true, ((mkRat (336229) 1000000))⟩,
    ⟨35, true, ((mkRat (5971) 31250))⟩,
    ⟨36, true, ((mkRat (76781) 500000))⟩,
    ⟨367, true, ((mkRat (9913) 100000))⟩,
    ⟨134, true, ((mkRat (74527) 500000))⟩,
    ⟨489, true, ((mkRat (103877) 1000000))⟩,
    ⟨78, true, ((mkRat (74611) 500000))⟩,
    ⟨156, true, ((mkRat (134909) 1000000))⟩,
    ⟨456, true, ((mkRat (70001) 500000))⟩,
    ⟨79, true, ((mkRat (91293) 500000))⟩,
    ⟨389, true, ((mkRat (79051) 500000))⟩,
    ⟨16, true, ((mkRat (320909) 1000000))⟩,
    ⟨38, true, ((mkRat (218217) 500000))⟩,
    ⟨37, true, ((mkRat (86423) 250000))⟩,
    ⟨39, true, ((mkRat (371347) 1000000))⟩,
    ⟨49, false, ((mkRat (308039) 500000))⟩,
    ⟨135, true, ((mkRat (320909) 1000000))⟩,
    ⟨348, true, ((mkRat (354979) 1000000))⟩,
    ⟨357, true, ((mkRat (326481) 1000000))⟩,
    ⟨458, true, ((mkRat (316077) 1000000))⟩,
    ⟨459, true, ((mkRat (184411) 1000000))⟩,
    ⟨346, true, ((mkRat (4357) 40000))⟩,
    ⟨469, true, ((mkRat (119491) 1000000))⟩,
    ⟨678, true, ((mkRat (49713) 500000))⟩,
    ⟨457, false, ((mkRat (694027) 1000000))⟩,
    ⟨379, true, ((mkRat (38371) 250000))⟩,
    ⟨679, true, ((mkRat (15469) 125000))⟩,
    ⟨35, true, ((mkRat (95537) 500000))⟩,
    ⟨57, true, ((mkRat (33081) 250000))⟩,
    ⟨345, false, ((mkRat (677207) 1000000))⟩,
    ⟨567, true, ((mkRat (67179) 500000))⟩,
    ⟨36, true, ((mkRat (153563) 1000000))⟩,
    ⟨367, true, ((mkRat (24783) 250000))⟩,
    ⟨46, true, ((mkRat (165107) 500000))⟩,
    ⟨69, true, ((mkRat (62393) 500000))⟩,
    ⟨39, true, ((mkRat (371349) 1000000))⟩,
    ⟨49, true, ((mkRat (370411) 1000000))⟩,
    ⟨345, true, ((mkRat (341927) 1000000))⟩,
    ⟨347, true, ((mkRat (84871) 250000))⟩,
    ⟨357, true, ((mkRat (32649) 100000))⟩,
    ⟨467, true, ((mkRat (336243) 1000000))⟩,
    ⟨35, true, ((mkRat (7643) 40000))⟩,
    ⟨346, true, ((mkRat (54463) 500000))⟩,
    ⟨36, true, ((mkRat (38391) 250000))⟩,
    ⟨367, true, ((mkRat (19827) 200000))⟩,
    ⟨489, true, ((mkRat (103879) 1000000))⟩,
    ⟨78, true, ((mkRat (37307) 250000))⟩,
    ⟨156, true, ((mkRat (13491) 100000))⟩,
    ⟨456, true, ((mkRat (140003) 1000000))⟩,
    ⟨37, true, ((mkRat (345699) 1000000))⟩,
    ⟨49, false, ((mkRat (154019) 250000))⟩,
    ⟨135, true, ((mkRat (32091) 100000))⟩,
    ⟨357, true, ((mkRat (326493) 1000000))⟩,
    ⟨459, true, ((mkRat (9221) 50000))⟩,
    ⟨678, true, ((mkRat (99427) 1000000))⟩,
    ⟨379, true, ((mkRat (76743) 500000))⟩,
    ⟨679, true, ((mkRat (61877) 500000))⟩,
    ⟨345, false, ((mkRat (338603) 500000))⟩,
    ⟨567, true, ((mkRat (134361) 1000000))⟩,
    ⟨367, true, ((mkRat (1549) 15625))⟩,
    ⟨347, true, ((mkRat (169743) 500000))⟩,
    ⟨357, true, ((mkRat (326497) 1000000))⟩,
    ⟨367, true, ((mkRat (99137) 1000000))⟩,
    ⟨37, true, ((mkRat (345701) 1000000))⟩]
theorem bittt_node_rmmppppmmmmppppmEndRecords_eq : bittt_node_rmmppppmmmmppppmEndRecords = bittt_node_rmmppppmmmmppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmppppmEndArea0_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea1_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea2_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea3_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea4_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea5_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea6_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea7_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea8_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea9_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea10_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea11_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea12_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea13_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea14_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea15_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea16_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea17_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea18_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea19_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea20_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea21_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea22_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea23_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea24_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea25_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea26_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea27_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea28_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea29_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea30_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea31_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 bittt_node_rmmppppmmmmppppmEndRecords (372,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmppppmEndArea_checked :
    bittt_node_rmmppppmmmmppppmEnd.area.check .bittt bittt_node_rmmppppmmmmppppmEndInput bittt_node_rmmppppmmmmppppmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmppppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 2)] bittt_node_rmmppppmmmmppppmEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmppppmEndArea0_checked, bittt_node_rmmppppmmmmppppmEndArea1_checked, bittt_node_rmmppppmmmmppppmEndArea2_checked, bittt_node_rmmppppmmmmppppmEndArea3_checked, bittt_node_rmmppppmmmmppppmEndArea4_checked, bittt_node_rmmppppmmmmppppmEndArea5_checked, bittt_node_rmmppppmmmmppppmEndArea6_checked, bittt_node_rmmppppmmmmppppmEndArea7_checked, bittt_node_rmmppppmmmmppppmEndArea8_checked, bittt_node_rmmppppmmmmppppmEndArea9_checked, bittt_node_rmmppppmmmmppppmEndArea10_checked, bittt_node_rmmppppmmmmppppmEndArea11_checked, bittt_node_rmmppppmmmmppppmEndArea12_checked, bittt_node_rmmppppmmmmppppmEndArea13_checked, bittt_node_rmmppppmmmmppppmEndArea14_checked, bittt_node_rmmppppmmmmppppmEndArea15_checked, bittt_node_rmmppppmmmmppppmEndArea16_checked, bittt_node_rmmppppmmmmppppmEndArea17_checked, bittt_node_rmmppppmmmmppppmEndArea18_checked, bittt_node_rmmppppmmmmppppmEndArea19_checked, bittt_node_rmmppppmmmmppppmEndArea20_checked, bittt_node_rmmppppmmmmppppmEndArea21_checked, bittt_node_rmmppppmmmmppppmEndArea22_checked, bittt_node_rmmppppmmmmppppmEndArea23_checked, bittt_node_rmmppppmmmmppppmEndArea24_checked, bittt_node_rmmppppmmmmppppmEndArea25_checked, bittt_node_rmmppppmmmmppppmEndArea26_checked, bittt_node_rmmppppmmmmppppmEndArea27_checked, bittt_node_rmmppppmmmmppppmEndArea28_checked, bittt_node_rmmppppmmmmppppmEndArea29_checked, bittt_node_rmmppppmmmmppppmEndArea30_checked, bittt_node_rmmppppmmmmppppmEndArea31_checked]

theorem bittt_node_rmmppppmmmmppppmEnd_checked : bittt_node_rmmppppmmmmppppmEnd.check .bittt bittt_node_rmmppppmmmmppppmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmmmppppmEndSigns_checked bittt_node_rmmppppmmmmppppmEndArea_checked
  rw [← bittt_node_rmmppppmmmmppppmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmppppm : Branch :=
  .refine bittt_node_rmmppppmmmmppppmStage0 (.refine bittt_node_rmmppppmmmmppppmStage1 (.weighted bittt_node_rmmppppmmmmppppmEnd))

theorem bittt_node_rmmppppmmmmppppm_checked : bittt_node_rmmppppmmmmppppm.check .bittt [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmppppmStage0.check .bittt bittt_node_rmmppppmmmmppppmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) && (bittt_node_rmmppppmmmmppppmStage1.check .bittt bittt_node_rmmppppmmmmppppmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) && (bittt_node_rmmppppmmmmppppmEnd.check .bittt bittt_node_rmmppppmmmmppppmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmppppmStage0_checked, bittt_node_rmmppppmmmmppppmStage1_checked, bittt_node_rmmppppmmmmppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
