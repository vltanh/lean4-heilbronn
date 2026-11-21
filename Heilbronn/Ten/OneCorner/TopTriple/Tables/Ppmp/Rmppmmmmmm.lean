module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmmmmmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-23431057621) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-34741759443) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-38022770001) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-138798988761) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-27838422251) 500000000000)),
    .box (1, 6, 8) true ((mkRat (914430443) 250000000000)),
    .box (2, 4, 9) false ((mkRat (16522362761) 200000000000)),
    .box (2, 7, 9) true ((mkRat (550665057) 12500000000)),
    .box (3, 6, 8) false ((mkRat (39246018881) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (43097207513) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (105409) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408857) 1000000))),
    (.floor (0, 2, 8) true, ((mkRat (1076520481) 3125000000))),
    (.floor (0, 3, 4) true, ((mkRat (949828713553) 1000000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 6) false, ((mkRat (38022770001) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (279511) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (138798988761) 500000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 4) true, ((mkRat (133255108239) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (168006289) 1000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (901523) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (47605048881) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (19770835771) 20000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (11805620167) 12500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (19387068259) 20000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (45337621) 62500000))),
    (.cap (0, 7, 8) true .box, ((mkRat (10642784143) 12500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660680031341) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (581009675491) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (354581) 500000))),
    (.cap (2, 7, 8) true .box, ((mkRat (564040008139) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (4443909687) 10000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (315193078777) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (249232502833) 500000000000)))], #[⟨.relation (.fan (2, 3, 8) 9), [47, 26, 33], ⟨areaIndex (2, 3, 9), false, ((mkRat (39501) 100000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 9), [49, 26, 38], ⟨areaIndex (2, 7, 9), false, ((mkRat (378041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 7, 8, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (54683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 7, 9, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (706837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 7, 9, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (181369) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [20, 5, 23, 4, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (98793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 55, 16, 6, 39], ⟨areaIndex (3, 4, 6), true, ((mkRat (29591) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 6, 27, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (18349) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [19, 6, 28, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (154031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [28, 60, 31, 6, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (136893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [34, 2, 17, 57, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (64389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 6, 59, 4, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (4139) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [62, 9, 34, 6, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (312853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [62, 10, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (130329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [26, 13, 5, 38, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (171227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [22, 33, 26, 66, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (96371) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [34, 3, 25, 6, 21, 60, 42], ⟨areaIndex (2, 4, 7), true, ((mkRat (175713) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 7 8 9), [25, 12, 38, 58, 26, 11, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (115817) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [59, 13, 29, 9, 62, 70, 42], ⟨areaIndex (4, 6, 7), true, ((mkRat (65643) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [62, 67, 35, 56, 32, 9, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (135267) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 20, 16, 4, 55, 14, 46], ⟨areaIndex (0, 1, 6), true, ((mkRat (69481) 500000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [19, 35, 33, 69, 26, 62, 52], ⟨areaIndex (2, 3, 9), true, ((mkRat (3579) 25000))⟩⟩,
    ⟨.relation (.six 4 7 3 6 8 9), [30, 35, 37, 62, 33, 71, 52], ⟨areaIndex (3, 6, 9), true, ((mkRat (12761) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 65, 12, 9, 75, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (154549) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 38, 9, 32, 56, 35, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (285641) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 68, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (204819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [24, 58, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (284793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [65, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (39779) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [33, 42, 78], ⟨areaIndex (0, 3, 9), false, ((mkRat (646631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [45, 78, 38], ⟨areaIndex (0, 7, 9), false, ((mkRat (138401) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [74, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (8229) 25000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [20, 24, 76], ⟨areaIndex (2, 4, 9), true, ((mkRat (340549) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [33, 75, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (36011) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 68, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (282371) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 2, 3, 7, 9) true)) ⟨areaIndex (0, 2, 9), areaIndex (0, 7, 9), areaIndex (0, 2, 7), (mkRat (1023) 1000)⟩, [79, 82], ⟨areaIndex (0, 2, 7), true, ((mkRat (5227) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 55, 73, 57, 63, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (191583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [41, 59, 64, 55, 77, 32, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (58033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 8, true⟩, [81, 75, 12, 55, 56, 78], ⟨areaIndex (0, 6, 8), true, ((mkRat (1363) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 88, 11, 64, 6, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (24493) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [45, 36, 90, 11, 3, 18, 83], ⟨areaIndex (2, 3, 6), true, ((mkRat (23759) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [45, 38, 78, 77, 3, 18, 83], ⟨areaIndex (2, 3, 9), true, ((mkRat (43057) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [45, 38, 78, 77, 80, 86], ⟨areaIndex (4, 8, 9), true, ((mkRat (102687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 59, 20, 92, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (153483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [47, 33, 26, 93, 3, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (125443) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [47, 33, 26, 93, 4, 6, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (86767) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 7, true⟩, [47, 33, 26, 93, 87, 60, 45], ⟨areaIndex (0, 7, 9), false, ((mkRat (267221) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 2, 4, false⟩, [47, 33, 26, 93, 46, 48], ⟨areaIndex (2, 4, 9), false, ((mkRat (587889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 76, 24, 20, 18, 62, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (99943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 94, 35, 61, 18, 83], ⟨areaIndex (2, 3, 9), true, ((mkRat (35437) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 94, 35, 59, 100, 85], ⟨areaIndex (3, 6, 9), true, ((mkRat (69241) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [11, 12, 89], ⟨areaIndex (0, 7, 9), true, ((mkRat (151033) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [101, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (72637) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [72, 33, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (165477) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 102, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (162241) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [35, 94, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (288687) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [38, 89, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (151033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 91, 97, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (112771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 60, 80, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (182053) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 60, 80, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (373707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [13, 12, 78, 11, 98], ⟨areaIndex (0, 6, 8), true, ((mkRat (78203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 6, 62, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (152971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [104, 6, 105, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (198921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [72, 113, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (6953) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [107, 2, 17, 111, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (132833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [115, 80, 107, 6, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (339937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [115, 97, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (84461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [84, 33, 26, 118, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (29987) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 117, 12, 80, 102, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (5427) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 38, 80, 32, 110, 35, 98], ⟨areaIndex (3, 4, 8), true, ((mkRat (347377) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 119, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (104069) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [115, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (1543) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [121, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (88189) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [118, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (98307) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [118, 33, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (38187) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 119, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (76487) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [106, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (124531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 91, 95, 111, 116, 115], ⟨areaIndex (4, 6, 7), true, ((mkRat (203211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [41, 128, 109, 91, 103, 32, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (14917) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [96, 102, 12, 91, 6, 125], ⟨areaIndex (0, 4, 6), true, ((mkRat (29601) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 4, 8, true⟩, [96, 102, 12, 91, 124, 126, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (42037) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 129, 11, 131, 6, 123], ⟨areaIndex (0, 3, 6), true, ((mkRat (128821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [45, 108, 112, 11, 3, 18, 104], ⟨areaIndex (2, 3, 6), true, ((mkRat (7657) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 128, 20, 134, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (9639) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 120, 24, 20, 18, 115, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (21157) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 119, 35, 114, 18, 104], ⟨areaIndex (2, 3, 9), true, ((mkRat (50071) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 119, 35, 128, 136, 106], ⟨areaIndex (3, 6, 9), true, ((mkRat (30017) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [137, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (96571) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 23, 132], ⟨areaIndex (2, 4, 8), true, ((mkRat (79237) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 138, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (67217) 200000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [38, 130, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (38167) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 123, 124, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (11806) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 6, 115, 3, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (15817) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [139, 6, 126, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (213043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [118, 144, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (183433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [127, 2, 17, 143, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (136093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [146, 125, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (184141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [148, 122, 33, 125, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (33497) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [37, 4, 122, 20, 12, 140, 99], ⟨areaIndex (0, 6, 8), true, ((mkRat (80139) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 126, 12, 124, 138, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (187189) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 149, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (105057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [146, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (40977) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [126, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (387249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [148, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (253377) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [148, 33, 149], ⟨areaIndex (3, 4, 8), true, ((mkRat (411129) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 149, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (79997) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [141, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (16123) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 133, 135, 143, 147, 146], ⟨areaIndex (4, 6, 7), true, ((mkRat (208097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [96, 138, 12, 133, 6, 155], ⟨areaIndex (0, 4, 6), true, ((mkRat (48983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 159, 11, 160, 6, 153], ⟨areaIndex (0, 3, 6), true, ((mkRat (132539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 2, 3, false⟩, [45, 142, 150, 11, 3, 18, 139], ⟨areaIndex (2, 3, 6), true, ((mkRat (25007) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 158, 20, 162, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (154759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 151, 24, 20, 18, 146, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (21461) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 149, 35, 145, 18, 139], ⟨areaIndex (2, 3, 9), true, ((mkRat (209863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 149, 35, 158, 164, 141], ⟨areaIndex (3, 6, 9), true, ((mkRat (154033) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [165, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (395863) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 166, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (340033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 153, 154, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (765159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [167, 6, 156, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (438601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [148, 153, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (47239) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [157, 2, 17, 169, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (139121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [171, 155, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (47477) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [173, 152, 33, 155, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (34689) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 156, 12, 154, 166, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (197171) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 174, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (42157) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [171, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (169431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [156, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (104127) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [173, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (512521) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [173, 33, 174], ⟨areaIndex (3, 4, 8), true, ((mkRat (13177) 31250))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 174, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (81189) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [168, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (261) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 161, 163, 169, 172, 171], ⟨areaIndex (4, 6, 7), true, ((mkRat (212257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [96, 166, 12, 161, 6, 179], ⟨areaIndex (0, 4, 6), true, ((mkRat (124569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 183, 11, 184, 6, 177], ⟨areaIndex (0, 3, 6), true, ((mkRat (134673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 183, 11, 184, 3, 170, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (126157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 182, 20, 186, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (154941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 175, 24, 20, 18, 171, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (108179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 174, 35, 170, 18, 167], ⟨areaIndex (2, 3, 9), true, ((mkRat (42797) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 174, 35, 182, 188, 168], ⟨areaIndex (3, 6, 9), true, ((mkRat (155601) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [189, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (79997) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 190, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (341601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 177, 178, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (12073) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [191, 6, 180, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (55473) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [173, 177, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (38427) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [181, 2, 17, 193, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (28139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [195, 179, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (192713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [197, 176, 33, 179, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (140757) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 180, 12, 178, 190, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (203671) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 198, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (211067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [195, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (17261) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [180, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (427043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [197, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (257663) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [197, 33, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (42647) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 198, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (326757) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [192, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (131101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 185, 187, 193, 196, 195], ⟨areaIndex (4, 6, 7), true, ((mkRat (214729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [96, 190, 12, 185, 6, 203], ⟨areaIndex (0, 4, 6), true, ((mkRat (62871) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 207, 11, 208, 6, 201], ⟨areaIndex (0, 3, 6), true, ((mkRat (135907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 207, 11, 208, 3, 194, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (63327) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 206, 20, 210, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (155013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 199, 24, 20, 18, 195, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (54341) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 198, 35, 194, 18, 191], ⟨areaIndex (2, 3, 9), true, ((mkRat (215721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 198, 35, 206, 212, 192], ⟨areaIndex (3, 6, 9), true, ((mkRat (156321) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [213, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (401721) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 214, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (342321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 201, 202, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (97) 125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [215, 6, 204, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (446003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [197, 201, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (19387) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [205, 2, 17, 217, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (70689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [219, 203, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (194191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [221, 200, 33, 203, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (141757) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 204, 12, 202, 214, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (103103) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 222, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (26401) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [219, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (34869) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [204, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (431849) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [221, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (129201) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [221, 33, 222], ⟨areaIndex (3, 4, 8), true, ((mkRat (107237) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 222, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (327757) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [216, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (65689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 209, 211, 217, 220, 219], ⟨areaIndex (4, 6, 7), true, ((mkRat (21587) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [96, 214, 12, 209, 6, 227], ⟨areaIndex (0, 4, 6), true, ((mkRat (126409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 231, 11, 232, 6, 225], ⟨areaIndex (0, 3, 6), true, ((mkRat (136597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 231, 11, 232, 3, 218, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (126867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 230, 20, 234, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (77523) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 223, 24, 20, 18, 219, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (27239) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 222, 35, 218, 18, 215], ⟨areaIndex (2, 3, 9), true, ((mkRat (216459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 222, 35, 230, 236, 216], ⟨areaIndex (3, 6, 9), true, ((mkRat (78339) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [237, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (402459) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 238, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (171339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 225, 226, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (777671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [239, 6, 228, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (446989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [221, 225, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (97407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [229, 2, 17, 241, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (141721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [243, 227, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (19499) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [245, 224, 33, 227, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (142289) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 228, 12, 226, 238, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (207409) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 246, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (211283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [243, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (175289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [228, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (434327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [245, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (517603) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [245, 33, 246], ⟨areaIndex (3, 4, 8), true, ((mkRat (430279) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 246, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (328289) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [240, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (26303) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 233, 235, 241, 244, 243], ⟨areaIndex (4, 6, 7), true, ((mkRat (43291) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [96, 238, 12, 233, 6, 251], ⟨areaIndex (0, 4, 6), true, ((mkRat (6339) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 255, 11, 256, 6, 249], ⟨areaIndex (0, 3, 6), true, ((mkRat (68489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [43, 255, 11, 256, 3, 242, 18], ⟨areaIndex (2, 3, 6), true, ((mkRat (126961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 254, 20, 258, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (155063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 247, 24, 20, 18, 243, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (54553) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 246, 35, 242, 18, 239], ⟨areaIndex (2, 3, 9), true, ((mkRat (216781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 246, 35, 254, 260, 240], ⟨areaIndex (3, 6, 9), true, ((mkRat (31373) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [261, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (402781) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 262, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (68573) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 249, 250, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (778563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [263, 6, 252, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (111861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [245, 249, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (195329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [253, 2, 17, 265, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (141903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [267, 251, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (97713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [269, 248, 33, 251, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (71289) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 252, 12, 250, 262, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (208037) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 270, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (211323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [267, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (43951) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [252, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (217829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [269, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (518039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [269, 33, 270], ⟨areaIndex (3, 4, 8), true, ((mkRat (107751) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [264, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (131587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [39, 16, 257, 259, 265, 268, 267], ⟨areaIndex (4, 6, 7), true, ((mkRat (216769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [96, 262, 12, 257, 6, 275], ⟨areaIndex (0, 4, 6), true, ((mkRat (25397) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [43, 278, 11, 279, 6, 273], ⟨areaIndex (0, 3, 6), true, ((mkRat (137187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 271, 24, 20, 18, 267, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (109187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 270, 35, 266, 18, 263], ⟨areaIndex (2, 3, 9), true, ((mkRat (108463) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 270, 35, 277, 281, 264], ⟨areaIndex (3, 6, 9), true, ((mkRat (39241) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [282, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (201463) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 283, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (85741) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 280, 275, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (127071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 273, 274, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (759033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [284, 6, 276, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (447661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [269, 273, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (195611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [289, 275, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (12229) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [290, 272, 33, 275, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (28547) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 8), [6, 37, 276, 12, 274, 283, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (1667) 8000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 38, 274, 32, 287, 35, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (158189) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 291, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (105673) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [289, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (88043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [276, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (436383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [290, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (518277) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [290, 33, 291], ⟨areaIndex (3, 4, 8), true, ((mkRat (431399) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [285, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (1053) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [41, 299, 286, 280, 293, 32, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (61371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 4, 8, true⟩, [96, 283, 12, 280, 296, 298, 291], ⟨areaIndex (4, 6, 8), true, ((mkRat (259023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [99, 292, 24, 20, 18, 289, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (6827) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 38, 291, 35, 6, 295, 287], ⟨areaIndex (0, 3, 9), true, ((mkRat (429207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 38, 291, 35, 288, 18, 284], ⟨areaIndex (2, 3, 9), true, ((mkRat (216993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [52, 38, 291, 35, 299, 302, 285], ⟨areaIndex (3, 6, 9), true, ((mkRat (157017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [96, 305, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (188599) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [304, 26, 33], ⟨areaIndex (2, 3, 8), true, ((mkRat (402993) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 23, 301], ⟨areaIndex (2, 4, 8), true, ((mkRat (445023) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [33, 305, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (343017) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [38, 300, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (154371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 13, 295, 296, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (759291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [307, 6, 298, 3, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (55971) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [290, 295, 32, 6, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (97883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [313, 297, 35, 6, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (39159) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [314, 294, 33, 297, 96], ⟨areaIndex (4, 8, 9), true, ((mkRat (71411) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 315, 6, 26, 4, 33, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (105679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [312, 40, 41], ⟨areaIndex (0, 2, 4), false, ((mkRat (365597) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [313, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (176241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [298, 6, 42], ⟨areaIndex (0, 4, 8), true, ((mkRat (218389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [314, 6, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (64801) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [314, 33, 315], ⟨areaIndex (3, 4, 8), true, ((mkRat (431617) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [35, 315, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (164411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [42, 33, 316, 303, 6, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (333709) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 317 (0, 2, 4) true, [((mkRat (365597) 500000), []), (-1, [1])]⟩,
    ⟨.endpoint 13 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 319 (0, 4, 8) false, [((mkRat (-218389) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 307 (2, 3, 8) true, [((mkRat (-402993) 1000000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 308 (2, 4, 8) false, [((mkRat (-445023) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 313 (3, 4, 7) false, [((mkRat (-597883) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 321 (3, 4, 8) false, [((mkRat (-1431617) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 322 (4, 7, 8) true, [((mkRat (-164411) 500000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 310 (6, 7, 8) true, [((mkRat (-154371) 500000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 32 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 315 (4, 8, 9) false, [((mkRat (-71411) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 314 (3, 4, 9) false, [((mkRat (-239159) 200000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 316 (0, 8, 9) false, [((mkRat (-105679) 500000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 16 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 20 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 26 (2, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 11]), (1, [1, 13]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 306 (0, 3, 6) true, [((mkRat (188599) 500000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 309 (3, 6, 8) false, [((mkRat (-343017) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2867) 5000), (mkRat (413) 625)), ⟨.record 31, (mkRat (93) 1000)⟩, ⟨.record 322, (mkRat (164411) 500000)⟩, ⟨.record 319, (mkRat (218389) 500000)⟩, ⟨.record 318, (mkRat (176241) 1000000)⟩, ⟨.record 50, (mkRat (4443909687) 10000000000)⟩, ⟨.record 6, (mkRat (949828713553) 1000000000000)⟩, ⟨.record 43, (mkRat (19387068259) 20000000000)⟩⟩, false, ⟨.record 41, (mkRat (19770835771) 20000000000)⟩⟩, [((mkRat (-236882881) 100000000), []), ((mkRat (236882881) 100000000), [2, 3]), ((mkRat (-19770835771) 20000000000), [2, 8]), ((mkRat (-236882881) 100000000), [3, 9]), ((mkRat (236882881) 100000000), [8]), ((mkRat (19770835771) 20000000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (2099) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 318, (mkRat (176241) 1000000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 35, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (949828713553) 1000000000000)⟩, ⟨.record 96, (mkRat (125443) 200000)⟩, ⟨.record 320, (mkRat (64801) 125000)⟩, ⟨.record 323, (mkRat (333709) 1000000)⟩⟩, true, ⟨.record 41, (mkRat (19770835771) 20000000000)⟩⟩, [((mkRat (-1382689873553) 1000000000000), []), ((mkRat (1382689873553) 1000000000000), [2, 3]), ((mkRat (-1382689873553) 1000000000000), [2, 12]), ((mkRat (-19770835771) 20000000000), [3, 13]), ((mkRat (19770835771) 20000000000), [12]), ((mkRat (1382689873553) 1000000000000), [13])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 311 (0, 3, 8) true, [((mkRat (-759291) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 35 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 23 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 24 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 37 (6, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [6, 13]), (1, [7, 10]), (-1, [7, 12]), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 1, false, ((mkRat (365597) 500000))⟩,
    ⟨1, 8, true, ((mkRat (842577) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (842577) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (523689) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (123719) 200000))⟩,
    ⟨4, 10, true, ((mkRat (548173) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (316913) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (82341) 250000))⟩,
    ⟨7, 10, true, ((mkRat (588703) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (134081) 250000))⟩,
    ⟨8, 10, true, ((mkRat (593463) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (639297) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (781301) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (159721) 200000))⟩,
    ⟨12, 12, true, ((mkRat (131651) 250000))⟩,
    ⟨12, 13, true, ((mkRat (546161) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (198649) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (133871) 250000))⟩,
    ⟨15, 7, false, ((mkRat (296153) 500000))⟩,
    ⟨16, 6, true, ((mkRat (20049) 62500))⟩,
    ⟨17, 12, true, ((mkRat (602681) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (104523) 200000))⟩,
    ⟨19, 6, false, ((mkRat (59563) 100000))⟩,
    ⟨20, 8, true, ((mkRat (859911) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (557889) 1000000))⟩,
    ⟨22, 2, true, ((mkRat (7517) 50000))⟩,
    ⟨23, 11, true, ((mkRat (13258) 15625))⟩,
    ⟨1, 8, true, ((mkRat (177893) 200000))⟩,
    ⟨1, 9, false, ((mkRat (257809) 500000))⟩,
    ⟨1, 11, true, ((mkRat (177893) 200000))⟩,
    ⟨3, 1, false, ((mkRat (598051) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (57807) 62500))⟩,
    ⟨5, 9, true, ((mkRat (379101) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (3727) 5000))⟩,
    ⟨7, 10, true, ((mkRat (611137) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (21581) 100000))⟩,
    ⟨8, 9, false, ((mkRat (30501) 62500))⟩,
    ⟨8, 10, true, ((mkRat (31637) 50000))⟩,
    ⟨8, 11, true, ((mkRat (914877) 1000000))⟩,
    ⟨24, 0, false, ((mkRat (217217) 250000))⟩,
    ⟨10, 9, true, ((mkRat (48051) 125000))⟩,
    ⟨10, 12, false, ((mkRat (724589) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (777623) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (629573) 1000000))⟩,
    ⟨25, 13, true, ((mkRat (647643) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (216311) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (621147) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (342089) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (291029) 500000))⟩,
    ⟨27, 6, false, ((mkRat (281749) 500000))⟩,
    ⟨17, 12, true, ((mkRat (646853) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (505373) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (184557) 1000000))⟩,
    ⟨22, 2, true, ((mkRat (31101) 200000))⟩,
    ⟨1, 8, true, ((mkRat (93723) 100000))⟩,
    ⟨1, 9, false, ((mkRat (483611) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (93723) 100000))⟩,
    ⟨29, 0, true, ((mkRat (503909) 1000000))⟩,
    ⟨29, 3, true, ((mkRat (21407) 200000))⟩,
    ⟨3, 1, false, ((mkRat (147607) 250000))⟩,
    ⟨5, 8, true, ((mkRat (964821) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (408731) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (179139) 250000))⟩,
    ⟨8, 3, false, ((mkRat (160427) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (115131) 250000))⟩,
    ⟨8, 10, true, ((mkRat (165791) 250000))⟩,
    ⟨8, 11, true, ((mkRat (963197) 1000000))⟩,
    ⟨24, 0, false, ((mkRat (213471) 250000))⟩,
    ⟨10, 2, false, ((mkRat (98589) 500000))⟩,
    ⟨10, 8, true, ((mkRat (60631) 62500))⟩,
    ⟨10, 9, true, ((mkRat (418851) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (695101) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (382841) 500000))⟩,
    ⟨12, 13, true, ((mkRat (331559) 500000))⟩,
    ⟨25, 13, true, ((mkRat (711777) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (59071) 250000))⟩,
    ⟨14, 10, false, ((mkRat (169907) 250000))⟩,
    ⟨14, 11, true, ((mkRat (983141) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (341691) 500000))⟩,
    ⟨14, 13, false, ((mkRat (91181) 125000))⟩,
    ⟨16, 6, true, ((mkRat (87331) 250000))⟩,
    ⟨26, 6, false, ((mkRat (135627) 250000))⟩,
    ⟨27, 6, false, ((mkRat (267727) 500000))⟩,
    ⟨17, 1, false, ((mkRat (56413) 125000))⟩,
    ⟨18, 7, false, ((mkRat (241389) 500000))⟩,
    ⟨30, 6, false, ((mkRat (212561) 500000))⟩],
    [((mkRat (503909) 1000000), (mkRat (213471) 250000)), ((mkRat (408857) 1000000), (mkRat (56413) 125000)), ((mkRat (31101) 200000), (mkRat (98589) 500000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87331) 250000), (mkRat (212561) 500000)), ((mkRat (59071) 250000), (mkRat (241389) 500000)), ((mkRat (60631) 62500), 1), ((mkRat (418851) 1000000), (mkRat (115131) 250000)), ((mkRat (165791) 250000), (mkRat (169907) 250000)), ((mkRat (983141) 1000000), 1), ((mkRat (341691) 500000), (mkRat (695101) 1000000)), ((mkRat (711777) 1000000), (mkRat (91181) 125000))]⟩⟩

def ppmp_node_rmppmmmmmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-38114823571) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-287359187511) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-135936686897) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-70794855713) 125000000000)),
    .box (0, 7, 9) true ((mkRat (-92595331917) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-214675313557) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-76668514923) 250000000000)),
    .box (1, 6, 7) true ((mkRat (31321857) 2000000000)),
    .box (1, 6, 8) true ((mkRat (-45355139413) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-43526913137) 500000000000)),
    .box (1, 7, 9) true ((mkRat (-791925897) 6250000000)),
    .box (1, 8, 9) false ((mkRat (-85426691339) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-439117558429) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-15640171627) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-64247460939) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-177816237957) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-102702771561) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-261538194579) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-7767705761) 40000000000)),
    .box (6, 7, 9) true ((mkRat (-65272909533) 500000000000)),
    .box (6, 8, 9) false ((mkRat (-830559417) 12500000000))],
   .capacity (0, 2, 3) true [] ((mkRat (5561701257) 62500000000))⟩

def ppmp_node_rmppmmmmmmStage0Input : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]

def ppmp_node_rmppmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))))

def ppmp_node_rmppmmmmmmStage0SignData1 : List SignStep := (ppmp_node_rmppmmmmmmStage0.signs.drop 0).take 8
def ppmp_node_rmppmmmmmmStage0Facts1 : List SFact := ppmp_node_rmppmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmmStage0Facts0
theorem ppmp_node_rmppmmmmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts0 ppmp_node_rmppmmmmmmStage0SignData1 = some ppmp_node_rmppmmmmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0SignData2 : List SignStep := (ppmp_node_rmppmmmmmmStage0.signs.drop 8).take 8
def ppmp_node_rmppmmmmmmStage0Facts2 : List SFact := ppmp_node_rmppmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmmStage0Facts1
theorem ppmp_node_rmppmmmmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts1 ppmp_node_rmppmmmmmmStage0SignData2 = some ppmp_node_rmppmmmmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0SignData3 : List SignStep := (ppmp_node_rmppmmmmmmStage0.signs.drop 16).take 5
def ppmp_node_rmppmmmmmmStage0Facts3 : List SFact := ppmp_node_rmppmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmmStage0Facts2
theorem ppmp_node_rmppmmmmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts2 ppmp_node_rmppmmmmmmStage0SignData3 = some ppmp_node_rmppmmmmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts0 ppmp_node_rmppmmmmmmStage0.signs = some ppmp_node_rmppmmmmmmStage0Facts3 := by
  let chunks := ppmp_node_rmppmmmmmmStage0SignData1 ++ (ppmp_node_rmppmmmmmmStage0SignData2 ++ (ppmp_node_rmppmmmmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmppmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts0 steps = some ppmp_node_rmppmmmmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmmmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmppmmmmmmStage0Signs2_checked (ppmp_node_rmppmmmmmmStage0Signs3_checked)))

theorem ppmp_node_rmppmmmmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Seeds_checked : ppmp_node_rmppmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmmStage0Seeds0_checked, ppmp_node_rmppmmmmmmStage0Seeds1_checked, ppmp_node_rmppmmmmmmStage0Seeds2_checked, ppmp_node_rmppmmmmmmStage0Seeds3_checked, ppmp_node_rmppmmmmmmStage0Seeds4_checked, ppmp_node_rmppmmmmmmStage0Seeds5_checked, ppmp_node_rmppmmmmmmStage0Seeds6_checked]

def ppmp_node_rmppmmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (43097207513) 250000000000))⟩,
    ⟨13, true, ((mkRat (105409) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408857) 1000000))⟩,
    ⟨28, true, ((mkRat (1076520481) 3125000000))⟩,
    ⟨34, true, ((mkRat (949828713553) 1000000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (38022770001) 200000000000))⟩,
    ⟨48, true, ((mkRat (279511) 1000000))⟩,
    ⟨49, true, ((mkRat (138798988761) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨124, true, ((mkRat (133255108239) 1000000000000))⟩,
    ⟨134, true, ((mkRat (168006289) 1000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (901523) 1000000))⟩,
    ⟨23, false, ((mkRat (47605048881) 250000000000))⟩,
    ⟨34, false, ((mkRat (19770835771) 20000000000))⟩,
    ⟨38, false, ((mkRat (11805620167) 12500000000))⟩,
    ⟨47, false, ((mkRat (19387068259) 20000000000))⟩,
    ⟨48, false, ((mkRat (45337621) 62500000))⟩,
    ⟨78, false, ((mkRat (10642784143) 12500000000))⟩,
    ⟨234, false, ((mkRat (660680031341) 1000000000000))⟩,
    ⟨238, false, ((mkRat (581009675491) 1000000000000))⟩,
    ⟨248, false, ((mkRat (354581) 500000))⟩,
    ⟨278, false, ((mkRat (564040008139) 1000000000000))⟩,
    ⟨347, false, ((mkRat (4443909687) 10000000000))⟩,
    ⟨348, false, ((mkRat (315193078777) 500000000000))⟩,
    ⟨478, false, ((mkRat (249232502833) 500000000000))⟩,
    ⟨239, false, ((mkRat (39501) 100000))⟩,
    ⟨279, false, ((mkRat (378041) 1000000))⟩,
    ⟨36, true, ((mkRat (54683) 500000))⟩,
    ⟨38, true, ((mkRat (706837) 1000000))⟩,
    ⟨47, true, ((mkRat (181369) 250000))⟩,
    ⟨26, true, ((mkRat (98793) 1000000))⟩,
    ⟨346, true, ((mkRat (29591) 250000))⟩,
    ⟨37, true, ((mkRat (18349) 125000))⟩,
    ⟨234, true, ((mkRat (154031) 500000))⟩,
    ⟨347, true, ((mkRat (136893) 1000000))⟩,
    ⟨147, true, ((mkRat (64389) 500000))⟩,
    ⟨46, true, ((mkRat (4139) 20000))⟩,
    ⟨348, true, ((mkRat (312853) 1000000))⟩,
    ⟨349, true, ((mkRat (130329) 1000000))⟩,
    ⟨89, true, ((mkRat (171227) 1000000))⟩,
    ⟨489, true, ((mkRat (96371) 1000000))⟩,
    ⟨247, true, ((mkRat (175713) 500000))⟩,
    ⟨68, true, ((mkRat (115817) 1000000))⟩,
    ⟨467, true, ((mkRat (65643) 500000))⟩,
    ⟨349, true, ((mkRat (135267) 1000000))⟩,
    ⟨16, true, ((mkRat (69481) 500000))⟩,
    ⟨239, true, ((mkRat (3579) 25000))⟩,
    ⟨369, true, ((mkRat (12761) 125000))⟩,
    ⟨469, true, ((mkRat (154549) 1000000))⟩,
    ⟨79, true, ((mkRat (285641) 1000000))⟩,
    ⟨89, true, ((mkRat (204819) 1000000))⟩,
    ⟨29, true, ((mkRat (284793) 1000000))⟩,
    ⟨48, true, ((mkRat (39779) 125000))⟩,
    ⟨39, false, ((mkRat (646631) 1000000))⟩,
    ⟨79, false, ((mkRat (138401) 250000))⟩,
    ⟨238, true, ((mkRat (8229) 25000))⟩,
    ⟨249, true, ((mkRat (340549) 1000000))⟩,
    ⟨368, true, ((mkRat (36011) 125000))⟩,
    ⟨478, true, ((mkRat (282371) 1000000))⟩,
    ⟨27, true, ((mkRat (5227) 40000))⟩,
    ⟨467, true, ((mkRat (191583) 1000000))⟩,
    ⟨679, true, ((mkRat (58033) 500000))⟩,
    ⟨68, true, ((mkRat (1363) 10000))⟩,
    ⟨36, true, ((mkRat (24493) 200000))⟩,
    ⟨236, true, ((mkRat (23759) 200000))⟩,
    ⟨239, true, ((mkRat (43057) 250000))⟩,
    ⟨489, true, ((mkRat (102687) 1000000))⟩,
    ⟨16, true, ((mkRat (153483) 1000000))⟩,
    ⟨39, false, ((mkRat (125443) 200000))⟩,
    ⟨49, true, ((mkRat (86767) 200000))⟩,
    ⟨79, false, ((mkRat (267221) 500000))⟩,
    ⟨249, false, ((mkRat (587889) 1000000))⟩,
    ⟨367, true, ((mkRat (99943) 1000000))⟩,
    ⟨239, true, ((mkRat (35437) 200000))⟩,
    ⟨369, true, ((mkRat (69241) 500000))⟩,
    ⟨79, true, ((mkRat (151033) 500000))⟩,
    ⟨238, true, ((mkRat (72637) 200000))⟩,
    ⟨348, true, ((mkRat (165477) 500000))⟩,
    ⟨368, true, ((mkRat (162241) 500000))⟩,
    ⟨478, true, ((mkRat (288687) 1000000))⟩,
    ⟨678, true, ((mkRat (151033) 500000))⟩,
    ⟨46, true, ((mkRat (112771) 500000))⟩,
    ⟨38, true, ((mkRat (182053) 250000))⟩,
    ⟨47, true, ((mkRat (373707) 500000))⟩,
    ⟨68, true, ((mkRat (78203) 500000))⟩,
    ⟨37, true, ((mkRat (152971) 1000000))⟩,
    ⟨234, true, ((mkRat (198921) 500000))⟩,
    ⟨347, true, ((mkRat (6953) 40000))⟩,
    ⟨147, true, ((mkRat (132833) 1000000))⟩,
    ⟨348, true, ((mkRat (339937) 1000000))⟩,
    ⟨349, true, ((mkRat (84461) 500000))⟩,
    ⟨489, true, ((mkRat (29987) 250000))⟩,
    ⟨469, true, ((mkRat (5427) 31250))⟩,
    ⟨348, true, ((mkRat (347377) 1000000))⟩,
    ⟨89, true, ((mkRat (104069) 500000))⟩,
    ⟨37, true, ((mkRat (1543) 10000))⟩,
    ⟨48, true, ((mkRat (88189) 250000))⟩,
    ⟨49, true, ((mkRat (98307) 200000))⟩,
    ⟨348, true, ((mkRat (38187) 100000))⟩,
    ⟨478, true, ((mkRat (76487) 250000))⟩,
    ⟨346, true, ((mkRat (124531) 1000000))⟩,
    ⟨467, true, ((mkRat (203211) 1000000))⟩,
    ⟨679, true, ((mkRat (14917) 125000))⟩,
    ⟨46, true, ((mkRat (29601) 125000))⟩,
    ⟨468, true, ((mkRat (42037) 200000))⟩,
    ⟨36, true, ((mkRat (128821) 1000000))⟩,
    ⟨236, true, ((mkRat (7657) 62500))⟩,
    ⟨16, true, ((mkRat (9639) 62500))⟩,
    ⟨367, true, ((mkRat (21157) 200000))⟩,
    ⟨239, true, ((mkRat (50071) 250000))⟩,
    ⟨369, true, ((mkRat (30017) 200000))⟩,
    ⟨238, true, ((mkRat (96571) 250000))⟩,
    ⟨248, true, ((mkRat (79237) 200000))⟩,
    ⟨368, true, ((mkRat (67217) 200000))⟩,
    ⟨678, true, ((mkRat (38167) 125000))⟩,
    ⟨47, true, ((mkRat (11806) 15625))⟩,
    ⟨37, true, ((mkRat (15817) 100000))⟩,
    ⟨234, true, ((mkRat (213043) 500000))⟩,
    ⟨347, true, ((mkRat (183433) 1000000))⟩,
    ⟨147, true, ((mkRat (136093) 1000000))⟩,
    ⟨349, true, ((mkRat (184141) 1000000))⟩,
    ⟨489, true, ((mkRat (33497) 250000))⟩,
    ⟨68, true, ((mkRat (80139) 500000))⟩,
    ⟨469, true, ((mkRat (187189) 1000000))⟩,
    ⟨89, true, ((mkRat (105057) 500000))⟩,
    ⟨37, true, ((mkRat (40977) 250000))⟩,
    ⟨48, true, ((mkRat (387249) 1000000))⟩,
    ⟨49, true, ((mkRat (253377) 500000))⟩,
    ⟨348, true, ((mkRat (411129) 1000000))⟩,
    ⟨478, true, ((mkRat (79997) 250000))⟩,
    ⟨346, true, ((mkRat (16123) 125000))⟩,
    ⟨467, true, ((mkRat (208097) 1000000))⟩,
    ⟨46, true, ((mkRat (48983) 200000))⟩,
    ⟨36, true, ((mkRat (132539) 1000000))⟩,
    ⟨236, true, ((mkRat (25007) 200000))⟩,
    ⟨16, true, ((mkRat (154759) 1000000))⟩,
    ⟨367, true, ((mkRat (21461) 200000))⟩,
    ⟨239, true, ((mkRat (209863) 1000000))⟩,
    ⟨369, true, ((mkRat (154033) 1000000))⟩,
    ⟨238, true, ((mkRat (395863) 1000000))⟩,
    ⟨368, true, ((mkRat (340033) 1000000))⟩,
    ⟨47, true, ((mkRat (765159) 1000000))⟩,
    ⟨234, true, ((mkRat (438601) 1000000))⟩,
    ⟨347, true, ((mkRat (47239) 250000))⟩,
    ⟨147, true, ((mkRat (139121) 1000000))⟩,
    ⟨349, true, ((mkRat (47477) 250000))⟩,
    ⟨489, true, ((mkRat (34689) 250000))⟩,
    ⟨469, true, ((mkRat (197171) 1000000))⟩,
    ⟨89, true, ((mkRat (42157) 200000))⟩,
    ⟨37, true, ((mkRat (169431) 1000000))⟩,
    ⟨48, true, ((mkRat (104127) 250000))⟩,
    ⟨49, true, ((mkRat (512521) 1000000))⟩,
    ⟨348, true, ((mkRat (13177) 31250))⟩,
    ⟨478, true, ((mkRat (81189) 250000))⟩,
    ⟨346, true, ((mkRat (261) 2000))⟩,
    ⟨467, true, ((mkRat (212257) 1000000))⟩,
    ⟨46, true, ((mkRat (124569) 500000))⟩,
    ⟨36, true, ((mkRat (134673) 1000000))⟩,
    ⟨236, true, ((mkRat (126157) 1000000))⟩,
    ⟨16, true, ((mkRat (154941) 1000000))⟩,
    ⟨367, true, ((mkRat (108179) 1000000))⟩,
    ⟨239, true, ((mkRat (42797) 200000))⟩,
    ⟨369, true, ((mkRat (155601) 1000000))⟩,
    ⟨238, true, ((mkRat (79997) 200000))⟩,
    ⟨368, true, ((mkRat (341601) 1000000))⟩,
    ⟨47, true, ((mkRat (12073) 15625))⟩,
    ⟨234, true, ((mkRat (55473) 125000))⟩,
    ⟨347, true, ((mkRat (38427) 200000))⟩,
    ⟨147, true, ((mkRat (28139) 200000))⟩,
    ⟨349, true, ((mkRat (192713) 1000000))⟩,
    ⟨489, true, ((mkRat (140757) 1000000))⟩,
    ⟨469, true, ((mkRat (203671) 1000000))⟩,
    ⟨89, true, ((mkRat (211067) 1000000))⟩,
    ⟨37, true, ((mkRat (17261) 100000))⟩,
    ⟨48, true, ((mkRat (427043) 1000000))⟩,
    ⟨49, true, ((mkRat (257663) 500000))⟩,
    ⟨348, true, ((mkRat (42647) 100000))⟩,
    ⟨478, true, ((mkRat (326757) 1000000))⟩,
    ⟨346, true, ((mkRat (131101) 1000000))⟩,
    ⟨467, true, ((mkRat (214729) 1000000))⟩,
    ⟨46, true, ((mkRat (62871) 250000))⟩,
    ⟨36, true, ((mkRat (135907) 1000000))⟩,
    ⟨236, true, ((mkRat (63327) 500000))⟩,
    ⟨16, true, ((mkRat (155013) 1000000))⟩,
    ⟨367, true, ((mkRat (54341) 500000))⟩,
    ⟨239, true, ((mkRat (215721) 1000000))⟩,
    ⟨369, true, ((mkRat (156321) 1000000))⟩,
    ⟨238, true, ((mkRat (401721) 1000000))⟩,
    ⟨368, true, ((mkRat (342321) 1000000))⟩,
    ⟨47, true, ((mkRat (97) 125))⟩,
    ⟨234, true, ((mkRat (446003) 1000000))⟩,
    ⟨347, true, ((mkRat (19387) 100000))⟩,
    ⟨147, true, ((mkRat (70689) 500000))⟩,
    ⟨349, true, ((mkRat (194191) 1000000))⟩,
    ⟨489, true, ((mkRat (141757) 1000000))⟩,
    ⟨469, true, ((mkRat (103103) 500000))⟩,
    ⟨89, true, ((mkRat (26401) 125000))⟩,
    ⟨37, true, ((mkRat (34869) 200000))⟩,
    ⟨48, true, ((mkRat (431849) 1000000))⟩,
    ⟨49, true, ((mkRat (129201) 250000))⟩,
    ⟨348, true, ((mkRat (107237) 250000))⟩,
    ⟨478, true, ((mkRat (327757) 1000000))⟩,
    ⟨346, true, ((mkRat (65689) 500000))⟩,
    ⟨467, true, ((mkRat (21587) 100000))⟩,
    ⟨46, true, ((mkRat (126409) 500000))⟩,
    ⟨36, true, ((mkRat (136597) 1000000))⟩,
    ⟨236, true, ((mkRat (126867) 1000000))⟩,
    ⟨16, true, ((mkRat (77523) 500000))⟩,
    ⟨367, true, ((mkRat (27239) 250000))⟩,
    ⟨239, true, ((mkRat (216459) 1000000))⟩,
    ⟨369, true, ((mkRat (78339) 500000))⟩,
    ⟨238, true, ((mkRat (402459) 1000000))⟩,
    ⟨368, true, ((mkRat (171339) 500000))⟩,
    ⟨47, true, ((mkRat (777671) 1000000))⟩,
    ⟨234, true, ((mkRat (446989) 1000000))⟩,
    ⟨347, true, ((mkRat (97407) 500000))⟩,
    ⟨147, true, ((mkRat (141721) 1000000))⟩,
    ⟨349, true, ((mkRat (19499) 100000))⟩,
    ⟨489, true, ((mkRat (142289) 1000000))⟩,
    ⟨469, true, ((mkRat (207409) 1000000))⟩,
    ⟨89, true, ((mkRat (211283) 1000000))⟩,
    ⟨37, true, ((mkRat (175289) 1000000))⟩,
    ⟨48, true, ((mkRat (434327) 1000000))⟩,
    ⟨49, true, ((mkRat (517603) 1000000))⟩,
    ⟨348, true, ((mkRat (430279) 1000000))⟩,
    ⟨478, true, ((mkRat (328289) 1000000))⟩,
    ⟨346, true, ((mkRat (26303) 200000))⟩,
    ⟨467, true, ((mkRat (43291) 200000))⟩,
    ⟨46, true, ((mkRat (6339) 25000))⟩,
    ⟨36, true, ((mkRat (68489) 500000))⟩,
    ⟨236, true, ((mkRat (126961) 1000000))⟩,
    ⟨16, true, ((mkRat (155063) 1000000))⟩,
    ⟨367, true, ((mkRat (54553) 500000))⟩,
    ⟨239, true, ((mkRat (216781) 1000000))⟩,
    ⟨369, true, ((mkRat (31373) 200000))⟩,
    ⟨238, true, ((mkRat (402781) 1000000))⟩,
    ⟨368, true, ((mkRat (68573) 200000))⟩,
    ⟨47, true, ((mkRat (778563) 1000000))⟩,
    ⟨234, true, ((mkRat (111861) 250000))⟩,
    ⟨347, true, ((mkRat (195329) 1000000))⟩,
    ⟨147, true, ((mkRat (141903) 1000000))⟩,
    ⟨349, true, ((mkRat (97713) 500000))⟩,
    ⟨489, true, ((mkRat (71289) 500000))⟩,
    ⟨469, true, ((mkRat (208037) 1000000))⟩,
    ⟨89, true, ((mkRat (211323) 1000000))⟩,
    ⟨37, true, ((mkRat (43951) 250000))⟩,
    ⟨48, true, ((mkRat (217829) 500000))⟩,
    ⟨49, true, ((mkRat (518039) 1000000))⟩,
    ⟨348, true, ((mkRat (107751) 250000))⟩,
    ⟨346, true, ((mkRat (131587) 1000000))⟩,
    ⟨467, true, ((mkRat (216769) 1000000))⟩,
    ⟨46, true, ((mkRat (25397) 100000))⟩,
    ⟨36, true, ((mkRat (137187) 1000000))⟩,
    ⟨367, true, ((mkRat (109187) 1000000))⟩,
    ⟨239, true, ((mkRat (108463) 500000))⟩,
    ⟨369, true, ((mkRat (39241) 250000))⟩,
    ⟨238, true, ((mkRat (201463) 500000))⟩,
    ⟨368, true, ((mkRat (85741) 250000))⟩,
    ⟨46, true, ((mkRat (127071) 500000))⟩,
    ⟨38, true, ((mkRat (759033) 1000000))⟩,
    ⟨234, true, ((mkRat (447661) 1000000))⟩,
    ⟨347, true, ((mkRat (195611) 1000000))⟩,
    ⟨349, true, ((mkRat (12229) 62500))⟩,
    ⟨489, true, ((mkRat (28547) 200000))⟩,
    ⟨469, true, ((mkRat (1667) 8000))⟩,
    ⟨79, true, ((mkRat (158189) 500000))⟩,
    ⟨89, true, ((mkRat (105673) 500000))⟩,
    ⟨37, true, ((mkRat (88043) 500000))⟩,
    ⟨48, true, ((mkRat (436383) 1000000))⟩,
    ⟨49, true, ((mkRat (518277) 1000000))⟩,
    ⟨348, true, ((mkRat (431399) 1000000))⟩,
    ⟨346, true, ((mkRat (1053) 8000))⟩,
    ⟨679, true, ((mkRat (61371) 500000))⟩,
    ⟨468, true, ((mkRat (259023) 1000000))⟩,
    ⟨367, true, ((mkRat (6827) 62500))⟩,
    ⟨39, true, ((mkRat (429207) 1000000))⟩,
    ⟨239, true, ((mkRat (216993) 1000000))⟩,
    ⟨369, true, ((mkRat (157017) 1000000))⟩,
    ⟨36, false, ((mkRat (188599) 500000))⟩,
    ⟨238, true, ((mkRat (402993) 1000000))⟩,
    ⟨248, true, ((mkRat (445023) 1000000))⟩,
    ⟨368, true, ((mkRat (343017) 1000000))⟩,
    ⟨678, true, ((mkRat (154371) 500000))⟩,
    ⟨38, true, ((mkRat (759291) 1000000))⟩,
    ⟨234, true, ((mkRat (55971) 125000))⟩,
    ⟨347, true, ((mkRat (97883) 500000))⟩,
    ⟨349, true, ((mkRat (39159) 200000))⟩,
    ⟨489, true, ((mkRat (71411) 500000))⟩,
    ⟨89, true, ((mkRat (105679) 500000))⟩,
    ⟨24, false, ((mkRat (365597) 500000))⟩,
    ⟨37, true, ((mkRat (176241) 1000000))⟩,
    ⟨48, true, ((mkRat (218389) 500000))⟩,
    ⟨49, true, ((mkRat (64801) 125000))⟩,
    ⟨348, true, ((mkRat (431617) 1000000))⟩,
    ⟨478, true, ((mkRat (164411) 500000))⟩,
    ⟨349, false, ((mkRat (333709) 1000000))⟩]
theorem ppmp_node_rmppmmmmmmStage0Records_eq : ppmp_node_rmppmmmmmmStage0Records = ppmp_node_rmppmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmmmmmStage0Area0_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area1_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area2_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area3_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area4_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area5_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area6_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area7_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area8_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area9_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area10_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area11_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area12_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area13_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area14_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area15_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area16_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area17_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area18_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area19_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area20_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area21_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area22_checked :
    ppmp_node_rmppmmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records (264,7) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Area_checked :
    ppmp_node_rmppmmmmmmStage0.area.check .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 7)] ppmp_node_rmppmmmmmmStage0Records_eq (by decide +kernel) ppmp_node_rmppmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmmStage0Area0_checked, ppmp_node_rmppmmmmmmStage0Area1_checked, ppmp_node_rmppmmmmmmStage0Area2_checked, ppmp_node_rmppmmmmmmStage0Area3_checked, ppmp_node_rmppmmmmmmStage0Area4_checked, ppmp_node_rmppmmmmmmStage0Area5_checked, ppmp_node_rmppmmmmmmStage0Area6_checked, ppmp_node_rmppmmmmmmStage0Area7_checked, ppmp_node_rmppmmmmmmStage0Area8_checked, ppmp_node_rmppmmmmmmStage0Area9_checked, ppmp_node_rmppmmmmmmStage0Area10_checked, ppmp_node_rmppmmmmmmStage0Area11_checked, ppmp_node_rmppmmmmmmStage0Area12_checked, ppmp_node_rmppmmmmmmStage0Area13_checked, ppmp_node_rmppmmmmmmStage0Area14_checked, ppmp_node_rmppmmmmmmStage0Area15_checked, ppmp_node_rmppmmmmmmStage0Area16_checked, ppmp_node_rmppmmmmmmStage0Area17_checked, ppmp_node_rmppmmmmmmStage0Area18_checked, ppmp_node_rmppmmmmmmStage0Area19_checked, ppmp_node_rmppmmmmmmStage0Area20_checked, ppmp_node_rmppmmmmmmStage0Area21_checked, ppmp_node_rmppmmmmmmStage0Area22_checked]

theorem ppmp_node_rmppmmmmmmStage0Factors0_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Factors1_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Factors2_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Factors3_checked :
    (listSlice ppmp_node_rmppmmmmmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Factors_checked : ppmp_node_rmppmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmmStage0Factors0_checked, ppmp_node_rmppmmmmmmStage0Factors1_checked, ppmp_node_rmppmmmmmmStage0Factors2_checked, ppmp_node_rmppmmmmmmStage0Factors3_checked]

def ppmp_node_rmppmmmmmmStage0CutData1 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmppmmmmmmStage0CutBox1 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (123719) 200000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (842577) 1000000), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (523689) 1000000), (mkRat (101539) 125000)), ((mkRat (842577) 1000000), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0CutData1 = some ppmp_node_rmppmmmmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData2 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmppmmmmmmStage0CutBox2 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (123719) 200000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (842577) 1000000), 1), ((mkRat (82341) 250000), (mkRat (134081) 250000)), ((mkRat (588703) 1000000), (mkRat (101539) 125000)), ((mkRat (842577) 1000000), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox1 ppmp_node_rmppmmmmmmStage0CutData2 = some ppmp_node_rmppmmmmmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData3 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmppmmmmmmStage0CutBox3 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (123719) 200000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (639297) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (842577) 1000000), 1), ((mkRat (82341) 250000), (mkRat (134081) 250000)), ((mkRat (593463) 1000000), (mkRat (101539) 125000)), ((mkRat (842577) 1000000), 1), ((mkRat (131651) 250000), (mkRat (781301) 1000000)), ((mkRat (92541) 200000), (mkRat (159721) 200000))]
theorem ppmp_node_rmppmmmmmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox2 ppmp_node_rmppmmmmmmStage0CutData3 = some ppmp_node_rmppmmmmmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData4 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmppmmmmmmStage0CutBox4 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (123719) 200000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20049) 62500), (mkRat (639297) 1000000)), ((mkRat (198649) 1000000), (mkRat (296153) 500000)), ((mkRat (842577) 1000000), 1), ((mkRat (82341) 250000), (mkRat (134081) 250000)), ((mkRat (593463) 1000000), (mkRat (101539) 125000)), ((mkRat (842577) 1000000), 1), ((mkRat (133871) 250000), (mkRat (781301) 1000000)), ((mkRat (546161) 1000000), (mkRat (159721) 200000))]
theorem ppmp_node_rmppmmmmmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox3 ppmp_node_rmppmmmmmmStage0CutData4 = some ppmp_node_rmppmmmmmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData5 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmppmmmmmmStage0CutBox5 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (123719) 200000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20049) 62500), (mkRat (59563) 100000)), ((mkRat (198649) 1000000), (mkRat (104523) 200000)), ((mkRat (859911) 1000000), 1), ((mkRat (82341) 250000), (mkRat (134081) 250000)), ((mkRat (593463) 1000000), (mkRat (101539) 125000)), ((mkRat (842577) 1000000), 1), ((mkRat (602681) 1000000), (mkRat (781301) 1000000)), ((mkRat (557889) 1000000), (mkRat (159721) 200000))]
theorem ppmp_node_rmppmmmmmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox4 ppmp_node_rmppmmmmmmStage0CutData5 = some ppmp_node_rmppmmmmmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData6 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmppmmmmmmStage0CutBox6 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (123719) 200000)), ((mkRat (7517) 50000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20049) 62500), (mkRat (59563) 100000)), ((mkRat (198649) 1000000), (mkRat (104523) 200000)), ((mkRat (177893) 200000), 1), ((mkRat (82341) 250000), (mkRat (257809) 500000)), ((mkRat (593463) 1000000), (mkRat (101539) 125000)), ((mkRat (177893) 200000), 1), ((mkRat (602681) 1000000), (mkRat (781301) 1000000)), ((mkRat (557889) 1000000), (mkRat (159721) 200000))]
theorem ppmp_node_rmppmmmmmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox5 ppmp_node_rmppmmmmmmStage0CutData6 = some ppmp_node_rmppmmmmmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData7 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmppmmmmmmStage0CutBox7 : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (598051) 1000000)), ((mkRat (7517) 50000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20049) 62500), (mkRat (59563) 100000)), ((mkRat (198649) 1000000), (mkRat (104523) 200000)), ((mkRat (57807) 62500), 1), ((mkRat (379101) 1000000), (mkRat (257809) 500000)), ((mkRat (611137) 1000000), (mkRat (3727) 5000)), ((mkRat (177893) 200000), 1), ((mkRat (602681) 1000000), (mkRat (781301) 1000000)), ((mkRat (557889) 1000000), (mkRat (159721) 200000))]
theorem ppmp_node_rmppmmmmmmStage0Cut7_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox6 ppmp_node_rmppmmmmmmStage0CutData7 = some ppmp_node_rmppmmmmmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData8 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmppmmmmmmStage0CutBox8 : Box := [((mkRat (105409) 250000), (mkRat (217217) 250000)), ((mkRat (408857) 1000000), (mkRat (598051) 1000000)), ((mkRat (7517) 50000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (21581) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20049) 62500), (mkRat (59563) 100000)), ((mkRat (198649) 1000000), (mkRat (104523) 200000)), ((mkRat (57807) 62500), 1), ((mkRat (379101) 1000000), (mkRat (30501) 62500)), ((mkRat (31637) 50000), (mkRat (3727) 5000)), ((mkRat (914877) 1000000), 1), ((mkRat (602681) 1000000), (mkRat (781301) 1000000)), ((mkRat (557889) 1000000), (mkRat (159721) 200000))]
theorem ppmp_node_rmppmmmmmmStage0Cut8_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox7 ppmp_node_rmppmmmmmmStage0CutData8 = some ppmp_node_rmppmmmmmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData9 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmppmmmmmmStage0CutBox9 : Box := [((mkRat (105409) 250000), (mkRat (217217) 250000)), ((mkRat (408857) 1000000), (mkRat (598051) 1000000)), ((mkRat (7517) 50000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (21581) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (20049) 62500), (mkRat (59563) 100000)), ((mkRat (198649) 1000000), (mkRat (104523) 200000)), ((mkRat (57807) 62500), 1), ((mkRat (48051) 125000), (mkRat (30501) 62500)), ((mkRat (31637) 50000), (mkRat (3727) 5000)), ((mkRat (914877) 1000000), 1), ((mkRat (602681) 1000000), (mkRat (724589) 1000000)), ((mkRat (647643) 1000000), (mkRat (777623) 1000000))]
theorem ppmp_node_rmppmmmmmmStage0Cut9_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox8 ppmp_node_rmppmmmmmmStage0CutData9 = some ppmp_node_rmppmmmmmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData10 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmppmmmmmmStage0CutBox10 : Box := [((mkRat (105409) 250000), (mkRat (217217) 250000)), ((mkRat (408857) 1000000), (mkRat (598051) 1000000)), ((mkRat (7517) 50000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (21581) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (342089) 1000000), (mkRat (281749) 500000)), ((mkRat (216311) 1000000), (mkRat (104523) 200000)), ((mkRat (57807) 62500), 1), ((mkRat (48051) 125000), (mkRat (30501) 62500)), ((mkRat (31637) 50000), (mkRat (3727) 5000)), ((mkRat (914877) 1000000), 1), ((mkRat (621147) 1000000), (mkRat (724589) 1000000)), ((mkRat (647643) 1000000), (mkRat (777623) 1000000))]
theorem ppmp_node_rmppmmmmmmStage0Cut10_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox9 ppmp_node_rmppmmmmmmStage0CutData10 = some ppmp_node_rmppmmmmmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData11 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmppmmmmmmStage0CutBox11 : Box := [((mkRat (105409) 250000), (mkRat (217217) 250000)), ((mkRat (408857) 1000000), (mkRat (598051) 1000000)), ((mkRat (31101) 200000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (184557) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (342089) 1000000), (mkRat (281749) 500000)), ((mkRat (216311) 1000000), (mkRat (505373) 1000000)), ((mkRat (93723) 100000), 1), ((mkRat (48051) 125000), (mkRat (30501) 62500)), ((mkRat (31637) 50000), (mkRat (3727) 5000)), ((mkRat (914877) 1000000), 1), ((mkRat (646853) 1000000), (mkRat (724589) 1000000)), ((mkRat (647643) 1000000), (mkRat (777623) 1000000))]
theorem ppmp_node_rmppmmmmmmStage0Cut11_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox10 ppmp_node_rmppmmmmmmStage0CutData11 = some ppmp_node_rmppmmmmmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData12 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmppmmmmmmStage0CutBox12 : Box := [((mkRat (503909) 1000000), (mkRat (217217) 250000)), ((mkRat (408857) 1000000), (mkRat (147607) 250000)), ((mkRat (31101) 200000), (mkRat (227463) 1000000)), ((mkRat (21407) 200000), (mkRat (184557) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (342089) 1000000), (mkRat (281749) 500000)), ((mkRat (216311) 1000000), (mkRat (505373) 1000000)), ((mkRat (93723) 100000), 1), ((mkRat (48051) 125000), (mkRat (483611) 1000000)), ((mkRat (31637) 50000), (mkRat (3727) 5000)), ((mkRat (93723) 100000), 1), ((mkRat (646853) 1000000), (mkRat (724589) 1000000)), ((mkRat (647643) 1000000), (mkRat (777623) 1000000))]
theorem ppmp_node_rmppmmmmmmStage0Cut12_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox11 ppmp_node_rmppmmmmmmStage0CutData12 = some ppmp_node_rmppmmmmmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData13 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmppmmmmmmStage0CutBox13 : Box := [((mkRat (503909) 1000000), (mkRat (217217) 250000)), ((mkRat (408857) 1000000), (mkRat (147607) 250000)), ((mkRat (31101) 200000), (mkRat (227463) 1000000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (342089) 1000000), (mkRat (281749) 500000)), ((mkRat (216311) 1000000), (mkRat (505373) 1000000)), ((mkRat (964821) 1000000), 1), ((mkRat (408731) 1000000), (mkRat (115131) 250000)), ((mkRat (31637) 50000), (mkRat (179139) 250000)), ((mkRat (93723) 100000), 1), ((mkRat (646853) 1000000), (mkRat (724589) 1000000)), ((mkRat (647643) 1000000), (mkRat (777623) 1000000))]
theorem ppmp_node_rmppmmmmmmStage0Cut13_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox12 ppmp_node_rmppmmmmmmStage0CutData13 = some ppmp_node_rmppmmmmmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData14 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmppmmmmmmStage0CutBox14 : Box := [((mkRat (503909) 1000000), (mkRat (213471) 250000)), ((mkRat (408857) 1000000), (mkRat (147607) 250000)), ((mkRat (31101) 200000), (mkRat (98589) 500000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (342089) 1000000), (mkRat (281749) 500000)), ((mkRat (216311) 1000000), (mkRat (505373) 1000000)), ((mkRat (60631) 62500), 1), ((mkRat (408731) 1000000), (mkRat (115131) 250000)), ((mkRat (165791) 250000), (mkRat (179139) 250000)), ((mkRat (963197) 1000000), 1), ((mkRat (646853) 1000000), (mkRat (724589) 1000000)), ((mkRat (647643) 1000000), (mkRat (777623) 1000000))]
theorem ppmp_node_rmppmmmmmmStage0Cut14_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox13 ppmp_node_rmppmmmmmmStage0CutData14 = some ppmp_node_rmppmmmmmmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData15 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rmppmmmmmmStage0CutBox15 : Box := [((mkRat (503909) 1000000), (mkRat (213471) 250000)), ((mkRat (408857) 1000000), (mkRat (147607) 250000)), ((mkRat (31101) 200000), (mkRat (98589) 500000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (342089) 1000000), (mkRat (281749) 500000)), ((mkRat (216311) 1000000), (mkRat (505373) 1000000)), ((mkRat (60631) 62500), 1), ((mkRat (418851) 1000000), (mkRat (115131) 250000)), ((mkRat (165791) 250000), (mkRat (179139) 250000)), ((mkRat (963197) 1000000), 1), ((mkRat (646853) 1000000), (mkRat (695101) 1000000)), ((mkRat (711777) 1000000), (mkRat (382841) 500000))]
theorem ppmp_node_rmppmmmmmmStage0Cut15_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox14 ppmp_node_rmppmmmmmmStage0CutData15 = some ppmp_node_rmppmmmmmmStage0CutBox15 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData16 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rmppmmmmmmStage0CutBox16 : Box := [((mkRat (503909) 1000000), (mkRat (213471) 250000)), ((mkRat (408857) 1000000), (mkRat (147607) 250000)), ((mkRat (31101) 200000), (mkRat (98589) 500000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (342089) 1000000), (mkRat (281749) 500000)), ((mkRat (59071) 250000), (mkRat (505373) 1000000)), ((mkRat (60631) 62500), 1), ((mkRat (418851) 1000000), (mkRat (115131) 250000)), ((mkRat (165791) 250000), (mkRat (169907) 250000)), ((mkRat (983141) 1000000), 1), ((mkRat (341691) 500000), (mkRat (695101) 1000000)), ((mkRat (711777) 1000000), (mkRat (91181) 125000))]
theorem ppmp_node_rmppmmmmmmStage0Cut16_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox15 ppmp_node_rmppmmmmmmStage0CutData16 = some ppmp_node_rmppmmmmmmStage0CutBox16 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData17 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 80).take 5
def ppmp_node_rmppmmmmmmStage0CutBox17 : Box := [((mkRat (503909) 1000000), (mkRat (213471) 250000)), ((mkRat (408857) 1000000), (mkRat (56413) 125000)), ((mkRat (31101) 200000), (mkRat (98589) 500000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87331) 250000), (mkRat (267727) 500000)), ((mkRat (59071) 250000), (mkRat (241389) 500000)), ((mkRat (60631) 62500), 1), ((mkRat (418851) 1000000), (mkRat (115131) 250000)), ((mkRat (165791) 250000), (mkRat (169907) 250000)), ((mkRat (983141) 1000000), 1), ((mkRat (341691) 500000), (mkRat (695101) 1000000)), ((mkRat (711777) 1000000), (mkRat (91181) 125000))]
theorem ppmp_node_rmppmmmmmmStage0Cut17_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox16 ppmp_node_rmppmmmmmmStage0CutData17 = some ppmp_node_rmppmmmmmmStage0CutBox17 := by
  decide +kernel

def ppmp_node_rmppmmmmmmStage0CutData18 : List Cut := (ppmp_node_rmppmmmmmmStage0.coordinate.updates.drop 85).take 1
def ppmp_node_rmppmmmmmmStage0CutBox18 : Box := [((mkRat (503909) 1000000), (mkRat (213471) 250000)), ((mkRat (408857) 1000000), (mkRat (56413) 125000)), ((mkRat (31101) 200000), (mkRat (98589) 500000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87331) 250000), (mkRat (212561) 500000)), ((mkRat (59071) 250000), (mkRat (241389) 500000)), ((mkRat (60631) 62500), 1), ((mkRat (418851) 1000000), (mkRat (115131) 250000)), ((mkRat (165791) 250000), (mkRat (169907) 250000)), ((mkRat (983141) 1000000), 1), ((mkRat (341691) 500000), (mkRat (695101) 1000000)), ((mkRat (711777) 1000000), (mkRat (91181) 125000))]
theorem ppmp_node_rmppmmmmmmStage0Cut18_checked : fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0CutBox17 ppmp_node_rmppmmmmmmStage0CutData18 = some ppmp_node_rmppmmmmmmStage0CutBox18 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0.coordinate.updates = some ppmp_node_rmppmmmmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmppmmmmmmStage0CutData1 ++ (ppmp_node_rmppmmmmmmStage0CutData2 ++ (ppmp_node_rmppmmmmmmStage0CutData3 ++ (ppmp_node_rmppmmmmmmStage0CutData4 ++ (ppmp_node_rmppmmmmmmStage0CutData5 ++ (ppmp_node_rmppmmmmmmStage0CutData6 ++ (ppmp_node_rmppmmmmmmStage0CutData7 ++ (ppmp_node_rmppmmmmmmStage0CutData8 ++ (ppmp_node_rmppmmmmmmStage0CutData9 ++ (ppmp_node_rmppmmmmmmStage0CutData10 ++ (ppmp_node_rmppmmmmmmStage0CutData11 ++ (ppmp_node_rmppmmmmmmStage0CutData12 ++ (ppmp_node_rmppmmmmmmStage0CutData13 ++ (ppmp_node_rmppmmmmmmStage0CutData14 ++ (ppmp_node_rmppmmmmmmStage0CutData15 ++ (ppmp_node_rmppmmmmmmStage0CutData16 ++ (ppmp_node_rmppmmmmmmStage0CutData17 ++ (ppmp_node_rmppmmmmmmStage0CutData18)))))))))))))))))
  have hUpdates : chunks = ppmp_node_rmppmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppmmmmmmStage0CutBox18 = ppmp_node_rmppmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0Input updates = some ppmp_node_rmppmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut14_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut15_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut16_checked (fastRefineBox_compose ppmp_node_rmppmmmmmmStage0Cut17_checked (ppmp_node_rmppmmmmmmStage0Cut18_checked)))))))))))))))))))

theorem ppmp_node_rmppmmmmmmStage0Coordinate_checked :
    ppmp_node_rmppmmmmmmStage0.coordinate.check .ppmp ppmp_node_rmppmmmmmmStage0Input ppmp_node_rmppmmmmmmStage0Facts3 ppmp_node_rmppmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppmmmmmmStage0Factors_checked ppmp_node_rmppmmmmmmStage0Cuts_checked

theorem ppmp_node_rmppmmmmmmStage0_checked : ppmp_node_rmppmmmmmmStage0.check .ppmp ppmp_node_rmppmmmmmmStage0Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppmmmmmmStage0Signs_checked ppmp_node_rmppmmmmmmStage0Area_checked (ppmp_node_rmppmmmmmmStage0Records_eq ▸ ppmp_node_rmppmmmmmmStage0Coordinate_checked)

def ppmp_node_rmppmmmmmmEndInput : Box := [((mkRat (503909) 1000000), (mkRat (213471) 250000)), ((mkRat (408857) 1000000), (mkRat (56413) 125000)), ((mkRat (31101) 200000), (mkRat (98589) 500000)), ((mkRat (21407) 200000), (mkRat (160427) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (87331) 250000), (mkRat (212561) 500000)), ((mkRat (59071) 250000), (mkRat (241389) 500000)), ((mkRat (60631) 62500), 1), ((mkRat (418851) 1000000), (mkRat (115131) 250000)), ((mkRat (165791) 250000), (mkRat (169907) 250000)), ((mkRat (983141) 1000000), 1), ((mkRat (341691) 500000), (mkRat (695101) 1000000)), ((mkRat (711777) 1000000), (mkRat (91181) 125000))]

def ppmp_node_rmppmmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))))

def ppmp_node_rmppmmmmmmEndSignData1 : List SignStep := (ppmp_node_rmppmmmmmmEnd.signs.drop 0).take 8
def ppmp_node_rmppmmmmmmEndFacts1 : List SFact := ppmp_node_rmppmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmmEndFacts0
theorem ppmp_node_rmppmmmmmmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmEndInput ppmp_node_rmppmmmmmmEndFacts0 ppmp_node_rmppmmmmmmEndSignData1 = some ppmp_node_rmppmmmmmmEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmmmmmmEndSignData2 : List SignStep := (ppmp_node_rmppmmmmmmEnd.signs.drop 8).take 8
def ppmp_node_rmppmmmmmmEndFacts2 : List SFact := ppmp_node_rmppmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmmEndFacts1
theorem ppmp_node_rmppmmmmmmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmEndInput ppmp_node_rmppmmmmmmEndFacts1 ppmp_node_rmppmmmmmmEndSignData2 = some ppmp_node_rmppmmmmmmEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmmmmmmEndSignData3 : List SignStep := (ppmp_node_rmppmmmmmmEnd.signs.drop 16).take 5
def ppmp_node_rmppmmmmmmEndFacts3 : List SFact := ppmp_node_rmppmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmmEndFacts2
theorem ppmp_node_rmppmmmmmmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmEndInput ppmp_node_rmppmmmmmmEndFacts2 ppmp_node_rmppmmmmmmEndSignData3 = some ppmp_node_rmppmmmmmmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmmEndInput ppmp_node_rmppmmmmmmEndFacts0 ppmp_node_rmppmmmmmmEnd.signs = some ppmp_node_rmppmmmmmmEndFacts3 := by
  let chunks := ppmp_node_rmppmmmmmmEndSignData1 ++ (ppmp_node_rmppmmmmmmEndSignData2 ++ (ppmp_node_rmppmmmmmmEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmmmmmEndInput ppmp_node_rmppmmmmmmEndFacts0 steps = some ppmp_node_rmppmmmmmmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmmmmmEndSigns1_checked (replaySigns_compose ppmp_node_rmppmmmmmmEndSigns2_checked (ppmp_node_rmppmmmmmmEndSigns3_checked)))

theorem ppmp_node_rmppmmmmmmEnd_checked : ppmp_node_rmppmmmmmmEnd.check .ppmp ppmp_node_rmppmmmmmmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) = true := by
  apply GeometricLeaf.check_of_parts ppmp_node_rmppmmmmmmEndSigns_checked
  decide +kernel

def ppmp_node_rmppmmmmmm : Branch :=
  .refine ppmp_node_rmppmmmmmmStage0 (.geometry ppmp_node_rmppmmmmmmEnd)

theorem ppmp_node_rmppmmmmmm_checked : ppmp_node_rmppmmmmmm.check .ppmp [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) = true := by
  change ppmp_node_rmppmmmmmmStage0.check .ppmp ppmp_node_rmppmmmmmmStage0Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) && (ppmp_node_rmppmmmmmmEnd.check .ppmp ppmp_node_rmppmmmmmmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))))) = true
  rw [ppmp_node_rmppmmmmmmStage0_checked, ppmp_node_rmppmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
