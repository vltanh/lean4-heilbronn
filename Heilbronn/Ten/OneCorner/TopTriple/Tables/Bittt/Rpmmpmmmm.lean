module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), false),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 1, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (139121363997) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 4, 8) 5), [47, 5, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (113511) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [47, 32, 10], ⟨areaIndex (0, 4, 5), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 2, 4, 44], ⟨areaIndex (0, 2, 8), true, ((mkRat (2987) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [2, 10, 52, 5, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (158843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 10, 4, 5, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (22279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [11, 53, 12, 2, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (108859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 3, 25, 1, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [56, 5, 55, 3, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (126317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [55, 6, 31, 2, 51], ⟨areaIndex (2, 4, 6), true, ((mkRat (116657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [57, 6, 31, 3, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (1121) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [50, 44, 26, 5, 8], ⟨areaIndex (3, 4, 5), false, ((mkRat (536421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [25, 8, 35, 3, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 5, 33, 8, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (39859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [14, 5, 15, 54, 60], ⟨areaIndex (0, 1, 5), true, ((mkRat (141071) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [11, 10, 15, 52, 12, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (178153) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 56, 63, 3, 12, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (121627) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [61, 63, 8, 65, 4, 15, 44], ⟨areaIndex (1, 5, 8), true, ((mkRat (97589) 500000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 5 8), [50, 40, 5, 20, 10, 17, 8], ⟨areaIndex (1, 5, 7), false, ((mkRat (75549) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 56, 9, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [58, 43, 6], ⟨areaIndex (0, 2, 6), false, ((mkRat (790343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [59, 44, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (379113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [61, 3, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (36761) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 5) false)) ⟨areaIndex (1, 4, 5), areaIndex (1, 5, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [15, 67], ⟨areaIndex (1, 4, 7), true, ((mkRat (22833) 200000))⟩⟩,
    ⟨.relation (.contact 0), [2], ⟨areaIndex (0, 1, 3), true, ((mkRat (347) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 4, false⟩, [41, 66, 10, 63, 0, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (546391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [69, 23, 9, 53, 3, 56, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (13279) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [44, 75, 5, 54, 73, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (42407) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [44, 75, 5, 54, 8, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (228121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [70, 68, 9, 54, 62, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (53389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [74, 31, 9, 6, 2, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (148447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 77, 10, 5, 3, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (96841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 77, 10, 5, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (504923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 4, false⟩, [47, 77, 10, 5, 39, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (56411) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 77, 10, 5, 40, 72, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (126349) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [82, 31, 19, 16, 73, 3, 80], ⟨areaIndex (0, 3, 6), true, ((mkRat (53697) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [82, 31, 19, 16, 76, 5], ⟨areaIndex (0, 5, 6), true, ((mkRat (10119) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [44, 84, 6], ⟨areaIndex (3, 4, 6), false, ((mkRat (18751) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [31, 6, 85], ⟨areaIndex (0, 4, 5), true, ((mkRat (28719) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [47, 87, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (222927) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [79, 13, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (334447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 8, 2, 71, 44], ⟨areaIndex (0, 2, 8), true, ((mkRat (135491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [2, 10, 90, 87, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (86173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 10, 71, 87, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (98299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [64, 6, 31, 2, 81], ⟨areaIndex (2, 4, 6), true, ((mkRat (80319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [75, 6, 31, 3, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (193491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 7⟩), [25, 87, 75, 7, 44], ⟨areaIndex (4, 5, 7), true, ((mkRat (229561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [61, 87, 75, 8, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (57613) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [95, 6, 31, 7, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (170107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [96, 6, 31, 8, 81], ⟨areaIndex (4, 6, 8), true, ((mkRat (170271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 87, 78, 8, 88], ⟨areaIndex (0, 4, 9), true, ((mkRat (226111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [68, 6, 31, 84, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (104721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [28, 8, 35, 71, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (128383) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [89, 10, 15, 90, 12, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (97063) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 56, 100, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (49879) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [93, 43, 6], ⟨areaIndex (0, 2, 6), false, ((mkRat (373181) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [94, 44, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (35243) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 100], ⟨areaIndex (0, 4, 5), true, ((mkRat (290721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [96, 47, 10], ⟨areaIndex (0, 4, 5), false, ((mkRat (7853) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [93, 13, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (173319) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 5) false)) ⟨areaIndex (1, 4, 5), areaIndex (1, 5, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [15, 83], ⟨areaIndex (1, 4, 7), true, ((mkRat (35291) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [108], ⟨areaIndex (2, 3, 4), false, ((mkRat (326681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [43, 102, 106, 91, 43], ⟨areaIndex (0, 2, 5), false, ((mkRat (515153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [104, 23, 100, 91, 3, 56, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (57539) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [44, 112, 106, 92, 73, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (221963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [44, 112, 106, 92, 42, 110], ⟨areaIndex (2, 3, 5), false, ((mkRat (807) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [105, 103, 100, 92, 7, 25, 97], ⟨areaIndex (4, 5, 7), true, ((mkRat (260431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [105, 103, 100, 92, 8, 61, 98], ⟨areaIndex (4, 5, 8), true, ((mkRat (65251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [105, 103, 100, 92, 99, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (111839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [107, 31, 100, 6, 43, 111], ⟨areaIndex (0, 2, 6), false, ((mkRat (725243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [107, 31, 100, 6, 2, 102], ⟨areaIndex (2, 4, 6), true, ((mkRat (164339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 116, 10, 106, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (11801) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 4, false⟩, [47, 116, 10, 106, 39, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (89031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 116, 10, 106, 40, 109, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (7607) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 116, 10, 106, 44, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (215783) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [121, 31, 19, 16, 113, 106], ⟨areaIndex (0, 5, 6), true, ((mkRat (107107) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 4, 1, 5, 2), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 5) true .box), ((mkRat (363282674811) 453500000000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 5) true .box), ((mkRat (93532951489) 113375000000))⟩⟩) ⟨areaIndex (2, 3, 4), areaIndex (2, 3, 5), areaIndex (3, 4, 5), (mkRat (20164) 15625)⟩, [123, 114], ⟨areaIndex (2, 3, 4), false, ((mkRat (627889) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [31, 6, 124], ⟨areaIndex (0, 4, 5), true, ((mkRat (293107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [47, 126, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (439937) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [119, 13, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (350339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [2, 10, 90, 126, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (174287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 10, 71, 126, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (12419) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [112, 6, 31, 3, 120], ⟨areaIndex (3, 4, 6), true, ((mkRat (26307) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [115, 6, 31, 7, 120], ⟨areaIndex (4, 6, 7), true, ((mkRat (188039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [116, 6, 31, 8, 120], ⟨areaIndex (4, 6, 8), true, ((mkRat (23519) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 126, 117, 8, 127], ⟨areaIndex (0, 4, 9), true, ((mkRat (119193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [103, 126, 31, 130, 123], ⟨areaIndex (0, 5, 6), true, ((mkRat (27643) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [128, 10, 15, 90, 12, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (195801) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 56, 135, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (50247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [131, 44, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (137579) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 135], ⟨areaIndex (0, 4, 5), true, ((mkRat (74143) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [47, 139, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (54559) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 5) false)) ⟨areaIndex (1, 4, 5), areaIndex (1, 5, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [15, 122], ⟨areaIndex (1, 4, 7), true, ((mkRat (146223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 2, true⟩, [43, 136, 139, 129, 43], ⟨areaIndex (0, 2, 5), false, ((mkRat (507627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [118, 23, 135, 129, 3, 56, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (118727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [44, 143, 139, 130, 42, 125], ⟨areaIndex (2, 3, 5), false, ((mkRat (77209) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [44, 143, 139, 130, 101, 28, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (4059) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [138, 137, 135, 130, 7, 25, 132], ⟨areaIndex (4, 5, 7), true, ((mkRat (11063) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [138, 137, 135, 130, 8, 61, 133], ⟨areaIndex (4, 5, 8), true, ((mkRat (277147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [138, 137, 135, 130, 134, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (114239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [120, 31, 135, 6, 43, 142], ⟨areaIndex (0, 2, 6), false, ((mkRat (705977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [120, 31, 135, 6, 2, 136], ⟨areaIndex (2, 4, 6), true, ((mkRat (87653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 147, 10, 139, 2, 90], ⟨areaIndex (0, 2, 5), true, ((mkRat (175423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 147, 10, 139, 3, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (99969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 147, 10, 139, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (455897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [47, 147, 10, 139, 7, 101], ⟨areaIndex (0, 5, 7), true, ((mkRat (62113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 147, 10, 139, 40, 141, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (59817) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [47, 147, 10, 139, 41, 18], ⟨areaIndex (1, 5, 8), false, ((mkRat (9113) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 147, 10, 139, 44, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (211273) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 4, 1, 5, 2), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 5) true .box), ((mkRat (363282674811) 453500000000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 5) true .box), ((mkRat (93532951489) 113375000000))⟩⟩) ⟨areaIndex (2, 3, 4), areaIndex (2, 3, 5), areaIndex (3, 4, 5), (mkRat (20164) 15625)⟩, [157, 144], ⟨areaIndex (2, 3, 4), false, ((mkRat (602901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [146, 139, 154], ⟨areaIndex (0, 4, 7), true, ((mkRat (697373) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [150, 13, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (180653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [152, 0, 139, 73, 44], ⟨areaIndex (0, 1, 5), true, ((mkRat (226373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [143, 6, 31, 3, 153], ⟨areaIndex (3, 4, 6), true, ((mkRat (219397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [146, 6, 31, 159, 153], ⟨areaIndex (4, 6, 7), true, ((mkRat (198679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [147, 6, 31, 8, 153], ⟨areaIndex (4, 6, 8), true, ((mkRat (198107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 139, 148, 8, 140], ⟨areaIndex (0, 4, 9), true, ((mkRat (244833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [137, 139, 31, 152, 157], ⟨areaIndex (0, 5, 6), true, ((mkRat (57269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [146, 10, 139, 145, 140], ⟨areaIndex (0, 5, 7), true, ((mkRat (3197) 25000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [160, 10, 15, 90, 12, 8, 41], ⟨areaIndex (2, 4, 5), true, ((mkRat (98479) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 56, 161, 3, 12, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (26471) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 56, 166, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (1578) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [61, 166, 8, 170, 71, 31, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (65439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 149, 166], ⟨areaIndex (0, 2, 5), false, ((mkRat (498439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [162, 44, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (339477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 166], ⟨areaIndex (0, 4, 5), true, ((mkRat (150269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [146, 174, 167], ⟨areaIndex (0, 4, 7), true, ((mkRat (704993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [47, 174, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (216253) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [10, 166, 171], ⟨areaIndex (0, 6, 8), true, ((mkRat (21151) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 8)), [147, 15, 156], ⟨areaIndex (1, 4, 8), true, ((mkRat (100497) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 5) false)) ⟨areaIndex (1, 4, 5), areaIndex (1, 5, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [15, 155], ⟨areaIndex (1, 4, 7), true, ((mkRat (14849) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [149, 23, 166, 151, 3, 56, 162], ⟨areaIndex (3, 4, 5), true, ((mkRat (12143) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [44, 180, 174, 152, 42, 158], ⟨areaIndex (2, 3, 5), false, ((mkRat (371013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [44, 180, 174, 152, 101, 28, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (25417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [173, 170, 166, 152, 175, 25, 163], ⟨areaIndex (4, 5, 7), true, ((mkRat (287541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [173, 170, 166, 152, 8, 61, 164], ⟨areaIndex (4, 5, 8), true, ((mkRat (143017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [173, 170, 166, 152, 165, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (1806) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [153, 31, 166, 6, 43, 172], ⟨areaIndex (0, 2, 6), false, ((mkRat (173423) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [153, 31, 166, 6, 8, 184], ⟨areaIndex (4, 6, 8), true, ((mkRat (2499) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 184, 10, 174, 2, 90], ⟨areaIndex (0, 2, 5), true, ((mkRat (44181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 184, 10, 174, 3, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (4027) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 184, 10, 174, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (44701) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 184, 10, 174, 40, 179, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (473033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [47, 184, 10, 174, 41, 178], ⟨areaIndex (1, 5, 8), false, ((mkRat (45057) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 184, 10, 174, 44, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (26027) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [47, 187, 177, 6, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (133281) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 4, 1, 5, 2), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 4) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 5) true .box), ((mkRat (363282674811) 453500000000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 4, 5) true .box), ((mkRat (93532951489) 113375000000))⟩⟩) ⟨areaIndex (2, 3, 4), areaIndex (2, 3, 5), areaIndex (3, 4, 5), (mkRat (20164) 15625)⟩, [193, 181], ⟨areaIndex (2, 3, 4), false, ((mkRat (36529) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [183, 174, 167], ⟨areaIndex (0, 4, 7), true, ((mkRat (715959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [168, 6, 31, 2, 190], ⟨areaIndex (2, 4, 6), true, ((mkRat (92681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [180, 6, 31, 3, 190], ⟨areaIndex (3, 4, 6), true, ((mkRat (224883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [183, 6, 31, 196, 190], ⟨areaIndex (4, 6, 7), true, ((mkRat (208777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [184, 6, 31, 8, 190], ⟨areaIndex (4, 6, 8), true, ((mkRat (40779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 174, 185, 8, 176], ⟨areaIndex (0, 4, 9), true, ((mkRat (250089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [169, 174, 15, 189, 193], ⟨areaIndex (0, 1, 5), true, ((mkRat (11521) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [170, 174, 31, 189, 193], ⟨areaIndex (0, 5, 6), true, ((mkRat (29463) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [183, 10, 174, 182, 176], ⟨areaIndex (0, 5, 7), true, ((mkRat (5299) 40000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [31, 90, 23, 8, 197, 10, 194], ⟨areaIndex (2, 4, 5), true, ((mkRat (200669) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 56, 202, 3, 12, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (2076) 15625))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 8), [1, 184, 22, 174, 71, 205, 193], ⟨areaIndex (0, 2, 8), true, ((mkRat (27271) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 56, 203, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (101409) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [61, 203, 8, 208, 71, 31, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (132113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 186, 203], ⟨areaIndex (0, 2, 5), false, ((mkRat (12071) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [198, 44, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (168367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 203], ⟨areaIndex (0, 4, 5), true, ((mkRat (75963) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [183, 212, 204], ⟨areaIndex (0, 4, 7), true, ((mkRat (180967) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [47, 212, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (53649) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [10, 203, 209], ⟨areaIndex (0, 6, 8), true, ((mkRat (68593) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 8)), [184, 15, 192], ⟨areaIndex (1, 4, 8), true, ((mkRat (3577) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 5) false)) ⟨areaIndex (1, 4, 5), areaIndex (1, 5, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [15, 191], ⟨areaIndex (1, 4, 7), true, ((mkRat (149991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [186, 23, 203, 188, 3, 56, 198], ⟨areaIndex (3, 4, 5), true, ((mkRat (246507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [44, 218, 212, 189, 42, 195], ⟨areaIndex (2, 3, 5), false, ((mkRat (180029) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [44, 218, 212, 189, 101, 28, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (50899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [211, 208, 203, 189, 213, 25, 199], ⟨areaIndex (4, 5, 7), true, ((mkRat (149313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [211, 208, 203, 189, 8, 61, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (145687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [211, 208, 203, 189, 201, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (58327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [190, 31, 203, 6, 43, 210], ⟨areaIndex (0, 2, 6), false, ((mkRat (684357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [190, 31, 203, 6, 8, 222], ⟨areaIndex (4, 6, 8), true, ((mkRat (102503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 222, 10, 212, 2, 207], ⟨areaIndex (0, 2, 5), true, ((mkRat (178447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 222, 10, 212, 3, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (20253) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 222, 10, 212, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (44167) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 222, 10, 212, 40, 217, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (468479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [47, 222, 10, 212, 41, 216], ⟨areaIndex (1, 5, 8), false, ((mkRat (222729) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 222, 10, 212, 44, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (411323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [47, 225, 215, 6, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (264019) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [221, 212, 204], ⟨areaIndex (0, 4, 7), true, ((mkRat (734953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [205, 6, 31, 2, 228], ⟨areaIndex (2, 4, 6), true, ((mkRat (37677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [218, 6, 31, 3, 228], ⟨areaIndex (3, 4, 6), true, ((mkRat (22837) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [221, 6, 31, 233, 228], ⟨areaIndex (4, 6, 7), true, ((mkRat (108817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [222, 6, 31, 8, 228], ⟨areaIndex (4, 6, 8), true, ((mkRat (51871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 212, 223, 8, 214], ⟨areaIndex (0, 4, 9), true, ((mkRat (254469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [206, 212, 15, 227, 231], ⟨areaIndex (0, 1, 5), true, ((mkRat (9421) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [208, 212, 31, 227, 231], ⟨areaIndex (0, 5, 6), true, ((mkRat (1886) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [221, 10, 212, 220, 214], ⟨areaIndex (0, 5, 7), true, ((mkRat (136777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 8⟩), [231, 230, 222, 206, 15], ⟨areaIndex (3, 5, 8), false, ((mkRat (129493) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [31, 207, 23, 8, 234, 10, 232], ⟨areaIndex (2, 4, 5), true, ((mkRat (203439) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 56, 239, 3, 12, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (66753) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 8), [1, 222, 22, 212, 71, 243, 231], ⟨areaIndex (0, 2, 8), true, ((mkRat (56007) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 56, 240, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (12721) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [61, 240, 8, 246, 71, 31, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (16647) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 224, 240], ⟨areaIndex (0, 2, 5), false, ((mkRat (470653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [235, 44, 6], ⟨areaIndex (0, 3, 6), false, ((mkRat (669981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 240], ⟨areaIndex (0, 4, 5), true, ((mkRat (19169) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [221, 250, 241], ⟨areaIndex (0, 4, 7), true, ((mkRat (742107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [47, 250, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (21317) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [10, 240, 247], ⟨areaIndex (0, 6, 8), true, ((mkRat (1084) 3125))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 8)), [222, 15, 230], ⟨areaIndex (1, 4, 8), true, ((mkRat (31229) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [219, 243, 231], ⟨areaIndex (2, 3, 4), false, ((mkRat (283971) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [218, 242, 252], ⟨areaIndex (3, 4, 8), false, ((mkRat (139561) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 5) false)) ⟨areaIndex (1, 4, 5), areaIndex (1, 5, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [15, 229], ⟨areaIndex (1, 4, 7), true, ((mkRat (151233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [224, 23, 240, 226, 3, 56, 235], ⟨areaIndex (3, 4, 5), true, ((mkRat (249313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 258, 250, 227, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (217667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [44, 258, 250, 227, 42, 255], ⟨areaIndex (2, 3, 5), false, ((mkRat (175303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [44, 258, 250, 227, 101, 28, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (50949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [249, 246, 240, 227, 251, 25, 236], ⟨areaIndex (4, 5, 7), true, ((mkRat (61671) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [249, 246, 240, 227, 8, 61, 237], ⟨areaIndex (4, 5, 8), true, ((mkRat (147411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [249, 246, 240, 227, 238, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (58763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [228, 31, 240, 6, 43, 248], ⟨areaIndex (0, 2, 6), false, ((mkRat (338987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [228, 31, 240, 6, 44, 259], ⟨areaIndex (0, 3, 6), false, ((mkRat (665531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [228, 31, 240, 6, 8, 263], ⟨areaIndex (4, 6, 8), true, ((mkRat (20821) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 263, 10, 250, 2, 245], ⟨areaIndex (0, 2, 5), true, ((mkRat (45527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 263, 10, 250, 3, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (40709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 263, 10, 250, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (219111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 263, 10, 250, 40, 257, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (232283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [47, 263, 10, 250, 41, 254], ⟨areaIndex (1, 5, 8), false, ((mkRat (110309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 263, 10, 250, 44, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (406927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [47, 267, 253, 6, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (262417) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [262, 250, 241], ⟨areaIndex (0, 4, 7), true, ((mkRat (187959) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [263, 250, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (347263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [243, 6, 31, 2, 270], ⟨areaIndex (2, 4, 6), true, ((mkRat (38091) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [258, 6, 31, 3, 270], ⟨areaIndex (3, 4, 6), true, ((mkRat (230763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [25, 276, 35, 3, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (141113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [262, 6, 31, 275, 270], ⟨areaIndex (4, 6, 7), true, ((mkRat (44999) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [263, 6, 31, 276, 270], ⟨areaIndex (4, 6, 8), true, ((mkRat (5249) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 250, 264, 276, 252], ⟨areaIndex (0, 4, 9), true, ((mkRat (258357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [244, 250, 15, 269, 273], ⟨areaIndex (0, 1, 5), true, ((mkRat (12009) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [246, 250, 31, 269, 273], ⟨areaIndex (0, 5, 6), true, ((mkRat (123221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [262, 10, 250, 261, 252], ⟨areaIndex (0, 5, 7), true, ((mkRat (140567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 7⟩), [273, 271, 262, 244, 15], ⟨areaIndex (3, 5, 7), false, ((mkRat (265013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 8⟩), [273, 272, 263, 244, 15], ⟨areaIndex (3, 5, 8), false, ((mkRat (20099) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [28, 276, 35, 71, 256], ⟨areaIndex (0, 7, 8), true, ((mkRat (131757) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [31, 245, 23, 276, 277, 10, 274], ⟨areaIndex (2, 4, 5), true, ((mkRat (206439) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 56, 283, 3, 12, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (134091) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 8), [1, 263, 22, 250, 71, 289, 273], ⟨areaIndex (0, 2, 8), true, ((mkRat (71667) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 56, 284, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (25521) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [279, 284, 276, 292, 71, 31, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (67093) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [289, 268, 250], ⟨areaIndex (0, 2, 4), true, ((mkRat (695251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 265, 284], ⟨areaIndex (0, 2, 5), false, ((mkRat (461753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [279, 3, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (1839) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [286, 259, 285], ⟨areaIndex (0, 3, 7), false, ((mkRat (824793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 284], ⟨areaIndex (0, 4, 5), true, ((mkRat (309221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [262, 298, 285], ⟨areaIndex (0, 4, 7), true, ((mkRat (758143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [263, 298, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (697043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [47, 298, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (423823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [10, 284, 293], ⟨areaIndex (0, 6, 8), true, ((mkRat (350407) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 8)), [263, 15, 272], ⟨areaIndex (1, 4, 8), true, ((mkRat (66293) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [260, 289, 273], ⟨areaIndex (2, 3, 4), false, ((mkRat (275547) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [258, 287, 301], ⟨areaIndex (3, 4, 8), false, ((mkRat (135397) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 5) false)) ⟨areaIndex (1, 4, 5), areaIndex (1, 5, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [15, 271], ⟨areaIndex (1, 4, 7), true, ((mkRat (1523) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [265, 23, 284, 268, 3, 56, 278], ⟨areaIndex (3, 4, 5), true, ((mkRat (251673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 307, 298, 269, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (430457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [44, 307, 298, 269, 42, 304], ⟨areaIndex (2, 3, 5), false, ((mkRat (68291) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [44, 307, 298, 269, 288, 28, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (102839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [266, 292, 284, 269, 299, 25, 280], ⟨areaIndex (4, 5, 7), true, ((mkRat (316771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [266, 292, 284, 269, 300, 279, 281], ⟨areaIndex (4, 5, 8), true, ((mkRat (74513) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [266, 292, 284, 269, 282, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (118363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [270, 31, 284, 6, 43, 295], ⟨areaIndex (0, 2, 6), false, ((mkRat (42097) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [270, 31, 284, 6, 44, 308], ⟨areaIndex (0, 3, 6), false, ((mkRat (165483) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [270, 31, 284, 6, 300, 312], ⟨areaIndex (4, 6, 8), true, ((mkRat (10559) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 312, 10, 298, 294, 291], ⟨areaIndex (0, 2, 5), true, ((mkRat (92793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 312, 10, 298, 3, 296], ⟨areaIndex (0, 3, 5), true, ((mkRat (102249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 312, 10, 298, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (27187) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 312, 10, 298, 40, 306, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (92223) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [47, 312, 10, 298, 41, 303], ⟨areaIndex (1, 5, 8), false, ((mkRat (87537) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 312, 10, 298, 44, 279], ⟨areaIndex (3, 4, 5), false, ((mkRat (402989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [47, 316, 302, 6, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (65233) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [289, 317, 298], ⟨areaIndex (0, 2, 4), true, ((mkRat (350623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [311, 298, 285], ⟨areaIndex (0, 4, 7), true, ((mkRat (766559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [312, 298, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (700273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [324, 10, 291, 298, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (186261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 3, 25, 1, 297], ⟨areaIndex (2, 3, 4), true, ((mkRat (62977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [289, 6, 31, 324, 319], ⟨areaIndex (2, 4, 6), true, ((mkRat (9703) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [307, 6, 31, 3, 319], ⟨areaIndex (3, 4, 6), true, ((mkRat (232981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [25, 326, 35, 3, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (70973) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [311, 6, 31, 325, 319], ⟨areaIndex (4, 6, 7), true, ((mkRat (57903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [312, 6, 31, 326, 319], ⟨areaIndex (4, 6, 8), true, ((mkRat (106719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [37, 298, 313, 326, 301], ⟨areaIndex (0, 4, 9), true, ((mkRat (263421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [35, 334, 36, 326, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (93091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [35, 15, 311, 303, 301], ⟨areaIndex (1, 4, 7), true, ((mkRat (160317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [290, 298, 15, 318, 322], ⟨areaIndex (0, 1, 5), true, ((mkRat (244469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [292, 298, 31, 318, 322], ⟨areaIndex (0, 5, 6), true, ((mkRat (31381) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [311, 10, 298, 310, 301], ⟨areaIndex (0, 5, 7), true, ((mkRat (7227) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 7⟩), [322, 320, 311, 290, 15], ⟨areaIndex (3, 5, 7), false, ((mkRat (513793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 8⟩), [322, 321, 312, 290, 15], ⟨areaIndex (3, 5, 8), false, ((mkRat (488947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [28, 326, 35, 296, 305], ⟨areaIndex (0, 7, 8), true, ((mkRat (6831) 50000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [31, 291, 23, 326, 329, 10, 323], ⟨areaIndex (2, 4, 5), true, ((mkRat (210463) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 328, 337, 3, 12, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (67339) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 8), [1, 312, 22, 298, 296, 343, 322], ⟨areaIndex (0, 2, 8), true, ((mkRat (73453) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 328, 338, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (51199) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [331, 338, 326, 346, 296, 31, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (135881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [343, 327, 298], ⟨areaIndex (0, 2, 4), true, ((mkRat (141189) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 314, 338], ⟨areaIndex (0, 2, 5), false, ((mkRat (113757) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [331, 3, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (147953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [340, 308, 339], ⟨areaIndex (0, 3, 7), false, ((mkRat (79971) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 338], ⟨areaIndex (0, 4, 5), true, ((mkRat (77881) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [311, 352, 339], ⟨areaIndex (0, 4, 7), true, ((mkRat (154567) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [312, 352, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (43911) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [47, 352, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (5269) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [10, 338, 347], ⟨areaIndex (0, 6, 8), true, ((mkRat (70881) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 8)), [312, 15, 321], ⟨areaIndex (1, 4, 8), true, ((mkRat (139367) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [309, 343, 322], ⟨areaIndex (2, 3, 4), false, ((mkRat (533981) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [307, 341, 355], ⟨areaIndex (3, 4, 8), false, ((mkRat (329397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [314, 23, 338, 327, 3, 328, 330], ⟨areaIndex (3, 4, 5), true, ((mkRat (253873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 360, 352, 318, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (212977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [44, 360, 352, 318, 42, 358], ⟨areaIndex (2, 3, 5), false, ((mkRat (332491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [44, 360, 352, 318, 342, 28, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (10417) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [315, 346, 338, 318, 353, 25, 332], ⟨areaIndex (4, 5, 7), true, ((mkRat (324323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [315, 346, 338, 318, 354, 331, 333], ⟨areaIndex (4, 5, 8), true, ((mkRat (60493) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [315, 346, 338, 318, 334, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (119363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [319, 31, 338, 6, 43, 349], ⟨areaIndex (0, 2, 6), false, ((mkRat (66969) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [319, 31, 338, 6, 44, 361], ⟨areaIndex (0, 3, 6), false, ((mkRat (658523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [319, 31, 338, 6, 354, 365], ⟨areaIndex (4, 6, 8), true, ((mkRat (107437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 365, 10, 352, 348, 345], ⟨areaIndex (0, 2, 5), true, ((mkRat (190283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 365, 10, 352, 3, 350], ⟨areaIndex (0, 3, 5), true, ((mkRat (205947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 365, 10, 352, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (430579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [47, 365, 10, 352, 40, 336, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (91433) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 8, false⟩, [47, 365, 10, 352, 41, 357], ⟨areaIndex (1, 5, 8), false, ((mkRat (217231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 365, 10, 352, 44, 331], ⟨areaIndex (3, 4, 5), false, ((mkRat (39881) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [47, 369, 356, 6, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (51817) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [343, 370, 352], ⟨areaIndex (0, 2, 4), true, ((mkRat (71227) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [364, 352, 339], ⟨areaIndex (0, 4, 7), true, ((mkRat (780387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [365, 352, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (706989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [377, 10, 345, 352, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (38199) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 3, 25, 1, 351], ⟨areaIndex (2, 3, 4), true, ((mkRat (8119) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [343, 6, 31, 377, 372], ⟨areaIndex (2, 4, 6), true, ((mkRat (199299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [360, 6, 31, 3, 372], ⟨areaIndex (3, 4, 6), true, ((mkRat (58961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [25, 379, 35, 3, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (142919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 7⟩), [364, 6, 31, 378, 372], ⟨areaIndex (4, 6, 7), true, ((mkRat (59651) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [365, 6, 31, 379, 372], ⟨areaIndex (4, 6, 8), true, ((mkRat (21803) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [335, 352, 366, 379, 355], ⟨areaIndex (0, 4, 9), true, ((mkRat (134499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [35, 387, 36, 379, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (94279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [344, 352, 15, 371, 375], ⟨areaIndex (0, 1, 5), true, ((mkRat (124639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [346, 352, 31, 371, 375], ⟨areaIndex (0, 5, 6), true, ((mkRat (32003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [364, 10, 352, 363, 355], ⟨areaIndex (0, 5, 7), true, ((mkRat (74271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 7⟩), [375, 373, 364, 344, 15], ⟨areaIndex (3, 5, 7), false, ((mkRat (15529) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 8⟩), [375, 374, 365, 344, 15], ⟨areaIndex (3, 5, 8), false, ((mkRat (475027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [28, 379, 35, 350, 359], ⟨areaIndex (0, 7, 8), true, ((mkRat (5663) 40000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [31, 345, 23, 379, 382, 10, 376], ⟨areaIndex (2, 4, 5), true, ((mkRat (215391) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 15, 381, 389, 3, 12, 43], ⟨areaIndex (1, 3, 5), true, ((mkRat (34067) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 8), [1, 365, 22, 352, 350, 395, 375], ⟨areaIndex (0, 2, 8), true, ((mkRat (18937) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 381, 390, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (103217) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [384, 390, 379, 398, 350, 31, 44], ⟨areaIndex (5, 6, 8), true, ((mkRat (138279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [395, 380, 352], ⟨areaIndex (0, 2, 4), true, ((mkRat (71791) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 367, 390], ⟨areaIndex (0, 2, 5), false, ((mkRat (224339) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [384, 3, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (74463) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [392, 361, 391], ⟨areaIndex (0, 3, 7), false, ((mkRat (38717) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 390], ⟨areaIndex (0, 4, 5), true, ((mkRat (78503) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [364, 404, 391], ⟨areaIndex (0, 4, 7), true, ((mkRat (786877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [365, 404, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (709477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [47, 404, 10], ⟨areaIndex (4, 5, 8), false, ((mkRat (52379) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [10, 390, 399], ⟨areaIndex (0, 6, 8), true, ((mkRat (359291) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 5)), [362, 395, 375], ⟨areaIndex (2, 3, 4), false, ((mkRat (51591) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [360, 393, 407], ⟨areaIndex (3, 4, 8), false, ((mkRat (320093) 500000))⟩⟩,
    ⟨.relation (.contact 0), [400], ⟨areaIndex (0, 1, 3), true, ((mkRat (71791) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [367, 23, 390, 380, 3, 381, 383], ⟨areaIndex (3, 4, 5), true, ((mkRat (258459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [44, 412, 404, 371, 44], ⟨areaIndex (0, 3, 5), false, ((mkRat (1309) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [44, 412, 404, 371, 394, 28, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (1651) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 7, true⟩, [368, 398, 390, 371, 405, 25, 385], ⟨areaIndex (4, 5, 7), true, ((mkRat (332393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [368, 398, 390, 371, 406, 384, 386], ⟨areaIndex (4, 5, 8), true, ((mkRat (3853) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 9, true⟩, [368, 398, 390, 371, 387, 27, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (24117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [372, 31, 390, 6, 43, 401], ⟨areaIndex (0, 2, 6), false, ((mkRat (664933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 3, true⟩, [372, 31, 390, 6, 44, 413], ⟨areaIndex (0, 3, 6), false, ((mkRat (40849) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [372, 31, 390, 6, 406, 416], ⟨areaIndex (4, 6, 8), true, ((mkRat (109907) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 416, 10, 404, 39, 41], ⟨areaIndex (0, 1, 5), false, ((mkRat (249483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 416, 10, 404, 400, 397], ⟨areaIndex (0, 2, 5), true, ((mkRat (39201) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 416, 10, 404, 3, 402], ⟨areaIndex (0, 3, 5), true, ((mkRat (103789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 416, 10, 404, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (106201) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 4, false⟩, [47, 416, 10, 404, 39, 48], ⟨areaIndex (1, 4, 5), false, ((mkRat (87269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [47, 416, 10, 404, 44, 384], ⟨areaIndex (3, 4, 5), false, ((mkRat (39423) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [47, 416, 10, 404, 46, 35], ⟨areaIndex (4, 5, 7), false, ((mkRat (453023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [47, 420, 408, 6, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (51323) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [425, 31, 19, 16, 411, 3, 423], ⟨areaIndex (0, 3, 6), true, ((mkRat (450723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [395, 422, 404], ⟨areaIndex (0, 2, 4), true, ((mkRat (22669) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [416, 404, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (178813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [430, 10, 397, 404, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (196849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 3, 25, 1, 403], ⟨areaIndex (2, 3, 4), true, ((mkRat (134161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [21, 3, 25, 1, 409], ⟨areaIndex (0, 3, 7), true, ((mkRat (40273) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [395, 6, 31, 430, 424], ⟨areaIndex (2, 4, 6), true, ((mkRat (205963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [412, 6, 31, 3, 424], ⟨areaIndex (3, 4, 6), true, ((mkRat (120027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [25, 431, 35, 3, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (288233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [416, 6, 31, 431, 424], ⟨areaIndex (4, 6, 8), true, ((mkRat (224067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [388, 404, 417, 431, 407], ⟨areaIndex (0, 4, 9), true, ((mkRat (138239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [35, 439, 36, 431, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (479) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [396, 404, 15, 423, 426], ⟨areaIndex (0, 1, 5), true, ((mkRat (63861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [398, 404, 31, 423, 426], ⟨areaIndex (0, 5, 6), true, ((mkRat (65591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [415, 10, 404, 414, 407], ⟨areaIndex (0, 5, 7), true, ((mkRat (152953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [28, 431, 35, 402, 410], ⟨areaIndex (0, 7, 8), true, ((mkRat (147173) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 5 6), [31, 397, 23, 431, 435, 10, 428], ⟨areaIndex (2, 4, 5), true, ((mkRat (27729) 125000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 7), [1, 415, 21, 404, 434, 445, 426], ⟨areaIndex (0, 2, 7), true, ((mkRat (66449) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 7 8), [446, 416, 24, 404, 444, 445, 427], ⟨areaIndex (0, 2, 8), true, ((mkRat (158689) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [1, 31, 433, 442, 3, 23, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (104187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 432, 441], ⟨areaIndex (0, 1, 2), true, ((mkRat (545293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [15, 424, 441], ⟨areaIndex (0, 1, 4), true, ((mkRat (2741) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [445, 432, 404], ⟨areaIndex (0, 2, 4), true, ((mkRat (732693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [23, 432, 442], ⟨areaIndex (0, 2, 6), true, ((mkRat (421031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [437, 3, 47], ⟨areaIndex (0, 3, 8), true, ((mkRat (300247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [31, 6, 442], ⟨areaIndex (0, 4, 5), true, ((mkRat (158591) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [415, 454, 443], ⟨areaIndex (0, 4, 7), true, ((mkRat (25079) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [416, 454, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (359211) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [435, 13, 16], ⟨areaIndex (1, 2, 4), true, ((mkRat (391963) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [451], ⟨areaIndex (0, 1, 3), true, ((mkRat (732693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [418, 23, 442, 432, 3, 433, 436], ⟨areaIndex (3, 4, 5), true, ((mkRat (263959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [44, 459, 454, 423, 458, 450], ⟨areaIndex (0, 1, 5), true, ((mkRat (257381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [44, 436, 6, 429, 458, 450], ⟨areaIndex (0, 1, 6), true, ((mkRat (118583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [419, 448, 442, 423, 456, 437, 438], ⟨areaIndex (4, 5, 8), true, ((mkRat (1263) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 1, false⟩, [424, 31, 442, 6, 39, 421], ⟨areaIndex (0, 1, 6), false, ((mkRat (359917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [424, 31, 442, 6, 3, 459], ⟨areaIndex (3, 4, 6), true, ((mkRat (120629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 4, 8, true⟩, [424, 31, 442, 6, 456, 462], ⟨areaIndex (4, 6, 8), true, ((mkRat (45281) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [47, 462, 10, 454, 39, 41], ⟨areaIndex (0, 1, 5), false, ((mkRat (245473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 2, false⟩, [47, 462, 10, 454, 451, 447], ⟨areaIndex (0, 2, 5), true, ((mkRat (51089) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [47, 462, 10, 454, 3, 453], ⟨areaIndex (0, 3, 5), true, ((mkRat (5241) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [47, 462, 10, 454, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (208647) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 451 (0, 2, 4) true, [((mkRat (-732693) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 449 (0, 1, 2) false, [((mkRat (-545293) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 458 (0, 1, 3) false, [((mkRat (-732693) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 455 (0, 4, 7) false, [((mkRat (-25079) 31250), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 456 (0, 4, 8) false, [((mkRat (-359211) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 450 (0, 1, 4) false, [((mkRat (-2741) 25000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 24 (2, 7, 8) true, [((mkRat (-93) 1000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 457 (1, 2, 4) true, [((mkRat (-391963) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 460 (0, 1, 5) false, [((mkRat (-257381) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 466 (0, 1, 5) false, [((mkRat (245473) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 467 (0, 2, 5) true, [((mkRat (-51089) 250000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 15 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 464 (3, 4, 6) true, [((mkRat (379371) 500000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 452 (0, 2, 6) true, [((mkRat (-421031) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 465 (4, 6, 8) true, [((mkRat (-45281) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 461 (0, 1, 6) false, [((mkRat (-118583) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 463 (0, 1, 6) false, [((mkRat (359917) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 29 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 440 (4, 8, 9) false, [((mkRat (-479) 5000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 36 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 468 (0, 3, 5) true, [((mkRat (-5241) 25000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 469 (0, 4, 5) false, [((mkRat (208647) 500000), []), (1, [3, 5]), (-1, [4])]⟩],
    [⟨0, 1, true, ((mkRat (732693) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (545293) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (732693) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (104973) 125000))⟩,
    ⟨4, 3, false, ((mkRat (2171) 8000))⟩,
    ⟨4, 10, true, ((mkRat (193633) 250000))⟩,
    ⟨5, 3, true, ((mkRat (2741) 25000))⟩,
    ⟨6, 1, false, ((mkRat (47027) 50000))⟩,
    ⟨7, 8, true, ((mkRat (842453) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (409897) 500000))⟩,
    ⟨8, 3, true, ((mkRat (95913) 500000))⟩,
    ⟨9, 9, true, ((mkRat (20219) 40000))⟩,
    ⟨10, 9, false, ((mkRat (432641) 500000))⟩,
    ⟨10, 11, true, ((mkRat (309119) 500000))⟩,
    ⟨11, 4, true, ((mkRat (156979) 500000))⟩,
    ⟨12, 4, false, ((mkRat (670057) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (447263) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (8691) 40000))⟩,
    ⟨15, 3, true, ((mkRat (96901) 500000))⟩,
    ⟨15, 4, true, ((mkRat (520481) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (5697) 15625))⟩,
    ⟨16, 7, false, ((mkRat (890929) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (13989) 31250))⟩,
    ⟨18, 7, false, ((mkRat (74081) 100000))⟩,
    ⟨19, 6, true, ((mkRat (144649) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (19649) 40000))⟩,
    ⟨21, 12, false, ((mkRat (439789) 500000))⟩,
    ⟨22, 13, false, ((mkRat (215207) 250000))⟩,
    ⟨23, 12, true, ((mkRat (210021) 500000))⟩,
    ⟨23, 13, true, ((mkRat (68767) 200000))⟩,
    ⟨24, 13, false, ((mkRat (846839) 1000000))⟩,
    ⟨25, 12, false, ((mkRat (866477) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (471587) 1000000))⟩,
    ⟨27, 2, false, ((mkRat (14887) 50000))⟩,
    ⟨27, 5, true, ((mkRat (64511) 250000))⟩],
    [((mkRat (732693) 1000000), (mkRat (409897) 500000)), ((mkRat (732693) 1000000), (mkRat (47027) 50000)), ((mkRat (93) 1000), (mkRat (14887) 50000)), ((mkRat (96901) 500000), (mkRat (2171) 8000)), ((mkRat (520481) 1000000), (mkRat (670057) 1000000)), ((mkRat (64511) 250000), (mkRat (5697) 15625)), ((mkRat (144649) 1000000), (mkRat (471587) 1000000)), ((mkRat (13989) 31250), (mkRat (74081) 100000)), ((mkRat (842453) 1000000), 1), ((mkRat (20219) 40000), (mkRat (432641) 500000)), ((mkRat (193633) 250000), (mkRat (441077) 500000)), ((mkRat (309119) 500000), 1), ((mkRat (210021) 500000), (mkRat (866477) 1000000)), ((mkRat (68767) 200000), (mkRat (846839) 1000000))]⟩⟩

def bittt_node_rpmmpmmmmEnd : CoordinateLeaf := ⟨bittt_node_rpmmpmmmmStage0, 28⟩

def bittt_node_rpmmpmmmmStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmmmmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmmmStage0Facts1 : List SFact := bittt_node_rpmmpmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmmStage0Facts0
theorem bittt_node_rpmmpmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts0 bittt_node_rpmmpmmmmStage0SignData1 = some bittt_node_rpmmpmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmmmStage0Facts2 : List SFact := bittt_node_rpmmpmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmmStage0Facts1
theorem bittt_node_rpmmpmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts1 bittt_node_rpmmpmmmmStage0SignData2 = some bittt_node_rpmmpmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmmmStage0Facts3 : List SFact := bittt_node_rpmmpmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmmStage0Facts2
theorem bittt_node_rpmmpmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts2 bittt_node_rpmmpmmmmStage0SignData3 = some bittt_node_rpmmpmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmmmStage0Facts4 : List SFact := bittt_node_rpmmpmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmmStage0Facts3
theorem bittt_node_rpmmpmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts3 bittt_node_rpmmpmmmmStage0SignData4 = some bittt_node_rpmmpmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmmmStage0.signs.drop 32).take 2
def bittt_node_rpmmpmmmmStage0Facts5 : List SFact := bittt_node_rpmmpmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmmmStage0Facts4
theorem bittt_node_rpmmpmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts4 bittt_node_rpmmpmmmmStage0SignData5 = some bittt_node_rpmmpmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts0 bittt_node_rpmmpmmmmStage0.signs = some bittt_node_rpmmpmmmmStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmmmStage0SignData1 ++ (bittt_node_rpmmpmmmmStage0SignData2 ++ (bittt_node_rpmmpmmmmStage0SignData3 ++ (bittt_node_rpmmpmmmmStage0SignData4 ++ (bittt_node_rpmmpmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts0 steps = some bittt_node_rpmmpmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmmmStage0Signs4_checked (bittt_node_rpmmpmmmmStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.area.seeds (48,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Seeds_checked : bittt_node_rpmmpmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmmStage0Seeds0_checked, bittt_node_rpmmpmmmmStage0Seeds1_checked, bittt_node_rpmmpmmmmStage0Seeds2_checked, bittt_node_rpmmpmmmmStage0Seeds3_checked, bittt_node_rpmmpmmmmStage0Seeds4_checked, bittt_node_rpmmpmmmmStage0Seeds5_checked, bittt_node_rpmmpmmmmStage0Seeds6_checked]

def bittt_node_rpmmpmmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨148, false, ((mkRat (139121363997) 250000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (113511) 250000))⟩,
    ⟨45, false, ((mkRat (160011) 250000))⟩,
    ⟨28, true, ((mkRat (2987) 12500))⟩,
    ⟨25, true, ((mkRat (158843) 1000000))⟩,
    ⟨35, true, ((mkRat (22279) 125000))⟩,
    ⟨245, true, ((mkRat (108859) 1000000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨345, true, ((mkRat (126317) 1000000))⟩,
    ⟨246, true, ((mkRat (116657) 1000000))⟩,
    ⟨346, true, ((mkRat (1121) 8000))⟩,
    ⟨345, false, ((mkRat (536421) 1000000))⟩,
    ⟨348, true, ((mkRat (141037) 500000))⟩,
    ⟨49, true, ((mkRat (39859) 200000))⟩,
    ⟨15, true, ((mkRat (141071) 1000000))⟩,
    ⟨245, true, ((mkRat (178153) 1000000))⟩,
    ⟨135, true, ((mkRat (121627) 1000000))⟩,
    ⟨158, true, ((mkRat (97589) 500000))⟩,
    ⟨157, false, ((mkRat (75549) 125000))⟩,
    ⟨356, true, ((mkRat (24571) 250000))⟩,
    ⟨26, false, ((mkRat (790343) 1000000))⟩,
    ⟨36, false, ((mkRat (379113) 500000))⟩,
    ⟨38, true, ((mkRat (36761) 125000))⟩,
    ⟨147, true, ((mkRat (22833) 200000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨45, false, ((mkRat (546391) 1000000))⟩,
    ⟨345, true, ((mkRat (13279) 62500))⟩,
    ⟨15, true, ((mkRat (42407) 200000))⟩,
    ⟨458, true, ((mkRat (228121) 1000000))⟩,
    ⟨459, true, ((mkRat (53389) 500000))⟩,
    ⟨246, true, ((mkRat (148447) 1000000))⟩,
    ⟨35, true, ((mkRat (96841) 500000))⟩,
    ⟨45, false, ((mkRat (504923) 1000000))⟩,
    ⟨145, false, ((mkRat (56411) 125000))⟩,
    ⟨157, false, ((mkRat (126349) 250000))⟩,
    ⟨36, true, ((mkRat (53697) 125000))⟩,
    ⟨56, true, ((mkRat (10119) 100000))⟩,
    ⟨346, false, ((mkRat (18751) 40000))⟩,
    ⟨45, true, ((mkRat (28719) 100000))⟩,
    ⟨458, false, ((mkRat (222927) 500000))⟩,
    ⟨124, true, ((mkRat (334447) 1000000))⟩,
    ⟨28, true, ((mkRat (135491) 500000))⟩,
    ⟨25, true, ((mkRat (86173) 500000))⟩,
    ⟨35, true, ((mkRat (98299) 500000))⟩,
    ⟨246, true, ((mkRat (80319) 500000))⟩,
    ⟨346, true, ((mkRat (193491) 1000000))⟩,
    ⟨457, true, ((mkRat (229561) 1000000))⟩,
    ⟨458, true, ((mkRat (57613) 250000))⟩,
    ⟨467, true, ((mkRat (170107) 1000000))⟩,
    ⟨468, true, ((mkRat (170271) 1000000))⟩,
    ⟨49, true, ((mkRat (226111) 1000000))⟩,
    ⟨56, true, ((mkRat (104721) 1000000))⟩,
    ⟨78, true, ((mkRat (128383) 1000000))⟩,
    ⟨245, true, ((mkRat (97063) 500000))⟩,
    ⟨356, true, ((mkRat (49879) 500000))⟩,
    ⟨26, false, ((mkRat (373181) 500000))⟩,
    ⟨36, false, ((mkRat (35243) 50000))⟩,
    ⟨45, true, ((mkRat (290721) 1000000))⟩,
    ⟨45, false, ((mkRat (7853) 15625))⟩,
    ⟨124, true, ((mkRat (173319) 500000))⟩,
    ⟨147, true, ((mkRat (35291) 250000))⟩,
    ⟨234, false, ((mkRat (326681) 500000))⟩,
    ⟨25, false, ((mkRat (515153) 1000000))⟩,
    ⟨345, true, ((mkRat (57539) 250000))⟩,
    ⟨15, true, ((mkRat (221963) 1000000))⟩,
    ⟨235, false, ((mkRat (807) 2000))⟩,
    ⟨457, true, ((mkRat (260431) 1000000))⟩,
    ⟨458, true, ((mkRat (65251) 250000))⟩,
    ⟨459, true, ((mkRat (111839) 1000000))⟩,
    ⟨26, false, ((mkRat (725243) 1000000))⟩,
    ⟨246, true, ((mkRat (164339) 1000000))⟩,
    ⟨45, false, ((mkRat (11801) 25000))⟩,
    ⟨145, false, ((mkRat (89031) 200000))⟩,
    ⟨157, false, ((mkRat (7607) 15625))⟩,
    ⟨345, false, ((mkRat (215783) 500000))⟩,
    ⟨56, true, ((mkRat (107107) 1000000))⟩,
    ⟨234, false, ((mkRat (627889) 1000000))⟩,
    ⟨45, true, ((mkRat (293107) 1000000))⟩,
    ⟨458, false, ((mkRat (439937) 1000000))⟩,
    ⟨124, true, ((mkRat (350339) 1000000))⟩,
    ⟨25, true, ((mkRat (174287) 1000000))⟩,
    ⟨35, true, ((mkRat (12419) 62500))⟩,
    ⟨346, true, ((mkRat (26307) 125000))⟩,
    ⟨467, true, ((mkRat (188039) 1000000))⟩,
    ⟨468, true, ((mkRat (23519) 125000))⟩,
    ⟨49, true, ((mkRat (119193) 500000))⟩,
    ⟨56, true, ((mkRat (27643) 250000))⟩,
    ⟨245, true, ((mkRat (195801) 1000000))⟩,
    ⟨356, true, ((mkRat (50247) 500000))⟩,
    ⟨36, false, ((mkRat (137579) 200000))⟩,
    ⟨45, true, ((mkRat (74143) 250000))⟩,
    ⟨458, false, ((mkRat (54559) 125000))⟩,
    ⟨147, true, ((mkRat (146223) 1000000))⟩,
    ⟨25, false, ((mkRat (507627) 1000000))⟩,
    ⟨345, true, ((mkRat (118727) 500000))⟩,
    ⟨235, false, ((mkRat (77209) 200000))⟩,
    ⟨578, true, ((mkRat (4059) 40000))⟩,
    ⟨457, true, ((mkRat (11063) 40000))⟩,
    ⟨458, true, ((mkRat (277147) 1000000))⟩,
    ⟨459, true, ((mkRat (114239) 1000000))⟩,
    ⟨26, false, ((mkRat (705977) 1000000))⟩,
    ⟨246, true, ((mkRat (87653) 500000))⟩,
    ⟨25, true, ((mkRat (175423) 1000000))⟩,
    ⟨35, true, ((mkRat (99969) 500000))⟩,
    ⟨45, false, ((mkRat (455897) 1000000))⟩,
    ⟨57, true, ((mkRat (62113) 500000))⟩,
    ⟨157, false, ((mkRat (59817) 125000))⟩,
    ⟨158, false, ((mkRat (9113) 20000))⟩,
    ⟨345, false, ((mkRat (211273) 500000))⟩,
    ⟨234, false, ((mkRat (602901) 1000000))⟩,
    ⟨47, true, ((mkRat (697373) 1000000))⟩,
    ⟨124, true, ((mkRat (180653) 500000))⟩,
    ⟨15, true, ((mkRat (226373) 1000000))⟩,
    ⟨346, true, ((mkRat (219397) 1000000))⟩,
    ⟨467, true, ((mkRat (198679) 1000000))⟩,
    ⟨468, true, ((mkRat (198107) 1000000))⟩,
    ⟨49, true, ((mkRat (244833) 1000000))⟩,
    ⟨56, true, ((mkRat (57269) 500000))⟩,
    ⟨57, true, ((mkRat (3197) 25000))⟩,
    ⟨245, true, ((mkRat (98479) 500000))⟩,
    ⟨135, true, ((mkRat (26471) 200000))⟩,
    ⟨356, true, ((mkRat (1578) 15625))⟩,
    ⟨568, true, ((mkRat (65439) 500000))⟩,
    ⟨25, false, ((mkRat (498439) 1000000))⟩,
    ⟨36, false, ((mkRat (339477) 500000))⟩,
    ⟨45, true, ((mkRat (150269) 500000))⟩,
    ⟨47, true, ((mkRat (704993) 1000000))⟩,
    ⟨458, false, ((mkRat (216253) 500000))⟩,
    ⟨68, true, ((mkRat (21151) 62500))⟩,
    ⟨148, true, ((mkRat (100497) 1000000))⟩,
    ⟨147, true, ((mkRat (14849) 100000))⟩,
    ⟨345, true, ((mkRat (12143) 50000))⟩,
    ⟨235, false, ((mkRat (371013) 1000000))⟩,
    ⟨578, true, ((mkRat (25417) 250000))⟩,
    ⟨457, true, ((mkRat (287541) 1000000))⟩,
    ⟨458, true, ((mkRat (143017) 500000))⟩,
    ⟨459, true, ((mkRat (1806) 15625))⟩,
    ⟨26, false, ((mkRat (173423) 250000))⟩,
    ⟨468, true, ((mkRat (2499) 12500))⟩,
    ⟨25, true, ((mkRat (44181) 250000))⟩,
    ⟨35, true, ((mkRat (4027) 20000))⟩,
    ⟨45, false, ((mkRat (44701) 100000))⟩,
    ⟨157, false, ((mkRat (473033) 1000000))⟩,
    ⟨158, false, ((mkRat (45057) 100000))⟩,
    ⟨345, false, ((mkRat (26027) 62500))⟩,
    ⟨68, false, ((mkRat (133281) 250000))⟩,
    ⟨234, false, ((mkRat (36529) 62500))⟩,
    ⟨47, true, ((mkRat (715959) 1000000))⟩,
    ⟨246, true, ((mkRat (92681) 500000))⟩,
    ⟨346, true, ((mkRat (224883) 1000000))⟩,
    ⟨467, true, ((mkRat (208777) 1000000))⟩,
    ⟨468, true, ((mkRat (40779) 200000))⟩,
    ⟨49, true, ((mkRat (250089) 1000000))⟩,
    ⟨15, true, ((mkRat (11521) 50000))⟩,
    ⟨56, true, ((mkRat (29463) 250000))⟩,
    ⟨57, true, ((mkRat (5299) 40000))⟩,
    ⟨245, true, ((mkRat (200669) 1000000))⟩,
    ⟨135, true, ((mkRat (2076) 15625))⟩,
    ⟨28, true, ((mkRat (27271) 100000))⟩,
    ⟨356, true, ((mkRat (101409) 1000000))⟩,
    ⟨568, true, ((mkRat (132113) 1000000))⟩,
    ⟨25, false, ((mkRat (12071) 25000))⟩,
    ⟨36, false, ((mkRat (168367) 250000))⟩,
    ⟨45, true, ((mkRat (75963) 250000))⟩,
    ⟨47, true, ((mkRat (180967) 250000))⟩,
    ⟨458, false, ((mkRat (53649) 125000))⟩,
    ⟨68, true, ((mkRat (68593) 200000))⟩,
    ⟨148, true, ((mkRat (3577) 31250))⟩,
    ⟨147, true, ((mkRat (149991) 1000000))⟩,
    ⟨345, true, ((mkRat (246507) 1000000))⟩,
    ⟨235, false, ((mkRat (180029) 500000))⟩,
    ⟨578, true, ((mkRat (50899) 500000))⟩,
    ⟨457, true, ((mkRat (149313) 500000))⟩,
    ⟨458, true, ((mkRat (145687) 500000))⟩,
    ⟨459, true, ((mkRat (58327) 500000))⟩,
    ⟨26, false, ((mkRat (684357) 1000000))⟩,
    ⟨468, true, ((mkRat (102503) 500000))⟩,
    ⟨25, true, ((mkRat (178447) 1000000))⟩,
    ⟨35, true, ((mkRat (20253) 100000))⟩,
    ⟨45, false, ((mkRat (44167) 100000))⟩,
    ⟨157, false, ((mkRat (468479) 1000000))⟩,
    ⟨158, false, ((mkRat (222729) 500000))⟩,
    ⟨345, false, ((mkRat (411323) 1000000))⟩,
    ⟨68, false, ((mkRat (264019) 500000))⟩,
    ⟨47, true, ((mkRat (734953) 1000000))⟩,
    ⟨246, true, ((mkRat (37677) 200000))⟩,
    ⟨346, true, ((mkRat (22837) 100000))⟩,
    ⟨467, true, ((mkRat (108817) 500000))⟩,
    ⟨468, true, ((mkRat (51871) 250000))⟩,
    ⟨49, true, ((mkRat (254469) 1000000))⟩,
    ⟨15, true, ((mkRat (9421) 40000))⟩,
    ⟨56, true, ((mkRat (1886) 15625))⟩,
    ⟨57, true, ((mkRat (136777) 1000000))⟩,
    ⟨358, false, ((mkRat (129493) 250000))⟩,
    ⟨245, true, ((mkRat (203439) 1000000))⟩,
    ⟨135, true, ((mkRat (66753) 500000))⟩,
    ⟨28, true, ((mkRat (56007) 200000))⟩,
    ⟨356, true, ((mkRat (12721) 125000))⟩,
    ⟨568, true, ((mkRat (16647) 125000))⟩,
    ⟨25, false, ((mkRat (470653) 1000000))⟩,
    ⟨36, false, ((mkRat (669981) 1000000))⟩,
    ⟨45, true, ((mkRat (19169) 62500))⟩,
    ⟨47, true, ((mkRat (742107) 1000000))⟩,
    ⟨458, false, ((mkRat (21317) 50000))⟩,
    ⟨68, true, ((mkRat (1084) 3125))⟩,
    ⟨148, true, ((mkRat (31229) 250000))⟩,
    ⟨234, false, ((mkRat (283971) 500000))⟩,
    ⟨348, false, ((mkRat (139561) 200000))⟩,
    ⟨147, true, ((mkRat (151233) 1000000))⟩,
    ⟨345, true, ((mkRat (249313) 1000000))⟩,
    ⟨35, false, ((mkRat (217667) 500000))⟩,
    ⟨235, false, ((mkRat (175303) 500000))⟩,
    ⟨578, true, ((mkRat (50949) 500000))⟩,
    ⟨457, true, ((mkRat (61671) 200000))⟩,
    ⟨458, true, ((mkRat (147411) 500000))⟩,
    ⟨459, true, ((mkRat (58763) 500000))⟩,
    ⟨26, false, ((mkRat (338987) 500000))⟩,
    ⟨36, false, ((mkRat (665531) 1000000))⟩,
    ⟨468, true, ((mkRat (20821) 100000))⟩,
    ⟨25, true, ((mkRat (45527) 250000))⟩,
    ⟨35, true, ((mkRat (40709) 200000))⟩,
    ⟨45, false, ((mkRat (219111) 500000))⟩,
    ⟨157, false, ((mkRat (232283) 500000))⟩,
    ⟨158, false, ((mkRat (110309) 250000))⟩,
    ⟨345, false, ((mkRat (406927) 1000000))⟩,
    ⟨68, false, ((mkRat (262417) 500000))⟩,
    ⟨47, true, ((mkRat (187959) 250000))⟩,
    ⟨48, true, ((mkRat (347263) 500000))⟩,
    ⟨246, true, ((mkRat (38091) 200000))⟩,
    ⟨346, true, ((mkRat (230763) 1000000))⟩,
    ⟨348, true, ((mkRat (141113) 500000))⟩,
    ⟨467, true, ((mkRat (44999) 200000))⟩,
    ⟨468, true, ((mkRat (5249) 25000))⟩,
    ⟨49, true, ((mkRat (258357) 1000000))⟩,
    ⟨15, true, ((mkRat (12009) 50000))⟩,
    ⟨56, true, ((mkRat (123221) 1000000))⟩,
    ⟨57, true, ((mkRat (140567) 1000000))⟩,
    ⟨357, false, ((mkRat (265013) 500000))⟩,
    ⟨358, false, ((mkRat (20099) 40000))⟩,
    ⟨78, true, ((mkRat (131757) 1000000))⟩,
    ⟨245, true, ((mkRat (206439) 1000000))⟩,
    ⟨135, true, ((mkRat (134091) 1000000))⟩,
    ⟨28, true, ((mkRat (71667) 250000))⟩,
    ⟨356, true, ((mkRat (25521) 250000))⟩,
    ⟨568, true, ((mkRat (67093) 500000))⟩,
    ⟨24, true, ((mkRat (695251) 1000000))⟩,
    ⟨25, false, ((mkRat (461753) 1000000))⟩,
    ⟨38, true, ((mkRat (1839) 6250))⟩,
    ⟨37, false, ((mkRat (824793) 1000000))⟩,
    ⟨45, true, ((mkRat (309221) 1000000))⟩,
    ⟨47, true, ((mkRat (758143) 1000000))⟩,
    ⟨48, true, ((mkRat (697043) 1000000))⟩,
    ⟨458, false, ((mkRat (423823) 1000000))⟩,
    ⟨68, true, ((mkRat (350407) 1000000))⟩,
    ⟨148, true, ((mkRat (66293) 500000))⟩,
    ⟨234, false, ((mkRat (275547) 500000))⟩,
    ⟨348, false, ((mkRat (135397) 200000))⟩,
    ⟨147, true, ((mkRat (1523) 10000))⟩,
    ⟨345, true, ((mkRat (251673) 1000000))⟩,
    ⟨35, false, ((mkRat (430457) 1000000))⟩,
    ⟨235, false, ((mkRat (68291) 200000))⟩,
    ⟨578, true, ((mkRat (102839) 1000000))⟩,
    ⟨457, true, ((mkRat (316771) 1000000))⟩,
    ⟨458, true, ((mkRat (74513) 250000))⟩,
    ⟨459, true, ((mkRat (118363) 1000000))⟩,
    ⟨26, false, ((mkRat (42097) 62500))⟩,
    ⟨36, false, ((mkRat (165483) 250000))⟩,
    ⟨468, true, ((mkRat (10559) 50000))⟩,
    ⟨25, true, ((mkRat (92793) 500000))⟩,
    ⟨35, true, ((mkRat (102249) 500000))⟩,
    ⟨45, false, ((mkRat (27187) 62500))⟩,
    ⟨157, false, ((mkRat (92223) 200000))⟩,
    ⟨158, false, ((mkRat (87537) 200000))⟩,
    ⟨345, false, ((mkRat (402989) 1000000))⟩,
    ⟨68, false, ((mkRat (65233) 125000))⟩,
    ⟨24, true, ((mkRat (350623) 500000))⟩,
    ⟨47, true, ((mkRat (766559) 1000000))⟩,
    ⟨48, true, ((mkRat (700273) 1000000))⟩,
    ⟨25, true, ((mkRat (186261) 1000000))⟩,
    ⟨234, true, ((mkRat (62977) 500000))⟩,
    ⟨246, true, ((mkRat (9703) 50000))⟩,
    ⟨346, true, ((mkRat (232981) 1000000))⟩,
    ⟨348, true, ((mkRat (70973) 250000))⟩,
    ⟨467, true, ((mkRat (57903) 250000))⟩,
    ⟨468, true, ((mkRat (106719) 500000))⟩,
    ⟨49, true, ((mkRat (263421) 1000000))⟩,
    ⟨489, true, ((mkRat (93091) 1000000))⟩,
    ⟨147, true, ((mkRat (160317) 1000000))⟩,
    ⟨15, true, ((mkRat (244469) 1000000))⟩,
    ⟨56, true, ((mkRat (31381) 250000))⟩,
    ⟨57, true, ((mkRat (7227) 50000))⟩,
    ⟨357, false, ((mkRat (513793) 1000000))⟩,
    ⟨358, false, ((mkRat (488947) 1000000))⟩,
    ⟨78, true, ((mkRat (6831) 50000))⟩,
    ⟨245, true, ((mkRat (210463) 1000000))⟩,
    ⟨135, true, ((mkRat (67339) 500000))⟩,
    ⟨28, true, ((mkRat (73453) 250000))⟩,
    ⟨356, true, ((mkRat (51199) 500000))⟩,
    ⟨568, true, ((mkRat (135881) 1000000))⟩,
    ⟨24, true, ((mkRat (141189) 200000))⟩,
    ⟨25, false, ((mkRat (113757) 250000))⟩,
    ⟨38, true, ((mkRat (147953) 500000))⟩,
    ⟨37, false, ((mkRat (79971) 100000))⟩,
    ⟨45, true, ((mkRat (77881) 250000))⟩,
    ⟨47, true, ((mkRat (154567) 200000))⟩,
    ⟨48, true, ((mkRat (43911) 62500))⟩,
    ⟨458, false, ((mkRat (5269) 12500))⟩,
    ⟨68, true, ((mkRat (70881) 200000))⟩,
    ⟨148, true, ((mkRat (139367) 1000000))⟩,
    ⟨234, false, ((mkRat (533981) 1000000))⟩,
    ⟨348, false, ((mkRat (329397) 500000))⟩,
    ⟨345, true, ((mkRat (253873) 1000000))⟩,
    ⟨35, false, ((mkRat (212977) 500000))⟩,
    ⟨235, false, ((mkRat (332491) 1000000))⟩,
    ⟨578, true, ((mkRat (10417) 100000))⟩,
    ⟨457, true, ((mkRat (324323) 1000000))⟩,
    ⟨458, true, ((mkRat (60493) 200000))⟩,
    ⟨459, true, ((mkRat (119363) 1000000))⟩,
    ⟨26, false, ((mkRat (66969) 100000))⟩,
    ⟨36, false, ((mkRat (658523) 1000000))⟩,
    ⟨468, true, ((mkRat (107437) 500000))⟩,
    ⟨25, true, ((mkRat (190283) 1000000))⟩,
    ⟨35, true, ((mkRat (205947) 1000000))⟩,
    ⟨45, false, ((mkRat (430579) 1000000))⟩,
    ⟨157, false, ((mkRat (91433) 200000))⟩,
    ⟨158, false, ((mkRat (217231) 500000))⟩,
    ⟨345, false, ((mkRat (39881) 100000))⟩,
    ⟨68, false, ((mkRat (51817) 100000))⟩,
    ⟨24, true, ((mkRat (71227) 100000))⟩,
    ⟨47, true, ((mkRat (780387) 1000000))⟩,
    ⟨48, true, ((mkRat (706989) 1000000))⟩,
    ⟨25, true, ((mkRat (38199) 200000))⟩,
    ⟨234, true, ((mkRat (8119) 62500))⟩,
    ⟨246, true, ((mkRat (199299) 1000000))⟩,
    ⟨346, true, ((mkRat (58961) 250000))⟩,
    ⟨348, true, ((mkRat (142919) 500000))⟩,
    ⟨467, true, ((mkRat (59651) 250000))⟩,
    ⟨468, true, ((mkRat (21803) 100000))⟩,
    ⟨49, true, ((mkRat (134499) 500000))⟩,
    ⟨489, true, ((mkRat (94279) 1000000))⟩,
    ⟨15, true, ((mkRat (124639) 500000))⟩,
    ⟨56, true, ((mkRat (32003) 250000))⟩,
    ⟨57, true, ((mkRat (74271) 500000))⟩,
    ⟨357, false, ((mkRat (15529) 31250))⟩,
    ⟨358, false, ((mkRat (475027) 1000000))⟩,
    ⟨78, true, ((mkRat (5663) 40000))⟩,
    ⟨245, true, ((mkRat (215391) 1000000))⟩,
    ⟨135, true, ((mkRat (34067) 250000))⟩,
    ⟨28, true, ((mkRat (18937) 62500))⟩,
    ⟨356, true, ((mkRat (103217) 1000000))⟩,
    ⟨568, true, ((mkRat (138279) 1000000))⟩,
    ⟨24, true, ((mkRat (71791) 100000))⟩,
    ⟨25, false, ((mkRat (224339) 500000))⟩,
    ⟨38, true, ((mkRat (74463) 250000))⟩,
    ⟨37, false, ((mkRat (38717) 50000))⟩,
    ⟨45, true, ((mkRat (78503) 250000))⟩,
    ⟨47, true, ((mkRat (786877) 1000000))⟩,
    ⟨48, true, ((mkRat (709477) 1000000))⟩,
    ⟨458, false, ((mkRat (52379) 125000))⟩,
    ⟨68, true, ((mkRat (359291) 1000000))⟩,
    ⟨234, false, ((mkRat (51591) 100000))⟩,
    ⟨348, false, ((mkRat (320093) 500000))⟩,
    ⟨13, true, ((mkRat (71791) 100000))⟩,
    ⟨345, true, ((mkRat (258459) 1000000))⟩,
    ⟨35, false, ((mkRat (1309) 3125))⟩,
    ⟨578, true, ((mkRat (1651) 15625))⟩,
    ⟨457, true, ((mkRat (332393) 1000000))⟩,
    ⟨458, true, ((mkRat (3853) 12500))⟩,
    ⟨459, true, ((mkRat (24117) 200000))⟩,
    ⟨26, false, ((mkRat (664933) 1000000))⟩,
    ⟨36, false, ((mkRat (40849) 62500))⟩,
    ⟨468, true, ((mkRat (109907) 500000))⟩,
    ⟨15, false, ((mkRat (249483) 500000))⟩,
    ⟨25, true, ((mkRat (39201) 200000))⟩,
    ⟨35, true, ((mkRat (103789) 500000))⟩,
    ⟨45, false, ((mkRat (106201) 250000))⟩,
    ⟨145, false, ((mkRat (87269) 200000))⟩,
    ⟨345, false, ((mkRat (39423) 100000))⟩,
    ⟨457, false, ((mkRat (453023) 1000000))⟩,
    ⟨68, false, ((mkRat (51323) 100000))⟩,
    ⟨36, true, ((mkRat (450723) 1000000))⟩,
    ⟨24, true, ((mkRat (22669) 31250))⟩,
    ⟨48, true, ((mkRat (178813) 250000))⟩,
    ⟨25, true, ((mkRat (196849) 1000000))⟩,
    ⟨234, true, ((mkRat (134161) 1000000))⟩,
    ⟨37, true, ((mkRat (40273) 200000))⟩,
    ⟨246, true, ((mkRat (205963) 1000000))⟩,
    ⟨346, true, ((mkRat (120027) 500000))⟩,
    ⟨348, true, ((mkRat (288233) 1000000))⟩,
    ⟨468, true, ((mkRat (224067) 1000000))⟩,
    ⟨49, true, ((mkRat (138239) 500000))⟩,
    ⟨489, true, ((mkRat (479) 5000))⟩,
    ⟨15, true, ((mkRat (63861) 250000))⟩,
    ⟨56, true, ((mkRat (65591) 500000))⟩,
    ⟨57, true, ((mkRat (152953) 1000000))⟩,
    ⟨78, true, ((mkRat (147173) 1000000))⟩,
    ⟨245, true, ((mkRat (27729) 125000))⟩,
    ⟨27, true, ((mkRat (66449) 250000))⟩,
    ⟨28, true, ((mkRat (158689) 500000))⟩,
    ⟨356, true, ((mkRat (104187) 1000000))⟩,
    ⟨12, true, ((mkRat (545293) 1000000))⟩,
    ⟨14, true, ((mkRat (2741) 25000))⟩,
    ⟨24, true, ((mkRat (732693) 1000000))⟩,
    ⟨26, true, ((mkRat (421031) 1000000))⟩,
    ⟨38, true, ((mkRat (300247) 1000000))⟩,
    ⟨45, true, ((mkRat (158591) 500000))⟩,
    ⟨47, true, ((mkRat (25079) 31250))⟩,
    ⟨48, true, ((mkRat (359211) 500000))⟩,
    ⟨124, true, ((mkRat (391963) 1000000))⟩,
    ⟨13, true, ((mkRat (732693) 1000000))⟩,
    ⟨345, true, ((mkRat (263959) 1000000))⟩,
    ⟨15, true, ((mkRat (257381) 1000000))⟩,
    ⟨16, true, ((mkRat (118583) 1000000))⟩,
    ⟨458, true, ((mkRat (1263) 4000))⟩,
    ⟨16, false, ((mkRat (359917) 1000000))⟩,
    ⟨346, true, ((mkRat (120629) 500000))⟩,
    ⟨468, true, ((mkRat (45281) 200000))⟩,
    ⟨15, false, ((mkRat (245473) 500000))⟩,
    ⟨25, true, ((mkRat (51089) 250000))⟩,
    ⟨35, true, ((mkRat (5241) 25000))⟩,
    ⟨45, false, ((mkRat (208647) 500000))⟩]
theorem bittt_node_rpmmpmmmmStage0Records_eq : bittt_node_rpmmpmmmmStage0Records = bittt_node_rpmmpmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmmmStage0Area0_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area1_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area2_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area3_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area4_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area5_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area6_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area7_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area8_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area9_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area10_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area11_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area12_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area13_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area14_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area15_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area16_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area17_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area18_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area19_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area20_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area21_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area22_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area23_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area24_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area25_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area26_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area27_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area28_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area29_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area30_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area31_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area32_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area33_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area34_checked :
    bittt_node_rpmmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Area_checked :
    bittt_node_rpmmpmmmmStage0.area.check .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12)] bittt_node_rpmmpmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmmStage0Area0_checked, bittt_node_rpmmpmmmmStage0Area1_checked, bittt_node_rpmmpmmmmStage0Area2_checked, bittt_node_rpmmpmmmmStage0Area3_checked, bittt_node_rpmmpmmmmStage0Area4_checked, bittt_node_rpmmpmmmmStage0Area5_checked, bittt_node_rpmmpmmmmStage0Area6_checked, bittt_node_rpmmpmmmmStage0Area7_checked, bittt_node_rpmmpmmmmStage0Area8_checked, bittt_node_rpmmpmmmmStage0Area9_checked, bittt_node_rpmmpmmmmStage0Area10_checked, bittt_node_rpmmpmmmmStage0Area11_checked, bittt_node_rpmmpmmmmStage0Area12_checked, bittt_node_rpmmpmmmmStage0Area13_checked, bittt_node_rpmmpmmmmStage0Area14_checked, bittt_node_rpmmpmmmmStage0Area15_checked, bittt_node_rpmmpmmmmStage0Area16_checked, bittt_node_rpmmpmmmmStage0Area17_checked, bittt_node_rpmmpmmmmStage0Area18_checked, bittt_node_rpmmpmmmmStage0Area19_checked, bittt_node_rpmmpmmmmStage0Area20_checked, bittt_node_rpmmpmmmmStage0Area21_checked, bittt_node_rpmmpmmmmStage0Area22_checked, bittt_node_rpmmpmmmmStage0Area23_checked, bittt_node_rpmmpmmmmStage0Area24_checked, bittt_node_rpmmpmmmmStage0Area25_checked, bittt_node_rpmmpmmmmStage0Area26_checked, bittt_node_rpmmpmmmmStage0Area27_checked, bittt_node_rpmmpmmmmStage0Area28_checked, bittt_node_rpmmpmmmmStage0Area29_checked, bittt_node_rpmmpmmmmStage0Area30_checked, bittt_node_rpmmpmmmmStage0Area31_checked, bittt_node_rpmmpmmmmStage0Area32_checked, bittt_node_rpmmpmmmmStage0Area33_checked, bittt_node_rpmmpmmmmStage0Area34_checked]

theorem bittt_node_rpmmpmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmmmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Factors_checked : bittt_node_rpmmpmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmmmStage0Factors0_checked, bittt_node_rpmmpmmmmStage0Factors1_checked, bittt_node_rpmmpmmmmStage0Factors2_checked, bittt_node_rpmmpmmmmStage0Factors3_checked]

def bittt_node_rpmmpmmmmStage0CutData1 : List Cut := (bittt_node_rpmmpmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmmmStage0CutBox1 : Box := [((mkRat (732693) 1000000), 1), ((mkRat (732693) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (2171) 8000)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (104973) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0CutData1 = some bittt_node_rpmmpmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0CutData2 : List Cut := (bittt_node_rpmmpmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmmmStage0CutBox2 : Box := [((mkRat (732693) 1000000), (mkRat (409897) 500000)), ((mkRat (732693) 1000000), (mkRat (47027) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2741) 25000), (mkRat (2171) 8000)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (842453) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (193633) 250000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0CutBox1 bittt_node_rpmmpmmmmStage0CutData2 = some bittt_node_rpmmpmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0CutData3 : List Cut := (bittt_node_rpmmpmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmmmStage0CutBox3 : Box := [((mkRat (732693) 1000000), (mkRat (409897) 500000)), ((mkRat (732693) 1000000), (mkRat (47027) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (95913) 500000), (mkRat (2171) 8000)), ((mkRat (156979) 500000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (842453) 1000000), 1), ((mkRat (20219) 40000), (mkRat (432641) 500000)), ((mkRat (193633) 250000), (mkRat (441077) 500000)), ((mkRat (309119) 500000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0CutBox2 bittt_node_rpmmpmmmmStage0CutData3 = some bittt_node_rpmmpmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0CutData4 : List Cut := (bittt_node_rpmmpmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmmmStage0CutBox4 : Box := [((mkRat (732693) 1000000), (mkRat (409897) 500000)), ((mkRat (732693) 1000000), (mkRat (47027) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (96901) 500000), (mkRat (2171) 8000)), ((mkRat (520481) 1000000), (mkRat (670057) 1000000)), ((mkRat (8691) 40000), (mkRat (447263) 1000000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (842453) 1000000), 1), ((mkRat (20219) 40000), (mkRat (432641) 500000)), ((mkRat (193633) 250000), (mkRat (441077) 500000)), ((mkRat (309119) 500000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0CutBox3 bittt_node_rpmmpmmmmStage0CutData4 = some bittt_node_rpmmpmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0CutData5 : List Cut := (bittt_node_rpmmpmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmmmStage0CutBox5 : Box := [((mkRat (732693) 1000000), (mkRat (409897) 500000)), ((mkRat (732693) 1000000), (mkRat (47027) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (96901) 500000), (mkRat (2171) 8000)), ((mkRat (520481) 1000000), (mkRat (670057) 1000000)), ((mkRat (8691) 40000), (mkRat (5697) 15625)), ((mkRat (144649) 1000000), (mkRat (14639) 20000)), ((mkRat (13989) 31250), (mkRat (74081) 100000)), ((mkRat (842453) 1000000), 1), ((mkRat (20219) 40000), (mkRat (432641) 500000)), ((mkRat (193633) 250000), (mkRat (441077) 500000)), ((mkRat (309119) 500000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0CutBox4 bittt_node_rpmmpmmmmStage0CutData5 = some bittt_node_rpmmpmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0CutData6 : List Cut := (bittt_node_rpmmpmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmmmStage0CutBox6 : Box := [((mkRat (732693) 1000000), (mkRat (409897) 500000)), ((mkRat (732693) 1000000), (mkRat (47027) 50000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (96901) 500000), (mkRat (2171) 8000)), ((mkRat (520481) 1000000), (mkRat (670057) 1000000)), ((mkRat (8691) 40000), (mkRat (5697) 15625)), ((mkRat (144649) 1000000), (mkRat (19649) 40000)), ((mkRat (13989) 31250), (mkRat (74081) 100000)), ((mkRat (842453) 1000000), 1), ((mkRat (20219) 40000), (mkRat (432641) 500000)), ((mkRat (193633) 250000), (mkRat (441077) 500000)), ((mkRat (309119) 500000), 1), ((mkRat (210021) 500000), (mkRat (439789) 500000)), ((mkRat (68767) 200000), (mkRat (215207) 250000))]
theorem bittt_node_rpmmpmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0CutBox5 bittt_node_rpmmpmmmmStage0CutData6 = some bittt_node_rpmmpmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmmmStage0CutData7 : List Cut := (bittt_node_rpmmpmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmmmStage0CutBox7 : Box := [((mkRat (732693) 1000000), (mkRat (409897) 500000)), ((mkRat (732693) 1000000), (mkRat (47027) 50000)), ((mkRat (93) 1000), (mkRat (14887) 50000)), ((mkRat (96901) 500000), (mkRat (2171) 8000)), ((mkRat (520481) 1000000), (mkRat (670057) 1000000)), ((mkRat (64511) 250000), (mkRat (5697) 15625)), ((mkRat (144649) 1000000), (mkRat (471587) 1000000)), ((mkRat (13989) 31250), (mkRat (74081) 100000)), ((mkRat (842453) 1000000), 1), ((mkRat (20219) 40000), (mkRat (432641) 500000)), ((mkRat (193633) 250000), (mkRat (441077) 500000)), ((mkRat (309119) 500000), 1), ((mkRat (210021) 500000), (mkRat (866477) 1000000)), ((mkRat (68767) 200000), (mkRat (846839) 1000000))]
theorem bittt_node_rpmmpmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0CutBox6 bittt_node_rpmmpmmmmStage0CutData7 = some bittt_node_rpmmpmmmmStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rpmmpmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0.coordinate.updates = some bittt_node_rpmmpmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmmmStage0CutData1 ++ (bittt_node_rpmmpmmmmStage0CutData2 ++ (bittt_node_rpmmpmmmmStage0CutData3 ++ (bittt_node_rpmmpmmmmStage0CutData4 ++ (bittt_node_rpmmpmmmmStage0CutData5 ++ (bittt_node_rpmmpmmmmStage0CutData6 ++ (bittt_node_rpmmpmmmmStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rpmmpmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmmmStage0CutBox7 = bittt_node_rpmmpmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0Input updates = some bittt_node_rpmmpmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmmmStage0Cut6_checked (bittt_node_rpmmpmmmmStage0Cut7_checked))))))))

theorem bittt_node_rpmmpmmmmStage0Coordinate_checked :
    bittt_node_rpmmpmmmmStage0.coordinate.check .bittt bittt_node_rpmmpmmmmStage0Input bittt_node_rpmmpmmmmStage0Facts5 bittt_node_rpmmpmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmmmStage0Factors_checked bittt_node_rpmmpmmmmStage0Cuts_checked

theorem bittt_node_rpmmpmmmmStage0_checked : bittt_node_rpmmpmmmmStage0.check .bittt bittt_node_rpmmpmmmmStage0Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmmmStage0Signs_checked bittt_node_rpmmpmmmmStage0Area_checked (bittt_node_rpmmpmmmmStage0Records_eq ▸ bittt_node_rpmmpmmmmStage0Coordinate_checked)

theorem bittt_node_rpmmpmmmmEnd_checked : bittt_node_rpmmpmmmmEnd.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmmpmmmmStage0_checked
  decide +kernel

def bittt_node_rpmmpmmmm : Branch :=
  .coordinateEnd bittt_node_rpmmpmmmmEnd

theorem bittt_node_rpmmpmmmm_checked : bittt_node_rpmmpmmmm.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmmpmmmmEnd.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true
  rw [bittt_node_rpmmpmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
