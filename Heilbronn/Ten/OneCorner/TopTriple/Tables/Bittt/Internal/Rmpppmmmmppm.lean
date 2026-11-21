module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (4047950347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (209360021) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (302727) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [39, 7, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [4, 12, 5, 7, 39], ⟨areaIndex (0, 2, 5), true, ((mkRat (46961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [21, 1, 22, 0, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [48, 7, 20, 6, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (53279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [29, 0, 20, 8, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [49, 8, 29, 6, 40], ⟨areaIndex (3, 4, 6), true, ((mkRat (28307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 11, 33, 9, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (9399) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [27, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [32, 3, 24, 9, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (13113) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [17, 12, 25, 1, 18, 6, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [53, 47, 6, 18, 1, 25, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (57849) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [52, 13, 16, 27, 11, 34, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (94567) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [53, 14, 6, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [50, 8, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (162533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [51, 39, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (785123) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 33, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (280567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 55, 7, 2, 13, 22, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (2103) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [59, 23, 14, 2, 6, 53, 51], ⟨areaIndex (3, 4, 5), true, ((mkRat (19761) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 63, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (700741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [39, 63, 12, 7, 54, 32, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (503) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [64, 29, 14, 8, 0, 55], ⟨areaIndex (1, 3, 6), true, ((mkRat (13667) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [64, 29, 14, 8, 6, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (2749) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 13, 61, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (1691) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 52, 16, 11, 15, 30, 65], ⟨areaIndex (5, 8, 9), true, ((mkRat (116507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [60, 58, 14, 12, 11, 28, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (29071) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 66, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (24927) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 67, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (760901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [62, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (20037) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [26, 19, 66], ⟨areaIndex (1, 2, 3), true, ((mkRat (36917) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (1004) 3125))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [33, 70, 69], ⟨areaIndex (3, 5, 8), true, ((mkRat (325791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 54, 9, 73, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (10789) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [75, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (130523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [25, 12, 56, 7, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (23503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 77, 34, 9, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (135029) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [74, 12, 25, 1, 18, 6, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (16419) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [78, 79, 6, 18, 1, 25, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (116157) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [78, 14, 6, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (49363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 81, 7, 2, 73, 22, 75], ⟨areaIndex (4, 5, 8), true, ((mkRat (36031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [71, 23, 14, 2, 6, 78, 67], ⟨areaIndex (3, 4, 5), true, ((mkRat (106911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 85, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (684529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [39, 85, 12, 7, 80, 32, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (20413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [86, 29, 14, 8, 0, 81], ⟨areaIndex (1, 3, 6), true, ((mkRat (28033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [86, 29, 14, 8, 6, 85], ⟨areaIndex (3, 4, 6), true, ((mkRat (35727) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 73, 75, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (36149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 52, 16, 11, 15, 76, 87], ⟨areaIndex (5, 8, 9), true, ((mkRat (12227) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [72, 83, 14, 12, 11, 28, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (117133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 88, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (198717) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 89, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (755443) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [84, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (82531) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [26, 19, 88], ⟨areaIndex (1, 2, 3), true, ((mkRat (74533) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 90], ⟨areaIndex (3, 4, 8), true, ((mkRat (82649) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [33, 92, 91], ⟨areaIndex (3, 5, 8), true, ((mkRat (332403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 80, 9, 95, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (355513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [97, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (32893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [25, 12, 82, 7, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (94219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 99, 34, 9, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (136363) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [96, 12, 25, 1, 18, 6, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (32903) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [100, 101, 6, 18, 1, 25, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (58141) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [100, 14, 6, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (12353) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 103, 7, 2, 95, 22, 97], ⟨areaIndex (4, 5, 8), true, ((mkRat (2286) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [93, 23, 14, 2, 6, 100, 89], ⟨areaIndex (3, 4, 5), true, ((mkRat (215557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 107, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (341397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [39, 107, 12, 7, 102, 32, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (25607) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [108, 29, 14, 8, 0, 103], ⟨areaIndex (1, 3, 6), true, ((mkRat (28113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [108, 29, 14, 8, 6, 107], ⟨areaIndex (3, 4, 6), true, ((mkRat (143507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 95, 97, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (14673) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 52, 16, 11, 15, 98, 109], ⟨areaIndex (5, 8, 9), true, ((mkRat (123137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [94, 105, 14, 12, 11, 28, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (117331) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 110, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (198637) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 111, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (188711) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [106, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (20769) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [26, 19, 110], ⟨areaIndex (1, 2, 3), true, ((mkRat (74613) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (33273) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [33, 114, 113], ⟨areaIndex (3, 5, 8), true, ((mkRat (83367) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 102, 9, 117, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (71649) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [119, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (32953) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [25, 12, 104, 7, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (3771) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 121, 34, 9, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (68359) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [118, 12, 25, 1, 18, 6, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (65821) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [122, 123, 6, 18, 1, 25, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (14539) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [122, 14, 6, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (49423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 125, 7, 2, 117, 22, 119], ⟨areaIndex (4, 5, 8), true, ((mkRat (146797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [115, 23, 14, 2, 6, 122, 111], ⟨areaIndex (3, 4, 5), true, ((mkRat (43169) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 129, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (341253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [39, 129, 12, 7, 124, 32, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (51259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [130, 29, 14, 8, 0, 125], ⟨areaIndex (1, 3, 6), true, ((mkRat (14063) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [130, 29, 14, 8, 6, 129], ⟨areaIndex (3, 4, 6), true, ((mkRat (143607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 117, 119, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (73609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 52, 16, 11, 15, 120, 131], ⟨areaIndex (5, 8, 9), true, ((mkRat (123287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [116, 127, 14, 12, 11, 28, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (29339) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 132, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (12414) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 133, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (94343) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [128, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (332797) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [26, 19, 132], ⟨areaIndex (1, 2, 3), true, ((mkRat (37313) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (166609) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [33, 136, 135], ⟨areaIndex (3, 5, 8), true, ((mkRat (333643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 124, 9, 139, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (35891) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [141, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (131867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [25, 12, 126, 7, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (94289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 143, 34, 9, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (34201) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [140, 12, 25, 1, 18, 6, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (131647) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [144, 145, 6, 18, 1, 25, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (116319) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [144, 14, 6, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (98851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 147, 7, 2, 139, 22, 141], ⟨areaIndex (4, 5, 8), true, ((mkRat (36727) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [137, 23, 14, 2, 6, 144, 133], ⟨areaIndex (3, 4, 5), true, ((mkRat (6747) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 151, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (682447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [39, 151, 12, 7, 146, 32, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (102539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [152, 29, 14, 8, 0, 147], ⟨areaIndex (1, 3, 6), true, ((mkRat (56257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [152, 29, 14, 8, 6, 151], ⟨areaIndex (3, 4, 6), true, ((mkRat (143627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 139, 141, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (147329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 52, 16, 11, 15, 142, 153], ⟨areaIndex (5, 8, 9), true, ((mkRat (61657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [138, 149, 14, 12, 11, 28, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (1467) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 154, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (397243) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 155, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (188681) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [150, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (83227) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [26, 19, 154], ⟨areaIndex (1, 2, 3), true, ((mkRat (149257) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (333329) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [33, 158, 157], ⟨areaIndex (3, 5, 8), true, ((mkRat (166837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 146, 9, 161, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (71813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [163, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (3297) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [25, 12, 148, 7, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (23573) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 165, 34, 9, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (5473) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [162, 12, 25, 1, 18, 6, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (2057) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [166, 167, 6, 18, 1, 25, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (116321) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [166, 14, 6, 23, 1, 29, 36], ⟨areaIndex (4, 5, 6), true, ((mkRat (98853) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 163, 16, 161, 52, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (29131) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [171, 12, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (284853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 169, 7, 2, 161, 22, 163], ⟨areaIndex (4, 5, 8), true, ((mkRat (73467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [159, 23, 14, 2, 6, 166, 155], ⟨areaIndex (3, 4, 5), true, ((mkRat (215917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 175, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (341217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [39, 175, 12, 7, 168, 32, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (20509) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [176, 29, 14, 8, 0, 169], ⟨areaIndex (1, 3, 6), true, ((mkRat (28129) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [176, 29, 14, 8, 6, 175], ⟨areaIndex (3, 4, 6), true, ((mkRat (8977) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 161, 163, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (73677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 52, 16, 11, 15, 164, 177], ⟨areaIndex (5, 8, 9), true, ((mkRat (123319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [160, 171, 14, 12, 11, 28, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (58681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [43, 174, 15, 12, 16, 172, 35], ⟨areaIndex (5, 7, 9), true, ((mkRat (6183) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 178, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (198621) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [174, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (166467) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (166677) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [52, 182, 183], ⟨areaIndex (3, 5, 7), true, ((mkRat (7757) 25000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [33, 182, 181], ⟨areaIndex (3, 5, 8), true, ((mkRat (333681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 168, 9, 185, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (179551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [186, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (131883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [25, 12, 170, 7, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (94293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 189, 34, 9, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (136829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 169, 7, 2, 185, 22, 186], ⟨areaIndex (4, 5, 8), true, ((mkRat (146939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [184, 23, 14, 2, 6, 190, 179], ⟨areaIndex (3, 4, 5), true, ((mkRat (215921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 194, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (68243) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [39, 194, 12, 7, 192, 32, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (51273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [195, 29, 14, 8, 0, 169], ⟨areaIndex (1, 3, 6), true, ((mkRat (112517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [195, 29, 14, 8, 6, 194], ⟨areaIndex (3, 4, 6), true, ((mkRat (143633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 185, 186, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (921) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [41, 52, 16, 11, 15, 188, 196], ⟨areaIndex (5, 8, 9), true, ((mkRat (123321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [36, 197, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (794483) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [193, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (332939) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (4167) 12500))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [33, 182, 200], ⟨areaIndex (3, 5, 8), true, ((mkRat (333683) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 35, 203, 16, 202, 52, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (145661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 169, 7, 2, 202, 22, 203], ⟨areaIndex (4, 5, 8), true, ((mkRat (7347) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 52, 16, 11, 202, 203, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (147361) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [206, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (16647) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 33, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (333361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [209, 1, 22, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (32971) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [210, 191, 6, 18, 1, 25, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (58161) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [211, 191, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (60723) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 169, 7, 2, 208, 22, 209], ⟨areaIndex (4, 5, 8), true, ((mkRat (146941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [201, 23, 14, 2, 6, 210, 198], ⟨areaIndex (3, 4, 5), true, ((mkRat (107961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [39, 214, 12, 7, 39], ⟨areaIndex (0, 3, 5), false, ((mkRat (682429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [215, 29, 14, 8, 9, 187], ⟨areaIndex (3, 6, 7), true, ((mkRat (136861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [213, 12, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (332941) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 212 (0, 2, 4) true, [((mkRat (-60723) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 217 (0, 4, 8) false, [((mkRat (-332941) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 209 (3, 4, 8) false, [((mkRat (-1333361) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 25 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 187 (3, 5, 7) false, [((mkRat (-7757) 25000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 216 (3, 6, 7) false, [((mkRat (-136861) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 52 (3, 7, 9) true, [((mkRat (-9399) 100000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 207 (4, 8, 9) false, [((mkRat (-147361) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 205 (4, 7, 9) false, [((mkRat (-145661) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 173 (0, 4, 6) false, [((mkRat (-284853) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 204 (3, 5, 8) false, [((mkRat (-333683) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 169 (1, 3, 5) false, [((mkRat (-2057) 15625), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 197 (1, 3, 6) false, [((mkRat (-112517) 1000000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 24 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (60723) 200000))⟩,
    ⟨1, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨2, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 10, true, ((mkRat (400947) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (230271) 500000))⟩,
    ⟨5, 10, true, ((mkRat (465163) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (39791) 50000))⟩,
    ⟨6, 0, false, ((mkRat (488709) 500000))⟩,
    ⟨7, 1, true, ((mkRat (305957) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (60799) 100000))⟩,
    ⟨7, 5, false, ((mkRat (383573) 500000))⟩,
    ⟨8, 1, false, ((mkRat (247499) 250000))⟩,
    ⟨8, 5, true, ((mkRat (12737) 40000))⟩,
    ⟨9, 4, false, ((mkRat (606823) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (893131) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (880899) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (203317) 250000))⟩,
    ⟨13, 12, true, ((mkRat (382267) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (78659) 250000))⟩,
    ⟨14, 13, false, ((mkRat (400911) 500000))⟩,
    ⟨15, 12, false, ((mkRat (217167) 250000))⟩,
    ⟨16, 4, true, ((mkRat (122613) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (296057) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (301407) 500000))⟩,
    ⟨19, 5, false, ((mkRat (152833) 200000))⟩,
    ⟨20, 7, false, ((mkRat (667859) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (488709) 500000))⟩,
    ⟨22, 4, false, ((mkRat (538573) 1000000))⟩,
    ⟨23, 2, true, ((mkRat (23787) 250000))⟩,
    ⟨1, 9, true, ((mkRat (375703) 500000))⟩,
    ⟨24, 3, true, ((mkRat (23787) 250000))⟩,
    ⟨25, 10, false, ((mkRat (110229) 125000))⟩,
    ⟨5, 9, false, ((mkRat (881783) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (469251) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (399089) 500000))⟩,
    ⟨26, 11, true, ((mkRat (32049) 40000))⟩,
    ⟨6, 0, false, ((mkRat (486433) 500000))⟩,
    ⟨7, 1, true, ((mkRat (324377) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (188919) 250000))⟩,
    ⟨8, 5, true, ((mkRat (319819) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (44653) 50000))⟩,
    ⟨13, 12, true, ((mkRat (79221) 200000))⟩,
    ⟨13, 13, true, ((mkRat (329259) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (799703) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (108331) 125000))⟩,
    ⟨27, 7, true, ((mkRat (121169) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (12343) 100000))⟩,
    ⟨17, 6, true, ((mkRat (296381) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (664441) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (486433) 500000))⟩,
    ⟨28, 3, false, ((mkRat (401003) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (21433) 40000))⟩,
    ⟨29, 8, true, ((mkRat (1517) 2500))⟩,
    ⟨23, 2, true, ((mkRat (95593) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (61893) 200000))⟩,
    ⟨1, 9, true, ((mkRat (150401) 200000))⟩,
    ⟨24, 3, true, ((mkRat (95593) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (220427) 250000))⟩,
    ⟨5, 9, false, ((mkRat (881697) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (2353) 5000))⟩,
    ⟨26, 11, true, ((mkRat (805207) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (969031) 1000000))⟩,
    ⟨7, 1, true, ((mkRat (65497) 200000))⟩,
    ⟨7, 5, false, ((mkRat (375247) 500000))⟩,
    ⟨8, 5, true, ((mkRat (160481) 500000))⟩,
    ⟨10, 6, false, ((mkRat (178043) 200000))⟩,
    ⟨13, 12, true, ((mkRat (398719) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (165887) 500000))⟩,
    ⟨14, 13, false, ((mkRat (799293) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (866279) 1000000))⟩,
    ⟨27, 7, true, ((mkRat (121331) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (123681) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (296451) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (132197) 200000))⟩,
    ⟨21, 1, false, ((mkRat (969031) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (100177) 250000))⟩,
    ⟨22, 4, false, ((mkRat (266383) 500000))⟩,
    ⟨29, 8, true, ((mkRat (151881) 250000))⟩],
    [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (65497) 200000), (mkRat (969031) 1000000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (123681) 1000000), (mkRat (266383) 500000)), ((mkRat (160481) 500000), (mkRat (375247) 500000)), ((mkRat (296451) 1000000), (mkRat (178043) 200000)), ((mkRat (121331) 1000000), (mkRat (132197) 200000)), ((mkRat (151881) 250000), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (398719) 1000000), (mkRat (866279) 1000000)), ((mkRat (165887) 500000), (mkRat (799293) 1000000))]⟩⟩

def bittt_node_rmpppmmmmppmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-12738193853) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-1579451131) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-19608975139) 250000000000)),
    .box (1, 5, 7) true ((mkRat (9863976719) 200000000000)),
    .box (1, 5, 8) true ((mkRat (7211403757) 200000000000)),
    .box (1, 6, 7) true ((mkRat (3027231243) 500000000000)),
    .box (1, 6, 8) true ((mkRat (5450841) 6250000000)),
    .box (1, 7, 9) false ((mkRat (42442578771) 500000000000)),
    .box (1, 8, 9) false ((mkRat (969352939) 15625000000)),
    .box (2, 5, 7) false ((mkRat (91113764339) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (3787200431) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-9426054593) 500000000000)),
    .box (4, 6, 7) true ((mkRat (2051262489) 40000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43799744939) 50000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (939021078961) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (969031) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (213600596237) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (969031) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990861978351) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (738670962167) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (205905489567) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (4775069671) 5000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (804735847249) 1000000000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [14, 2, 15, 0, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (19273) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [17, 1, 18, 0, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (105909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [41, 5, 40, 4, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (23521) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [25, 0, 40, 6, 36], ⟨areaIndex (1, 3, 6), true, ((mkRat (24877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [42, 6, 25, 4, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (15637) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [27, 8, 28, 7, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (94751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 1, 18, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (133477) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [14, 9, 21, 1, 15, 4, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (137623) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [47, 10, 5, 18, 2, 23, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (11647) 125000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [45, 10, 13, 23, 8, 29, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (95103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [43, 6, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (776523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [48, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (34897) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 28, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (281103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 47, 5, 2, 51, 18, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (137493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [50, 19, 11, 2, 4, 46, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (21603) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 54, 9, 5, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (85229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [55, 25, 11, 6, 0, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (113431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [55, 25, 11, 6, 4, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (148949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 45, 13, 8, 51, 52, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (135657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 56, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (3813) 5000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [53, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (323493) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 16, 56], ⟨areaIndex (1, 2, 3), true, ((mkRat (299431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (321657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [62, 1, 18, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (138407) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [61, 9, 21, 1, 15, 4, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (2181) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 64, 5, 2, 60, 18, 62], ⟨areaIndex (4, 5, 8), true, ((mkRat (74073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [59, 19, 11, 2, 4, 63, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (114821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 66, 9, 5, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (33411) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [67, 25, 11, 6, 0, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (58007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [67, 25, 11, 6, 4, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (153877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 45, 13, 8, 60, 62, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (29067) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 68, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (760017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [65, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (167073) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 16, 68], ⟨areaIndex (1, 2, 3), true, ((mkRat (151007) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (66267) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [74, 1, 18, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (69763) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [73, 9, 21, 1, 15, 4, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (17479) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 76, 5, 2, 72, 18, 74], ⟨areaIndex (4, 5, 8), true, ((mkRat (150671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [71, 19, 11, 2, 4, 75, 69], ⟨areaIndex (3, 4, 5), true, ((mkRat (1157) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 78, 9, 5, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (333231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [79, 25, 11, 6, 0, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (23271) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [79, 25, 11, 6, 4, 78], ⟨areaIndex (3, 4, 6), true, ((mkRat (154529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 45, 13, 8, 72, 74, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (147653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 80, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (189919) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [77, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (336671) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 16, 80], ⟨areaIndex (1, 2, 3), true, ((mkRat (60471) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (333653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [86, 1, 18, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (69897) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [85, 9, 21, 1, 15, 4, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (27973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 88, 5, 2, 84, 18, 86], ⟨areaIndex (4, 5, 8), true, ((mkRat (75633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [83, 19, 11, 2, 4, 87, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (57931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 90, 9, 5, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (333069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [91, 25, 11, 6, 0, 88], ⟨areaIndex (1, 3, 6), true, ((mkRat (1819) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [91, 25, 11, 6, 4, 90], ⟨areaIndex (3, 4, 6), true, ((mkRat (154649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 45, 13, 8, 84, 86, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (29641) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 92, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (151923) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [89, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (168633) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 16, 92], ⟨areaIndex (1, 2, 3), true, ((mkRat (18901) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (66841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [98, 1, 18, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (139857) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [97, 9, 21, 1, 15, 4, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (13987) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 100, 5, 2, 96, 18, 98], ⟨areaIndex (4, 5, 8), true, ((mkRat (75703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [95, 19, 11, 2, 4, 99, 93], ⟨areaIndex (3, 4, 5), true, ((mkRat (231793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 102, 9, 5, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (666069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [103, 25, 11, 6, 0, 100], ⟨areaIndex (1, 3, 6), true, ((mkRat (116429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [103, 25, 11, 6, 4, 102], ⟨areaIndex (3, 4, 6), true, ((mkRat (6187) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 45, 13, 8, 96, 98, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (9271) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 104, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (379801) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [35, 105, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (743187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [101, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (168703) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 16, 104], ⟨areaIndex (1, 2, 3), true, ((mkRat (302429) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (5224) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [111, 1, 18, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (4371) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [110, 9, 21, 1, 15, 4, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (4371) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [112, 11, 4, 19, 1, 25, 32], ⟨areaIndex (4, 5, 6), true, ((mkRat (5321) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [114, 9, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (14621) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 113, 5, 2, 109, 18, 111], ⟨areaIndex (4, 5, 8), true, ((mkRat (151439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [107, 19, 11, 2, 4, 112, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (231809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 117, 9, 5, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (666053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [118, 25, 11, 6, 0, 113], ⟨areaIndex (1, 3, 6), true, ((mkRat (7277) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [118, 25, 11, 6, 4, 117], ⟨areaIndex (3, 4, 6), true, ((mkRat (154681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 45, 13, 8, 109, 111, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (148367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [108, 114, 11, 9, 8, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (59817) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 119, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (759599) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [116, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (337439) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (334367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [125, 1, 18, 4, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (34969) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 30, 125, 13, 124, 45, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (9459) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [32, 113, 5, 2, 124, 18, 125], ⟨areaIndex (4, 5, 8), true, ((mkRat (151447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [123, 19, 11, 2, 4, 126, 120], ⟨areaIndex (3, 4, 5), true, ((mkRat (231813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 129, 9, 5, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (666049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [130, 25, 11, 6, 0, 113], ⟨areaIndex (1, 3, 6), true, ((mkRat (116433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 45, 13, 8, 124, 125, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (74187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [39, 128, 12, 9, 13, 127, 30], ⟨areaIndex (5, 7, 9), true, ((mkRat (49871) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [128, 9, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (337447) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (167187) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [45, 122, 133], ⟨areaIndex (3, 5, 7), true, ((mkRat (314127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [136, 6, 25, 7, 130], ⟨areaIndex (3, 6, 7), true, ((mkRat (35191) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 30, 135, 13, 134, 45, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (75673) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 29 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 21 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 137 (3, 6, 7) false, [((mkRat (-35191) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 138 (4, 7, 9) false, [((mkRat (-75673) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 6 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 115 (0, 4, 6) false, [((mkRat (-14621) 50000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 113 (1, 3, 5) false, [((mkRat (-4371) 31250), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 131 (1, 3, 6) false, [((mkRat (-116433) 1000000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (23993) 250000))⟩,
    ⟨1, 2, false, ((mkRat (61791) 200000))⟩,
    ⟨1, 9, true, ((mkRat (150461) 200000))⟩,
    ⟨2, 3, true, ((mkRat (23993) 250000))⟩,
    ⟨3, 10, false, ((mkRat (440819) 500000))⟩,
    ⟨4, 9, false, ((mkRat (88163) 100000))⟩,
    ⟨4, 10, true, ((mkRat (471433) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (403799) 500000))⟩,
    ⟨6, 0, false, ((mkRat (966933) 1000000))⟩,
    ⟨7, 1, true, ((mkRat (329103) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (186887) 250000))⟩,
    ⟨8, 5, true, ((mkRat (160631) 500000))⟩,
    ⟨9, 6, false, ((mkRat (441393) 500000))⟩,
    ⟨10, 12, true, ((mkRat (399551) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (66513) 200000))⟩,
    ⟨11, 13, false, ((mkRat (396419) 500000))⟩,
    ⟨12, 12, false, ((mkRat (866151) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (2429) 20000))⟩,
    ⟨14, 4, true, ((mkRat (15479) 125000))⟩,
    ⟨15, 6, true, ((mkRat (12163) 40000))⟩,
    ⟨16, 5, false, ((mkRat (745583) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (325213) 500000))⟩,
    ⟨18, 1, false, ((mkRat (966933) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (400457) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (531457) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (121627) 200000))⟩,
    ⟨0, 2, true, ((mkRat (4809) 50000))⟩,
    ⟨1, 2, false, ((mkRat (154267) 500000))⟩,
    ⟨1, 9, true, ((mkRat (75249) 100000))⟩,
    ⟨2, 3, true, ((mkRat (4809) 50000))⟩,
    ⟨3, 10, false, ((mkRat (881597) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (110199) 125000))⟩,
    ⟨4, 10, true, ((mkRat (235961) 500000))⟩,
    ⟨5, 11, true, ((mkRat (808987) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (965691) 1000000))⟩,
    ⟨7, 1, true, ((mkRat (164939) 500000))⟩,
    ⟨8, 5, true, ((mkRat (12859) 40000))⟩,
    ⟨9, 6, false, ((mkRat (176459) 200000))⟩,
    ⟨10, 12, true, ((mkRat (203119) 500000))⟩,
    ⟨10, 13, true, ((mkRat (13317) 40000))⟩,
    ⟨11, 13, false, ((mkRat (791929) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (86609) 100000))⟩,
    ⟨13, 7, true, ((mkRat (24449) 200000))⟩,
    ⟨14, 4, true, ((mkRat (123919) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (304177) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (148877) 200000))⟩,
    ⟨17, 7, false, ((mkRat (324683) 500000))⟩,
    ⟨18, 1, false, ((mkRat (965691) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (400319) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (132657) 250000))⟩,
    ⟨21, 8, true, ((mkRat (76059) 125000))⟩,
    ⟨0, 2, true, ((mkRat (6019) 62500))⟩,
    ⟨1, 2, false, ((mkRat (308301) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (376299) 500000))⟩,
    ⟨2, 3, true, ((mkRat (6019) 62500))⟩,
    ⟨3, 10, false, ((mkRat (881573) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (88157) 100000))⟩,
    ⟨4, 10, true, ((mkRat (47221) 100000))⟩,
    ⟨5, 11, true, ((mkRat (809797) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (964971) 1000000))⟩,
    ⟨7, 1, true, ((mkRat (82587) 250000))⟩,
    ⟨8, 5, true, ((mkRat (80399) 250000))⟩,
    ⟨9, 6, false, ((mkRat (440763) 500000))⟩,
    ⟨10, 12, true, ((mkRat (81457) 200000))⟩,
    ⟨10, 13, true, ((mkRat (83281) 250000))⟩,
    ⟨11, 13, false, ((mkRat (197943) 250000))⟩,
    ⟨12, 12, false, ((mkRat (173211) 200000))⟩,
    ⟨13, 7, true, ((mkRat (122293) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (12397) 100000))⟩,
    ⟨15, 6, true, ((mkRat (304197) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (185923) 250000))⟩,
    ⟨17, 7, false, ((mkRat (648781) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (964971) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (400237) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (10603) 20000))⟩,
    ⟨21, 8, true, ((mkRat (19021) 31250))⟩],
    [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]⟩⟩

def bittt_node_rmpppmmmmppmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmppmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppmmmmppmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmppmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmStage0Facts1 : List SFact := bittt_node_rmpppmmmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage0Facts0
theorem bittt_node_rmpppmmmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts0 bittt_node_rmpppmmmmppmStage0SignData1 = some bittt_node_rmpppmmmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmppmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmStage0Facts2 : List SFact := bittt_node_rmpppmmmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage0Facts1
theorem bittt_node_rmpppmmmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts1 bittt_node_rmpppmmmmppmStage0SignData2 = some bittt_node_rmpppmmmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmppmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmStage0Facts3 : List SFact := bittt_node_rmpppmmmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage0Facts2
theorem bittt_node_rmpppmmmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts2 bittt_node_rmpppmmmmppmStage0SignData3 = some bittt_node_rmpppmmmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmppmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmStage0Facts4 : List SFact := bittt_node_rmpppmmmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage0Facts3
theorem bittt_node_rmpppmmmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts3 bittt_node_rmpppmmmmppmStage0SignData4 = some bittt_node_rmpppmmmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmppmStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmppmStage0Facts5 : List SFact := bittt_node_rmpppmmmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage0Facts4
theorem bittt_node_rmpppmmmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts4 bittt_node_rmpppmmmmppmStage0SignData5 = some bittt_node_rmpppmmmmppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts0 bittt_node_rmpppmmmmppmStage0.signs = some bittt_node_rmpppmmmmppmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmppmStage0SignData1 ++ (bittt_node_rmpppmmmmppmStage0SignData2 ++ (bittt_node_rmpppmmmmppmStage0SignData3 ++ (bittt_node_rmpppmmmmppmStage0SignData4 ++ (bittt_node_rmpppmmmmppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts0 steps = some bittt_node_rmpppmmmmppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppmStage0Signs4_checked (bittt_node_rmpppmmmmppmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Seeds_checked : bittt_node_rmpppmmmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmStage0Seeds0_checked, bittt_node_rmpppmmmmppmStage0Seeds1_checked, bittt_node_rmpppmmmmppmStage0Seeds2_checked, bittt_node_rmpppmmmmppmStage0Seeds3_checked, bittt_node_rmpppmmmmppmStage0Seeds4_checked, bittt_node_rmpppmmmmppmStage0Seeds5_checked]

def bittt_node_rmpppmmmmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (209360021) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (302727) 1000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨25, true, ((mkRat (46961) 500000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (53279) 500000))⟩,
    ⟨136, true, ((mkRat (18867) 200000))⟩,
    ⟨346, true, ((mkRat (28307) 250000))⟩,
    ⟨379, true, ((mkRat (9399) 100000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨78, true, ((mkRat (13113) 100000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨245, true, ((mkRat (57849) 500000))⟩,
    ⟨489, true, ((mkRat (94567) 1000000))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨16, false, ((mkRat (162533) 200000))⟩,
    ⟨46, false, ((mkRat (785123) 1000000))⟩,
    ⟨348, true, ((mkRat (280567) 1000000))⟩,
    ⟨458, true, ((mkRat (2103) 15625))⟩,
    ⟨345, true, ((mkRat (19761) 100000))⟩,
    ⟨35, false, ((mkRat (700741) 1000000))⟩,
    ⟨578, true, ((mkRat (503) 5000))⟩,
    ⟨136, true, ((mkRat (13667) 125000))⟩,
    ⟨346, true, ((mkRat (2749) 20000))⟩,
    ⟨489, true, ((mkRat (1691) 12500))⟩,
    ⟨589, true, ((mkRat (116507) 1000000))⟩,
    ⟨359, true, ((mkRat (29071) 250000))⟩,
    ⟨16, false, ((mkRat (24927) 31250))⟩,
    ⟨46, false, ((mkRat (760901) 1000000))⟩,
    ⟨48, true, ((mkRat (20037) 62500))⟩,
    ⟨123, true, ((mkRat (36917) 125000))⟩,
    ⟨348, true, ((mkRat (1004) 3125))⟩,
    ⟨358, true, ((mkRat (325791) 1000000))⟩,
    ⟨47, true, ((mkRat (10789) 31250))⟩,
    ⟨134, true, ((mkRat (130523) 1000000))⟩,
    ⟨25, true, ((mkRat (23503) 250000))⟩,
    ⟨78, true, ((mkRat (135029) 1000000))⟩,
    ⟨135, true, ((mkRat (16419) 125000))⟩,
    ⟨245, true, ((mkRat (116157) 1000000))⟩,
    ⟨456, true, ((mkRat (49363) 500000))⟩,
    ⟨458, true, ((mkRat (36031) 250000))⟩,
    ⟨345, true, ((mkRat (106911) 500000))⟩,
    ⟨35, false, ((mkRat (684529) 1000000))⟩,
    ⟨578, true, ((mkRat (20413) 200000))⟩,
    ⟨136, true, ((mkRat (28033) 250000))⟩,
    ⟨346, true, ((mkRat (35727) 250000))⟩,
    ⟨489, true, ((mkRat (36149) 250000))⟩,
    ⟨589, true, ((mkRat (12227) 100000))⟩,
    ⟨359, true, ((mkRat (117133) 1000000))⟩,
    ⟨16, false, ((mkRat (198717) 250000))⟩,
    ⟨46, false, ((mkRat (755443) 1000000))⟩,
    ⟨48, true, ((mkRat (82531) 250000))⟩,
    ⟨123, true, ((mkRat (74533) 250000))⟩,
    ⟨348, true, ((mkRat (82649) 250000))⟩,
    ⟨358, true, ((mkRat (332403) 1000000))⟩,
    ⟨47, true, ((mkRat (355513) 1000000))⟩,
    ⟨134, true, ((mkRat (32893) 250000))⟩,
    ⟨25, true, ((mkRat (94219) 1000000))⟩,
    ⟨78, true, ((mkRat (136363) 1000000))⟩,
    ⟨135, true, ((mkRat (32903) 250000))⟩,
    ⟨245, true, ((mkRat (58141) 500000))⟩,
    ⟨456, true, ((mkRat (12353) 125000))⟩,
    ⟨458, true, ((mkRat (2286) 15625))⟩,
    ⟨345, true, ((mkRat (215557) 1000000))⟩,
    ⟨35, false, ((mkRat (341397) 500000))⟩,
    ⟨578, true, ((mkRat (25607) 250000))⟩,
    ⟨136, true, ((mkRat (28113) 250000))⟩,
    ⟨346, true, ((mkRat (143507) 1000000))⟩,
    ⟨489, true, ((mkRat (14673) 100000))⟩,
    ⟨589, true, ((mkRat (123137) 1000000))⟩,
    ⟨359, true, ((mkRat (117331) 1000000))⟩,
    ⟨16, false, ((mkRat (198637) 250000))⟩,
    ⟨46, false, ((mkRat (188711) 250000))⟩,
    ⟨48, true, ((mkRat (20769) 62500))⟩,
    ⟨123, true, ((mkRat (74613) 250000))⟩,
    ⟨348, true, ((mkRat (33273) 100000))⟩,
    ⟨358, true, ((mkRat (83367) 250000))⟩,
    ⟨47, true, ((mkRat (71649) 200000))⟩,
    ⟨134, true, ((mkRat (32953) 250000))⟩,
    ⟨25, true, ((mkRat (3771) 40000))⟩,
    ⟨78, true, ((mkRat (68359) 500000))⟩,
    ⟨135, true, ((mkRat (65821) 500000))⟩,
    ⟨245, true, ((mkRat (14539) 125000))⟩,
    ⟨456, true, ((mkRat (49423) 500000))⟩,
    ⟨458, true, ((mkRat (146797) 1000000))⟩,
    ⟨345, true, ((mkRat (43169) 200000))⟩,
    ⟨35, false, ((mkRat (341253) 500000))⟩,
    ⟨578, true, ((mkRat (51259) 500000))⟩,
    ⟨136, true, ((mkRat (14063) 125000))⟩,
    ⟨346, true, ((mkRat (143607) 1000000))⟩,
    ⟨489, true, ((mkRat (73609) 500000))⟩,
    ⟨589, true, ((mkRat (123287) 1000000))⟩,
    ⟨359, true, ((mkRat (29339) 250000))⟩,
    ⟨16, false, ((mkRat (12414) 15625))⟩,
    ⟨46, false, ((mkRat (94343) 125000))⟩,
    ⟨48, true, ((mkRat (332797) 1000000))⟩,
    ⟨123, true, ((mkRat (37313) 125000))⟩,
    ⟨348, true, ((mkRat (166609) 500000))⟩,
    ⟨358, true, ((mkRat (333643) 1000000))⟩,
    ⟨47, true, ((mkRat (35891) 100000))⟩,
    ⟨134, true, ((mkRat (131867) 1000000))⟩,
    ⟨25, true, ((mkRat (94289) 1000000))⟩,
    ⟨78, true, ((mkRat (34201) 250000))⟩,
    ⟨135, true, ((mkRat (131647) 1000000))⟩,
    ⟨245, true, ((mkRat (116319) 1000000))⟩,
    ⟨456, true, ((mkRat (98851) 1000000))⟩,
    ⟨458, true, ((mkRat (36727) 250000))⟩,
    ⟨345, true, ((mkRat (6747) 31250))⟩,
    ⟨35, false, ((mkRat (682447) 1000000))⟩,
    ⟨578, true, ((mkRat (102539) 1000000))⟩,
    ⟨136, true, ((mkRat (56257) 500000))⟩,
    ⟨346, true, ((mkRat (143627) 1000000))⟩,
    ⟨489, true, ((mkRat (147329) 1000000))⟩,
    ⟨589, true, ((mkRat (61657) 500000))⟩,
    ⟨359, true, ((mkRat (1467) 12500))⟩,
    ⟨16, false, ((mkRat (397243) 500000))⟩,
    ⟨46, false, ((mkRat (188681) 250000))⟩,
    ⟨48, true, ((mkRat (83227) 250000))⟩,
    ⟨123, true, ((mkRat (149257) 500000))⟩,
    ⟨348, true, ((mkRat (333329) 1000000))⟩,
    ⟨358, true, ((mkRat (166837) 500000))⟩,
    ⟨47, true, ((mkRat (71813) 200000))⟩,
    ⟨134, true, ((mkRat (3297) 25000))⟩,
    ⟨25, true, ((mkRat (23573) 250000))⟩,
    ⟨78, true, ((mkRat (5473) 40000))⟩,
    ⟨135, true, ((mkRat (2057) 15625))⟩,
    ⟨245, true, ((mkRat (116321) 1000000))⟩,
    ⟨456, true, ((mkRat (98853) 1000000))⟩,
    ⟨479, true, ((mkRat (29131) 200000))⟩,
    ⟨46, true, ((mkRat (284853) 1000000))⟩,
    ⟨458, true, ((mkRat (73467) 500000))⟩,
    ⟨345, true, ((mkRat (215917) 1000000))⟩,
    ⟨35, false, ((mkRat (341217) 500000))⟩,
    ⟨578, true, ((mkRat (20509) 200000))⟩,
    ⟨136, true, ((mkRat (28129) 250000))⟩,
    ⟨346, true, ((mkRat (8977) 62500))⟩,
    ⟨489, true, ((mkRat (73677) 500000))⟩,
    ⟨589, true, ((mkRat (123319) 1000000))⟩,
    ⟨359, true, ((mkRat (58681) 500000))⟩,
    ⟨579, true, ((mkRat (6183) 62500))⟩,
    ⟨16, false, ((mkRat (198621) 250000))⟩,
    ⟨48, true, ((mkRat (166467) 500000))⟩,
    ⟨348, true, ((mkRat (166677) 500000))⟩,
    ⟨357, true, ((mkRat (7757) 25000))⟩,
    ⟨358, true, ((mkRat (333681) 1000000))⟩,
    ⟨47, true, ((mkRat (179551) 500000))⟩,
    ⟨134, true, ((mkRat (131883) 1000000))⟩,
    ⟨25, true, ((mkRat (94293) 1000000))⟩,
    ⟨78, true, ((mkRat (136829) 1000000))⟩,
    ⟨458, true, ((mkRat (146939) 1000000))⟩,
    ⟨345, true, ((mkRat (215921) 1000000))⟩,
    ⟨35, false, ((mkRat (68243) 100000))⟩,
    ⟨578, true, ((mkRat (51273) 500000))⟩,
    ⟨136, true, ((mkRat (112517) 1000000))⟩,
    ⟨346, true, ((mkRat (143633) 1000000))⟩,
    ⟨489, true, ((mkRat (921) 6250))⟩,
    ⟨589, true, ((mkRat (123321) 1000000))⟩,
    ⟨16, false, ((mkRat (794483) 1000000))⟩,
    ⟨48, true, ((mkRat (332939) 1000000))⟩,
    ⟨348, true, ((mkRat (4167) 12500))⟩,
    ⟨358, true, ((mkRat (333683) 1000000))⟩,
    ⟨479, true, ((mkRat (145661) 1000000))⟩,
    ⟨458, true, ((mkRat (7347) 50000))⟩,
    ⟨489, true, ((mkRat (147361) 1000000))⟩,
    ⟨48, true, ((mkRat (16647) 50000))⟩,
    ⟨348, true, ((mkRat (333361) 1000000))⟩,
    ⟨134, true, ((mkRat (32971) 250000))⟩,
    ⟨245, true, ((mkRat (58161) 500000))⟩,
    ⟨24, true, ((mkRat (60723) 200000))⟩,
    ⟨458, true, ((mkRat (146941) 1000000))⟩,
    ⟨345, true, ((mkRat (107961) 500000))⟩,
    ⟨35, false, ((mkRat (682429) 1000000))⟩,
    ⟨367, true, ((mkRat (136861) 1000000))⟩,
    ⟨48, true, ((mkRat (332941) 1000000))⟩]
theorem bittt_node_rmpppmmmmppmStage0Records_eq : bittt_node_rmpppmmmmppmStage0Records = bittt_node_rmpppmmmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmStage0Area0_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area1_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area2_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area3_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area4_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area5_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area6_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area7_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area8_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area9_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area10_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area11_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area12_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area13_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area14_checked :
    bittt_node_rmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records (168,4) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Area_checked :
    bittt_node_rmpppmmmmppmStage0.area.check .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 4)] bittt_node_rmpppmmmmppmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmStage0Area0_checked, bittt_node_rmpppmmmmppmStage0Area1_checked, bittt_node_rmpppmmmmppmStage0Area2_checked, bittt_node_rmpppmmmmppmStage0Area3_checked, bittt_node_rmpppmmmmppmStage0Area4_checked, bittt_node_rmpppmmmmppmStage0Area5_checked, bittt_node_rmpppmmmmppmStage0Area6_checked, bittt_node_rmpppmmmmppmStage0Area7_checked, bittt_node_rmpppmmmmppmStage0Area8_checked, bittt_node_rmpppmmmmppmStage0Area9_checked, bittt_node_rmpppmmmmppmStage0Area10_checked, bittt_node_rmpppmmmmppmStage0Area11_checked, bittt_node_rmpppmmmmppmStage0Area12_checked, bittt_node_rmpppmmmmppmStage0Area13_checked, bittt_node_rmpppmmmmppmStage0Area14_checked]

theorem bittt_node_rmpppmmmmppmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmppmStage0.coordinate.factors (24,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Factors_checked : bittt_node_rmpppmmmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmStage0Factors0_checked, bittt_node_rmpppmmmmppmStage0Factors1_checked, bittt_node_rmpppmmmmppmStage0Factors2_checked, bittt_node_rmpppmmmmppmStage0Factors3_checked]

def bittt_node_rmpppmmmmppmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (60723) 200000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (400947) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0CutData1 = some bittt_node_rmpppmmmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (305957) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox1 bittt_node_rmpppmmmmppmStage0CutData2 = some bittt_node_rmpppmmmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (305957) 1000000), (mkRat (247499) 250000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (606823) 1000000)), ((mkRat (12737) 40000), (mkRat (383573) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox2 bittt_node_rmpppmmmmppmStage0CutData3 = some bittt_node_rmpppmmmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (305957) 1000000), (mkRat (247499) 250000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (606823) 1000000)), ((mkRat (12737) 40000), (mkRat (383573) 500000)), ((mkRat (295487) 1000000), (mkRat (893131) 1000000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (382267) 1000000), (mkRat (880899) 1000000)), ((mkRat (78659) 250000), (mkRat (203317) 250000))]
theorem bittt_node_rmpppmmmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox3 bittt_node_rmpppmmmmppmStage0CutData4 = some bittt_node_rmpppmmmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (305957) 1000000), (mkRat (247499) 250000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (122613) 1000000), (mkRat (301407) 500000)), ((mkRat (12737) 40000), (mkRat (383573) 500000)), ((mkRat (296057) 1000000), (mkRat (893131) 1000000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (382267) 1000000), (mkRat (217167) 250000)), ((mkRat (78659) 250000), (mkRat (400911) 500000))]
theorem bittt_node_rmpppmmmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox4 bittt_node_rmpppmmmmppmStage0CutData5 = some bittt_node_rmpppmmmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (305957) 1000000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (122613) 1000000), (mkRat (538573) 1000000)), ((mkRat (12737) 40000), (mkRat (152833) 200000)), ((mkRat (296057) 1000000), (mkRat (893131) 1000000)), ((mkRat (753) 6250), (mkRat (667859) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (382267) 1000000), (mkRat (217167) 250000)), ((mkRat (78659) 250000), (mkRat (400911) 500000))]
theorem bittt_node_rmpppmmmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox5 bittt_node_rmpppmmmmppmStage0CutData6 = some bittt_node_rmpppmmmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (488709) 500000)), ((mkRat (305957) 1000000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (122613) 1000000), (mkRat (538573) 1000000)), ((mkRat (12737) 40000), (mkRat (152833) 200000)), ((mkRat (296057) 1000000), (mkRat (893131) 1000000)), ((mkRat (753) 6250), (mkRat (667859) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (39791) 50000), 1), ((mkRat (382267) 1000000), (mkRat (217167) 250000)), ((mkRat (78659) 250000), (mkRat (400911) 500000))]
theorem bittt_node_rmpppmmmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox6 bittt_node_rmpppmmmmppmStage0CutData7 = some bittt_node_rmpppmmmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (324377) 1000000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (122613) 1000000), (mkRat (538573) 1000000)), ((mkRat (12737) 40000), (mkRat (188919) 250000)), ((mkRat (296057) 1000000), (mkRat (893131) 1000000)), ((mkRat (753) 6250), (mkRat (667859) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (382267) 1000000), (mkRat (217167) 250000)), ((mkRat (78659) 250000), (mkRat (400911) 500000))]
theorem bittt_node_rmpppmmmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox7 bittt_node_rmpppmmmmppmStage0CutData8 = some bittt_node_rmpppmmmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (324377) 1000000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (122613) 1000000), (mkRat (538573) 1000000)), ((mkRat (319819) 1000000), (mkRat (188919) 250000)), ((mkRat (296057) 1000000), (mkRat (44653) 50000)), ((mkRat (753) 6250), (mkRat (667859) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (79221) 200000), (mkRat (217167) 250000)), ((mkRat (329259) 1000000), (mkRat (799703) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox8 bittt_node_rmpppmmmmppmStage0CutData9 = some bittt_node_rmpppmmmmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (324377) 1000000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (12343) 100000), (mkRat (538573) 1000000)), ((mkRat (319819) 1000000), (mkRat (188919) 250000)), ((mkRat (296381) 1000000), (mkRat (44653) 50000)), ((mkRat (121169) 1000000), (mkRat (664441) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (79221) 200000), (mkRat (108331) 125000)), ((mkRat (329259) 1000000), (mkRat (799703) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox9 bittt_node_rmpppmmmmppmStage0CutData10 = some bittt_node_rmpppmmmmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (324377) 1000000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (401003) 1000000)), ((mkRat (12343) 100000), (mkRat (21433) 40000)), ((mkRat (319819) 1000000), (mkRat (188919) 250000)), ((mkRat (296381) 1000000), (mkRat (44653) 50000)), ((mkRat (121169) 1000000), (mkRat (664441) 1000000)), ((mkRat (1517) 2500), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (32049) 40000), 1), ((mkRat (79221) 200000), (mkRat (108331) 125000)), ((mkRat (329259) 1000000), (mkRat (799703) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox10 bittt_node_rmpppmmmmppmStage0CutData11 = some bittt_node_rmpppmmmmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (486433) 500000)), ((mkRat (324377) 1000000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (12343) 100000), (mkRat (21433) 40000)), ((mkRat (319819) 1000000), (mkRat (188919) 250000)), ((mkRat (296381) 1000000), (mkRat (44653) 50000)), ((mkRat (121169) 1000000), (mkRat (664441) 1000000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (469251) 1000000), (mkRat (220427) 250000)), ((mkRat (32049) 40000), 1), ((mkRat (79221) 200000), (mkRat (108331) 125000)), ((mkRat (329259) 1000000), (mkRat (799703) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox11 bittt_node_rmpppmmmmppmStage0CutData12 = some bittt_node_rmpppmmmmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData13 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (65497) 200000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (12343) 100000), (mkRat (21433) 40000)), ((mkRat (319819) 1000000), (mkRat (375247) 500000)), ((mkRat (296381) 1000000), (mkRat (44653) 50000)), ((mkRat (121169) 1000000), (mkRat (664441) 1000000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (79221) 200000), (mkRat (108331) 125000)), ((mkRat (329259) 1000000), (mkRat (799703) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox12 bittt_node_rmpppmmmmppmStage0CutData13 = some bittt_node_rmpppmmmmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData14 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (65497) 200000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (12343) 100000), (mkRat (21433) 40000)), ((mkRat (160481) 500000), (mkRat (375247) 500000)), ((mkRat (296381) 1000000), (mkRat (178043) 200000)), ((mkRat (121169) 1000000), (mkRat (664441) 1000000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (398719) 1000000), (mkRat (108331) 125000)), ((mkRat (165887) 500000), (mkRat (799293) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox13 bittt_node_rmpppmmmmppmStage0CutData14 = some bittt_node_rmpppmmmmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData15 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmppmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (65497) 200000), (mkRat (486433) 500000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (401003) 1000000)), ((mkRat (123681) 1000000), (mkRat (21433) 40000)), ((mkRat (160481) 500000), (mkRat (375247) 500000)), ((mkRat (296451) 1000000), (mkRat (178043) 200000)), ((mkRat (121331) 1000000), (mkRat (132197) 200000)), ((mkRat (1517) 2500), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (398719) 1000000), (mkRat (866279) 1000000)), ((mkRat (165887) 500000), (mkRat (799293) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox14 bittt_node_rmpppmmmmppmStage0CutData15 = some bittt_node_rmpppmmmmppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage0CutData16 : List Cut := (bittt_node_rmpppmmmmppmStage0.coordinate.updates.drop 75).take 4
def bittt_node_rmpppmmmmppmStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (65497) 200000), (mkRat (969031) 1000000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (123681) 1000000), (mkRat (266383) 500000)), ((mkRat (160481) 500000), (mkRat (375247) 500000)), ((mkRat (296451) 1000000), (mkRat (178043) 200000)), ((mkRat (121331) 1000000), (mkRat (132197) 200000)), ((mkRat (151881) 250000), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (398719) 1000000), (mkRat (866279) 1000000)), ((mkRat (165887) 500000), (mkRat (799293) 1000000))]
theorem bittt_node_rmpppmmmmppmStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0CutBox15 bittt_node_rmpppmmmmppmStage0CutData16 = some bittt_node_rmpppmmmmppmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0.coordinate.updates = some bittt_node_rmpppmmmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppmStage0CutData1 ++ (bittt_node_rmpppmmmmppmStage0CutData2 ++ (bittt_node_rmpppmmmmppmStage0CutData3 ++ (bittt_node_rmpppmmmmppmStage0CutData4 ++ (bittt_node_rmpppmmmmppmStage0CutData5 ++ (bittt_node_rmpppmmmmppmStage0CutData6 ++ (bittt_node_rmpppmmmmppmStage0CutData7 ++ (bittt_node_rmpppmmmmppmStage0CutData8 ++ (bittt_node_rmpppmmmmppmStage0CutData9 ++ (bittt_node_rmpppmmmmppmStage0CutData10 ++ (bittt_node_rmpppmmmmppmStage0CutData11 ++ (bittt_node_rmpppmmmmppmStage0CutData12 ++ (bittt_node_rmpppmmmmppmStage0CutData13 ++ (bittt_node_rmpppmmmmppmStage0CutData14 ++ (bittt_node_rmpppmmmmppmStage0CutData15 ++ (bittt_node_rmpppmmmmppmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppmStage0CutBox16 = bittt_node_rmpppmmmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0Input updates = some bittt_node_rmpppmmmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage0Cut15_checked (bittt_node_rmpppmmmmppmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppmmmmppmStage0Coordinate_checked :
    bittt_node_rmpppmmmmppmStage0.coordinate.check .bittt bittt_node_rmpppmmmmppmStage0Input bittt_node_rmpppmmmmppmStage0Facts5 bittt_node_rmpppmmmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppmStage0Factors_checked bittt_node_rmpppmmmmppmStage0Cuts_checked

theorem bittt_node_rmpppmmmmppmStage0_checked : bittt_node_rmpppmmmmppmStage0.check .bittt bittt_node_rmpppmmmmppmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppmStage0Signs_checked bittt_node_rmpppmmmmppmStage0Area_checked (bittt_node_rmpppmmmmppmStage0Records_eq ▸ bittt_node_rmpppmmmmppmStage0Coordinate_checked)

def bittt_node_rmpppmmmmppmStage1Input : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (65497) 200000), (mkRat (969031) 1000000)), ((mkRat (95593) 1000000), (mkRat (61893) 200000)), ((mkRat (95593) 1000000), (mkRat (100177) 250000)), ((mkRat (123681) 1000000), (mkRat (266383) 500000)), ((mkRat (160481) 500000), (mkRat (375247) 500000)), ((mkRat (296451) 1000000), (mkRat (178043) 200000)), ((mkRat (121331) 1000000), (mkRat (132197) 200000)), ((mkRat (151881) 250000), 1), ((mkRat (150401) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (220427) 250000)), ((mkRat (805207) 1000000), 1), ((mkRat (398719) 1000000), (mkRat (866279) 1000000)), ((mkRat (165887) 500000), (mkRat (799293) 1000000))]

def bittt_node_rmpppmmmmppmStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppmmmmppmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmppmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmStage1Facts1 : List SFact := bittt_node_rmpppmmmmppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage1Facts0
theorem bittt_node_rmpppmmmmppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts0 bittt_node_rmpppmmmmppmStage1SignData1 = some bittt_node_rmpppmmmmppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmppmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmStage1Facts2 : List SFact := bittt_node_rmpppmmmmppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage1Facts1
theorem bittt_node_rmpppmmmmppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts1 bittt_node_rmpppmmmmppmStage1SignData2 = some bittt_node_rmpppmmmmppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmppmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmStage1Facts3 : List SFact := bittt_node_rmpppmmmmppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage1Facts2
theorem bittt_node_rmpppmmmmppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts2 bittt_node_rmpppmmmmppmStage1SignData3 = some bittt_node_rmpppmmmmppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmppmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmStage1Facts4 : List SFact := bittt_node_rmpppmmmmppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage1Facts3
theorem bittt_node_rmpppmmmmppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts3 bittt_node_rmpppmmmmppmStage1SignData4 = some bittt_node_rmpppmmmmppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmppmStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmppmStage1Facts5 : List SFact := bittt_node_rmpppmmmmppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmStage1Facts4
theorem bittt_node_rmpppmmmmppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts4 bittt_node_rmpppmmmmppmStage1SignData5 = some bittt_node_rmpppmmmmppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts0 bittt_node_rmpppmmmmppmStage1.signs = some bittt_node_rmpppmmmmppmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmppmStage1SignData1 ++ (bittt_node_rmpppmmmmppmStage1SignData2 ++ (bittt_node_rmpppmmmmppmStage1SignData3 ++ (bittt_node_rmpppmmmmppmStage1SignData4 ++ (bittt_node_rmpppmmmmppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts0 steps = some bittt_node_rmpppmmmmppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppmStage1Signs4_checked (bittt_node_rmpppmmmmppmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmppmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Seeds_checked : bittt_node_rmpppmmmmppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmStage1Seeds0_checked, bittt_node_rmpppmmmmppmStage1Seeds1_checked, bittt_node_rmpppmmmmppmStage1Seeds2_checked, bittt_node_rmpppmmmmppmStage1Seeds3_checked, bittt_node_rmpppmmmmppmStage1Seeds4_checked]

def bittt_node_rmpppmmmmppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43799744939) 50000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (939021078961) 1000000000000))⟩,
    ⟨13, false, ((mkRat (969031) 1000000))⟩,
    ⟨18, false, ((mkRat (213600596237) 250000000000))⟩,
    ⟨24, false, ((mkRat (969031) 1000000))⟩,
    ⟨34, false, ((mkRat (990861978351) 1000000000000))⟩,
    ⟨35, false, ((mkRat (738670962167) 1000000000000))⟩,
    ⟨37, false, ((mkRat (205905489567) 250000000000))⟩,
    ⟨38, false, ((mkRat (4775069671) 5000000000))⟩,
    ⟨48, false, ((mkRat (804735847249) 1000000000000))⟩,
    ⟨135, true, ((mkRat (19273) 200000))⟩,
    ⟨134, true, ((mkRat (105909) 1000000))⟩,
    ⟨345, true, ((mkRat (23521) 200000))⟩,
    ⟨136, true, ((mkRat (24877) 250000))⟩,
    ⟨346, true, ((mkRat (15637) 125000))⟩,
    ⟨379, true, ((mkRat (94751) 1000000))⟩,
    ⟨134, true, ((mkRat (133477) 1000000))⟩,
    ⟨135, true, ((mkRat (137623) 1000000))⟩,
    ⟨458, true, ((mkRat (11647) 125000))⟩,
    ⟨489, true, ((mkRat (95103) 1000000))⟩,
    ⟨16, false, ((mkRat (776523) 1000000))⟩,
    ⟨48, true, ((mkRat (34897) 125000))⟩,
    ⟨348, true, ((mkRat (281103) 1000000))⟩,
    ⟨458, true, ((mkRat (137493) 1000000))⟩,
    ⟨345, true, ((mkRat (21603) 100000))⟩,
    ⟨35, false, ((mkRat (85229) 125000))⟩,
    ⟨136, true, ((mkRat (113431) 1000000))⟩,
    ⟨346, true, ((mkRat (148949) 1000000))⟩,
    ⟨489, true, ((mkRat (135657) 1000000))⟩,
    ⟨16, false, ((mkRat (3813) 5000))⟩,
    ⟨48, true, ((mkRat (323493) 1000000))⟩,
    ⟨123, true, ((mkRat (299431) 1000000))⟩,
    ⟨348, true, ((mkRat (321657) 1000000))⟩,
    ⟨134, true, ((mkRat (138407) 1000000))⟩,
    ⟨135, true, ((mkRat (2181) 15625))⟩,
    ⟨458, true, ((mkRat (74073) 500000))⟩,
    ⟨345, true, ((mkRat (114821) 500000))⟩,
    ⟨35, false, ((mkRat (33411) 50000))⟩,
    ⟨136, true, ((mkRat (58007) 500000))⟩,
    ⟨346, true, ((mkRat (153877) 1000000))⟩,
    ⟨489, true, ((mkRat (29067) 200000))⟩,
    ⟨16, false, ((mkRat (760017) 1000000))⟩,
    ⟨48, true, ((mkRat (167073) 500000))⟩,
    ⟨123, true, ((mkRat (151007) 500000))⟩,
    ⟨348, true, ((mkRat (66267) 200000))⟩,
    ⟨134, true, ((mkRat (69763) 500000))⟩,
    ⟨135, true, ((mkRat (17479) 125000))⟩,
    ⟨458, true, ((mkRat (150671) 1000000))⟩,
    ⟨345, true, ((mkRat (1157) 5000))⟩,
    ⟨35, false, ((mkRat (333231) 500000))⟩,
    ⟨136, true, ((mkRat (23271) 200000))⟩,
    ⟨346, true, ((mkRat (154529) 1000000))⟩,
    ⟨489, true, ((mkRat (147653) 1000000))⟩,
    ⟨16, false, ((mkRat (189919) 250000))⟩,
    ⟨48, true, ((mkRat (336671) 1000000))⟩,
    ⟨123, true, ((mkRat (60471) 200000))⟩,
    ⟨348, true, ((mkRat (333653) 1000000))⟩,
    ⟨134, true, ((mkRat (69897) 500000))⟩,
    ⟨135, true, ((mkRat (27973) 200000))⟩,
    ⟨458, true, ((mkRat (75633) 500000))⟩,
    ⟨345, true, ((mkRat (57931) 250000))⟩,
    ⟨35, false, ((mkRat (333069) 500000))⟩,
    ⟨136, true, ((mkRat (1819) 15625))⟩,
    ⟨346, true, ((mkRat (154649) 1000000))⟩,
    ⟨489, true, ((mkRat (29641) 200000))⟩,
    ⟨16, false, ((mkRat (151923) 200000))⟩,
    ⟨48, true, ((mkRat (168633) 500000))⟩,
    ⟨123, true, ((mkRat (18901) 62500))⟩,
    ⟨348, true, ((mkRat (66841) 200000))⟩,
    ⟨134, true, ((mkRat (139857) 1000000))⟩,
    ⟨135, true, ((mkRat (13987) 100000))⟩,
    ⟨458, true, ((mkRat (75703) 500000))⟩,
    ⟨345, true, ((mkRat (231793) 1000000))⟩,
    ⟨35, false, ((mkRat (666069) 1000000))⟩,
    ⟨136, true, ((mkRat (116429) 1000000))⟩,
    ⟨346, true, ((mkRat (6187) 40000))⟩,
    ⟨489, true, ((mkRat (9271) 62500))⟩,
    ⟨16, false, ((mkRat (379801) 500000))⟩,
    ⟨46, false, ((mkRat (743187) 1000000))⟩,
    ⟨48, true, ((mkRat (168703) 500000))⟩,
    ⟨123, true, ((mkRat (302429) 1000000))⟩,
    ⟨348, true, ((mkRat (5224) 15625))⟩,
    ⟨134, true, ((mkRat (4371) 31250))⟩,
    ⟨135, true, ((mkRat (4371) 31250))⟩,
    ⟨456, true, ((mkRat (5321) 50000))⟩,
    ⟨46, true, ((mkRat (14621) 50000))⟩,
    ⟨458, true, ((mkRat (151439) 1000000))⟩,
    ⟨345, true, ((mkRat (231809) 1000000))⟩,
    ⟨35, false, ((mkRat (666053) 1000000))⟩,
    ⟨136, true, ((mkRat (7277) 62500))⟩,
    ⟨346, true, ((mkRat (154681) 1000000))⟩,
    ⟨489, true, ((mkRat (148367) 1000000))⟩,
    ⟨359, true, ((mkRat (59817) 500000))⟩,
    ⟨16, false, ((mkRat (759599) 1000000))⟩,
    ⟨48, true, ((mkRat (337439) 1000000))⟩,
    ⟨348, true, ((mkRat (334367) 1000000))⟩,
    ⟨134, true, ((mkRat (34969) 250000))⟩,
    ⟨479, true, ((mkRat (9459) 62500))⟩,
    ⟨458, true, ((mkRat (151447) 1000000))⟩,
    ⟨345, true, ((mkRat (231813) 1000000))⟩,
    ⟨35, false, ((mkRat (666049) 1000000))⟩,
    ⟨136, true, ((mkRat (116433) 1000000))⟩,
    ⟨489, true, ((mkRat (74187) 500000))⟩,
    ⟨579, true, ((mkRat (49871) 500000))⟩,
    ⟨48, true, ((mkRat (337447) 1000000))⟩,
    ⟨348, true, ((mkRat (167187) 500000))⟩,
    ⟨357, true, ((mkRat (314127) 1000000))⟩,
    ⟨367, true, ((mkRat (35191) 250000))⟩,
    ⟨479, true, ((mkRat (75673) 500000))⟩]
theorem bittt_node_rmpppmmmmppmStage1Records_eq : bittt_node_rmpppmmmmppmStage1Records = bittt_node_rmpppmmmmppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmStage1Area0_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area1_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area2_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area3_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area4_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area5_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area6_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area7_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area8_checked :
    bittt_node_rmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records (96,3) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Area_checked :
    bittt_node_rmpppmmmmppmStage1.area.check .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 3)] bittt_node_rmpppmmmmppmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmStage1Area0_checked, bittt_node_rmpppmmmmppmStage1Area1_checked, bittt_node_rmpppmmmmppmStage1Area2_checked, bittt_node_rmpppmmmmppmStage1Area3_checked, bittt_node_rmpppmmmmppmStage1Area4_checked, bittt_node_rmpppmmmmppmStage1Area5_checked, bittt_node_rmpppmmmmppmStage1Area6_checked, bittt_node_rmpppmmmmppmStage1Area7_checked, bittt_node_rmpppmmmmppmStage1Area8_checked]

theorem bittt_node_rmpppmmmmppmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Factors_checked : bittt_node_rmpppmmmmppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmStage1Factors0_checked, bittt_node_rmpppmmmmppmStage1Factors1_checked, bittt_node_rmpppmmmmppmStage1Factors2_checked]

def bittt_node_rmpppmmmmppmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (969031) 1000000)), ((mkRat (65497) 200000), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (123681) 1000000), (mkRat (266383) 500000)), ((mkRat (160481) 500000), (mkRat (375247) 500000)), ((mkRat (296451) 1000000), (mkRat (178043) 200000)), ((mkRat (121331) 1000000), (mkRat (132197) 200000)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (881697) 1000000)), ((mkRat (2353) 5000), (mkRat (440819) 500000)), ((mkRat (805207) 1000000), 1), ((mkRat (398719) 1000000), (mkRat (866279) 1000000)), ((mkRat (165887) 500000), (mkRat (799293) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1CutData1 = some bittt_node_rmpppmmmmppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (329103) 1000000), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (123681) 1000000), (mkRat (266383) 500000)), ((mkRat (160481) 500000), (mkRat (375247) 500000)), ((mkRat (296451) 1000000), (mkRat (178043) 200000)), ((mkRat (121331) 1000000), (mkRat (132197) 200000)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (398719) 1000000), (mkRat (866279) 1000000)), ((mkRat (165887) 500000), (mkRat (799293) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox1 bittt_node_rmpppmmmmppmStage1CutData2 = some bittt_node_rmpppmmmmppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (329103) 1000000), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (123681) 1000000), (mkRat (266383) 500000)), ((mkRat (160631) 500000), (mkRat (186887) 250000)), ((mkRat (296451) 1000000), (mkRat (441393) 500000)), ((mkRat (121331) 1000000), (mkRat (132197) 200000)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (399551) 1000000), (mkRat (866279) 1000000)), ((mkRat (66513) 200000), (mkRat (799293) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox2 bittt_node_rmpppmmmmppmStage1CutData3 = some bittt_node_rmpppmmmmppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (329103) 1000000), (mkRat (969031) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (100177) 250000)), ((mkRat (15479) 125000), (mkRat (266383) 500000)), ((mkRat (160631) 500000), (mkRat (186887) 250000)), ((mkRat (12163) 40000), (mkRat (441393) 500000)), ((mkRat (2429) 20000), (mkRat (132197) 200000)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (399551) 1000000), (mkRat (866151) 1000000)), ((mkRat (66513) 200000), (mkRat (396419) 500000))]
theorem bittt_node_rmpppmmmmppmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox3 bittt_node_rmpppmmmmppmStage1CutData4 = some bittt_node_rmpppmmmmppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (329103) 1000000), (mkRat (966933) 1000000)), ((mkRat (23993) 250000), (mkRat (61791) 200000)), ((mkRat (23993) 250000), (mkRat (400457) 1000000)), ((mkRat (15479) 125000), (mkRat (531457) 1000000)), ((mkRat (160631) 500000), (mkRat (745583) 1000000)), ((mkRat (12163) 40000), (mkRat (441393) 500000)), ((mkRat (2429) 20000), (mkRat (325213) 500000)), ((mkRat (151881) 250000), 1), ((mkRat (150461) 200000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (399551) 1000000), (mkRat (866151) 1000000)), ((mkRat (66513) 200000), (mkRat (396419) 500000))]
theorem bittt_node_rmpppmmmmppmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox4 bittt_node_rmpppmmmmppmStage1CutData5 = some bittt_node_rmpppmmmmppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (966933) 1000000)), ((mkRat (329103) 1000000), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (15479) 125000), (mkRat (531457) 1000000)), ((mkRat (160631) 500000), (mkRat (745583) 1000000)), ((mkRat (12163) 40000), (mkRat (441393) 500000)), ((mkRat (2429) 20000), (mkRat (325213) 500000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (88163) 100000)), ((mkRat (471433) 1000000), (mkRat (440819) 500000)), ((mkRat (403799) 500000), 1), ((mkRat (399551) 1000000), (mkRat (866151) 1000000)), ((mkRat (66513) 200000), (mkRat (396419) 500000))]
theorem bittt_node_rmpppmmmmppmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox5 bittt_node_rmpppmmmmppmStage1CutData6 = some bittt_node_rmpppmmmmppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData7 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (329103) 1000000), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (15479) 125000), (mkRat (531457) 1000000)), ((mkRat (160631) 500000), (mkRat (745583) 1000000)), ((mkRat (12163) 40000), (mkRat (441393) 500000)), ((mkRat (2429) 20000), (mkRat (325213) 500000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (399551) 1000000), (mkRat (866151) 1000000)), ((mkRat (66513) 200000), (mkRat (396419) 500000))]
theorem bittt_node_rmpppmmmmppmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox6 bittt_node_rmpppmmmmppmStage1CutData7 = some bittt_node_rmpppmmmmppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData8 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (164939) 500000), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (15479) 125000), (mkRat (531457) 1000000)), ((mkRat (12859) 40000), (mkRat (745583) 1000000)), ((mkRat (12163) 40000), (mkRat (176459) 200000)), ((mkRat (2429) 20000), (mkRat (325213) 500000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (203119) 500000), (mkRat (866151) 1000000)), ((mkRat (13317) 40000), (mkRat (396419) 500000))]
theorem bittt_node_rmpppmmmmppmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox7 bittt_node_rmpppmmmmppmStage1CutData8 = some bittt_node_rmpppmmmmppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData9 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (164939) 500000), (mkRat (966933) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400457) 1000000)), ((mkRat (123919) 1000000), (mkRat (531457) 1000000)), ((mkRat (12859) 40000), (mkRat (745583) 1000000)), ((mkRat (304177) 1000000), (mkRat (176459) 200000)), ((mkRat (24449) 200000), (mkRat (325213) 500000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (203119) 500000), (mkRat (86609) 100000)), ((mkRat (13317) 40000), (mkRat (791929) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox8 bittt_node_rmpppmmmmppmStage1CutData9 = some bittt_node_rmpppmmmmppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData10 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (164939) 500000), (mkRat (965691) 1000000)), ((mkRat (4809) 50000), (mkRat (154267) 500000)), ((mkRat (4809) 50000), (mkRat (400319) 1000000)), ((mkRat (123919) 1000000), (mkRat (132657) 250000)), ((mkRat (12859) 40000), (mkRat (148877) 200000)), ((mkRat (304177) 1000000), (mkRat (176459) 200000)), ((mkRat (24449) 200000), (mkRat (324683) 500000)), ((mkRat (121627) 200000), 1), ((mkRat (75249) 100000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (203119) 500000), (mkRat (86609) 100000)), ((mkRat (13317) 40000), (mkRat (791929) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox9 bittt_node_rmpppmmmmppmStage1CutData10 = some bittt_node_rmpppmmmmppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData11 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (965691) 1000000)), ((mkRat (164939) 500000), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (123919) 1000000), (mkRat (132657) 250000)), ((mkRat (12859) 40000), (mkRat (148877) 200000)), ((mkRat (304177) 1000000), (mkRat (176459) 200000)), ((mkRat (24449) 200000), (mkRat (324683) 500000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (110199) 125000)), ((mkRat (235961) 500000), (mkRat (881597) 1000000)), ((mkRat (808987) 1000000), 1), ((mkRat (203119) 500000), (mkRat (86609) 100000)), ((mkRat (13317) 40000), (mkRat (791929) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox10 bittt_node_rmpppmmmmppmStage1CutData11 = some bittt_node_rmpppmmmmppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData12 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (164939) 500000), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (123919) 1000000), (mkRat (132657) 250000)), ((mkRat (12859) 40000), (mkRat (148877) 200000)), ((mkRat (304177) 1000000), (mkRat (176459) 200000)), ((mkRat (24449) 200000), (mkRat (324683) 500000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (203119) 500000), (mkRat (86609) 100000)), ((mkRat (13317) 40000), (mkRat (791929) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox11 bittt_node_rmpppmmmmppmStage1CutData12 = some bittt_node_rmpppmmmmppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData13 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (123919) 1000000), (mkRat (132657) 250000)), ((mkRat (80399) 250000), (mkRat (148877) 200000)), ((mkRat (304177) 1000000), (mkRat (440763) 500000)), ((mkRat (24449) 200000), (mkRat (324683) 500000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (86609) 100000)), ((mkRat (83281) 250000), (mkRat (791929) 1000000))]
theorem bittt_node_rmpppmmmmppmStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox12 bittt_node_rmpppmmmmppmStage1CutData13 = some bittt_node_rmpppmmmmppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData14 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (965691) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400319) 1000000)), ((mkRat (12397) 100000), (mkRat (132657) 250000)), ((mkRat (80399) 250000), (mkRat (148877) 200000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (324683) 500000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox13 bittt_node_rmpppmmmmppmStage1CutData14 = some bittt_node_rmpppmmmmppmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData15 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmppmStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (76059) 125000), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox14 bittt_node_rmpppmmmmppmStage1CutData15 = some bittt_node_rmpppmmmmppmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmppmStage1CutData16 : List Cut := (bittt_node_rmpppmmmmppmStage1.coordinate.updates.drop 75).take 1
def bittt_node_rmpppmmmmppmStage1CutBox16 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1CutBox15 bittt_node_rmpppmmmmppmStage1CutData16 = some bittt_node_rmpppmmmmppmStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1.coordinate.updates = some bittt_node_rmpppmmmmppmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppmStage1CutData1 ++ (bittt_node_rmpppmmmmppmStage1CutData2 ++ (bittt_node_rmpppmmmmppmStage1CutData3 ++ (bittt_node_rmpppmmmmppmStage1CutData4 ++ (bittt_node_rmpppmmmmppmStage1CutData5 ++ (bittt_node_rmpppmmmmppmStage1CutData6 ++ (bittt_node_rmpppmmmmppmStage1CutData7 ++ (bittt_node_rmpppmmmmppmStage1CutData8 ++ (bittt_node_rmpppmmmmppmStage1CutData9 ++ (bittt_node_rmpppmmmmppmStage1CutData10 ++ (bittt_node_rmpppmmmmppmStage1CutData11 ++ (bittt_node_rmpppmmmmppmStage1CutData12 ++ (bittt_node_rmpppmmmmppmStage1CutData13 ++ (bittt_node_rmpppmmmmppmStage1CutData14 ++ (bittt_node_rmpppmmmmppmStage1CutData15 ++ (bittt_node_rmpppmmmmppmStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppmStage1CutBox16 = bittt_node_rmpppmmmmppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1Input updates = some bittt_node_rmpppmmmmppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmStage1Cut15_checked (bittt_node_rmpppmmmmppmStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppmmmmppmStage1Coordinate_checked :
    bittt_node_rmpppmmmmppmStage1.coordinate.check .bittt bittt_node_rmpppmmmmppmStage1Input bittt_node_rmpppmmmmppmStage1Facts5 bittt_node_rmpppmmmmppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppmStage1Factors_checked bittt_node_rmpppmmmmppmStage1Cuts_checked

theorem bittt_node_rmpppmmmmppmStage1_checked : bittt_node_rmpppmmmmppmStage1.check .bittt bittt_node_rmpppmmmmppmStage1Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppmStage1Signs_checked bittt_node_rmpppmmmmppmStage1Area_checked (bittt_node_rmpppmmmmppmStage1Records_eq ▸ bittt_node_rmpppmmmmppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
