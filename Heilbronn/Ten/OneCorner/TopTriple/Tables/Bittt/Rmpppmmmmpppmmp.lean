module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpppmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-2444547363) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-576305917) 226750000000)),
    .box (1, 5, 8) true ((mkRat (19320109311) 250000000000)),
    .box (1, 6, 8) true ((mkRat (20577371101) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (480097907) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203477557) 250000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 7) true .box, ((mkRat (2410616887) 2500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (229553719) 250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (2, 4, 7) false .box, ((mkRat (2205514687) 2500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (2, 5, 7) false .box, ((mkRat (4851979243) 6250000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193735511083) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [64, 9, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [68, 43, 28], ⟨areaIndex (1, 4, 6), false, ((mkRat (399281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [6, 13, 7, 9, 64], ⟨areaIndex (0, 2, 5), true, ((mkRat (204039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [14, 18, 13, 22, 67], ⟨areaIndex (0, 5, 7), true, ((mkRat (55589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [26, 36, 29, 32, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (24637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [44, 28, 43, 29, 68], ⟨areaIndex (2, 6, 7), true, ((mkRat (154607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [40, 42, 38, 44, 74], ⟨areaIndex (2, 3, 4), true, ((mkRat (33423) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [48, 1, 32, 8, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (63819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [83, 15, 48, 7, 64], ⟨areaIndex (2, 4, 8), true, ((mkRat (11647) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 8⟩), [85, 13, 42, 15, 62], ⟨areaIndex (4, 5, 8), true, ((mkRat (6219) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 4, 81, 22, 66], ⟨areaIndex (1, 7, 8), true, ((mkRat (47799) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [25, 13, 38, 1, 27, 8, 62], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [26, 20, 43, 4, 28, 14, 63], ⟨areaIndex (1, 4, 6), true, ((mkRat (8787) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [28, 23, 46, 4, 30, 20, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (5619) 50000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [42, 20, 45, 14, 43, 80, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (114297) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [8, 45, 13, 39, 9, 43, 77], ⟨areaIndex (0, 2, 6), true, ((mkRat (90849) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [88, 82, 50, 29, 34, 40, 74], ⟨areaIndex (1, 3, 6), true, ((mkRat (15017) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [26, 51, 81, 41, 29, 49, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (112959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [93, 10, 58], ⟨areaIndex (0, 1, 6), false, ((mkRat (49179) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [91, 13, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (300297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [86, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (4461) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [39, 28, 93], ⟨areaIndex (1, 2, 3), true, ((mkRat (38267) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [43, 28, 89], ⟨areaIndex (1, 2, 4), true, ((mkRat (18087) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [51, 94, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (298959) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [37, 90, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (14919) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [43, 45, 91], ⟨areaIndex (2, 4, 5), true, ((mkRat (300297) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [99], ⟨areaIndex (2, 3, 4), false, ((mkRat (31913) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [58, 88, 9, 2, 97, 32, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (135291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 93, 10, 3, 16, 33, 49], ⟨areaIndex (4, 6, 9), true, ((mkRat (23069) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [95, 34, 17, 2, 16, 33, 105], ⟨areaIndex (4, 5, 9), true, ((mkRat (14703) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [60, 37, 23, 5, 6, 98, 40], ⟨areaIndex (2, 3, 9), true, ((mkRat (112821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [62, 102, 13, 79, 6, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (592807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [62, 102, 13, 79, 61, 103], ⟨areaIndex (2, 3, 5), false, ((mkRat (508081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 102, 13, 79, 12, 107, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (75349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 43, 96, 92, 12, 107, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (93) 800))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [108, 50, 17, 10, 0, 88], ⟨areaIndex (1, 3, 6), true, ((mkRat (129243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [108, 50, 17, 10, 5, 94, 35], ⟨areaIndex (1, 6, 9), true, ((mkRat (125311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [108, 50, 17, 10, 16, 49, 106], ⟨areaIndex (4, 6, 9), true, ((mkRat (63021) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [68, 43, 89, 28, 57, 59], ⟨areaIndex (0, 1, 6), false, ((mkRat (186537) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [68, 43, 89, 28, 1, 62], ⟨areaIndex (0, 4, 6), false, ((mkRat (667427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 43, 89, 28, 69, 81], ⟨areaIndex (1, 6, 7), false, ((mkRat (321077) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 43, 89, 28, 100, 40, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (155281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [71, 51, 37, 94, 32, 48, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (114919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [117, 56, 37, 113, 98, 39, 40], ⟨areaIndex (2, 3, 9), true, ((mkRat (123867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [109, 50, 45, 39, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (42423) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 54, 51, 49, 112, 89, 101], ⟨areaIndex (1, 6, 9), true, ((mkRat (7863) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 110, 84, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (24289) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (35430432419) 45350000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [98, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (167293) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [118, 10, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (341281) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [111, 10, 21], ⟨areaIndex (0, 3, 9), true, ((mkRat (1209) 4000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [104, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (321291) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [106, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (37953) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [39, 28, 112], ⟨areaIndex (1, 2, 3), true, ((mkRat (315243) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [37, 122, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (17163) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [49, 52, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (300919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [125, 18, 9, 22, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (57061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [99, 87, 29, 32, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (6747) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [124, 32, 131, 99, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (157653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 4, 133, 22, 66], ⟨areaIndex (1, 7, 8), true, ((mkRat (98323) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [50, 1, 34, 8, 112, 13, 116], ⟨areaIndex (1, 3, 5), true, ((mkRat (147743) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [99, 20, 43, 4, 28, 14, 63], ⟨areaIndex (1, 4, 6), true, ((mkRat (92231) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [102, 20, 45, 14, 43, 132, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (29213) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [99, 51, 133, 120, 29, 49, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (2529) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [43, 28, 137], ⟨areaIndex (1, 2, 4), true, ((mkRat (185231) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [51, 139, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (6249) 20000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [43, 45, 138], ⟨areaIndex (2, 4, 5), true, ((mkRat (75713) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [140], ⟨areaIndex (2, 3, 4), false, ((mkRat (314769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [58, 136, 9, 2, 127, 32, 131], ⟨areaIndex (4, 5, 8), true, ((mkRat (9129) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 128, 123, 114], ⟨areaIndex (4, 5, 9), true, ((mkRat (12649) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [62, 142, 13, 79, 6, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (295137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [62, 142, 13, 79, 61, 143], ⟨areaIndex (2, 3, 5), false, ((mkRat (502209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 142, 13, 79, 126, 120, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (79621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 43, 121, 92, 126, 120, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (15367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [146, 50, 17, 10, 0, 136], ⟨areaIndex (1, 3, 6), true, ((mkRat (132619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [146, 50, 17, 10, 128, 49, 145], ⟨areaIndex (4, 6, 9), true, ((mkRat (131461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 43, 137, 28, 69, 133], ⟨areaIndex (1, 6, 7), false, ((mkRat (32033) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 43, 137, 28, 141, 40, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (6297) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [71, 51, 37, 139, 32, 131, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (58751) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [152, 56, 37, 122, 129, 39, 40], ⟨areaIndex (2, 3, 9), true, ((mkRat (125261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [147, 50, 45, 39, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (68453) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 54, 51, 49, 150, 137, 130], ⟨areaIndex (1, 6, 9), true, ((mkRat (166723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 148, 134, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (50379) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (35430432419) 45350000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [129, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (17227) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [153, 10, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (13737) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [149, 10, 21], ⟨areaIndex (0, 3, 9), true, ((mkRat (38617) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [144, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (10377) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [145, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (31249) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [39, 28, 150], ⟨areaIndex (1, 2, 3), true, ((mkRat (318619) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [37, 157, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (352723) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [49, 52, 154], ⟨areaIndex (3, 4, 8), true, ((mkRat (151751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [160, 18, 9, 22, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (11433) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [140, 135, 29, 32, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (2749) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [159, 32, 166, 140, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (81389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 4, 168, 22, 66], ⟨areaIndex (1, 7, 8), true, ((mkRat (19781) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [50, 1, 34, 8, 150, 13, 116], ⟨areaIndex (1, 3, 5), true, ((mkRat (148213) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [140, 20, 43, 4, 28, 14, 63], ⟨areaIndex (1, 4, 6), true, ((mkRat (92691) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [142, 20, 45, 14, 43, 167, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (14643) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [140, 51, 168, 155, 29, 49, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (5113) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 154, 169, 24, 1, 52, 64], ⟨areaIndex (1, 8, 9), true, ((mkRat (26563) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [43, 28, 172], ⟨areaIndex (1, 2, 4), true, ((mkRat (185691) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [51, 174, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (12553) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [52, 174, 175], ⟨areaIndex (1, 3, 8), true, ((mkRat (327077) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [43, 45, 173], ⟨areaIndex (2, 4, 5), true, ((mkRat (37893) 125000))⟩⟩,
    ⟨.relation (.anchorQuad true), [176], ⟨areaIndex (2, 3, 4), false, ((mkRat (314309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [58, 171, 9, 2, 162, 32, 166], ⟨areaIndex (4, 5, 8), true, ((mkRat (148009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 163, 158, 151], ⟨areaIndex (4, 5, 9), true, ((mkRat (5239) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [62, 179, 13, 79, 6, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (117997) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [62, 179, 13, 79, 61, 180], ⟨areaIndex (2, 3, 5), false, ((mkRat (501587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 179, 13, 79, 161, 155, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (161459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 43, 156, 92, 161, 155, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (124123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [183, 50, 17, 10, 0, 171], ⟨areaIndex (1, 3, 6), true, ((mkRat (66379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [183, 50, 17, 10, 163, 49, 182], ⟨areaIndex (4, 6, 9), true, ((mkRat (8349) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 43, 172, 28, 69, 168], ⟨areaIndex (1, 6, 7), false, ((mkRat (640341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 43, 172, 28, 177, 40, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (157643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [71, 51, 37, 174, 32, 166, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (58903) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [189, 56, 37, 157, 164, 39, 40], ⟨areaIndex (2, 3, 9), true, ((mkRat (125767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [184, 50, 45, 39, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (171287) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 54, 51, 49, 187, 172, 165], ⟨areaIndex (1, 6, 9), true, ((mkRat (6727) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 185, 169, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (101373) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [190, 10, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (343643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [186, 10, 21], ⟨areaIndex (0, 3, 9), true, ((mkRat (310123) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [181, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (334009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [182, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (12679) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [39, 28, 187], ⟨areaIndex (1, 2, 3), true, ((mkRat (159379) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [37, 194, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (14167) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [49, 52, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (151903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [196, 18, 9, 22, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (114351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [200, 32, 176, 178, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (82287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [176, 170, 29, 32, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (110293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [202, 0, 204, 11, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (327891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 4, 205, 22, 66], ⟨areaIndex (1, 7, 8), true, ((mkRat (49501) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [50, 1, 34, 8, 187, 13, 116], ⟨areaIndex (1, 3, 5), true, ((mkRat (148233) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [176, 20, 43, 4, 28, 14, 63], ⟨areaIndex (1, 4, 6), true, ((mkRat (185479) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [179, 20, 45, 14, 43, 203, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (117177) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [176, 51, 205, 192, 29, 49, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (128033) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [43, 28, 209], ⟨areaIndex (1, 2, 4), true, ((mkRat (371479) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [51, 211, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (314033) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [43, 45, 210], ⟨areaIndex (2, 4, 5), true, ((mkRat (303177) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [212], ⟨areaIndex (2, 3, 4), false, ((mkRat (628521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [58, 208, 9, 2, 198, 32, 202], ⟨areaIndex (4, 5, 8), true, ((mkRat (14833) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 199, 195, 188], ⟨areaIndex (4, 5, 9), true, ((mkRat (6613) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [62, 214, 13, 79, 6, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (9218) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [62, 214, 13, 79, 61, 215], ⟨areaIndex (2, 3, 5), false, ((mkRat (501521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 214, 13, 79, 197, 192, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (80937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 43, 193, 92, 197, 192, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (124417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [218, 50, 17, 10, 0, 208], ⟨areaIndex (1, 3, 6), true, ((mkRat (132769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [218, 50, 17, 10, 199, 49, 217], ⟨areaIndex (4, 6, 9), true, ((mkRat (4203) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 43, 209, 28, 69, 205], ⟨areaIndex (1, 6, 7), false, ((mkRat (20009) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 43, 209, 28, 213, 40, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (39419) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [71, 51, 37, 211, 32, 202, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (58921) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [224, 56, 37, 194, 200, 39, 40], ⟨areaIndex (2, 3, 9), true, ((mkRat (12579) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [219, 50, 45, 39, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (342607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 54, 51, 49, 222, 209, 201], ⟨areaIndex (1, 6, 9), true, ((mkRat (2631) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 220, 204, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (101589) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [225, 10, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (85919) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [221, 10, 21], ⟨areaIndex (0, 3, 9), true, ((mkRat (310417) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [216, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (33433) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [217, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (15913) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [39, 28, 222], ⟨areaIndex (1, 2, 3), true, ((mkRat (318769) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [37, 229, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (22149) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [49, 52, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (151921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [231, 18, 9, 22, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (57177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [235, 32, 212, 206, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (164939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [212, 207, 29, 32, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (110343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [237, 0, 239, 11, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (82043) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 4, 240, 22, 66], ⟨areaIndex (1, 7, 8), true, ((mkRat (12377) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [50, 1, 34, 8, 222, 13, 116], ⟨areaIndex (1, 3, 5), true, ((mkRat (74117) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [212, 20, 43, 4, 28, 14, 63], ⟨areaIndex (1, 4, 6), true, ((mkRat (185489) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [214, 20, 45, 14, 43, 238, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (5859) 50000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [212, 51, 240, 227, 29, 49, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (128053) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [235, 54, 40, 230, 29, 49, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (131323) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [212, 56, 43, 37, 28, 54, 78], ⟨areaIndex (2, 7, 9), true, ((mkRat (129847) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [43, 28, 244], ⟨areaIndex (1, 2, 4), true, ((mkRat (371489) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [51, 246, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (314053) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [43, 45, 245], ⟨areaIndex (2, 4, 5), true, ((mkRat (15159) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [247, 248, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (35417) 100000))⟩⟩,
    ⟨.relation (.anchorQuad true), [249], ⟨areaIndex (2, 3, 4), false, ((mkRat (628511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [58, 243, 9, 2, 233, 32, 237], ⟨areaIndex (4, 5, 8), true, ((mkRat (148381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 234, 230, 223], ⟨areaIndex (4, 5, 9), true, ((mkRat (16587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [62, 251, 13, 79, 6, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (589949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [62, 251, 13, 79, 61, 253], ⟨areaIndex (2, 3, 5), false, ((mkRat (250757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 251, 13, 79, 232, 227, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (32393) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 43, 228, 92, 232, 227, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (124453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [256, 50, 17, 10, 0, 243], ⟨areaIndex (1, 3, 6), true, ((mkRat (13277) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [256, 50, 17, 10, 234, 49, 255], ⟨areaIndex (4, 6, 9), true, ((mkRat (134767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 43, 244, 28, 69, 240], ⟨areaIndex (1, 6, 7), false, ((mkRat (16007) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 43, 244, 28, 29, 252], ⟨areaIndex (2, 6, 7), true, ((mkRat (20819) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 43, 244, 28, 250, 40, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (157679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [71, 51, 37, 246, 32, 237, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (117847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [262, 56, 37, 229, 235, 39, 40], ⟨areaIndex (2, 3, 9), true, ((mkRat (3931) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [257, 50, 45, 39, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (34261) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 54, 51, 49, 260, 244, 236], ⟨areaIndex (1, 6, 9), true, ((mkRat (84207) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [75, 54, 51, 49, 39, 43, 263], ⟨areaIndex (2, 6, 9), true, ((mkRat (25639) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 258, 239, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (101633) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [269, 92, 21], ⟨areaIndex (0, 2, 9), true, ((mkRat (188627) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [264, 10, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (343679) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [259, 10, 21], ⟨areaIndex (0, 3, 9), true, ((mkRat (310453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [254, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (334381) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [255, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (39837) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [39, 28, 260], ⟨areaIndex (1, 2, 3), true, ((mkRat (31877) 100000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [37, 268, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (177207) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [49, 52, 265], ⟨areaIndex (3, 4, 8), true, ((mkRat (303847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [276, 32, 249, 241, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (165057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [249, 242, 29, 32, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (2207) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [278, 0, 279, 11, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (164129) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [249, 20, 43, 4, 28, 14, 63], ⟨areaIndex (1, 4, 6), true, ((mkRat (18549) 100000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [251, 20, 45, 14, 43, 238, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (117181) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [249, 51, 280, 266, 29, 49, 72], ⟨areaIndex (1, 3, 9), true, ((mkRat (25611) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [276, 54, 40, 270, 29, 49, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (2052) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [47, 17, 14, 50, 272, 283, 64], ⟨areaIndex (5, 6, 7), true, ((mkRat (65951) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [249, 56, 43, 37, 28, 54, 78], ⟨areaIndex (2, 7, 9), true, ((mkRat (129849) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [43, 28, 282], ⟨areaIndex (1, 2, 4), true, ((mkRat (37149) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [51, 284, 37], ⟨areaIndex (1, 3, 7), true, ((mkRat (62811) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [43, 45, 283], ⟨areaIndex (2, 4, 5), true, ((mkRat (303181) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [285, 287, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (354177) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [288], ⟨areaIndex (2, 3, 4), false, ((mkRat (62851) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [58, 243, 9, 2, 274, 32, 278], ⟨areaIndex (4, 5, 8), true, ((mkRat (148389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 275, 270, 261], ⟨areaIndex (4, 5, 9), true, ((mkRat (132817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [62, 290, 13, 79, 6, 64], ⟨areaIndex (0, 3, 5), false, ((mkRat (147487) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [62, 290, 13, 79, 61, 292], ⟨areaIndex (2, 3, 5), false, ((mkRat (501513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 290, 13, 79, 273, 266, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (161977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [62, 43, 267, 92, 273, 266, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (124457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [295, 50, 17, 10, 275, 49, 294], ⟨areaIndex (4, 6, 9), true, ((mkRat (26971) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 43, 282, 28, 29, 291], ⟨areaIndex (2, 6, 7), true, ((mkRat (166553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 43, 282, 28, 289, 40, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (1971) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [296, 50, 45, 39, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (342611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [75, 54, 51, 49, 260, 282, 277], ⟨areaIndex (1, 6, 9), true, ((mkRat (84209) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 297, 279, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (101647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [300, 92, 20], ⟨areaIndex (0, 2, 7), true, ((mkRat (441251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [298, 10, 21], ⟨areaIndex (0, 3, 9), true, ((mkRat (310457) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [293, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (334389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [294, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (318817) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [37, 303, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (177209) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [45, 300, 286], ⟨areaIndex (2, 5, 7), true, ((mkRat (78291) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [6, 307, 7, 11, 64], ⟨areaIndex (0, 2, 8), true, ((mkRat (517207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [276, 32, 288, 281, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (41273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [278, 0, 312, 11, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (164141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 308, 304, 299], ⟨areaIndex (4, 5, 9), true, ((mkRat (66427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [62, 290, 13, 79, 306, 266, 49], ⟨areaIndex (3, 5, 9), true, ((mkRat (80989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [295, 50, 17, 10, 308, 49, 314], ⟨areaIndex (4, 6, 9), true, ((mkRat (843) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 315, 312, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (101651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [314, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (159427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [276, 32, 288, 313, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (165101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 318, 317, 316], ⟨areaIndex (4, 5, 9), true, ((mkRat (2076) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [295, 50, 17, 10, 318, 49, 320], ⟨areaIndex (4, 6, 9), true, ((mkRat (16861) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [76, 55, 52, 315, 319, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (25413) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [320, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (19929) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [115, 34, 17, 2, 323, 322, 321], ⟨areaIndex (4, 5, 9), true, ((mkRat (132867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [324, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (318867) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 305 (0, 2, 7) true, [((mkRat (-441251) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 311 (0, 2, 8) true, [((mkRat (-517207) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 7 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 14 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 29 (1, 2, 7) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 288 (1, 2, 4) true, [((mkRat (-37149) 100000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 278 (3, 4, 8) false, [((mkRat (-1303847) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 53 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 92 (0, 2, 6) true, [((mkRat (-90849) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 301 (3, 6, 7) false, [((mkRat (-1971) 12500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 51 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 265 (4, 8, 9) false, [((mkRat (-117847) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 49 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 271 (0, 2, 9) true, [((mkRat (-188627) 500000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 52 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 43 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 302 (0, 4, 6) false, [((mkRat (-342611) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 325 (0, 4, 9) false, [((mkRat (-318867) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 309 (1, 6, 7) true, [((mkRat (-177209) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 310 (2, 5, 7) false, [((mkRat (-78291) 200000), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 290 (2, 4, 5) true, [((mkRat (-303181) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 243 (1, 3, 5) false, [((mkRat (-74117) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 9 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 295 (0, 3, 5) true, [((mkRat (147487) 250000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (500193) 1000000))⟩,
    ⟨0, 9, true, ((mkRat (441251) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (517207) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (347) 500))⟩,
    ⟨3, 8, true, ((mkRat (183759) 250000))⟩,
    ⟨4, 9, true, ((mkRat (559077) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (18873) 200000))⟩,
    ⟨6, 10, true, ((mkRat (429367) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (881949) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (599143) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (90849) 500000))⟩,
    ⟨10, 6, false, ((mkRat (40007) 50000))⟩,
    ⟨11, 12, false, ((mkRat (441061) 500000))⟩,
    ⟨12, 13, false, ((mkRat (106301) 125000))⟩,
    ⟨13, 12, true, ((mkRat (346267) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (156873) 500000))⟩,
    ⟨14, 13, true, ((mkRat (188627) 500000))⟩,
    ⟨15, 12, false, ((mkRat (173681) 200000))⟩,
    ⟨16, 4, true, ((mkRat (6019) 50000))⟩,
    ⟨17, 6, false, ((mkRat (399211) 500000))⟩,
    ⟨18, 6, true, ((mkRat (89939) 250000))⟩,
    ⟨19, 12, true, ((mkRat (177233) 500000))⟩,
    ⟨20, 7, false, ((mkRat (603113) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (139037) 250000))⟩,
    ⟨22, 4, false, ((mkRat (523427) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (77983) 100000))⟩,
    ⟨24, 2, false, ((mkRat (401521) 1000000))⟩,
    ⟨25, 4, false, ((mkRat (38523) 100000))⟩,
    ⟨26, 10, false, ((mkRat (441061) 500000))⟩,
    ⟨27, 11, true, ((mkRat (733931) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (746757) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (27117) 31250))⟩,
    ⟨28, 5, true, ((mkRat (58039) 200000))⟩,
    ⟨29, 5, false, ((mkRat (372313) 500000))⟩,
    ⟨25, 4, false, ((mkRat (189293) 500000))⟩,
    ⟨30, 13, true, ((mkRat (381737) 1000000))⟩,
    ⟨15, 12, false, ((mkRat (86347) 100000))⟩,
    ⟨29, 5, false, ((mkRat (741959) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (354889) 1000000))⟩,
    ⟨25, 4, false, ((mkRat (94521) 250000))⟩,
    ⟨30, 13, true, ((mkRat (385417) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (94521) 250000)), ((mkRat (58039) 200000), (mkRat (741959) 1000000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (603113) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (354889) 1000000), (mkRat (86347) 100000)), ((mkRat (385417) 1000000), (mkRat (106301) 125000))]⟩⟩

def bittt_node_rmpppmmmmpppmmpStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-3871566213) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-26541214863) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-1436100579) 113375000000)),
    .box (1, 5, 8) true ((mkRat (18749397609) 500000000000)),
    .box (1, 6, 7) true ((mkRat (55664478047) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (42025162589) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-31960601699) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-33057141749) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (20627259273) 250000000000)),
    .box (3, 4, 5) true ((mkRat (4728434393) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-6232970153) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-8649130287) 200000000000)),
    .box (4, 6, 7) true ((mkRat (51509020907) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (190111610271) 226750000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 5) false .box, ((mkRat (94521) 250000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (401521) 1000000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (881949) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (198244811) 200000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (189448539779) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (162572920237) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (292327787) 500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 2, 7) true .box, ((mkRat (459036303) 500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (229548167) 250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (788949) 1000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (109353208967) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (166969497723) 200000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (38788998969) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (142899965523) 200000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (77457038779) 100000000000)))], #[⟨.relation (.fan (1, 2, 4) 6), [62, 38, 24], ⟨areaIndex (1, 4, 6), false, ((mkRat (399281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [6, 13, 7, 9, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (40813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [14, 16, 13, 19, 60], ⟨areaIndex (0, 5, 7), true, ((mkRat (111321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [22, 31, 25, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (98551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [38, 0, 24, 7, 62], ⟨areaIndex (0, 2, 6), true, ((mkRat (93403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 7⟩), [35, 23, 33, 25, 61], ⟨areaIndex (2, 5, 7), true, ((mkRat (86493) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [39, 24, 38, 25, 62], ⟨areaIndex (2, 6, 7), true, ((mkRat (154607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [35, 37, 33, 39, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (26757) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 74, 19, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (97163) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 13, 33, 2, 23, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (129867) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 14, 76, 2, 25, 13, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (161259) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [22, 18, 38, 4, 24, 14, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (87891) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [37, 18, 40, 14, 38, 73, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (114339) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 24, 44, 0, 10, 23, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (67893) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [80, 77, 44, 25, 29, 35, 68], ⟨areaIndex (1, 3, 6), true, ((mkRat (60113) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [22, 46, 74, 36, 25, 43, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (14921) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [21, 49, 35, 28, 25, 43, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (62829) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [22, 51, 38, 32, 24, 49, 71], ⟨areaIndex (2, 7, 9), true, ((mkRat (108307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [85, 10, 52], ⟨areaIndex (0, 1, 6), false, ((mkRat (393387) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [29, 3, 84], ⟨areaIndex (0, 1, 6), true, ((mkRat (160893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 10, 84], ⟨areaIndex (0, 3, 5), true, ((mkRat (160893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [83, 13, 84], ⟨areaIndex (0, 4, 6), true, ((mkRat (549) 1600))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [34, 24, 85], ⟨areaIndex (1, 2, 3), true, ((mkRat (153113) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 82], ⟨areaIndex (1, 2, 4), true, ((mkRat (180891) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [46, 86, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (38171) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 83], ⟨areaIndex (2, 4, 5), true, ((mkRat (300339) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [87, 88, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (65393) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 7, 3, 2) false)) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (1023) 1000)⟩, [94, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (155019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [52, 85, 10, 90, 15, 28, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (57681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [89, 29, 84, 3, 15, 28, 99], ⟨areaIndex (4, 5, 9), true, ((mkRat (117629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [54, 32, 20, 5, 6, 93, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (11283) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 96, 13, 72, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (37043) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [56, 96, 13, 72, 55, 66], ⟨areaIndex (2, 3, 5), false, ((mkRat (90459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 96, 13, 72, 8, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (66063) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [56, 96, 13, 72, 12, 101, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (150707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [56, 38, 92, 75, 12, 101, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (58551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [58, 104, 13, 91, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (11913) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [58, 104, 13, 91, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (117011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [58, 104, 13, 91, 58], ⟨areaIndex (3, 4, 5), false, ((mkRat (576439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [102, 44, 84, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (372751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [102, 44, 84, 10, 1, 80], ⟨areaIndex (1, 3, 6), true, ((mkRat (64637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [102, 44, 84, 10, 5, 86, 30], ⟨areaIndex (1, 6, 9), true, ((mkRat (64113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [102, 44, 84, 10, 8, 104], ⟨areaIndex (3, 4, 6), true, ((mkRat (86511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [102, 44, 84, 10, 15, 43, 100], ⟨areaIndex (4, 6, 9), true, ((mkRat (2521) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [62, 38, 82, 24, 2, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (667427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 38, 82, 24, 63, 74], ⟨areaIndex (1, 6, 7), false, ((mkRat (610653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [62, 38, 82, 24, 25, 97], ⟨areaIndex (2, 6, 7), true, ((mkRat (162229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [65, 46, 32, 86, 27, 42, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (4597) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [116, 51, 32, 112, 93, 34, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (125473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [116, 51, 32, 112, 25, 117], ⟨areaIndex (2, 7, 9), true, ((mkRat (163) 1250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [103, 44, 40, 34, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (46231) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 7, true⟩, [103, 44, 40, 34, 25, 95, 81], ⟨areaIndex (1, 6, 7), true, ((mkRat (300431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 5, false⟩, [103, 44, 40, 34, 96, 104], ⟨areaIndex (4, 5, 6), true, ((mkRat (11609) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [69, 49, 46, 43, 93, 94, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (36393) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 111, 82, 122], ⟨areaIndex (1, 6, 9), true, ((mkRat (31521) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [70, 50, 47, 105, 98, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (50223) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [93, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (83671) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [94, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (197877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [100, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (303629) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 24, 111], ⟨areaIndex (1, 2, 3), true, ((mkRat (157637) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 125, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (68721) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [38, 40, 123], ⟨areaIndex (2, 4, 5), true, ((mkRat (30209) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [87, 120, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (174529) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 47, 118], ⟨areaIndex (3, 4, 8), true, ((mkRat (12037) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [94, 79, 25, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (3393) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [133, 24, 38, 25, 62], ⟨areaIndex (2, 6, 7), true, ((mkRat (8287) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [127, 13, 132, 8, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (6721) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 135, 19, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (25029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 6, 9⟩), [136, 32, 25, 51, 116], ⟨areaIndex (2, 7, 9), true, ((mkRat (65467) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [44, 2, 29, 8, 111, 13, 115], ⟨areaIndex (1, 3, 5), true, ((mkRat (73899) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [94, 18, 38, 4, 24, 14, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (184511) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [91, 24, 44, 0, 10, 23, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (2228) 15625))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [18, 124, 51, 0, 20, 24, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (3803) 40000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [137, 24, 44, 94, 113, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (63917) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [8, 40, 13, 34, 91, 38, 109], ⟨areaIndex (0, 2, 6), true, ((mkRat (101093) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [94, 46, 135, 119, 25, 43, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (133929) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [130, 49, 35, 126, 25, 43, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (130811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 10, 142], ⟨areaIndex (0, 3, 5), true, ((mkRat (20537) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [106, 10, 143], ⟨areaIndex (0, 3, 9), true, ((mkRat (305177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 141], ⟨areaIndex (1, 2, 4), true, ((mkRat (370511) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 144], ⟨areaIndex (2, 4, 5), true, ((mkRat (156917) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [147, 139, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (70949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [110, 29, 142, 107, 129, 126, 114], ⟨areaIndex (4, 5, 9), true, ((mkRat (25813) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 151, 13, 108, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (36207) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [56, 151, 13, 108, 55, 66], ⟨areaIndex (2, 3, 5), false, ((mkRat (225167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 151, 13, 108, 8, 127], ⟨areaIndex (3, 4, 5), true, ((mkRat (278687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [56, 151, 13, 108, 149, 119, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (10163) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [56, 38, 121, 145, 149, 119, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (62371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [58, 156, 13, 148, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (95943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [58, 156, 13, 148, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (238787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [58, 156, 13, 148, 58], ⟨areaIndex (3, 4, 5), false, ((mkRat (569633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [154, 44, 142, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (369813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [154, 44, 142, 10, 1, 140], ⟨areaIndex (1, 3, 6), true, ((mkRat (67569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [154, 44, 142, 10, 8, 156], ⟨areaIndex (3, 4, 6), true, ((mkRat (89667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [154, 44, 142, 10, 129, 43, 153], ⟨areaIndex (4, 6, 9), true, ((mkRat (132603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 38, 141, 24, 63, 135], ⟨areaIndex (1, 6, 7), false, ((mkRat (30453) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [62, 38, 141, 24, 25, 152], ⟨areaIndex (2, 6, 7), true, ((mkRat (166643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [65, 46, 32, 146, 27, 134, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (117509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [166, 51, 32, 125, 130, 34, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (126939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [166, 51, 32, 125, 25, 167], ⟨areaIndex (2, 7, 9), true, ((mkRat (26283) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [155, 44, 40, 34, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (371053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [69, 49, 46, 43, 130, 150, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (371759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 163, 141, 131], ⟨areaIndex (1, 6, 9), true, ((mkRat (84349) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [70, 50, 47, 157, 128, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (13199) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [130, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (172287) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [150, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (50663) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [153, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (63013) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 24, 163], ⟨areaIndex (1, 2, 3), true, ((mkRat (160569) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 173, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (177349) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [147, 170, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (177613) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 47, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (303509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [150, 138, 25, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (110691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [180, 24, 38, 25, 62], ⟨areaIndex (2, 6, 7), true, ((mkRat (521) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [175, 13, 151, 8, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (279147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 182, 19, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (100739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 6, 9⟩), [183, 32, 25, 51, 166], ⟨areaIndex (2, 7, 9), true, ((mkRat (131427) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [44, 2, 29, 8, 163, 13, 115], ⟨areaIndex (1, 3, 5), true, ((mkRat (29723) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [150, 18, 38, 4, 24, 14, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (185431) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [148, 24, 44, 0, 10, 23, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (71837) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [18, 172, 51, 0, 20, 24, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (95869) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [184, 24, 44, 150, 164, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (65933) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [8, 40, 13, 34, 148, 38, 161], ⟨areaIndex (0, 2, 6), true, ((mkRat (205713) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [150, 46, 182, 169, 25, 43, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (67707) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [178, 49, 35, 174, 25, 43, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (132109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 10, 189], ⟨areaIndex (0, 3, 5), true, ((mkRat (164837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [158, 10, 190], ⟨areaIndex (0, 3, 9), true, ((mkRat (313611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 188], ⟨areaIndex (1, 2, 4), true, ((mkRat (371431) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 191], ⟨areaIndex (2, 4, 5), true, ((mkRat (158933) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [194, 186, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (44567) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [162, 29, 189, 159, 177, 174, 165], ⟨areaIndex (4, 5, 9), true, ((mkRat (67717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 198, 13, 160, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (115063) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [56, 198, 13, 160, 55, 66], ⟨areaIndex (2, 3, 5), false, ((mkRat (449749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 198, 13, 160, 8, 175], ⟨areaIndex (3, 4, 5), true, ((mkRat (282527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [56, 198, 13, 160, 196, 169, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (166281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [56, 38, 171, 192, 196, 169, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (126109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [58, 203, 13, 195, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (24011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [58, 203, 13, 195, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (29943) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [58, 203, 13, 195, 58], ⟨areaIndex (3, 4, 5), false, ((mkRat (568551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [201, 44, 189, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (737817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [201, 44, 189, 10, 1, 187], ⟨areaIndex (1, 3, 6), true, ((mkRat (136209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [201, 44, 189, 10, 8, 203], ⟨areaIndex (3, 4, 6), true, ((mkRat (181201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [201, 44, 189, 10, 177, 43, 200], ⟨areaIndex (4, 6, 9), true, ((mkRat (33939) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 38, 188, 24, 63, 182], ⟨areaIndex (1, 6, 7), false, ((mkRat (152181) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [62, 38, 188, 24, 25, 199], ⟨areaIndex (2, 6, 7), true, ((mkRat (10433) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [65, 46, 32, 193, 27, 181, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (58907) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [213, 51, 32, 173, 178, 34, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (63927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [213, 51, 32, 173, 25, 214], ⟨areaIndex (2, 7, 9), true, ((mkRat (131531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [202, 44, 40, 34, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (74283) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [69, 49, 46, 43, 178, 197, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (47027) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 210, 188, 179], ⟨areaIndex (1, 6, 9), true, ((mkRat (85527) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [70, 50, 47, 204, 176, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (21233) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [178, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (175491) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [197, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (40631) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [200, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (160717) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 24, 210], ⟨areaIndex (1, 2, 3), true, ((mkRat (322209) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 220, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (178527) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [194, 217, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (2229) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 47, 215], ⟨areaIndex (3, 4, 8), true, ((mkRat (151907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [197, 185, 25, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (111043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [227, 24, 38, 25, 62], ⟨areaIndex (2, 6, 7), true, ((mkRat (5217) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [222, 13, 198, 8, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (11313) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 229, 19, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (100843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 6, 9⟩), [230, 32, 25, 51, 213], ⟨areaIndex (2, 7, 9), true, ((mkRat (131533) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [44, 2, 29, 8, 210, 13, 115], ⟨areaIndex (1, 3, 5), true, ((mkRat (37191) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [197, 18, 38, 4, 24, 14, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (23191) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [195, 24, 44, 0, 10, 23, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (71923) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [18, 219, 51, 0, 20, 24, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (301) 3125))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [231, 24, 44, 197, 211, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (66447) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [8, 40, 13, 34, 195, 38, 208], ⟨areaIndex (0, 2, 6), true, ((mkRat (206281) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [197, 46, 229, 216, 25, 43, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (33923) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [225, 49, 35, 221, 25, 43, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (132303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 10, 236], ⟨areaIndex (0, 3, 5), true, ((mkRat (164923) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [205, 10, 237], ⟨areaIndex (0, 3, 9), true, ((mkRat (315429) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 235], ⟨areaIndex (1, 2, 4), true, ((mkRat (46441) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 238], ⟨areaIndex (2, 4, 5), true, ((mkRat (159447) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [241, 233, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (89209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [209, 29, 236, 206, 224, 221, 212], ⟨areaIndex (4, 5, 9), true, ((mkRat (137151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 245, 13, 207, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (71787) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [56, 245, 13, 207, 55, 66], ⟨areaIndex (2, 3, 5), false, ((mkRat (281) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 245, 13, 207, 8, 222], ⟨areaIndex (3, 4, 5), true, ((mkRat (283687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [56, 245, 13, 207, 243, 216, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (41793) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [56, 38, 218, 239, 243, 216, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (126631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [58, 250, 13, 242, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (4803) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [58, 250, 13, 242, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (47933) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [58, 250, 13, 242, 58], ⟨areaIndex (3, 4, 5), false, ((mkRat (568379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [248, 44, 236, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (92169) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [248, 44, 236, 10, 1, 234], ⟨areaIndex (1, 3, 6), true, ((mkRat (5459) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [248, 44, 236, 10, 8, 250], ⟨areaIndex (3, 4, 6), true, ((mkRat (18171) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [248, 44, 236, 10, 224, 43, 247], ⟨areaIndex (4, 6, 9), true, ((mkRat (137141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 38, 235, 24, 63, 229], ⟨areaIndex (1, 6, 7), false, ((mkRat (152167) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [62, 38, 235, 24, 25, 246], ⟨areaIndex (2, 6, 7), true, ((mkRat (6679) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [65, 46, 32, 240, 27, 228, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (2357) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [260, 51, 32, 220, 225, 34, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (128021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [260, 51, 32, 220, 25, 261], ⟨areaIndex (2, 7, 9), true, ((mkRat (2631) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [249, 44, 40, 34, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (371507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [69, 49, 46, 43, 225, 244, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (377021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 257, 235, 226], ⟨areaIndex (1, 6, 9), true, ((mkRat (17157) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [70, 50, 47, 251, 223, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (4249) 40000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [225, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (176077) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [244, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (25401) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [247, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (323151) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 24, 257], ⟨areaIndex (1, 2, 3), true, ((mkRat (12899) 40000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 267, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (35757) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [241, 264, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (356853) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 47, 262], ⟨areaIndex (3, 4, 8), true, ((mkRat (6077) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [244, 232, 25, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (13887) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [274, 24, 38, 25, 62], ⟨areaIndex (2, 6, 7), true, ((mkRat (83489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [269, 13, 245, 8, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (141871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [48, 4, 276, 19, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (50429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 6, 9⟩), [277, 32, 25, 51, 260], ⟨areaIndex (2, 7, 9), true, ((mkRat (131551) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [44, 2, 29, 8, 257, 13, 115], ⟨areaIndex (1, 3, 5), true, ((mkRat (148801) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [244, 18, 38, 4, 24, 14, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (185539) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [242, 24, 44, 0, 10, 23, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (71937) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [18, 266, 51, 0, 20, 24, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (48201) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [278, 24, 44, 244, 258, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (8321) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [8, 40, 13, 34, 242, 38, 255], ⟨areaIndex (0, 2, 6), true, ((mkRat (51593) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [244, 46, 276, 263, 25, 43, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (135733) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [272, 49, 35, 268, 25, 43, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (66171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 10, 283], ⟨areaIndex (0, 3, 5), true, ((mkRat (164937) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [252, 10, 284], ⟨areaIndex (0, 3, 9), true, ((mkRat (316033) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 282], ⟨areaIndex (1, 2, 4), true, ((mkRat (371539) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 285], ⟨areaIndex (2, 4, 5), true, ((mkRat (9973) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [288, 280, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (356893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [256, 29, 283, 253, 271, 268, 259], ⟨areaIndex (4, 5, 9), true, ((mkRat (34403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 292, 13, 254, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (71757) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 292, 13, 254, 8, 269], ⟨areaIndex (3, 4, 5), true, ((mkRat (35493) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [56, 292, 13, 254, 290, 263, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (83717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [56, 38, 265, 286, 290, 263, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (3961) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [58, 296, 13, 289, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (96063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [58, 296, 13, 289, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (47937) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [295, 44, 283, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (368621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [295, 44, 283, 10, 1, 281], ⟨areaIndex (1, 3, 6), true, ((mkRat (68269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [295, 44, 283, 10, 8, 296], ⟨areaIndex (3, 4, 6), true, ((mkRat (45457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [295, 44, 283, 10, 271, 43, 294], ⟨areaIndex (4, 6, 9), true, ((mkRat (137513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 38, 282, 24, 63, 276], ⟨areaIndex (1, 6, 7), false, ((mkRat (30433) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [62, 38, 282, 24, 25, 293], ⟨areaIndex (2, 6, 7), true, ((mkRat (33397) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [65, 46, 32, 287, 27, 275, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (58927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [305, 51, 32, 267, 272, 34, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (64031) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [305, 51, 32, 267, 25, 306], ⟨areaIndex (2, 7, 9), true, ((mkRat (131553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [69, 49, 46, 43, 272, 291, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (377219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 302, 282, 273], ⟨areaIndex (1, 6, 9), true, ((mkRat (34337) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [70, 50, 47, 297, 270, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (13279) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [272, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (88111) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [291, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (101607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [294, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (80903) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 24, 302], ⟨areaIndex (1, 2, 3), true, ((mkRat (161269) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 311, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (71537) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 47, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (151927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [291, 279, 25, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (111103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [313, 13, 292, 8, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (141979) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [44, 2, 29, 8, 302, 13, 115], ⟨areaIndex (1, 3, 5), true, ((mkRat (14881) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [291, 18, 38, 4, 24, 14, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (9277) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [289, 24, 44, 0, 10, 23, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (71939) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [18, 310, 51, 0, 20, 24, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (48211) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [320, 24, 44, 291, 303, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (133191) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [291, 46, 319, 308, 25, 43, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (135741) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [316, 49, 35, 312, 25, 43, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (2647) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 10, 323], ⟨areaIndex (0, 3, 5), true, ((mkRat (164939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [298, 10, 324], ⟨areaIndex (0, 3, 9), true, ((mkRat (158087) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 322], ⟨areaIndex (1, 2, 4), true, ((mkRat (18577) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 325], ⟨areaIndex (2, 4, 5), true, ((mkRat (319191) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [327, 309, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (356903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [301, 29, 323, 299, 315, 312, 304], ⟨areaIndex (4, 5, 9), true, ((mkRat (137729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 331, 13, 300, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (287001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 331, 13, 300, 8, 313], ⟨areaIndex (3, 4, 5), true, ((mkRat (71001) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [56, 331, 13, 300, 329, 308, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (33499) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [58, 335, 13, 328, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (239687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [58, 335, 13, 328, 58], ⟨areaIndex (3, 4, 5), false, ((mkRat (568347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [334, 44, 323, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (737217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [334, 44, 323, 10, 1, 321], ⟨areaIndex (1, 3, 6), true, ((mkRat (17069) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [334, 44, 323, 10, 8, 335], ⟨areaIndex (3, 4, 6), true, ((mkRat (36371) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [334, 44, 323, 10, 315, 43, 333], ⟨areaIndex (4, 6, 9), true, ((mkRat (13761) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 38, 322, 24, 63, 319], ⟨areaIndex (1, 6, 7), false, ((mkRat (608659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [62, 38, 322, 24, 25, 332], ⟨areaIndex (2, 6, 7), true, ((mkRat (83493) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [65, 46, 32, 326, 27, 318, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (23571) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [343, 51, 32, 311, 25, 344], ⟨areaIndex (2, 7, 9), true, ((mkRat (65777) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 340, 322, 317], ⟨areaIndex (1, 6, 9), true, ((mkRat (171711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [69, 49, 46, 43, 34, 38, 344], ⟨areaIndex (2, 6, 9), true, ((mkRat (10263) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [70, 50, 47, 336, 314, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (106233) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [316, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (2754) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [333, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (323729) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 24, 340], ⟨areaIndex (1, 2, 3), true, ((mkRat (40319) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 347, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (357711) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 47, 345], ⟨areaIndex (3, 4, 8), true, ((mkRat (60771) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [350, 13, 331, 8, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (284007) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [44, 2, 29, 8, 340, 13, 115], ⟨areaIndex (1, 3, 5), true, ((mkRat (37203) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [328, 24, 44, 0, 10, 23, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (143879) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [355, 24, 44, 330, 341, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (133203) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [8, 40, 13, 34, 328, 38, 338], ⟨areaIndex (0, 2, 6), true, ((mkRat (206389) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [352, 49, 35, 349, 25, 43, 65], ⟨areaIndex (2, 4, 9), true, ((mkRat (2068) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [44, 10, 357], ⟨areaIndex (0, 3, 5), true, ((mkRat (329879) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 358], ⟨areaIndex (2, 4, 5), true, ((mkRat (319203) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [360, 346, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (178453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [339, 29, 357, 299, 351, 349, 342], ⟨areaIndex (4, 5, 9), true, ((mkRat (68879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 362, 13, 337, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (57399) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 362, 13, 337, 8, 350], ⟨areaIndex (3, 4, 5), true, ((mkRat (284017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [58, 366, 13, 361, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (29961) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [365, 44, 357, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (184303) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [365, 44, 357, 10, 1, 356], ⟨areaIndex (1, 3, 6), true, ((mkRat (27311) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [365, 44, 357, 10, 8, 366], ⟨areaIndex (3, 4, 6), true, ((mkRat (181861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [365, 44, 357, 10, 351, 43, 364], ⟨areaIndex (4, 6, 9), true, ((mkRat (27527) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 369, 322, 353], ⟨areaIndex (1, 6, 9), true, ((mkRat (42929) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (109353208967) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (124226149) 226750000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [352, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (22033) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [364, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (161879) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [34, 24, 369], ⟨areaIndex (1, 2, 3), true, ((mkRat (64511) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 372, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (89429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [373, 13, 362, 8, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (142009) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [377, 24, 44, 330, 370, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (66603) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 378], ⟨areaIndex (2, 4, 5), true, ((mkRat (159603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [368, 29, 357, 299, 374, 349, 371], ⟨areaIndex (4, 5, 9), true, ((mkRat (27553) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 379, 13, 367, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (573987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 2, 3, true⟩, [56, 379, 13, 367, 55, 66], ⟨areaIndex (2, 3, 5), false, ((mkRat (224777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 4, false⟩, [56, 379, 13, 367, 8, 373], ⟨areaIndex (3, 4, 5), true, ((mkRat (284021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 4, 7, true⟩, [56, 379, 13, 367, 14, 363], ⟨areaIndex (4, 5, 7), true, ((mkRat (254721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [381, 44, 357, 10, 52, 53], ⟨areaIndex (0, 1, 6), false, ((mkRat (73721) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [381, 44, 357, 10, 1, 356], ⟨areaIndex (1, 3, 6), true, ((mkRat (34139) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [381, 44, 357, 10, 8, 383], ⟨areaIndex (3, 4, 6), true, ((mkRat (90931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [381, 44, 357, 10, 374, 43, 380], ⟨areaIndex (4, 6, 9), true, ((mkRat (137641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [382, 44, 40, 34, 7, 8, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (23221) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [69, 49, 46, 43, 375, 330, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (188639) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [69, 49, 46, 43, 386, 322, 376], ⟨areaIndex (1, 6, 9), true, ((mkRat (85859) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [380, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (64753) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [32, 391, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (178859) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [18, 390, 51, 0, 20, 24, 63], ⟨areaIndex (0, 6, 9), true, ((mkRat (24107) 250000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [383, 24, 44, 330, 387, 23, 61], ⟨areaIndex (4, 5, 6), true, ((mkRat (133207) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [348, 359, 394], ⟨areaIndex (0, 2, 9), true, ((mkRat (405447) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [38, 40, 395], ⟨areaIndex (2, 4, 5), true, ((mkRat (319207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [385, 29, 357, 299, 392, 349, 388], ⟨areaIndex (4, 5, 9), true, ((mkRat (137767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 0, 3, true⟩, [56, 397, 13, 367, 6, 58], ⟨areaIndex (0, 3, 5), false, ((mkRat (286993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [399, 44, 357, 10, 14, 41, 384], ⟨areaIndex (4, 6, 7), true, ((mkRat (331981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [398, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (323767) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 330 (1, 2, 4) true, [((mkRat (-18577) 50000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 354 (3, 4, 8) false, [((mkRat (-260771) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 48 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 359 (0, 2, 6) true, [((mkRat (-206389) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 345 (4, 8, 9) false, [((mkRat (-23571) 200000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 396 (0, 2, 9) true, [((mkRat (-405447) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 47 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 361 (0, 3, 5) true, [((mkRat (-329879) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 399 (0, 3, 5) true, [((mkRat (286993) 500000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 38 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 389 (0, 4, 6) false, [((mkRat (-23221) 62500), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 401 (0, 4, 9) false, [((mkRat (-323767) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 393 (1, 6, 7) true, [((mkRat (-178859) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 400 (4, 6, 7) true, [((mkRat (-331981) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 14 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 33 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 44 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 45 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 3, true, ((mkRat (47219) 500000))⟩,
    ⟨1, 10, true, ((mkRat (429449) 1000000))⟩,
    ⟨2, 9, false, ((mkRat (881933) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (206389) 1000000))⟩,
    ⟨4, 13, false, ((mkRat (425189) 500000))⟩,
    ⟨5, 13, true, ((mkRat (405447) 1000000))⟩,
    ⟨6, 12, false, ((mkRat (428429) 500000))⟩,
    ⟨7, 5, true, ((mkRat (170537) 500000))⟩,
    ⟨8, 5, false, ((mkRat (145159) 200000))⟩,
    ⟨9, 4, true, ((mkRat (12521) 100000))⟩,
    ⟨10, 6, false, ((mkRat (783667) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (195513) 500000))⟩,
    ⟨12, 12, true, ((mkRat (45257) 125000))⟩,
    ⟨13, 7, false, ((mkRat (119223) 200000))⟩,
    ⟨14, 7, false, ((mkRat (594729) 1000000))⟩,
    ⟨15, 2, false, ((mkRat (401473) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (375043) 1000000))⟩,
    ⟨17, 8, true, ((mkRat (373399) 500000))⟩,
    ⟨18, 2, true, ((mkRat (6253) 62500))⟩,
    ⟨6, 12, false, ((mkRat (42833) 50000))⟩,
    ⟨19, 7, false, ((mkRat (568691) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (171203) 500000))⟩,
    ⟨8, 5, false, ((mkRat (181139) 250000))⟩,
    ⟨9, 4, true, ((mkRat (15667) 125000))⟩,
    ⟨15, 3, false, ((mkRat (198871) 500000))⟩,
    ⟨16, 4, false, ((mkRat (93371) 250000))⟩,
    ⟨20, 10, false, ((mkRat (881057) 1000000))⟩,
    ⟨21, 9, false, ((mkRat (881773) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (147393) 200000))⟩,
    ⟨23, 10, false, ((mkRat (881033) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (54009) 125000))⟩,
    ⟨18, 2, true, ((mkRat (100737) 1000000))⟩,
    ⟨4, 13, false, ((mkRat (850171) 1000000))⟩,
    ⟨6, 12, false, ((mkRat (856271) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (56707) 100000))⟩,
    ⟨7, 5, true, ((mkRat (42813) 125000))⟩,
    ⟨8, 5, false, ((mkRat (72393) 100000))⟩,
    ⟨10, 6, false, ((mkRat (782701) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (2483) 6250))⟩,
    ⟨16, 4, false, ((mkRat (186279) 500000))⟩,
    ⟨20, 10, false, ((mkRat (27529) 31250))⟩,
    ⟨21, 9, false, ((mkRat (440877) 500000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (100737) 1000000), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (2483) 6250)), ((mkRat (15667) 125000), (mkRat (186279) 500000)), ((mkRat (42813) 125000), (mkRat (72393) 100000)), ((mkRat (195513) 500000), (mkRat (782701) 1000000)), ((mkRat (206389) 1000000), (mkRat (56707) 100000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (440877) 500000)), ((mkRat (54009) 125000), (mkRat (27529) 31250)), ((mkRat (147393) 200000), 1), ((mkRat (45257) 125000), (mkRat (856271) 1000000)), ((mkRat (405447) 1000000), (mkRat (850171) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-61677312817) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-103587769) 625000000)),
    .box (0, 4, 9) false ((mkRat (-151875407) 6250000000)),
    .box (1, 5, 7) true ((mkRat (40098321517) 500000000000)),
    .box (1, 5, 8) true ((mkRat (104905569) 5000000000)),
    .box (1, 6, 7) true ((mkRat (21799614883) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (752833063) 40000000000)),
    .box (2, 5, 7) false ((mkRat (-83743933587) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-4727396649) 100000000000)),
    .box (2, 6, 7) false ((mkRat (16828883783) 250000000000)),
    .box (3, 4, 5) true ((mkRat (5226211) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-1710588273) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-1436688011) 25000000000)),
    .box (4, 5, 9) true ((mkRat (914757791) 10000000000)),
    .box (4, 6, 7) true ((mkRat (21044771949) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (204070321) 781250000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)], ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 7) true .box, ((mkRat (440877) 500000))),
    (.cap (1, 2, 3) true .box, ((mkRat (292311131) 500000000)))], #[⟨.relation (.six 0 7 1 2 4 6), [7, 6, 12, 1, 9, 5, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (175821) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [2, 9, 14, 0, 3, 8, 16], ⟨areaIndex (0, 5, 6), true, ((mkRat (135793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [14, 3, 18], ⟨areaIndex (0, 3, 5), true, ((mkRat (321793) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [12, 9, 17], ⟨areaIndex (1, 2, 4), true, ((mkRat (361821) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [20, 6, 12, 1, 9, 5, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (46139) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [19, 9, 14, 0, 3, 8, 16], ⟨areaIndex (0, 5, 6), true, ((mkRat (142601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [14, 3, 22], ⟨areaIndex (0, 3, 5), true, ((mkRat (328601) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [12, 9, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (92639) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [24, 6, 12, 1, 9, 5, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (185477) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [23, 9, 14, 0, 3, 8, 16], ⟨areaIndex (0, 5, 6), true, ((mkRat (35921) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [14, 3, 26], ⟨areaIndex (0, 3, 5), true, ((mkRat (82421) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [12, 9, 25], ⟨areaIndex (1, 2, 4), true, ((mkRat (371477) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [28, 6, 12, 1, 9, 5, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (92787) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [27, 9, 14, 0, 3, 8, 16], ⟨areaIndex (0, 5, 6), true, ((mkRat (8991) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [14, 3, 30], ⟨areaIndex (0, 3, 5), true, ((mkRat (5154) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [12, 9, 29], ⟨areaIndex (1, 2, 4), true, ((mkRat (185787) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [32, 6, 12, 1, 9, 5, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (37117) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [31, 9, 14, 0, 3, 8, 16], ⟨areaIndex (0, 5, 6), true, ((mkRat (143883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [14, 3, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (329883) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [12, 9, 33], ⟨areaIndex (1, 2, 4), true, ((mkRat (74317) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [36, 6, 12, 1, 9, 5, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (92793) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [35, 9, 14, 0, 3, 8, 16], ⟨areaIndex (0, 5, 6), true, ((mkRat (8993) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [14, 3, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (10309) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [12, 9, 37], ⟨areaIndex (1, 2, 4), true, ((mkRat (185793) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [39, 9, 14, 0, 3, 8, 16], ⟨areaIndex (0, 5, 6), true, ((mkRat (143889) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 2 true,
    .endpoint 3 false,
    .endpoint 4 true,
    .endpoint 5 false,
    .endpoint 7 true,
    .physical ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    .endpoint 0 true,
    .endpoint 1 true,
    .endpoint 6 true,
    .physical ⟨.endpoint 4 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 6 false,
    .physical ⟨.endpoint 41 (0, 5, 6) false, [((mkRat (-143889) 1000000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    .endpoint 2 false,
    .physical ⟨.endpoint 40 (1, 2, 4) true, [((mkRat (-185793) 500000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    .endpoint 7 false,
    .physical ⟨.endpoint 9 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    .endpoint 1 false,
    .endpoint 4 false,
    .physical ⟨.endpoint 10 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    .endpoint 0 false,
    .physical ⟨.endpoint 11 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.endpoint 12 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    .physical ⟨.endpoint 13 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 14 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    .endpoint 3 true,
    .physical ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    .endpoint 5 true], [(4, [0, 1]), (3, [0, 2]), (2, [0, 3]), (22, [0, 4]), (13, [0, 5]), (44, [6]), (12, [6, 7]), (5, [6, 8]), (5, [6, 3]), (6, [6, 9]), (3, [6, 5]), (25, [10]), (22, [10, 1]), (5, [10, 11]), (11, [12, 13]), (10, [14, 13]), (7, [14, 9]), (30, [14, 15]), (97, [16]), (1, [16, 17]), (6, [16, 18]), (11, [19, 20]), (4, [19, 17]), (14, [19, 13]), (8, [19, 2]), (5, [21, 2]), (8, [21, 5]), (100, [22]), (25, [22, 7]), (6, [22, 1]), (3, [22, 18]), (90, [23]), (3, [23, 13]), (85, [24]), (14, [24, 7]), (7, [24, 8]), (12, [24, 25]), (9, [26, 11]), (3, [26, 5]), (1, [7, 7, 18]), (1, [7, 8, 13]), (1, [7, 8, 18]), (2, [20, 17, 4]), (1, [7, 2, 3]), (1, [8, 2, 27]), (1, [8, 27, 11]), (2, [13, 25, 9]), (1, [1, 2, 5])]⟩⟩

def bittt_node_rmpppmmmmpppmmpStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]

def bittt_node_rmpppmmmmpppmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmpppmmmmpppmmpStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmpStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage0Facts0
theorem bittt_node_rmpppmmmmpppmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts0 bittt_node_rmpppmmmmpppmmpStage0SignData1 = some bittt_node_rmpppmmmmpppmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmpStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage0Facts1
theorem bittt_node_rmpppmmmmpppmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts1 bittt_node_rmpppmmmmpppmmpStage0SignData2 = some bittt_node_rmpppmmmmpppmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmpStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage0Facts2
theorem bittt_node_rmpppmmmmpppmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts2 bittt_node_rmpppmmmmpppmmpStage0SignData3 = some bittt_node_rmpppmmmmpppmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmpStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage0Facts3
theorem bittt_node_rmpppmmmmpppmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts3 bittt_node_rmpppmmmmpppmmpStage0SignData4 = some bittt_node_rmpppmmmmpppmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmpStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage0Facts4
theorem bittt_node_rmpppmmmmpppmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts4 bittt_node_rmpppmmmmpppmmpStage0SignData5 = some bittt_node_rmpppmmmmpppmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0SignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage0.signs.drop 40).take 1
def bittt_node_rmpppmmmmpppmmpStage0Facts6 : List SFact := bittt_node_rmpppmmmmpppmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage0Facts5
theorem bittt_node_rmpppmmmmpppmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts5 bittt_node_rmpppmmmmpppmmpStage0SignData6 = some bittt_node_rmpppmmmmpppmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts0 bittt_node_rmpppmmmmpppmmpStage0.signs = some bittt_node_rmpppmmmmpppmmpStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmpStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmpStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmpStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmpStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmpStage0SignData5 ++ (bittt_node_rmpppmmmmpppmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage0Signs5_checked (bittt_node_rmpppmmmmpppmmpStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.area.seeds (72,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Seeds_checked : bittt_node_rmpppmmmmpppmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds8_checked, bittt_node_rmpppmmmmpppmmpStage0Seeds9_checked]

def bittt_node_rmpppmmmmpppmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (480097907) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (203477557) 250000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨127, false, ((mkRat (2410616887) 2500000000))⟩,
    ⟨128, false, ((mkRat (229553719) 250000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨247, false, ((mkRat (2205514687) 2500000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨257, false, ((mkRat (4851979243) 6250000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨358, false, ((mkRat (193735511083) 250000000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨146, false, ((mkRat (399281) 1000000))⟩,
    ⟨25, true, ((mkRat (204039) 1000000))⟩,
    ⟨57, true, ((mkRat (55589) 500000))⟩,
    ⟨147, true, ((mkRat (24637) 250000))⟩,
    ⟨267, true, ((mkRat (154607) 1000000))⟩,
    ⟨234, true, ((mkRat (33423) 250000))⟩,
    ⟨134, true, ((mkRat (63819) 500000))⟩,
    ⟨248, true, ((mkRat (11647) 50000))⟩,
    ⟨458, true, ((mkRat (6219) 62500))⟩,
    ⟨178, true, ((mkRat (47799) 500000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨146, true, ((mkRat (8787) 50000))⟩,
    ⟨169, true, ((mkRat (5619) 50000))⟩,
    ⟨456, true, ((mkRat (114297) 1000000))⟩,
    ⟨26, true, ((mkRat (90849) 500000))⟩,
    ⟨136, true, ((mkRat (15017) 125000))⟩,
    ⟨139, true, ((mkRat (112959) 1000000))⟩,
    ⟨16, false, ((mkRat (49179) 62500))⟩,
    ⟨46, true, ((mkRat (300297) 1000000))⟩,
    ⟨48, true, ((mkRat (4461) 15625))⟩,
    ⟨123, true, ((mkRat (38267) 125000))⟩,
    ⟨124, true, ((mkRat (18087) 50000))⟩,
    ⟨137, true, ((mkRat (298959) 1000000))⟩,
    ⟨167, true, ((mkRat (14919) 50000))⟩,
    ⟨245, true, ((mkRat (300297) 1000000))⟩,
    ⟨234, false, ((mkRat (31913) 50000))⟩,
    ⟨458, true, ((mkRat (135291) 1000000))⟩,
    ⟨469, true, ((mkRat (23069) 200000))⟩,
    ⟨459, true, ((mkRat (14703) 125000))⟩,
    ⟨239, true, ((mkRat (112821) 1000000))⟩,
    ⟨35, false, ((mkRat (592807) 1000000))⟩,
    ⟨235, false, ((mkRat (508081) 1000000))⟩,
    ⟨359, true, ((mkRat (75349) 500000))⟩,
    ⟨369, true, ((mkRat (93) 800))⟩,
    ⟨136, true, ((mkRat (129243) 1000000))⟩,
    ⟨169, true, ((mkRat (125311) 1000000))⟩,
    ⟨469, true, ((mkRat (63021) 500000))⟩,
    ⟨16, false, ((mkRat (186537) 250000))⟩,
    ⟨46, false, ((mkRat (667427) 1000000))⟩,
    ⟨167, false, ((mkRat (321077) 500000))⟩,
    ⟨367, true, ((mkRat (155281) 1000000))⟩,
    ⟨489, true, ((mkRat (114919) 1000000))⟩,
    ⟨239, true, ((mkRat (123867) 1000000))⟩,
    ⟨46, true, ((mkRat (42423) 125000))⟩,
    ⟨169, true, ((mkRat (7863) 50000))⟩,
    ⟨149, true, ((mkRat (24289) 250000))⟩,
    ⟨234, true, ((mkRat (167293) 1000000))⟩,
    ⟨37, true, ((mkRat (341281) 1000000))⟩,
    ⟨39, true, ((mkRat (1209) 4000))⟩,
    ⟨48, true, ((mkRat (321291) 1000000))⟩,
    ⟨49, true, ((mkRat (37953) 125000))⟩,
    ⟨123, true, ((mkRat (315243) 1000000))⟩,
    ⟨167, true, ((mkRat (17163) 50000))⟩,
    ⟨348, true, ((mkRat (300919) 1000000))⟩,
    ⟨57, true, ((mkRat (57061) 500000))⟩,
    ⟨147, true, ((mkRat (6747) 62500))⟩,
    ⟨134, true, ((mkRat (157653) 1000000))⟩,
    ⟨178, true, ((mkRat (98323) 1000000))⟩,
    ⟨135, true, ((mkRat (147743) 1000000))⟩,
    ⟨146, true, ((mkRat (92231) 500000))⟩,
    ⟨456, true, ((mkRat (29213) 250000))⟩,
    ⟨139, true, ((mkRat (2529) 20000))⟩,
    ⟨124, true, ((mkRat (185231) 500000))⟩,
    ⟨137, true, ((mkRat (6249) 20000))⟩,
    ⟨245, true, ((mkRat (75713) 250000))⟩,
    ⟨234, false, ((mkRat (314769) 500000))⟩,
    ⟨458, true, ((mkRat (9129) 62500))⟩,
    ⟨459, true, ((mkRat (12649) 100000))⟩,
    ⟨35, false, ((mkRat (295137) 500000))⟩,
    ⟨235, false, ((mkRat (502209) 1000000))⟩,
    ⟨359, true, ((mkRat (79621) 500000))⟩,
    ⟨369, true, ((mkRat (15367) 125000))⟩,
    ⟨136, true, ((mkRat (132619) 1000000))⟩,
    ⟨469, true, ((mkRat (131461) 1000000))⟩,
    ⟨167, false, ((mkRat (32033) 50000))⟩,
    ⟨367, true, ((mkRat (6297) 40000))⟩,
    ⟨489, true, ((mkRat (58751) 500000))⟩,
    ⟨239, true, ((mkRat (125261) 1000000))⟩,
    ⟨46, true, ((mkRat (68453) 200000))⟩,
    ⟨169, true, ((mkRat (166723) 1000000))⟩,
    ⟨149, true, ((mkRat (50379) 500000))⟩,
    ⟨234, true, ((mkRat (17227) 100000))⟩,
    ⟨37, true, ((mkRat (13737) 40000))⟩,
    ⟨39, true, ((mkRat (38617) 125000))⟩,
    ⟨48, true, ((mkRat (10377) 31250))⟩,
    ⟨49, true, ((mkRat (31249) 100000))⟩,
    ⟨123, true, ((mkRat (318619) 1000000))⟩,
    ⟨167, true, ((mkRat (352723) 1000000))⟩,
    ⟨348, true, ((mkRat (151751) 500000))⟩,
    ⟨57, true, ((mkRat (11433) 100000))⟩,
    ⟨147, true, ((mkRat (2749) 25000))⟩,
    ⟨134, true, ((mkRat (81389) 500000))⟩,
    ⟨178, true, ((mkRat (19781) 200000))⟩,
    ⟨135, true, ((mkRat (148213) 1000000))⟩,
    ⟨146, true, ((mkRat (92691) 500000))⟩,
    ⟨456, true, ((mkRat (14643) 125000))⟩,
    ⟨139, true, ((mkRat (5113) 40000))⟩,
    ⟨189, true, ((mkRat (26563) 250000))⟩,
    ⟨124, true, ((mkRat (185691) 500000))⟩,
    ⟨137, true, ((mkRat (12553) 40000))⟩,
    ⟨138, true, ((mkRat (327077) 1000000))⟩,
    ⟨245, true, ((mkRat (37893) 125000))⟩,
    ⟨234, false, ((mkRat (314309) 500000))⟩,
    ⟨458, true, ((mkRat (148009) 1000000))⟩,
    ⟨459, true, ((mkRat (5239) 40000))⟩,
    ⟨35, false, ((mkRat (117997) 200000))⟩,
    ⟨235, false, ((mkRat (501587) 1000000))⟩,
    ⟨359, true, ((mkRat (161459) 1000000))⟩,
    ⟨369, true, ((mkRat (124123) 1000000))⟩,
    ⟨136, true, ((mkRat (66379) 500000))⟩,
    ⟨469, true, ((mkRat (8349) 62500))⟩,
    ⟨167, false, ((mkRat (640341) 1000000))⟩,
    ⟨367, true, ((mkRat (157643) 1000000))⟩,
    ⟨489, true, ((mkRat (58903) 500000))⟩,
    ⟨239, true, ((mkRat (125767) 1000000))⟩,
    ⟨46, true, ((mkRat (171287) 500000))⟩,
    ⟨169, true, ((mkRat (6727) 40000))⟩,
    ⟨149, true, ((mkRat (101373) 1000000))⟩,
    ⟨37, true, ((mkRat (343643) 1000000))⟩,
    ⟨39, true, ((mkRat (310123) 1000000))⟩,
    ⟨48, true, ((mkRat (334009) 1000000))⟩,
    ⟨49, true, ((mkRat (12679) 40000))⟩,
    ⟨123, true, ((mkRat (159379) 500000))⟩,
    ⟨167, true, ((mkRat (14167) 40000))⟩,
    ⟨348, true, ((mkRat (151903) 500000))⟩,
    ⟨57, true, ((mkRat (114351) 1000000))⟩,
    ⟨134, true, ((mkRat (82287) 500000))⟩,
    ⟨147, true, ((mkRat (110293) 1000000))⟩,
    ⟨138, true, ((mkRat (327891) 1000000))⟩,
    ⟨178, true, ((mkRat (49501) 500000))⟩,
    ⟨135, true, ((mkRat (148233) 1000000))⟩,
    ⟨146, true, ((mkRat (185479) 1000000))⟩,
    ⟨456, true, ((mkRat (117177) 1000000))⟩,
    ⟨139, true, ((mkRat (128033) 1000000))⟩,
    ⟨124, true, ((mkRat (371479) 1000000))⟩,
    ⟨137, true, ((mkRat (314033) 1000000))⟩,
    ⟨245, true, ((mkRat (303177) 1000000))⟩,
    ⟨234, false, ((mkRat (628521) 1000000))⟩,
    ⟨458, true, ((mkRat (14833) 100000))⟩,
    ⟨459, true, ((mkRat (6613) 50000))⟩,
    ⟨35, false, ((mkRat (9218) 15625))⟩,
    ⟨235, false, ((mkRat (501521) 1000000))⟩,
    ⟨359, true, ((mkRat (80937) 500000))⟩,
    ⟨369, true, ((mkRat (124417) 1000000))⟩,
    ⟨136, true, ((mkRat (132769) 1000000))⟩,
    ⟨469, true, ((mkRat (4203) 31250))⟩,
    ⟨167, false, ((mkRat (20009) 31250))⟩,
    ⟨367, true, ((mkRat (39419) 250000))⟩,
    ⟨489, true, ((mkRat (58921) 500000))⟩,
    ⟨239, true, ((mkRat (12579) 100000))⟩,
    ⟨46, true, ((mkRat (342607) 1000000))⟩,
    ⟨169, true, ((mkRat (2631) 15625))⟩,
    ⟨149, true, ((mkRat (101589) 1000000))⟩,
    ⟨37, true, ((mkRat (85919) 250000))⟩,
    ⟨39, true, ((mkRat (310417) 1000000))⟩,
    ⟨48, true, ((mkRat (33433) 100000))⟩,
    ⟨49, true, ((mkRat (15913) 50000))⟩,
    ⟨123, true, ((mkRat (318769) 1000000))⟩,
    ⟨167, true, ((mkRat (22149) 62500))⟩,
    ⟨348, true, ((mkRat (151921) 500000))⟩,
    ⟨57, true, ((mkRat (57177) 500000))⟩,
    ⟨134, true, ((mkRat (164939) 1000000))⟩,
    ⟨147, true, ((mkRat (110343) 1000000))⟩,
    ⟨138, true, ((mkRat (82043) 250000))⟩,
    ⟨178, true, ((mkRat (12377) 125000))⟩,
    ⟨135, true, ((mkRat (74117) 500000))⟩,
    ⟨146, true, ((mkRat (185489) 1000000))⟩,
    ⟨456, true, ((mkRat (5859) 50000))⟩,
    ⟨139, true, ((mkRat (128053) 1000000))⟩,
    ⟨249, true, ((mkRat (131323) 1000000))⟩,
    ⟨279, true, ((mkRat (129847) 1000000))⟩,
    ⟨124, true, ((mkRat (371489) 1000000))⟩,
    ⟨137, true, ((mkRat (314053) 1000000))⟩,
    ⟨245, true, ((mkRat (15159) 50000))⟩,
    ⟨247, true, ((mkRat (35417) 100000))⟩,
    ⟨234, false, ((mkRat (628511) 1000000))⟩,
    ⟨458, true, ((mkRat (148381) 1000000))⟩,
    ⟨459, true, ((mkRat (16587) 125000))⟩,
    ⟨35, false, ((mkRat (589949) 1000000))⟩,
    ⟨235, false, ((mkRat (250757) 500000))⟩,
    ⟨359, true, ((mkRat (32393) 200000))⟩,
    ⟨369, true, ((mkRat (124453) 1000000))⟩,
    ⟨136, true, ((mkRat (13277) 100000))⟩,
    ⟨469, true, ((mkRat (134767) 1000000))⟩,
    ⟨167, false, ((mkRat (16007) 25000))⟩,
    ⟨267, true, ((mkRat (20819) 125000))⟩,
    ⟨367, true, ((mkRat (157679) 1000000))⟩,
    ⟨489, true, ((mkRat (117847) 1000000))⟩,
    ⟨239, true, ((mkRat (3931) 31250))⟩,
    ⟨46, true, ((mkRat (34261) 100000))⟩,
    ⟨169, true, ((mkRat (84207) 500000))⟩,
    ⟨269, true, ((mkRat (25639) 250000))⟩,
    ⟨149, true, ((mkRat (101633) 1000000))⟩,
    ⟨29, true, ((mkRat (188627) 500000))⟩,
    ⟨37, true, ((mkRat (343679) 1000000))⟩,
    ⟨39, true, ((mkRat (310453) 1000000))⟩,
    ⟨48, true, ((mkRat (334381) 1000000))⟩,
    ⟨49, true, ((mkRat (39837) 125000))⟩,
    ⟨123, true, ((mkRat (31877) 100000))⟩,
    ⟨167, true, ((mkRat (177207) 500000))⟩,
    ⟨348, true, ((mkRat (303847) 1000000))⟩,
    ⟨134, true, ((mkRat (165057) 1000000))⟩,
    ⟨147, true, ((mkRat (2207) 20000))⟩,
    ⟨138, true, ((mkRat (164129) 500000))⟩,
    ⟨146, true, ((mkRat (18549) 100000))⟩,
    ⟨456, true, ((mkRat (117181) 1000000))⟩,
    ⟨139, true, ((mkRat (25611) 200000))⟩,
    ⟨249, true, ((mkRat (2052) 15625))⟩,
    ⟨567, true, ((mkRat (65951) 500000))⟩,
    ⟨279, true, ((mkRat (129849) 1000000))⟩,
    ⟨124, true, ((mkRat (37149) 100000))⟩,
    ⟨137, true, ((mkRat (62811) 200000))⟩,
    ⟨245, true, ((mkRat (303181) 1000000))⟩,
    ⟨247, true, ((mkRat (354177) 1000000))⟩,
    ⟨234, false, ((mkRat (62851) 100000))⟩,
    ⟨458, true, ((mkRat (148389) 1000000))⟩,
    ⟨459, true, ((mkRat (132817) 1000000))⟩,
    ⟨35, false, ((mkRat (147487) 250000))⟩,
    ⟨235, false, ((mkRat (501513) 1000000))⟩,
    ⟨359, true, ((mkRat (161977) 1000000))⟩,
    ⟨369, true, ((mkRat (124457) 1000000))⟩,
    ⟨469, true, ((mkRat (26971) 200000))⟩,
    ⟨267, true, ((mkRat (166553) 1000000))⟩,
    ⟨367, true, ((mkRat (1971) 12500))⟩,
    ⟨46, true, ((mkRat (342611) 1000000))⟩,
    ⟨169, true, ((mkRat (84209) 500000))⟩,
    ⟨149, true, ((mkRat (101647) 1000000))⟩,
    ⟨27, true, ((mkRat (441251) 1000000))⟩,
    ⟨39, true, ((mkRat (310457) 1000000))⟩,
    ⟨48, true, ((mkRat (334389) 1000000))⟩,
    ⟨49, true, ((mkRat (318817) 1000000))⟩,
    ⟨167, true, ((mkRat (177209) 500000))⟩,
    ⟨257, true, ((mkRat (78291) 200000))⟩,
    ⟨28, true, ((mkRat (517207) 1000000))⟩,
    ⟨134, true, ((mkRat (41273) 250000))⟩,
    ⟨138, true, ((mkRat (164141) 500000))⟩,
    ⟨459, true, ((mkRat (66427) 500000))⟩,
    ⟨359, true, ((mkRat (80989) 500000))⟩,
    ⟨469, true, ((mkRat (843) 6250))⟩,
    ⟨149, true, ((mkRat (101651) 1000000))⟩,
    ⟨49, true, ((mkRat (159427) 500000))⟩,
    ⟨134, true, ((mkRat (165101) 1000000))⟩,
    ⟨459, true, ((mkRat (2076) 15625))⟩,
    ⟨469, true, ((mkRat (16861) 125000))⟩,
    ⟨149, true, ((mkRat (25413) 250000))⟩,
    ⟨49, true, ((mkRat (19929) 62500))⟩,
    ⟨459, true, ((mkRat (132867) 1000000))⟩,
    ⟨49, true, ((mkRat (318867) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmpStage0Records_eq : bittt_node_rmpppmmmmpppmmpStage0Records = bittt_node_rmpppmmmmpppmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmpStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area14_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area15_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area16_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area17_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area18_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area19_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area20_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records (240,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Area_checked :
    bittt_node_rmpppmmmmpppmmpStage0.area.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 9)] bittt_node_rmpppmmmmpppmmpStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpStage0Area0_checked, bittt_node_rmpppmmmmpppmmpStage0Area1_checked, bittt_node_rmpppmmmmpppmmpStage0Area2_checked, bittt_node_rmpppmmmmpppmmpStage0Area3_checked, bittt_node_rmpppmmmmpppmmpStage0Area4_checked, bittt_node_rmpppmmmmpppmmpStage0Area5_checked, bittt_node_rmpppmmmmpppmmpStage0Area6_checked, bittt_node_rmpppmmmmpppmmpStage0Area7_checked, bittt_node_rmpppmmmmpppmmpStage0Area8_checked, bittt_node_rmpppmmmmpppmmpStage0Area9_checked, bittt_node_rmpppmmmmpppmmpStage0Area10_checked, bittt_node_rmpppmmmmpppmmpStage0Area11_checked, bittt_node_rmpppmmmmpppmmpStage0Area12_checked, bittt_node_rmpppmmmmpppmmpStage0Area13_checked, bittt_node_rmpppmmmmpppmmpStage0Area14_checked, bittt_node_rmpppmmmmpppmmpStage0Area15_checked, bittt_node_rmpppmmmmpppmmpStage0Area16_checked, bittt_node_rmpppmmmmpppmmpStage0Area17_checked, bittt_node_rmpppmmmmpppmmpStage0Area18_checked, bittt_node_rmpppmmmmpppmmpStage0Area19_checked, bittt_node_rmpppmmmmpppmmpStage0Area20_checked]

theorem bittt_node_rmpppmmmmpppmmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Factors_checked : bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpStage0Factors0_checked, bittt_node_rmpppmmmmpppmmpStage0Factors1_checked, bittt_node_rmpppmmmmpppmmpStage0Factors2_checked, bittt_node_rmpppmmmmpppmmpStage0Factors3_checked]

def bittt_node_rmpppmmmmpppmmpStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (183759) 250000), 1), ((mkRat (441251) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0CutData1 = some bittt_node_rmpppmmmmpppmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (599143) 1000000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (183759) 250000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox1 bittt_node_rmpppmmmmpppmmpStage0CutData2 = some bittt_node_rmpppmmmmpppmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (599143) 1000000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (40007) 50000)), ((mkRat (90849) 500000), (mkRat (314101) 500000)), ((mkRat (183759) 250000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (346267) 1000000), (mkRat (441061) 500000)), ((mkRat (313381) 1000000), (mkRat (106301) 125000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox2 bittt_node_rmpppmmmmpppmmpStage0CutData3 = some bittt_node_rmpppmmmmpppmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (599143) 1000000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (314101) 500000)), ((mkRat (183759) 250000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (346267) 1000000), (mkRat (173681) 200000)), ((mkRat (188627) 500000), (mkRat (106301) 125000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox3 bittt_node_rmpppmmmmpppmmpStage0CutData4 = some bittt_node_rmpppmmmmpppmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (523427) 1000000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (603113) 1000000)), ((mkRat (183759) 250000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (177233) 500000), (mkRat (173681) 200000)), ((mkRat (188627) 500000), (mkRat (106301) 125000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox4 bittt_node_rmpppmmmmpppmmpStage0CutData5 = some bittt_node_rmpppmmmmpppmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (38523) 100000)), ((mkRat (145079) 500000), (mkRat (77983) 100000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (603113) 1000000)), ((mkRat (183759) 250000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (177233) 500000), (mkRat (173681) 200000)), ((mkRat (188627) 500000), (mkRat (106301) 125000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox5 bittt_node_rmpppmmmmpppmmpStage0CutData6 = some bittt_node_rmpppmmmmpppmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (189293) 500000)), ((mkRat (58039) 200000), (mkRat (372313) 500000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (603113) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (177233) 500000), (mkRat (27117) 31250)), ((mkRat (188627) 500000), (mkRat (106301) 125000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox6 bittt_node_rmpppmmmmpppmmpStage0CutData7 = some bittt_node_rmpppmmmmpppmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmpStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (94521) 250000)), ((mkRat (58039) 200000), (mkRat (741959) 1000000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (603113) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (354889) 1000000), (mkRat (86347) 100000)), ((mkRat (381737) 1000000), (mkRat (106301) 125000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox7 bittt_node_rmpppmmmmpppmmpStage0CutData8 = some bittt_node_rmpppmmmmpppmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates.drop 40).take 1
def bittt_node_rmpppmmmmpppmmpStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (94521) 250000)), ((mkRat (58039) 200000), (mkRat (741959) 1000000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (603113) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (354889) 1000000), (mkRat (86347) 100000)), ((mkRat (385417) 1000000), (mkRat (106301) 125000))]
theorem bittt_node_rmpppmmmmpppmmpStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0CutBox8 bittt_node_rmpppmmmmpppmmpStage0CutData9 = some bittt_node_rmpppmmmmpppmmpStage0CutBox9 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmpStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData6 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData7 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData8 ++ (bittt_node_rmpppmmmmpppmmpStage0CutData9))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmpStage0CutBox9 = bittt_node_rmpppmmmmpppmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0Input updates = some bittt_node_rmpppmmmmpppmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage0Cut8_checked (bittt_node_rmpppmmmmpppmmpStage0Cut9_checked))))))))))

theorem bittt_node_rmpppmmmmpppmmpStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmpStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input bittt_node_rmpppmmmmpppmmpStage0Facts6 bittt_node_rmpppmmmmpppmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmpStage0Factors_checked bittt_node_rmpppmmmmpppmmpStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmpStage0_checked : bittt_node_rmpppmmmmpppmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmpStage0Signs_checked bittt_node_rmpppmmmmpppmmpStage0Area_checked (bittt_node_rmpppmmmmpppmmpStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmpStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmpStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (18873) 200000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (94521) 250000)), ((mkRat (58039) 200000), (mkRat (741959) 1000000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (90849) 500000), (mkRat (603113) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881949) 1000000)), ((mkRat (429367) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (354889) 1000000), (mkRat (86347) 100000)), ((mkRat (385417) 1000000), (mkRat (106301) 125000))]

def bittt_node_rmpppmmmmpppmmpStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmpppmmmmpppmmpStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmpStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage1Facts0
theorem bittt_node_rmpppmmmmpppmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts0 bittt_node_rmpppmmmmpppmmpStage1SignData1 = some bittt_node_rmpppmmmmpppmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmpStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage1Facts1
theorem bittt_node_rmpppmmmmpppmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts1 bittt_node_rmpppmmmmpppmmpStage1SignData2 = some bittt_node_rmpppmmmmpppmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmpStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage1Facts2
theorem bittt_node_rmpppmmmmpppmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts2 bittt_node_rmpppmmmmpppmmpStage1SignData3 = some bittt_node_rmpppmmmmpppmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmpStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage1Facts3
theorem bittt_node_rmpppmmmmpppmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts3 bittt_node_rmpppmmmmpppmmpStage1SignData4 = some bittt_node_rmpppmmmmpppmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage1.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmpStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage1Facts4
theorem bittt_node_rmpppmmmmpppmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts4 bittt_node_rmpppmmmmpppmmpStage1SignData5 = some bittt_node_rmpppmmmmpppmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1SignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmpStage1.signs.drop 40).take 1
def bittt_node_rmpppmmmmpppmmpStage1Facts6 : List SFact := bittt_node_rmpppmmmmpppmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpStage1Facts5
theorem bittt_node_rmpppmmmmpppmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts5 bittt_node_rmpppmmmmpppmmpStage1SignData6 = some bittt_node_rmpppmmmmpppmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts0 bittt_node_rmpppmmmmpppmmpStage1.signs = some bittt_node_rmpppmmmmpppmmpStage1Facts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmpStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmpStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmpStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmpStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmpStage1SignData5 ++ (bittt_node_rmpppmmmmpppmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage1Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpStage1Signs5_checked (bittt_node_rmpppmmmmpppmmpStage1Signs6_checked))))))

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.area.seeds (64,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Seeds_checked : bittt_node_rmpppmmmmpppmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpStage1Seeds0_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds1_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds2_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds3_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds4_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds5_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds6_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds7_checked, bittt_node_rmpppmmmmpppmmpStage1Seeds8_checked]

def bittt_node_rmpppmmmmpppmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (190111610271) 226750000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨15, false, ((mkRat (94521) 250000))⟩,
    ⟨17, false, (1)⟩,
    ⟨23, false, ((mkRat (401521) 1000000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (881949) 1000000))⟩,
    ⟨34, false, ((mkRat (198244811) 200000000))⟩,
    ⟨47, false, ((mkRat (189448539779) 200000000000))⟩,
    ⟨48, false, ((mkRat (162572920237) 200000000000))⟩,
    ⟨123, false, ((mkRat (292327787) 500000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨127, false, ((mkRat (459036303) 500000000))⟩,
    ⟨128, false, ((mkRat (229548167) 250000000))⟩,
    ⟨137, false, ((mkRat (788949) 1000000))⟩,
    ⟨234, false, ((mkRat (109353208967) 200000000000))⟩,
    ⟨247, false, ((mkRat (166969497723) 200000000000))⟩,
    ⟨257, false, ((mkRat (38788998969) 50000000000))⟩,
    ⟨347, false, ((mkRat (142899965523) 200000000000))⟩,
    ⟨358, false, ((mkRat (77457038779) 100000000000))⟩,
    ⟨146, false, ((mkRat (399281) 1000000))⟩,
    ⟨25, true, ((mkRat (40813) 200000))⟩,
    ⟨57, true, ((mkRat (111321) 1000000))⟩,
    ⟨147, true, ((mkRat (98551) 1000000))⟩,
    ⟨26, true, ((mkRat (93403) 500000))⟩,
    ⟨257, true, ((mkRat (86493) 250000))⟩,
    ⟨267, true, ((mkRat (154607) 1000000))⟩,
    ⟨234, true, ((mkRat (26757) 200000))⟩,
    ⟨178, true, ((mkRat (97163) 1000000))⟩,
    ⟨135, true, ((mkRat (129867) 1000000))⟩,
    ⟨157, true, ((mkRat (161259) 1000000))⟩,
    ⟨146, true, ((mkRat (87891) 500000))⟩,
    ⟨456, true, ((mkRat (114339) 1000000))⟩,
    ⟨56, true, ((mkRat (67893) 500000))⟩,
    ⟨136, true, ((mkRat (60113) 500000))⟩,
    ⟨139, true, ((mkRat (14921) 125000))⟩,
    ⟨249, true, ((mkRat (62829) 500000))⟩,
    ⟨279, true, ((mkRat (108307) 1000000))⟩,
    ⟨16, false, ((mkRat (393387) 500000))⟩,
    ⟨16, true, ((mkRat (160893) 500000))⟩,
    ⟨35, true, ((mkRat (160893) 500000))⟩,
    ⟨46, true, ((mkRat (549) 1600))⟩,
    ⟨123, true, ((mkRat (153113) 500000))⟩,
    ⟨124, true, ((mkRat (180891) 500000))⟩,
    ⟨137, true, ((mkRat (38171) 125000))⟩,
    ⟨245, true, ((mkRat (300339) 1000000))⟩,
    ⟨247, true, ((mkRat (65393) 200000))⟩,
    ⟨134, true, ((mkRat (155019) 1000000))⟩,
    ⟨469, true, ((mkRat (57681) 500000))⟩,
    ⟨459, true, ((mkRat (117629) 1000000))⟩,
    ⟨239, true, ((mkRat (11283) 100000))⟩,
    ⟨35, false, ((mkRat (37043) 62500))⟩,
    ⟨235, false, ((mkRat (90459) 200000))⟩,
    ⟨345, true, ((mkRat (66063) 250000))⟩,
    ⟨359, true, ((mkRat (150707) 1000000))⟩,
    ⟨369, true, ((mkRat (58551) 500000))⟩,
    ⟨15, true, ((mkRat (11913) 125000))⟩,
    ⟨25, true, ((mkRat (117011) 500000))⟩,
    ⟨345, false, ((mkRat (576439) 1000000))⟩,
    ⟨16, false, ((mkRat (372751) 500000))⟩,
    ⟨136, true, ((mkRat (64637) 500000))⟩,
    ⟨169, true, ((mkRat (64113) 500000))⟩,
    ⟨346, true, ((mkRat (86511) 500000))⟩,
    ⟨469, true, ((mkRat (2521) 20000))⟩,
    ⟨46, false, ((mkRat (667427) 1000000))⟩,
    ⟨167, false, ((mkRat (610653) 1000000))⟩,
    ⟨267, true, ((mkRat (162229) 1000000))⟩,
    ⟨489, true, ((mkRat (4597) 40000))⟩,
    ⟨239, true, ((mkRat (125473) 1000000))⟩,
    ⟨279, true, ((mkRat (163) 1250))⟩,
    ⟨46, true, ((mkRat (46231) 125000))⟩,
    ⟨167, true, ((mkRat (300431) 1000000))⟩,
    ⟨456, true, ((mkRat (11609) 100000))⟩,
    ⟨129, true, ((mkRat (36393) 100000))⟩,
    ⟨169, true, ((mkRat (31521) 200000))⟩,
    ⟨149, true, ((mkRat (50223) 500000))⟩,
    ⟨234, true, ((mkRat (83671) 500000))⟩,
    ⟨134, true, ((mkRat (197877) 1000000))⟩,
    ⟨49, true, ((mkRat (303629) 1000000))⟩,
    ⟨123, true, ((mkRat (157637) 500000))⟩,
    ⟨167, true, ((mkRat (68721) 200000))⟩,
    ⟨245, true, ((mkRat (30209) 100000))⟩,
    ⟨247, true, ((mkRat (174529) 500000))⟩,
    ⟨348, true, ((mkRat (12037) 40000))⟩,
    ⟨147, true, ((mkRat (3393) 31250))⟩,
    ⟨267, true, ((mkRat (8287) 50000))⟩,
    ⟨345, true, ((mkRat (6721) 25000))⟩,
    ⟨178, true, ((mkRat (25029) 250000))⟩,
    ⟨279, true, ((mkRat (65467) 500000))⟩,
    ⟨135, true, ((mkRat (73899) 500000))⟩,
    ⟨146, true, ((mkRat (184511) 1000000))⟩,
    ⟨56, true, ((mkRat (2228) 15625))⟩,
    ⟨69, true, ((mkRat (3803) 40000))⟩,
    ⟨456, true, ((mkRat (63917) 500000))⟩,
    ⟨26, true, ((mkRat (101093) 500000))⟩,
    ⟨139, true, ((mkRat (133929) 1000000))⟩,
    ⟨249, true, ((mkRat (130811) 1000000))⟩,
    ⟨35, true, ((mkRat (20537) 62500))⟩,
    ⟨39, true, ((mkRat (305177) 1000000))⟩,
    ⟨124, true, ((mkRat (370511) 1000000))⟩,
    ⟨245, true, ((mkRat (156917) 500000))⟩,
    ⟨247, true, ((mkRat (70949) 200000))⟩,
    ⟨459, true, ((mkRat (25813) 200000))⟩,
    ⟨35, false, ((mkRat (36207) 62500))⟩,
    ⟨235, false, ((mkRat (225167) 500000))⟩,
    ⟨345, true, ((mkRat (278687) 1000000))⟩,
    ⟨359, true, ((mkRat (10163) 62500))⟩,
    ⟨369, true, ((mkRat (62371) 500000))⟩,
    ⟨15, true, ((mkRat (95943) 1000000))⟩,
    ⟨25, true, ((mkRat (238787) 1000000))⟩,
    ⟨345, false, ((mkRat (569633) 1000000))⟩,
    ⟨16, false, ((mkRat (369813) 500000))⟩,
    ⟨136, true, ((mkRat (67569) 500000))⟩,
    ⟨346, true, ((mkRat (89667) 500000))⟩,
    ⟨469, true, ((mkRat (132603) 1000000))⟩,
    ⟨167, false, ((mkRat (30453) 50000))⟩,
    ⟨267, true, ((mkRat (166643) 1000000))⟩,
    ⟨489, true, ((mkRat (117509) 1000000))⟩,
    ⟨239, true, ((mkRat (126939) 1000000))⟩,
    ⟨279, true, ((mkRat (26283) 200000))⟩,
    ⟨46, true, ((mkRat (371053) 1000000))⟩,
    ⟨129, true, ((mkRat (371759) 1000000))⟩,
    ⟨169, true, ((mkRat (84349) 500000))⟩,
    ⟨149, true, ((mkRat (13199) 125000))⟩,
    ⟨234, true, ((mkRat (172287) 1000000))⟩,
    ⟨134, true, ((mkRat (50663) 250000))⟩,
    ⟨49, true, ((mkRat (63013) 200000))⟩,
    ⟨123, true, ((mkRat (160569) 500000))⟩,
    ⟨167, true, ((mkRat (177349) 500000))⟩,
    ⟨247, true, ((mkRat (177613) 500000))⟩,
    ⟨348, true, ((mkRat (303509) 1000000))⟩,
    ⟨147, true, ((mkRat (110691) 1000000))⟩,
    ⟨267, true, ((mkRat (521) 3125))⟩,
    ⟨345, true, ((mkRat (279147) 1000000))⟩,
    ⟨178, true, ((mkRat (100739) 1000000))⟩,
    ⟨279, true, ((mkRat (131427) 1000000))⟩,
    ⟨135, true, ((mkRat (29723) 200000))⟩,
    ⟨146, true, ((mkRat (185431) 1000000))⟩,
    ⟨56, true, ((mkRat (71837) 500000))⟩,
    ⟨69, true, ((mkRat (95869) 1000000))⟩,
    ⟨456, true, ((mkRat (65933) 500000))⟩,
    ⟨26, true, ((mkRat (205713) 1000000))⟩,
    ⟨139, true, ((mkRat (67707) 500000))⟩,
    ⟨249, true, ((mkRat (132109) 1000000))⟩,
    ⟨35, true, ((mkRat (164837) 500000))⟩,
    ⟨39, true, ((mkRat (313611) 1000000))⟩,
    ⟨124, true, ((mkRat (371431) 1000000))⟩,
    ⟨245, true, ((mkRat (158933) 500000))⟩,
    ⟨247, true, ((mkRat (44567) 125000))⟩,
    ⟨459, true, ((mkRat (67717) 500000))⟩,
    ⟨35, false, ((mkRat (115063) 200000))⟩,
    ⟨235, false, ((mkRat (449749) 1000000))⟩,
    ⟨345, true, ((mkRat (282527) 1000000))⟩,
    ⟨359, true, ((mkRat (166281) 1000000))⟩,
    ⟨369, true, ((mkRat (126109) 1000000))⟩,
    ⟨15, true, ((mkRat (24011) 250000))⟩,
    ⟨25, true, ((mkRat (29943) 125000))⟩,
    ⟨345, false, ((mkRat (568551) 1000000))⟩,
    ⟨16, false, ((mkRat (737817) 1000000))⟩,
    ⟨136, true, ((mkRat (136209) 1000000))⟩,
    ⟨346, true, ((mkRat (181201) 1000000))⟩,
    ⟨469, true, ((mkRat (33939) 250000))⟩,
    ⟨167, false, ((mkRat (152181) 250000))⟩,
    ⟨267, true, ((mkRat (10433) 62500))⟩,
    ⟨489, true, ((mkRat (58907) 500000))⟩,
    ⟨239, true, ((mkRat (63927) 500000))⟩,
    ⟨279, true, ((mkRat (131531) 1000000))⟩,
    ⟨46, true, ((mkRat (74283) 200000))⟩,
    ⟨129, true, ((mkRat (47027) 125000))⟩,
    ⟨169, true, ((mkRat (85527) 500000))⟩,
    ⟨149, true, ((mkRat (21233) 200000))⟩,
    ⟨234, true, ((mkRat (175491) 1000000))⟩,
    ⟨134, true, ((mkRat (40631) 200000))⟩,
    ⟨49, true, ((mkRat (160717) 500000))⟩,
    ⟨123, true, ((mkRat (322209) 1000000))⟩,
    ⟨167, true, ((mkRat (178527) 500000))⟩,
    ⟨247, true, ((mkRat (2229) 6250))⟩,
    ⟨348, true, ((mkRat (151907) 500000))⟩,
    ⟨147, true, ((mkRat (111043) 1000000))⟩,
    ⟨267, true, ((mkRat (5217) 31250))⟩,
    ⟨345, true, ((mkRat (11313) 40000))⟩,
    ⟨178, true, ((mkRat (100843) 1000000))⟩,
    ⟨279, true, ((mkRat (131533) 1000000))⟩,
    ⟨135, true, ((mkRat (37191) 250000))⟩,
    ⟨146, true, ((mkRat (23191) 125000))⟩,
    ⟨56, true, ((mkRat (71923) 500000))⟩,
    ⟨69, true, ((mkRat (301) 3125))⟩,
    ⟨456, true, ((mkRat (66447) 500000))⟩,
    ⟨26, true, ((mkRat (206281) 1000000))⟩,
    ⟨139, true, ((mkRat (33923) 250000))⟩,
    ⟨249, true, ((mkRat (132303) 1000000))⟩,
    ⟨35, true, ((mkRat (164923) 500000))⟩,
    ⟨39, true, ((mkRat (315429) 1000000))⟩,
    ⟨124, true, ((mkRat (46441) 125000))⟩,
    ⟨245, true, ((mkRat (159447) 500000))⟩,
    ⟨247, true, ((mkRat (89209) 250000))⟩,
    ⟨459, true, ((mkRat (137151) 1000000))⟩,
    ⟨35, false, ((mkRat (71787) 125000))⟩,
    ⟨235, false, ((mkRat (281) 625))⟩,
    ⟨345, true, ((mkRat (283687) 1000000))⟩,
    ⟨359, true, ((mkRat (41793) 250000))⟩,
    ⟨369, true, ((mkRat (126631) 1000000))⟩,
    ⟨15, true, ((mkRat (4803) 50000))⟩,
    ⟨25, true, ((mkRat (47933) 200000))⟩,
    ⟨345, false, ((mkRat (568379) 1000000))⟩,
    ⟨16, false, ((mkRat (92169) 125000))⟩,
    ⟨136, true, ((mkRat (5459) 40000))⟩,
    ⟨346, true, ((mkRat (18171) 100000))⟩,
    ⟨469, true, ((mkRat (137141) 1000000))⟩,
    ⟨167, false, ((mkRat (152167) 250000))⟩,
    ⟨267, true, ((mkRat (6679) 40000))⟩,
    ⟨489, true, ((mkRat (2357) 20000))⟩,
    ⟨239, true, ((mkRat (128021) 1000000))⟩,
    ⟨279, true, ((mkRat (2631) 20000))⟩,
    ⟨46, true, ((mkRat (371507) 1000000))⟩,
    ⟨129, true, ((mkRat (377021) 1000000))⟩,
    ⟨169, true, ((mkRat (17157) 100000))⟩,
    ⟨149, true, ((mkRat (4249) 40000))⟩,
    ⟨234, true, ((mkRat (176077) 1000000))⟩,
    ⟨134, true, ((mkRat (25401) 125000))⟩,
    ⟨49, true, ((mkRat (323151) 1000000))⟩,
    ⟨123, true, ((mkRat (12899) 40000))⟩,
    ⟨167, true, ((mkRat (35757) 100000))⟩,
    ⟨247, true, ((mkRat (356853) 1000000))⟩,
    ⟨348, true, ((mkRat (6077) 20000))⟩,
    ⟨147, true, ((mkRat (13887) 125000))⟩,
    ⟨267, true, ((mkRat (83489) 500000))⟩,
    ⟨345, true, ((mkRat (141871) 500000))⟩,
    ⟨178, true, ((mkRat (50429) 500000))⟩,
    ⟨279, true, ((mkRat (131551) 1000000))⟩,
    ⟨135, true, ((mkRat (148801) 1000000))⟩,
    ⟨146, true, ((mkRat (185539) 1000000))⟩,
    ⟨56, true, ((mkRat (71937) 500000))⟩,
    ⟨69, true, ((mkRat (48201) 500000))⟩,
    ⟨456, true, ((mkRat (8321) 62500))⟩,
    ⟨26, true, ((mkRat (51593) 250000))⟩,
    ⟨139, true, ((mkRat (135733) 1000000))⟩,
    ⟨249, true, ((mkRat (66171) 500000))⟩,
    ⟨35, true, ((mkRat (164937) 500000))⟩,
    ⟨39, true, ((mkRat (316033) 1000000))⟩,
    ⟨124, true, ((mkRat (371539) 1000000))⟩,
    ⟨245, true, ((mkRat (9973) 31250))⟩,
    ⟨247, true, ((mkRat (356893) 1000000))⟩,
    ⟨459, true, ((mkRat (34403) 250000))⟩,
    ⟨35, false, ((mkRat (71757) 125000))⟩,
    ⟨345, true, ((mkRat (35493) 125000))⟩,
    ⟨359, true, ((mkRat (83717) 500000))⟩,
    ⟨369, true, ((mkRat (3961) 31250))⟩,
    ⟨15, true, ((mkRat (96063) 1000000))⟩,
    ⟨25, true, ((mkRat (47937) 200000))⟩,
    ⟨16, false, ((mkRat (368621) 500000))⟩,
    ⟨136, true, ((mkRat (68269) 500000))⟩,
    ⟨346, true, ((mkRat (45457) 250000))⟩,
    ⟨469, true, ((mkRat (137513) 1000000))⟩,
    ⟨167, false, ((mkRat (30433) 50000))⟩,
    ⟨267, true, ((mkRat (33397) 200000))⟩,
    ⟨489, true, ((mkRat (58927) 500000))⟩,
    ⟨239, true, ((mkRat (64031) 500000))⟩,
    ⟨279, true, ((mkRat (131553) 1000000))⟩,
    ⟨129, true, ((mkRat (377219) 1000000))⟩,
    ⟨169, true, ((mkRat (34337) 200000))⟩,
    ⟨149, true, ((mkRat (13279) 125000))⟩,
    ⟨234, true, ((mkRat (88111) 500000))⟩,
    ⟨134, true, ((mkRat (101607) 500000))⟩,
    ⟨49, true, ((mkRat (80903) 250000))⟩,
    ⟨123, true, ((mkRat (161269) 500000))⟩,
    ⟨167, true, ((mkRat (71537) 200000))⟩,
    ⟨348, true, ((mkRat (151927) 500000))⟩,
    ⟨147, true, ((mkRat (111103) 1000000))⟩,
    ⟨345, true, ((mkRat (141979) 500000))⟩,
    ⟨135, true, ((mkRat (14881) 100000))⟩,
    ⟨146, true, ((mkRat (9277) 50000))⟩,
    ⟨56, true, ((mkRat (71939) 500000))⟩,
    ⟨69, true, ((mkRat (48211) 500000))⟩,
    ⟨456, true, ((mkRat (133191) 1000000))⟩,
    ⟨139, true, ((mkRat (135741) 1000000))⟩,
    ⟨249, true, ((mkRat (2647) 20000))⟩,
    ⟨35, true, ((mkRat (164939) 500000))⟩,
    ⟨39, true, ((mkRat (158087) 500000))⟩,
    ⟨124, true, ((mkRat (18577) 50000))⟩,
    ⟨245, true, ((mkRat (319191) 1000000))⟩,
    ⟨247, true, ((mkRat (356903) 1000000))⟩,
    ⟨459, true, ((mkRat (137729) 1000000))⟩,
    ⟨35, false, ((mkRat (287001) 500000))⟩,
    ⟨345, true, ((mkRat (71001) 250000))⟩,
    ⟨359, true, ((mkRat (33499) 200000))⟩,
    ⟨25, true, ((mkRat (239687) 1000000))⟩,
    ⟨345, false, ((mkRat (568347) 1000000))⟩,
    ⟨16, false, ((mkRat (737217) 1000000))⟩,
    ⟨136, true, ((mkRat (17069) 125000))⟩,
    ⟨346, true, ((mkRat (36371) 200000))⟩,
    ⟨469, true, ((mkRat (13761) 100000))⟩,
    ⟨167, false, ((mkRat (608659) 1000000))⟩,
    ⟨267, true, ((mkRat (83493) 500000))⟩,
    ⟨489, true, ((mkRat (23571) 200000))⟩,
    ⟨279, true, ((mkRat (65777) 500000))⟩,
    ⟨169, true, ((mkRat (171711) 1000000))⟩,
    ⟨269, true, ((mkRat (10263) 100000))⟩,
    ⟨149, true, ((mkRat (106233) 1000000))⟩,
    ⟨234, true, ((mkRat (2754) 15625))⟩,
    ⟨49, true, ((mkRat (323729) 1000000))⟩,
    ⟨123, true, ((mkRat (40319) 125000))⟩,
    ⟨167, true, ((mkRat (357711) 1000000))⟩,
    ⟨348, true, ((mkRat (60771) 200000))⟩,
    ⟨345, true, ((mkRat (284007) 1000000))⟩,
    ⟨135, true, ((mkRat (37203) 250000))⟩,
    ⟨56, true, ((mkRat (143879) 1000000))⟩,
    ⟨456, true, ((mkRat (133203) 1000000))⟩,
    ⟨26, true, ((mkRat (206389) 1000000))⟩,
    ⟨249, true, ((mkRat (2068) 15625))⟩,
    ⟨35, true, ((mkRat (329879) 1000000))⟩,
    ⟨245, true, ((mkRat (319203) 1000000))⟩,
    ⟨247, true, ((mkRat (178453) 500000))⟩,
    ⟨459, true, ((mkRat (68879) 500000))⟩,
    ⟨35, false, ((mkRat (57399) 100000))⟩,
    ⟨345, true, ((mkRat (284017) 1000000))⟩,
    ⟨25, true, ((mkRat (29961) 125000))⟩,
    ⟨16, false, ((mkRat (184303) 250000))⟩,
    ⟨136, true, ((mkRat (27311) 200000))⟩,
    ⟨346, true, ((mkRat (181861) 1000000))⟩,
    ⟨469, true, ((mkRat (27527) 200000))⟩,
    ⟨169, true, ((mkRat (42929) 250000))⟩,
    ⟨234, true, ((mkRat (22033) 125000))⟩,
    ⟨49, true, ((mkRat (161879) 500000))⟩,
    ⟨123, true, ((mkRat (64511) 200000))⟩,
    ⟨167, true, ((mkRat (89429) 250000))⟩,
    ⟨345, true, ((mkRat (142009) 500000))⟩,
    ⟨456, true, ((mkRat (66603) 500000))⟩,
    ⟨245, true, ((mkRat (159603) 500000))⟩,
    ⟨459, true, ((mkRat (27553) 200000))⟩,
    ⟨35, false, ((mkRat (573987) 1000000))⟩,
    ⟨235, false, ((mkRat (224777) 500000))⟩,
    ⟨345, true, ((mkRat (284021) 1000000))⟩,
    ⟨457, true, ((mkRat (254721) 1000000))⟩,
    ⟨16, false, ((mkRat (73721) 100000))⟩,
    ⟨136, true, ((mkRat (34139) 250000))⟩,
    ⟨346, true, ((mkRat (90931) 500000))⟩,
    ⟨469, true, ((mkRat (137641) 1000000))⟩,
    ⟨46, true, ((mkRat (23221) 62500))⟩,
    ⟨129, true, ((mkRat (188639) 500000))⟩,
    ⟨169, true, ((mkRat (85859) 500000))⟩,
    ⟨49, true, ((mkRat (64753) 200000))⟩,
    ⟨167, true, ((mkRat (178859) 500000))⟩,
    ⟨69, true, ((mkRat (24107) 250000))⟩,
    ⟨456, true, ((mkRat (133207) 1000000))⟩,
    ⟨29, true, ((mkRat (405447) 1000000))⟩,
    ⟨245, true, ((mkRat (319207) 1000000))⟩,
    ⟨459, true, ((mkRat (137767) 1000000))⟩,
    ⟨35, false, ((mkRat (286993) 500000))⟩,
    ⟨467, true, ((mkRat (331981) 1000000))⟩,
    ⟨49, true, ((mkRat (323767) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmpStage1Records_eq : bittt_node_rmpppmmmmpppmmpStage1Records = bittt_node_rmpppmmmmpppmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmpStage1Area0_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area1_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area2_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area3_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area4_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area5_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area6_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area7_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area8_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area9_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area10_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area11_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area12_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area13_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area14_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area15_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area16_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area17_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area18_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area19_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area20_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area21_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area22_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area23_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area24_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area25_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area26_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area27_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records (324,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Area_checked :
    bittt_node_rmpppmmmmpppmmpStage1.area.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 7)] bittt_node_rmpppmmmmpppmmpStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpStage1Area0_checked, bittt_node_rmpppmmmmpppmmpStage1Area1_checked, bittt_node_rmpppmmmmpppmmpStage1Area2_checked, bittt_node_rmpppmmmmpppmmpStage1Area3_checked, bittt_node_rmpppmmmmpppmmpStage1Area4_checked, bittt_node_rmpppmmmmpppmmpStage1Area5_checked, bittt_node_rmpppmmmmpppmmpStage1Area6_checked, bittt_node_rmpppmmmmpppmmpStage1Area7_checked, bittt_node_rmpppmmmmpppmmpStage1Area8_checked, bittt_node_rmpppmmmmpppmmpStage1Area9_checked, bittt_node_rmpppmmmmpppmmpStage1Area10_checked, bittt_node_rmpppmmmmpppmmpStage1Area11_checked, bittt_node_rmpppmmmmpppmmpStage1Area12_checked, bittt_node_rmpppmmmmpppmmpStage1Area13_checked, bittt_node_rmpppmmmmpppmmpStage1Area14_checked, bittt_node_rmpppmmmmpppmmpStage1Area15_checked, bittt_node_rmpppmmmmpppmmpStage1Area16_checked, bittt_node_rmpppmmmmpppmmpStage1Area17_checked, bittt_node_rmpppmmmmpppmmpStage1Area18_checked, bittt_node_rmpppmmmmpppmmpStage1Area19_checked, bittt_node_rmpppmmmmpppmmpStage1Area20_checked, bittt_node_rmpppmmmmpppmmpStage1Area21_checked, bittt_node_rmpppmmmmpppmmpStage1Area22_checked, bittt_node_rmpppmmmmpppmmpStage1Area23_checked, bittt_node_rmpppmmmmpppmmpStage1Area24_checked, bittt_node_rmpppmmmmpppmmpStage1Area25_checked, bittt_node_rmpppmmmmpppmmpStage1Area26_checked, bittt_node_rmpppmmmmpppmmpStage1Area27_checked]

theorem bittt_node_rmpppmmmmpppmmpStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Factors_checked : bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpStage1Factors0_checked, bittt_node_rmpppmmmmpppmmpStage1Factors1_checked, bittt_node_rmpppmmmmpppmmpStage1Factors2_checked]

def bittt_node_rmpppmmmmpppmmpStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (47219) 500000), (mkRat (91249) 226750)), ((mkRat (6019) 50000), (mkRat (94521) 250000)), ((mkRat (58039) 200000), (mkRat (741959) 1000000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (206389) 1000000), (mkRat (603113) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881933) 1000000)), ((mkRat (429449) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (354889) 1000000), (mkRat (86347) 100000)), ((mkRat (385417) 1000000), (mkRat (425189) 500000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1CutData1 = some bittt_node_rmpppmmmmpppmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (47219) 500000), (mkRat (91249) 226750)), ((mkRat (12521) 100000), (mkRat (94521) 250000)), ((mkRat (170537) 500000), (mkRat (145159) 200000)), ((mkRat (89939) 250000), (mkRat (399211) 500000)), ((mkRat (206389) 1000000), (mkRat (603113) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881933) 1000000)), ((mkRat (429449) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (354889) 1000000), (mkRat (428429) 500000)), ((mkRat (405447) 1000000), (mkRat (425189) 500000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox1 bittt_node_rmpppmmmmpppmmpStage1CutData2 = some bittt_node_rmpppmmmmpppmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (401521) 1000000)), ((mkRat (47219) 500000), (mkRat (91249) 226750)), ((mkRat (12521) 100000), (mkRat (94521) 250000)), ((mkRat (170537) 500000), (mkRat (145159) 200000)), ((mkRat (195513) 500000), (mkRat (783667) 1000000)), ((mkRat (206389) 1000000), (mkRat (594729) 1000000)), ((mkRat (746757) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (881933) 1000000)), ((mkRat (429449) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (45257) 125000), (mkRat (428429) 500000)), ((mkRat (405447) 1000000), (mkRat (425189) 500000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox2 bittt_node_rmpppmmmmpppmmpStage1CutData3 = some bittt_node_rmpppmmmmpppmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (6253) 62500), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (91249) 226750)), ((mkRat (12521) 100000), (mkRat (375043) 1000000)), ((mkRat (170537) 500000), (mkRat (145159) 200000)), ((mkRat (195513) 500000), (mkRat (783667) 1000000)), ((mkRat (206389) 1000000), (mkRat (594729) 1000000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (881933) 1000000)), ((mkRat (429449) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (45257) 125000), (mkRat (42833) 50000)), ((mkRat (405447) 1000000), (mkRat (425189) 500000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox3 bittt_node_rmpppmmmmpppmmpStage1CutData4 = some bittt_node_rmpppmmmmpppmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (6253) 62500), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (198871) 500000)), ((mkRat (15667) 125000), (mkRat (375043) 1000000)), ((mkRat (171203) 500000), (mkRat (181139) 250000)), ((mkRat (195513) 500000), (mkRat (783667) 1000000)), ((mkRat (206389) 1000000), (mkRat (568691) 1000000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (881933) 1000000)), ((mkRat (429449) 1000000), (mkRat (441061) 500000)), ((mkRat (733931) 1000000), 1), ((mkRat (45257) 125000), (mkRat (42833) 50000)), ((mkRat (405447) 1000000), (mkRat (425189) 500000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox4 bittt_node_rmpppmmmmpppmmpStage1CutData5 = some bittt_node_rmpppmmmmpppmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (6253) 62500), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (198871) 500000)), ((mkRat (15667) 125000), (mkRat (93371) 250000)), ((mkRat (171203) 500000), (mkRat (181139) 250000)), ((mkRat (195513) 500000), (mkRat (783667) 1000000)), ((mkRat (206389) 1000000), (mkRat (568691) 1000000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (881773) 1000000)), ((mkRat (429449) 1000000), (mkRat (881033) 1000000)), ((mkRat (147393) 200000), 1), ((mkRat (45257) 125000), (mkRat (42833) 50000)), ((mkRat (405447) 1000000), (mkRat (425189) 500000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox5 bittt_node_rmpppmmmmpppmmpStage1CutData6 = some bittt_node_rmpppmmmmpppmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData7 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (100737) 1000000), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (198871) 500000)), ((mkRat (15667) 125000), (mkRat (93371) 250000)), ((mkRat (171203) 500000), (mkRat (181139) 250000)), ((mkRat (195513) 500000), (mkRat (783667) 1000000)), ((mkRat (206389) 1000000), (mkRat (56707) 100000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (881773) 1000000)), ((mkRat (54009) 125000), (mkRat (881033) 1000000)), ((mkRat (147393) 200000), 1), ((mkRat (45257) 125000), (mkRat (856271) 1000000)), ((mkRat (405447) 1000000), (mkRat (850171) 1000000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox6 bittt_node_rmpppmmmmpppmmpStage1CutData7 = some bittt_node_rmpppmmmmpppmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData8 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpppmmpStage1CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (100737) 1000000), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (2483) 6250)), ((mkRat (15667) 125000), (mkRat (186279) 500000)), ((mkRat (42813) 125000), (mkRat (72393) 100000)), ((mkRat (195513) 500000), (mkRat (782701) 1000000)), ((mkRat (206389) 1000000), (mkRat (56707) 100000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (881773) 1000000)), ((mkRat (54009) 125000), (mkRat (881033) 1000000)), ((mkRat (147393) 200000), 1), ((mkRat (45257) 125000), (mkRat (856271) 1000000)), ((mkRat (405447) 1000000), (mkRat (850171) 1000000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox7 bittt_node_rmpppmmmmpppmmpStage1CutData8 = some bittt_node_rmpppmmmmpppmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpStage1CutData9 : List Cut := (bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates.drop 40).take 2
def bittt_node_rmpppmmmmpppmmpStage1CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (100737) 1000000), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (2483) 6250)), ((mkRat (15667) 125000), (mkRat (186279) 500000)), ((mkRat (42813) 125000), (mkRat (72393) 100000)), ((mkRat (195513) 500000), (mkRat (782701) 1000000)), ((mkRat (206389) 1000000), (mkRat (56707) 100000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (440877) 500000)), ((mkRat (54009) 125000), (mkRat (27529) 31250)), ((mkRat (147393) 200000), 1), ((mkRat (45257) 125000), (mkRat (856271) 1000000)), ((mkRat (405447) 1000000), (mkRat (850171) 1000000))]
theorem bittt_node_rmpppmmmmpppmmpStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1CutBox8 bittt_node_rmpppmmmmpppmmpStage1CutData9 = some bittt_node_rmpppmmmmpppmmpStage1CutBox9 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmpStage1CutData1 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData2 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData3 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData4 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData5 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData6 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData7 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData8 ++ (bittt_node_rmpppmmmmpppmmpStage1CutData9))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmpStage1CutBox9 = bittt_node_rmpppmmmmpppmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1Input updates = some bittt_node_rmpppmmmmpppmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmpStage1Cut8_checked (bittt_node_rmpppmmmmpppmmpStage1Cut9_checked))))))))))

theorem bittt_node_rmpppmmmmpppmmpStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmpStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input bittt_node_rmpppmmmmpppmmpStage1Facts6 bittt_node_rmpppmmmmpppmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmpStage1Factors_checked bittt_node_rmpppmmmmpppmmpStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmpStage1_checked : bittt_node_rmpppmmmmpppmmpStage1.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmpStage1Signs_checked bittt_node_rmpppmmmmpppmmpStage1Area_checked (bittt_node_rmpppmmmmpppmmpStage1Records_eq ▸ bittt_node_rmpppmmmmpppmmpStage1Coordinate_checked)

def bittt_node_rmpppmmmmpppmmpEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (100737) 1000000), (mkRat (401473) 1000000)), ((mkRat (47219) 500000), (mkRat (2483) 6250)), ((mkRat (15667) 125000), (mkRat (186279) 500000)), ((mkRat (42813) 125000), (mkRat (72393) 100000)), ((mkRat (195513) 500000), (mkRat (782701) 1000000)), ((mkRat (206389) 1000000), (mkRat (56707) 100000)), ((mkRat (373399) 500000), 1), ((mkRat (559077) 1000000), (mkRat (440877) 500000)), ((mkRat (54009) 125000), (mkRat (27529) 31250)), ((mkRat (147393) 200000), 1), ((mkRat (45257) 125000), (mkRat (856271) 1000000)), ((mkRat (405447) 1000000), (mkRat (850171) 1000000))]

def bittt_node_rmpppmmmmpppmmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmpppmmmmpppmmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmpEndFacts1 : List SFact := bittt_node_rmpppmmmmpppmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpEndFacts0
theorem bittt_node_rmpppmmmmpppmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts0 bittt_node_rmpppmmmmpppmmpEndSignData1 = some bittt_node_rmpppmmmmpppmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmpEndFacts2 : List SFact := bittt_node_rmpppmmmmpppmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpEndFacts1
theorem bittt_node_rmpppmmmmpppmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts1 bittt_node_rmpppmmmmpppmmpEndSignData2 = some bittt_node_rmpppmmmmpppmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmpEndFacts3 : List SFact := bittt_node_rmpppmmmmpppmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpEndFacts2
theorem bittt_node_rmpppmmmmpppmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts2 bittt_node_rmpppmmmmpppmmpEndSignData3 = some bittt_node_rmpppmmmmpppmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmpEndFacts4 : List SFact := bittt_node_rmpppmmmmpppmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpEndFacts3
theorem bittt_node_rmpppmmmmpppmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts3 bittt_node_rmpppmmmmpppmmpEndSignData4 = some bittt_node_rmpppmmmmpppmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmpEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmpEndFacts5 : List SFact := bittt_node_rmpppmmmmpppmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpEndFacts4
theorem bittt_node_rmpppmmmmpppmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts4 bittt_node_rmpppmmmmpppmmpEndSignData5 = some bittt_node_rmpppmmmmpppmmpEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmpEndSignData6 : List SignStep := (bittt_node_rmpppmmmmpppmmpEnd.signs.drop 40).take 1
def bittt_node_rmpppmmmmpppmmpEndFacts6 : List SFact := bittt_node_rmpppmmmmpppmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmpEndFacts5
theorem bittt_node_rmpppmmmmpppmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts5 bittt_node_rmpppmmmmpppmmpEndSignData6 = some bittt_node_rmpppmmmmpppmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts0 bittt_node_rmpppmmmmpppmmpEnd.signs = some bittt_node_rmpppmmmmpppmmpEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmpppmmpEndSignData1 ++ (bittt_node_rmpppmmmmpppmmpEndSignData2 ++ (bittt_node_rmpppmmmmpppmmpEndSignData3 ++ (bittt_node_rmpppmmmmpppmmpEndSignData4 ++ (bittt_node_rmpppmmmmpppmmpEndSignData5 ++ (bittt_node_rmpppmmmmpppmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts0 steps = some bittt_node_rmpppmmmmpppmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmpEndSigns5_checked (bittt_node_rmpppmmmmpppmmpEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmpppmmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmpEnd.area.seeds (16,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpEndSeeds_checked : bittt_node_rmpppmmmmpppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpEndSeeds0_checked, bittt_node_rmpppmmmmpppmmpEndSeeds1_checked, bittt_node_rmpppmmmmpppmmpEndSeeds2_checked]

def bittt_node_rmpppmmmmpppmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨27, false, ((mkRat (440877) 500000))⟩,
    ⟨123, false, ((mkRat (292311131) 500000000))⟩,
    ⟨146, true, ((mkRat (175821) 1000000))⟩,
    ⟨56, true, ((mkRat (135793) 1000000))⟩,
    ⟨35, true, ((mkRat (321793) 1000000))⟩,
    ⟨124, true, ((mkRat (361821) 1000000))⟩,
    ⟨146, true, ((mkRat (46139) 250000))⟩,
    ⟨56, true, ((mkRat (142601) 1000000))⟩,
    ⟨35, true, ((mkRat (328601) 1000000))⟩,
    ⟨124, true, ((mkRat (92639) 250000))⟩,
    ⟨146, true, ((mkRat (185477) 1000000))⟩,
    ⟨56, true, ((mkRat (35921) 250000))⟩,
    ⟨35, true, ((mkRat (82421) 250000))⟩,
    ⟨124, true, ((mkRat (371477) 1000000))⟩,
    ⟨146, true, ((mkRat (92787) 500000))⟩,
    ⟨56, true, ((mkRat (8991) 62500))⟩,
    ⟨35, true, ((mkRat (5154) 15625))⟩,
    ⟨124, true, ((mkRat (185787) 500000))⟩,
    ⟨146, true, ((mkRat (37117) 200000))⟩,
    ⟨56, true, ((mkRat (143883) 1000000))⟩,
    ⟨35, true, ((mkRat (329883) 1000000))⟩,
    ⟨124, true, ((mkRat (74317) 200000))⟩,
    ⟨146, true, ((mkRat (92793) 500000))⟩,
    ⟨56, true, ((mkRat (8993) 62500))⟩,
    ⟨35, true, ((mkRat (10309) 31250))⟩,
    ⟨124, true, ((mkRat (185793) 500000))⟩,
    ⟨56, true, ((mkRat (143889) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmpEndRecords_eq : bittt_node_rmpppmmmmpppmmpEndRecords = bittt_node_rmpppmmmmpppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmpEndArea0_checked :
    bittt_node_rmpppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 bittt_node_rmpppmmmmpppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpEndArea1_checked :
    bittt_node_rmpppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 bittt_node_rmpppmmmmpppmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpEndArea2_checked :
    bittt_node_rmpppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 bittt_node_rmpppmmmmpppmmpEndRecords (24,1) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmpEndArea_checked :
    bittt_node_rmpppmmmmpppmmpEnd.area.check .bittt bittt_node_rmpppmmmmpppmmpEndInput bittt_node_rmpppmmmmpppmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmpEndRecords [(0, 12), (12, 12), (24, 1)] bittt_node_rmpppmmmmpppmmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmpEndArea0_checked, bittt_node_rmpppmmmmpppmmpEndArea1_checked, bittt_node_rmpppmmmmpppmmpEndArea2_checked]

theorem bittt_node_rmpppmmmmpppmmpEnd_checked : bittt_node_rmpppmmmmpppmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmpppmmmmpppmmpEndSigns_checked bittt_node_rmpppmmmmpppmmpEndArea_checked
  rw [← bittt_node_rmpppmmmmpppmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpppmmp : Branch :=
  .refine bittt_node_rmpppmmmmpppmmpStage0 (.refine bittt_node_rmpppmmmmpppmmpStage1 (.weighted bittt_node_rmpppmmmmpppmmpEnd))

theorem bittt_node_rmpppmmmmpppmmp_checked : bittt_node_rmpppmmmmpppmmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppmmpStage0.check .bittt bittt_node_rmpppmmmmpppmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) && (bittt_node_rmpppmmmmpppmmpStage1.check .bittt bittt_node_rmpppmmmmpppmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) && (bittt_node_rmpppmmmmpppmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppmmpStage0_checked, bittt_node_rmpppmmmmpppmmpStage1_checked, bittt_node_rmpppmmmmpppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
