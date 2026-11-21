module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppppp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (27433481329) 200000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 4) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (309533927021) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [35, 25, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (86543) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [40, 21, 13], ⟨areaIndex (1, 4, 6), false, ((mkRat (108267) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [43, 30, 18], ⟨areaIndex (1, 4, 9), false, ((mkRat (13503) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 11, 6, 9, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 0, 14, 5, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [41, 46, 14, 5, 0], ⟨areaIndex (3, 4, 6), false, ((mkRat (170637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 23, 3, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (45441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [20, 8, 26, 3, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (20319) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 7, 26, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 1, 17, 5, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (385893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 1, 17, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (440343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [28, 1, 17, 9, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (217) 800))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [52, 49, 21, 5, 31], ⟨areaIndex (3, 4, 6), true, ((mkRat (31031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [52, 49, 21, 5, 51], ⟨areaIndex (0, 2, 4), true, ((mkRat (405639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [54, 56, 28, 5, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (175413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [54, 10, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 9, 28, 7, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (74557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [26, 57, 28, 15, 44], ⟨areaIndex (1, 7, 8), true, ((mkRat (112029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [28, 18, 30, 63, 43], ⟨areaIndex (7, 8, 9), true, ((mkRat (12823) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [61, 18, 30, 16, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (34421) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 50, 26, 49, 60, 11, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (389) 1600))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [12, 11, 19, 2, 14, 4, 35], ⟨areaIndex (1, 2, 6), true, ((mkRat (32113) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [55, 11, 58, 2, 14, 9, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (271917) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [55, 11, 58, 2, 14, 9, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (334143) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [52, 11, 21, 69, 19, 9, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (196189) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [70, 62, 25, 56, 54, 66, 36], ⟨areaIndex (4, 6, 7), true, ((mkRat (149531) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [59, 14, 21, 0, 49, 12, 41], ⟨areaIndex (0, 2, 6), true, ((mkRat (172817) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [71, 0, 11, 55, 9, 14, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (153843) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [28, 0, 62, 55, 56, 15, 38], ⟨areaIndex (1, 3, 8), true, ((mkRat (362371) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [60, 67, 17, 19, 74, 21, 41], ⟨areaIndex (2, 6, 8), true, ((mkRat (39723) 250000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 4 6), [21, 15, 68, 20, 67, 54, 40], ⟨areaIndex (3, 6, 7), true, ((mkRat (119027) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 6), [21, 74, 68, 53, 67, 60, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (34371) 200000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [69, 27, 26, 73, 62, 70, 36], ⟨areaIndex (4, 6, 7), true, ((mkRat (23747) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 78, 55, 11, 1, 76, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (63091) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 30, 5, 18, 1, 65, 41], ⟨areaIndex (0, 8, 9), true, ((mkRat (210999) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 64, 54, 80, 69, 30, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (169767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 5, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (29373) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [76, 50, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (100899) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [77, 50, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (606549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 82, 80], ⟨areaIndex (0, 4, 8), true, ((mkRat (538983) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [76, 14, 79], ⟨areaIndex (1, 3, 7), true, ((mkRat (338209) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [61, 81, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (76717) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 30, 64], ⟨areaIndex (4, 7, 8), true, ((mkRat (36073) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [33, 75, 66, 72, 83, 20, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (18539) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 7, true⟩, [35, 89, 11, 50, 2, 86], ⟨areaIndex (1, 6, 7), true, ((mkRat (147971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [39, 30, 80, 82, 84, 87], ⟨areaIndex (3, 8, 9), true, ((mkRat (2283) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [39, 30, 80, 82, 62, 88], ⟨areaIndex (7, 8, 9), true, ((mkRat (58927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [41, 70, 68, 14, 0, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (127913) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [41, 70, 68, 14, 1, 34], ⟨areaIndex (0, 4, 6), false, ((mkRat (131967) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [45, 30, 91, 61, 5, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (29643) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [5, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (674603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [89, 93, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (248569) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 93, 11], ⟨areaIndex (3, 6, 7), false, ((mkRat (91673) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [30, 95, 80], ⟨areaIndex (0, 4, 8), true, ((mkRat (541143) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [89, 14, 90], ⟨areaIndex (1, 3, 7), true, ((mkRat (389283) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [61, 91, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (198229) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 30, 92], ⟨areaIndex (4, 7, 8), true, ((mkRat (151927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 11, 93, 96, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (30613) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [35, 94, 5, 11, 93], ⟨areaIndex (0, 4, 7), false, ((mkRat (30151) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [98, 34, 70, 97, 93], ⟨areaIndex (3, 4, 7), false, ((mkRat (5129) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [101, 97, 26, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (150199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [105, 36, 26, 5, 97], ⟨areaIndex (3, 4, 8), false, ((mkRat (89931) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [98, 41, 106, 14, 100], ⟨areaIndex (3, 4, 6), false, ((mkRat (119309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 6, 7⟩), [20, 70, 19, 106, 98], ⟨areaIndex (2, 3, 4), true, ((mkRat (251887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [109, 103, 21, 5, 108], ⟨areaIndex (0, 2, 4), true, ((mkRat (35447) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [108, 31, 21, 5, 103], ⟨areaIndex (2, 3, 4), false, ((mkRat (127419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [108, 31, 109, 103, 21], ⟨areaIndex (0, 3, 4), false, ((mkRat (962647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [109, 96, 106, 110, 112], ⟨areaIndex (2, 4, 7), true, ((mkRat (453051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [111, 39, 107, 31, 5], ⟨areaIndex (2, 4, 8), false, ((mkRat (625941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 8⟩), [113, 99, 102, 110, 104], ⟨areaIndex (2, 4, 8), true, ((mkRat (27299) 40000))⟩⟩]⟩, .interval 115 114⟩

def ppmp_node_rpppppEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpppppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpppppEndSignData1 : List SignStep := (ppmp_node_rpppppEnd.signs.drop 0).take 8
def ppmp_node_rpppppEndFacts1 : List SFact := ppmp_node_rpppppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpppppEndFacts0
theorem ppmp_node_rpppppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts0 ppmp_node_rpppppEndSignData1 = some ppmp_node_rpppppEndFacts1 := by
  decide +kernel

def ppmp_node_rpppppEndSignData2 : List SignStep := (ppmp_node_rpppppEnd.signs.drop 8).take 8
def ppmp_node_rpppppEndFacts2 : List SFact := ppmp_node_rpppppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpppppEndFacts1
theorem ppmp_node_rpppppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts1 ppmp_node_rpppppEndSignData2 = some ppmp_node_rpppppEndFacts2 := by
  decide +kernel

def ppmp_node_rpppppEndSignData3 : List SignStep := (ppmp_node_rpppppEnd.signs.drop 16).take 8
def ppmp_node_rpppppEndFacts3 : List SFact := ppmp_node_rpppppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpppppEndFacts2
theorem ppmp_node_rpppppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts2 ppmp_node_rpppppEndSignData3 = some ppmp_node_rpppppEndFacts3 := by
  decide +kernel

def ppmp_node_rpppppEndSignData4 : List SignStep := (ppmp_node_rpppppEnd.signs.drop 24).take 1
def ppmp_node_rpppppEndFacts4 : List SFact := ppmp_node_rpppppEndSignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rpppppEndFacts3
theorem ppmp_node_rpppppEndSigns4_checked :
    replaySigns .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts3 ppmp_node_rpppppEndSignData4 = some ppmp_node_rpppppEndFacts4 := by
  decide +kernel

theorem ppmp_node_rpppppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts0 ppmp_node_rpppppEnd.signs = some ppmp_node_rpppppEndFacts4 := by
  let chunks := ppmp_node_rpppppEndSignData1 ++ (ppmp_node_rpppppEndSignData2 ++ (ppmp_node_rpppppEndSignData3 ++ (ppmp_node_rpppppEndSignData4)))
  have hSteps : chunks = ppmp_node_rpppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts0 steps = some ppmp_node_rpppppEndFacts4)
    hSteps (replaySigns_compose ppmp_node_rpppppEndSigns1_checked (replaySigns_compose ppmp_node_rpppppEndSigns2_checked (replaySigns_compose ppmp_node_rpppppEndSigns3_checked (ppmp_node_rpppppEndSigns4_checked))))

theorem ppmp_node_rpppppEndSeeds0_checked :
    (listSlice ppmp_node_rpppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndSeeds1_checked :
    (listSlice ppmp_node_rpppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndSeeds2_checked :
    (listSlice ppmp_node_rpppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndSeeds3_checked :
    (listSlice ppmp_node_rpppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndSeeds4_checked :
    (listSlice ppmp_node_rpppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndSeeds5_checked :
    (listSlice ppmp_node_rpppppEnd.area.seeds (40,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndSeeds_checked : ppmp_node_rpppppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpppppEndSeeds0_checked, ppmp_node_rpppppEndSeeds1_checked, ppmp_node_rpppppEndSeeds2_checked, ppmp_node_rpppppEndSeeds3_checked, ppmp_node_rpppppEndSeeds4_checked, ppmp_node_rpppppEndSeeds5_checked]

def ppmp_node_rpppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (27433481329) 200000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨24, false, ((mkRat (892231) 1000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨124, false, ((mkRat (309533927021) 500000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨36, false, ((mkRat (86543) 250000))⟩,
    ⟨146, false, ((mkRat (108267) 250000))⟩,
    ⟨149, false, ((mkRat (13503) 50000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨346, false, ((mkRat (170637) 500000))⟩,
    ⟨234, true, ((mkRat (45441) 250000))⟩,
    ⟨238, true, ((mkRat (20319) 200000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨134, true, ((mkRat (385893) 1000000))⟩,
    ⟨48, true, ((mkRat (440343) 1000000))⟩,
    ⟨147, true, ((mkRat (217) 800))⟩,
    ⟨346, true, ((mkRat (31031) 200000))⟩,
    ⟨24, true, ((mkRat (405639) 1000000))⟩,
    ⟨348, true, ((mkRat (175413) 500000))⟩,
    ⟨349, true, ((mkRat (60409) 500000))⟩,
    ⟨78, true, ((mkRat (74557) 250000))⟩,
    ⟨178, true, ((mkRat (112029) 500000))⟩,
    ⟨789, true, ((mkRat (12823) 125000))⟩,
    ⟨389, true, ((mkRat (34421) 250000))⟩,
    ⟨68, true, ((mkRat (389) 1600))⟩,
    ⟨126, true, ((mkRat (32113) 250000))⟩,
    ⟨146, true, ((mkRat (271917) 1000000))⟩,
    ⟨37, true, ((mkRat (334143) 1000000))⟩,
    ⟨346, true, ((mkRat (196189) 1000000))⟩,
    ⟨467, true, ((mkRat (149531) 1000000))⟩,
    ⟨26, true, ((mkRat (172817) 1000000))⟩,
    ⟨46, true, ((mkRat (153843) 500000))⟩,
    ⟨138, true, ((mkRat (362371) 1000000))⟩,
    ⟨268, true, ((mkRat (39723) 250000))⟩,
    ⟨367, true, ((mkRat (119027) 1000000))⟩,
    ⟨368, true, ((mkRat (34371) 200000))⟩,
    ⟨467, true, ((mkRat (23747) 125000))⟩,
    ⟨167, true, ((mkRat (63091) 500000))⟩,
    ⟨89, true, ((mkRat (210999) 1000000))⟩,
    ⟨389, true, ((mkRat (169767) 1000000))⟩,
    ⟨49, true, ((mkRat (29373) 125000))⟩,
    ⟨37, true, ((mkRat (100899) 250000))⟩,
    ⟨38, true, ((mkRat (606549) 1000000))⟩,
    ⟨48, true, ((mkRat (538983) 1000000))⟩,
    ⟨137, true, ((mkRat (338209) 1000000))⟩,
    ⟨348, true, ((mkRat (76717) 200000))⟩,
    ⟨478, true, ((mkRat (36073) 125000))⟩,
    ⟨367, true, ((mkRat (18539) 125000))⟩,
    ⟨167, true, ((mkRat (147971) 1000000))⟩,
    ⟨389, true, ((mkRat (2283) 12500))⟩,
    ⟨789, true, ((mkRat (58927) 500000))⟩,
    ⟨36, true, ((mkRat (127913) 500000))⟩,
    ⟨46, false, ((mkRat (131967) 250000))⟩,
    ⟨49, true, ((mkRat (29643) 125000))⟩,
    ⟨47, true, ((mkRat (674603) 1000000))⟩,
    ⟨37, true, ((mkRat (248569) 500000))⟩,
    ⟨367, false, ((mkRat (91673) 500000))⟩,
    ⟨48, true, ((mkRat (541143) 1000000))⟩,
    ⟨137, true, ((mkRat (389283) 1000000))⟩,
    ⟨348, true, ((mkRat (198229) 500000))⟩,
    ⟨478, true, ((mkRat (151927) 500000))⟩,
    ⟨46, true, ((mkRat (30613) 62500))⟩,
    ⟨47, false, ((mkRat (30151) 40000))⟩,
    ⟨347, false, ((mkRat (5129) 15625))⟩,
    ⟨347, true, ((mkRat (150199) 500000))⟩,
    ⟨348, false, ((mkRat (89931) 200000))⟩,
    ⟨346, false, ((mkRat (119309) 500000))⟩,
    ⟨234, true, ((mkRat (251887) 1000000))⟩,
    ⟨24, true, ((mkRat (35447) 40000))⟩,
    ⟨234, false, ((mkRat (127419) 500000))⟩,
    ⟨34, false, ((mkRat (962647) 1000000))⟩,
    ⟨247, true, ((mkRat (453051) 1000000))⟩,
    ⟨248, false, ((mkRat (625941) 1000000))⟩,
    ⟨248, true, ((mkRat (27299) 40000))⟩]
theorem ppmp_node_rpppppEndRecords_eq : ppmp_node_rpppppEndRecords = ppmp_node_rpppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpppppEndArea0_checked :
    ppmp_node_rpppppEnd.area.checkSlice .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 ppmp_node_rpppppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndArea1_checked :
    ppmp_node_rpppppEnd.area.checkSlice .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 ppmp_node_rpppppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndArea2_checked :
    ppmp_node_rpppppEnd.area.checkSlice .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 ppmp_node_rpppppEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndArea3_checked :
    ppmp_node_rpppppEnd.area.checkSlice .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 ppmp_node_rpppppEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndArea4_checked :
    ppmp_node_rpppppEnd.area.checkSlice .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 ppmp_node_rpppppEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndArea5_checked :
    ppmp_node_rpppppEnd.area.checkSlice .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 ppmp_node_rpppppEndRecords (60,10) = true := by
  decide +kernel

theorem ppmp_node_rpppppEndArea_checked :
    ppmp_node_rpppppEnd.area.check .ppmp ppmp_node_rpppppEndInput ppmp_node_rpppppEndFacts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 10)] ppmp_node_rpppppEndRecords_eq (by decide +kernel) ppmp_node_rpppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpppppEndArea0_checked, ppmp_node_rpppppEndArea1_checked, ppmp_node_rpppppEndArea2_checked, ppmp_node_rpppppEndArea3_checked, ppmp_node_rpppppEndArea4_checked, ppmp_node_rpppppEndArea5_checked]

theorem ppmp_node_rpppppEnd_checked : ppmp_node_rpppppEnd.check .ppmp ppmp_node_rpppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpppppEndSigns_checked ppmp_node_rpppppEndArea_checked
  rw [← ppmp_node_rpppppEndRecords_eq]
  decide +kernel

def ppmp_node_rppppp : Branch :=
  .area ppmp_node_rpppppEnd

theorem ppmp_node_rppppp_checked : ppmp_node_rppppp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpppppEnd.check .ppmp ppmp_node_rpppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rpppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
