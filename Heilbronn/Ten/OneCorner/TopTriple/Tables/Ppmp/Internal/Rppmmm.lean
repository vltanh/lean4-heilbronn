module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rppmmm in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rppmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (150080382441) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [16, 4, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (4201) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [35, 26, 12], ⟨areaIndex (0, 4, 9), false, ((mkRat (141499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [8, 3, 1, 11, 31], ⟨areaIndex (0, 1, 6), true, ((mkRat (127439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [20, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [21, 2, 15, 7, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (85451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [42, 10, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [39, 44, 16, 7, 12, 43, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (1119) 5000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 42, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (33489) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 45, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (2049) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [44, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (29373) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [44, 46, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (173887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [28, 13, 8, 41, 7, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (53833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [29, 16, 12, 45, 2, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (281913) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [36, 50, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (148197) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (104117748943) 125000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (16835285477) 100000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (3308914153) 6250000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1404662045321) 1000000000000)⟩, [7, 51], ⟨areaIndex (0, 3, 9), true, ((mkRat (283471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [49, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (194991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [44, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (44037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [54, 48, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (34419) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [47, 56, 16, 7, 12, 55, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (62259) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 54, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (8493) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 57, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (108759) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [56, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (125921) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [56, 58, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (91641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [28, 13, 8, 52, 7, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (108171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [36, 62, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (593) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [61, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (200513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [56, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (178929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 60, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (71243) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [59, 66, 16, 7, 12, 65, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (129027) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 64, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (4263) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 67, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (222027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [66, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (64163) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [66, 68, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (185951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [28, 13, 8, 63, 7, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (108439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [36, 72, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (74139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [71, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (101041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [66, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (89861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [74, 70, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (35973) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [69, 76, 16, 7, 12, 75, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (261123) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 74, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (136567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 77, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (447123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [76, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (129029) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [76, 78, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (373459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [28, 13, 8, 73, 7, 75], ⟨areaIndex (3, 4, 6), true, ((mkRat (21703) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [36, 82, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (74143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [81, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (202539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [76, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (89977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [84, 80, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (28861) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [79, 86, 16, 7, 12, 85, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (131063) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 84, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (13661) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 87, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (224063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [86, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (258471) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [86, 88, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (74783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [28, 13, 8, 83, 7, 85], ⟨areaIndex (3, 4, 6), true, ((mkRat (108537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [36, 92, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (2317) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [91, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (202673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [86, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (90011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [94, 90, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (144427) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [89, 96, 16, 7, 12, 95, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (52489) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 94, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (136623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 97, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (89689) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [96, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (258593) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [96, 98, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (7481) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [28, 13, 8, 93, 7, 95], ⟨areaIndex (3, 4, 6), true, ((mkRat (1696) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [36, 102, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (148289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [101, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (202713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [96, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (90021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [104, 100, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (144463) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [99, 106, 16, 7, 12, 105, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (16409) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 104, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (136627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 107, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (14017) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [106, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (258629) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [106, 108, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (37409) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [31, 22, 11, 8, 12, 108, 27], ⟨areaIndex (6, 8, 9), true, ((mkRat (6289) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [111, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (8109) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [106, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (11253) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [113, 110, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (144473) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [109, 115, 16, 7, 12, 114, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (131287) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 27, 113, 12, 9, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (34157) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 116, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (224287) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [115, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (258639) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [115, 117, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (374101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [29, 16, 12, 116, 7, 114, 38], ⟨areaIndex (3, 4, 9), false, ((mkRat (360971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [120, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (25341) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [115, 2, 15, 7, 51], ⟨areaIndex (1, 3, 4), true, ((mkRat (3601) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [122, 119, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (36119) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [118, 124, 16, 7, 12, 123, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (262583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 125, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (448583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [124, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (129321) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [124, 117, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (46763) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [28, 13, 8, 103, 7, 123], ⟨areaIndex (3, 4, 6), true, ((mkRat (108547) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [17, 19, 129], ⟨areaIndex (2, 3, 4), true, ((mkRat (294547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [128, 9, 23, 7, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (202729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [131, 127, 25, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (144477) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [126, 132, 16, 7, 12, 123, 38], ⟨areaIndex (0, 1, 9), true, ((mkRat (52517) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 133, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (89717) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [132, 7, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (258643) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 135, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (444643) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [132, 117, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (74821) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [31, 22, 11, 8, 136, 137, 24], ⟨areaIndex (4, 6, 8), true, ((mkRat (324567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [35, 26, 12, 135, 9, 131, 23], ⟨areaIndex (3, 7, 9), true, ((mkRat (129573) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 136 (0, 4, 8) false, [((mkRat (-444643) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 134 (0, 1, 8) false, [((mkRat (-89717) 200000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 130 (2, 3, 4) true, [((mkRat (705453) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 137 (3, 4, 8) false, [((mkRat (-274821) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 24 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 14 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 22 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 138 (4, 6, 8) true, [((mkRat (-324567) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 103 (0, 1, 6) false, [((mkRat (-148289) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 139 (3, 7, 9) true, [((mkRat (-129573) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 132 (3, 4, 9) false, [((mkRat (-1144477) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 25 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 11 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 19 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 53 (0, 3, 9) true, [((mkRat (-283471) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (1667) 2500)), ⟨.record 23, (mkRat (93) 1000)⟩, ⟨.record 24, (mkRat (279) 1000)⟩, ⟨.record 136, (mkRat (444643) 1000000)⟩, ⟨.record 9, (mkRat (279) 1000)⟩, ⟨.record 37, (mkRat (11500019431) 25000000000)⟩, ⟨.record 7, (mkRat (189421607373) 200000000000)⟩, ⟨.record 34, (mkRat (60785937631) 62500000000)⟩⟩, true, ⟨.record 31, (mkRat (66521404349) 125000000000)⟩⟩, [((mkRat (-214691096901) 125000000000), []), ((mkRat (214691096901) 125000000000), [2, 3]), ((mkRat (-224970001) 100000000), [3, 9]), ((mkRat (224970001) 100000000), [8])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (1667) 2500)), ⟨.record 23, (mkRat (93) 1000)⟩, ⟨.record 24, (mkRat (279) 1000)⟩, ⟨.record 136, (mkRat (444643) 1000000)⟩, ⟨.record 9, (mkRat (279) 1000)⟩, ⟨.record 37, (mkRat (11500019431) 25000000000)⟩, ⟨.record 7, (mkRat (189421607373) 200000000000)⟩, ⟨.record 34, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 30, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-224970001) 100000000), []), ((mkRat (224970001) 100000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-224970001) 100000000), [3, 9]), ((mkRat (224970001) 100000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (2641) 5000), (mkRat (3599) 10000), (mkRat (3049) 10000)), ⟨.record 9, (mkRat (279) 1000)⟩, ⟨.record 139, (mkRat (129573) 1000000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 7, (mkRat (189421607373) 200000000000)⟩, ⟨.record 33, (mkRat (104117748943) 125000000000)⟩, ⟨.record 135, (mkRat (258643) 1000000)⟩, ⟨.record 121, (mkRat (360971) 1000000)⟩⟩, true, ⟨.record 30, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-1537415045321) 1000000000000), []), ((mkRat (1537415045321) 1000000000000), [2, 3]), ((mkRat (-1537415045321) 1000000000000), [2, 12]), ((mkRat (-15468474559) 15625000000), [3, 13]), ((mkRat (15468474559) 15625000000), [12]), ((mkRat (1537415045321) 1000000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (2641) 5000), (mkRat (3599) 10000), (mkRat (3049) 10000)), ⟨.record 9, (mkRat (279) 1000)⟩, ⟨.record 139, (mkRat (129573) 1000000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 7, (mkRat (189421607373) 200000000000)⟩, ⟨.record 33, (mkRat (104117748943) 125000000000)⟩, ⟨.record 135, (mkRat (258643) 1000000)⟩, ⟨.record 121, (mkRat (360971) 1000000)⟩⟩, false, ⟨.record 51, (mkRat (281913) 500000)⟩⟩, [((mkRat (-973589045321) 1000000000000), []), ((mkRat (973589045321) 1000000000000), [2, 3]), ((mkRat (-1537415045321) 1000000000000), [2, 12]), ((mkRat (1537415045321) 1000000000000), [13])]⟩,
    ⟨.endpoint 117 (3, 8, 9) true, [((mkRat (-34157) 250000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 112 (6, 8, 9) true, [((mkRat (-6289) 62500), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (44999) 125000))⟩,
    ⟨2, 10, true, ((mkRat (254977) 500000))⟩,
    ⟨3, 0, true, ((mkRat (548857) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (96301) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (890949) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨8, 10, true, ((mkRat (513937) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (699353) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (38313) 62500))⟩,
    ⟨9, 10, true, ((mkRat (532233) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (183009) 250000))⟩,
    ⟨10, 0, false, ((mkRat (14771) 15625))⟩,
    ⟨11, 7, true, ((mkRat (104383) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (207699) 250000))⟩,
    ⟨13, 7, false, ((mkRat (137451) 250000))⟩,
    ⟨14, 6, true, ((mkRat (78431) 500000))⟩,
    ⟨15, 12, false, ((mkRat (186331) 250000))⟩,
    ⟨16, 13, false, ((mkRat (871003) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (24233) 62500))⟩,
    ⟨17, 13, true, ((mkRat (258273) 500000))⟩,
    ⟨18, 13, true, ((mkRat (26321) 50000))⟩,
    ⟨19, 6, true, ((mkRat (284023) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (267869) 500000))⟩,
    ⟨20, 6, true, ((mkRat (65911) 200000))⟩,
    ⟨21, 7, true, ((mkRat (2547) 20000))⟩,
    ⟨22, 13, true, ((mkRat (151839) 250000))⟩,
    ⟨23, 2, false, ((mkRat (116659) 500000))⟩,
    ⟨23, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨24, 9, true, ((mkRat (21121) 50000))⟩,
    ⟨25, 8, true, ((mkRat (786973) 1000000))⟩,
    ⟨26, 8, true, ((mkRat (816701) 1000000))⟩,
    ⟨27, 13, true, ((mkRat (626569) 1000000))⟩,
    ⟨28, 13, true, ((mkRat (26349) 40000))⟩,
    ⟨0, 1, true, ((mkRat (398597) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104383) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (274449) 500000))⟩,
    ⟨4, 3, true, ((mkRat (12297) 125000))⟩,
    ⟨5, 1, false, ((mkRat (8677) 10000))⟩,
    ⟨7, 10, false, ((mkRat (163431) 200000))⟩,
    ⟨9, 9, false, ((mkRat (305921) 500000))⟩,
    ⟨9, 10, true, ((mkRat (23257) 40000))⟩,
    ⟨9, 11, true, ((mkRat (405229) 500000))⟩,
    ⟨10, 0, false, ((mkRat (915237) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (408367) 500000))⟩,
    ⟨15, 12, false, ((mkRat (93083) 125000))⟩,
    ⟨16, 13, false, ((mkRat (435307) 500000))⟩,
    ⟨17, 12, true, ((mkRat (77989) 200000))⟩,
    ⟨18, 12, true, ((mkRat (420307) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (734277) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (248997) 500000))⟩,
    ⟨20, 6, true, ((mkRat (42761) 125000))⟩,
    ⟨21, 7, true, ((mkRat (32177) 250000))⟩,
    ⟨30, 12, false, ((mkRat (355739) 500000))⟩,
    ⟨23, 2, false, ((mkRat (115777) 500000))⟩,
    ⟨23, 3, false, ((mkRat (283) 1250))⟩,
    ⟨24, 9, true, ((mkRat (43719) 100000))⟩,
    ⟨26, 8, true, ((mkRat (409133) 500000))⟩,
    ⟨28, 13, true, ((mkRat (662171) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (200817) 500000))⟩,
    ⟨0, 2, true, ((mkRat (107179) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (548959) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (101613) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (173221) 200000))⟩,
    ⟨7, 8, true, ((mkRat (415937) 500000))⟩,
    ⟨7, 10, false, ((mkRat (815719) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (304651) 500000))⟩,
    ⟨9, 10, true, ((mkRat (597339) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (166339) 200000))⟩,
    ⟨10, 0, false, ((mkRat (906849) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (814787) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (108721) 125000))⟩,
    ⟨18, 12, true, ((mkRat (217917) 500000))⟩,
    ⟨19, 7, false, ((mkRat (484991) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (174563) 500000))⟩,
    ⟨21, 7, true, ((mkRat (65209) 500000))⟩,
    ⟨30, 12, false, ((mkRat (139973) 200000))⟩,
    ⟨23, 2, false, ((mkRat (45757) 200000))⟩,
    ⟨23, 3, false, ((mkRat (223977) 1000000))⟩,
    ⟨24, 9, true, ((mkRat (27573) 62500))⟩,
    ⟨28, 13, true, ((mkRat (664773) 1000000))⟩],
    [((mkRat (548959) 1000000), (mkRat (906849) 1000000)), ((mkRat (200817) 500000), (mkRat (173221) 200000)), ((mkRat (107179) 1000000), (mkRat (45757) 200000)), ((mkRat (101613) 1000000), (mkRat (223977) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (174563) 500000), (mkRat (814787) 1000000)), ((mkRat (65209) 500000), (mkRat (484991) 1000000)), ((mkRat (415937) 500000), 1), ((mkRat (27573) 62500), (mkRat (304651) 500000)), ((mkRat (597339) 1000000), (mkRat (815719) 1000000)), ((mkRat (166339) 200000), 1), ((mkRat (217917) 500000), (mkRat (139973) 200000)), ((mkRat (664773) 1000000), (mkRat (108721) 125000))]⟩⟩

def ppmp_node_rppmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (11198608759) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-20186175439) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-240499170793) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-30128246583) 125000000000)),
    .box (0, 7, 9) true ((mkRat (-31644557593) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-92786196543) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-1670229543) 31250000000)),
    .box (1, 6, 7) true ((mkRat (6922677897) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-2139391717) 15625000000)),
    .box (1, 6, 9) true ((mkRat (83626989) 6250000000)),
    .box (2, 4, 9) false ((mkRat (212602691) 62500000000)),
    .box (2, 7, 9) true ((mkRat (-5445842489) 125000000000)),
    .box (3, 6, 8) false ((mkRat (1121273489) 62500000000)),
    .box (4, 6, 7) true ((mkRat (22453465419) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (88947202157) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (2706984457) 200000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (548959) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (228332359583) 500000000000))),
    (.floor (0, 1, 9) false, ((mkRat (119627498403) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189751484411) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (129014145717) 200000000000))),
    (.floor (0, 4, 7) false, ((mkRat (347702182973) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (30128246583) 125000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (906849) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (739733959431) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (260071288277) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (935977803319) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (411527873857) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (59698224751) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (146241595193) 200000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (46029571753) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (318784416513) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (12470790131) 31250000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [16, 3, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (212627) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [24, 10, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (17081) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 24, 12], ⟨areaIndex (0, 4, 9), false, ((mkRat (68151) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [19, 1, 14, 5, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (177699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [23, 1, 14, 9, 38], ⟨areaIndex (1, 4, 7), true, ((mkRat (134483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [23, 37, 24, 9, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (32697) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [21, 2, 15, 7, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (1021) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [21, 9, 22, 7, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (48377) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [21, 37, 22, 8, 34], ⟨areaIndex (0, 7, 8), true, ((mkRat (344571) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [40, 12, 23, 36, 14, 44, 32], ⟨areaIndex (1, 7, 9), true, ((mkRat (14377) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [5, 45, 43, 3, 7, 14, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (189879) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [36, 23, 16, 9, 12, 40, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (292503) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [7, 24, 21, 41, 8, 23, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (3743) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 25, 43, 12, 7, 24, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (138381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 47, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (478503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [48, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (275421) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 46, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (21063) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [48, 49, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (381101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 3, true⟩, [27, 16, 12, 47, 26, 29], ⟨areaIndex (0, 3, 9), false, ((mkRat (203661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [27, 16, 12, 47, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (26783) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 39, 42, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (226803) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (611) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 8) false), ((mkRat (186681) 500000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189751484411) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (59698224751) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (451100775601) 1000000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (2082249) 1000000)⟩, [5, 28], ⟨areaIndex (0, 4, 7), true, ((mkRat (711759) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [49, 56, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (57273) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 58, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (95561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [53, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (207869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [48, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (38143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [23, 1, 14, 57, 55], ⟨areaIndex (1, 4, 7), true, ((mkRat (3493) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [60, 51, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (152313) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [50, 23, 16, 57, 12, 62, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (61989) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 25, 60, 12, 7, 24, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (139779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 64, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (99189) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (143213) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [65, 56, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (229791) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [63, 65, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (96273) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 61, 59, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (253467) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [65, 70, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (243123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 71, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (199487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [69, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (209059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [63, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (38233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [73, 67, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (31013) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [71, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (14223) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [66, 23, 16, 57, 12, 62, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (314009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 77, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (500009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [75, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (144589) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [76, 70, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (488697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [27, 16, 12, 77, 8, 80], ⟨areaIndex (3, 8, 9), true, ((mkRat (71269) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 74, 72, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (131221) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [81, 82, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (24899) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [75, 81, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (390603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 83, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (40597) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [84, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (105351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [75, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (95821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [86, 79, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (31233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [83, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (28741) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [78, 23, 16, 57, 12, 62, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (78739) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 90, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (125239) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [88, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (145139) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [89, 82, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (499147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [27, 16, 12, 90, 8, 93], ⟨areaIndex (3, 8, 9), true, ((mkRat (35963) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 87, 85, 93], ⟨areaIndex (1, 3, 9), true, ((mkRat (265947) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [94, 95, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (502799) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [88, 94, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (393017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 96, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (204421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [97, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (211421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [88, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (191833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [99, 92, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (78313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [96, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (144311) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [91, 23, 16, 57, 12, 62, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (315177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 103, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (501177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [101, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (290739) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [102, 95, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (251629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [27, 16, 12, 103, 8, 106], ⟨areaIndex (3, 8, 9), true, ((mkRat (9023) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 100, 98, 106], ⟨areaIndex (1, 3, 9), true, ((mkRat (133671) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [107, 108, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (50471) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [101, 107, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (196997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 109, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (204991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [110, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (211713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [101, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (95957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [112, 105, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (156817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [109, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (144551) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [104, 23, 16, 57, 12, 62, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (315229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 116, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (501229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [114, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (29093) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [115, 108, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (504893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [27, 16, 12, 116, 8, 119], ⟨areaIndex (3, 8, 9), true, ((mkRat (72287) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 113, 111, 119], ⟨areaIndex (1, 3, 9), true, ((mkRat (267899) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [120, 121, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (505473) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [114, 120, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (394391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 122, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (102609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [123, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (211831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [114, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (191947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [125, 118, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (31379) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [122, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (144647) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [117, 23, 16, 57, 12, 62, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (315241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 129, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (501241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [127, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [128, 121, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (252773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [27, 16, 12, 129, 8, 132], ⟨areaIndex (3, 8, 9), true, ((mkRat (9041) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 126, 124, 132], ⟨areaIndex (1, 3, 9), true, ((mkRat (134061) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [133, 134, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (252889) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [127, 133, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (394551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 135, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (205309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [136, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (211879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [127, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (4799) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [138, 131, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (156927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [135, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (28937) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [130, 23, 16, 57, 12, 62, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (78811) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [16, 142, 12], ⟨areaIndex (0, 1, 8), true, ((mkRat (125311) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [140, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (1819) 6250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [141, 134, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (505807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [27, 16, 12, 142, 8, 145], ⟨areaIndex (3, 8, 9), true, ((mkRat (144689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 139, 137, 145], ⟨areaIndex (1, 3, 9), true, ((mkRat (268211) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [146, 147, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (5059) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [140, 146, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (49327) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 148, 7, 29], ⟨areaIndex (1, 3, 7), true, ((mkRat (41069) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [149, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (105949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [140, 1, 14, 5, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (95983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [151, 144, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (7847) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [148, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (144701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [153, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (291053) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [154, 147, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (63239) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [27, 16, 12, 142, 5, 152, 34], ⟨areaIndex (3, 4, 9), false, ((mkRat (66769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [27, 16, 12, 142, 8, 156], ⟨areaIndex (3, 8, 9), true, ((mkRat (72351) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [35, 25, 24, 23, 152, 150, 156], ⟨areaIndex (1, 3, 9), true, ((mkRat (268247) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [158, 159, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (505949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [153, 158, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (197321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [161, 7, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (105953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [162, 155, 23, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (31389) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [160, 12, 16, 8, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (144707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [163, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (145529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [28, 20, 11, 6, 12, 164, 25], ⟨areaIndex (6, 8, 9), true, ((mkRat (20449) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [32, 24, 12, 165, 7, 162, 21], ⟨areaIndex (3, 7, 9), true, ((mkRat (6589) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 143 (0, 1, 8) false, [((mkRat (-125311) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 22 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 24 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 23 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 11 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 18 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 6 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 166 (6, 8, 9) true, [((mkRat (-20449) 200000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (2641) 5000), (mkRat (363) 1000), (mkRat (3049) 10000)), ⟨.record 7, (mkRat (279) 1000)⟩, ⟨.record 167, (mkRat (6589) 50000)⟩, ⟨.record 23, (mkRat (93) 1000)⟩, ⟨.record 5, (mkRat (189751484411) 200000000000)⟩, ⟨.record 54, (mkRat (203661) 250000)⟩, ⟨.record 165, (mkRat (145529) 500000)⟩, ⟨.record 157, (mkRat (66769) 200000)⟩⟩, false, ⟨.record 55, (mkRat (26783) 50000)⟩⟩, [((mkRat (-205821726411) 200000000000), []), ((mkRat (205821726411) 200000000000), [2, 3]), ((mkRat (-312953726411) 200000000000), [2, 12]), ((mkRat (312953726411) 200000000000), [13])]⟩],
    [⟨0, 1, true, ((mkRat (81299) 200000))⟩,
    ⟨0, 2, true, ((mkRat (107377) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (614481) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (12819) 125000))⟩,
    ⟨3, 1, false, ((mkRat (428341) 500000))⟩,
    ⟨4, 8, true, ((mkRat (849367) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (407357) 500000))⟩,
    ⟨5, 9, false, ((mkRat (152059) 250000))⟩,
    ⟨5, 10, true, ((mkRat (601807) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (210171) 250000))⟩,
    ⟨6, 0, false, ((mkRat (451487) 500000))⟩,
    ⟨7, 6, false, ((mkRat (814319) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (217353) 250000))⟩,
    ⟨9, 12, true, ((mkRat (221743) 500000))⟩,
    ⟨9, 13, true, ((mkRat (677567) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (94729) 200000))⟩,
    ⟨11, 6, true, ((mkRat (355533) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (16397) 125000))⟩,
    ⟨13, 12, false, ((mkRat (696973) 1000000))⟩,
    ⟨14, 2, false, ((mkRat (113989) 500000))⟩,
    ⟨14, 3, false, ((mkRat (44761) 200000))⟩,
    ⟨15, 9, true, ((mkRat (111833) 250000))⟩,
    ⟨16, 13, true, ((mkRat (689489) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (203967) 500000))⟩,
    ⟨0, 2, true, ((mkRat (54279) 500000))⟩,
    ⟨1, 0, true, ((mkRat (615239) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (6437) 62500))⟩,
    ⟨3, 1, false, ((mkRat (846607) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (855259) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (813881) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (303767) 500000))⟩,
    ⟨5, 10, true, ((mkRat (121563) 200000))⟩,
    ⟨5, 11, true, ((mkRat (84861) 100000))⟩,
    ⟨6, 0, false, ((mkRat (899813) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (813619) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (434589) 500000))⟩,
    ⟨9, 12, true, ((mkRat (89867) 200000))⟩,
    ⟨10, 7, false, ((mkRat (14663) 31250))⟩,
    ⟨11, 6, true, ((mkRat (7157) 20000))⟩,
    ⟨12, 7, true, ((mkRat (131847) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (696069) 1000000))⟩,
    ⟨14, 2, false, ((mkRat (227599) 1000000))⟩,
    ⟨14, 3, false, ((mkRat (222777) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (449939) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (172637) 250000))⟩,
    ⟨0, 1, true, ((mkRat (408613) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (2197) 20000))⟩,
    ⟨1, 0, true, ((mkRat (153967) 250000))⟩,
    ⟨2, 3, true, ((mkRat (51677) 500000))⟩,
    ⟨3, 1, false, ((mkRat (845083) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (861681) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (162627) 200000))⟩,
    ⟨5, 9, false, ((mkRat (303461) 500000))⟩,
    ⟨5, 10, true, ((mkRat (61057) 100000))⟩,
    ⟨5, 11, true, ((mkRat (853067) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (179583) 200000))⟩,
    ⟨7, 6, false, ((mkRat (162581) 200000))⟩,
    ⟨8, 13, false, ((mkRat (434487) 500000))⟩,
    ⟨9, 12, true, ((mkRat (453061) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (138541) 200000))⟩,
    ⟨10, 7, false, ((mkRat (464639) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (359777) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (132521) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (173809) 250000))⟩,
    ⟨14, 2, false, ((mkRat (28411) 125000))⟩,
    ⟨14, 3, false, ((mkRat (221649) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (450823) 1000000))⟩],
    [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (28411) 125000)), ((mkRat (51677) 500000), (mkRat (221649) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (359777) 1000000), (mkRat (162581) 200000)), ((mkRat (132521) 1000000), (mkRat (464639) 1000000)), ((mkRat (861681) 1000000), 1), ((mkRat (450823) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (173809) 250000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))]⟩⟩

def ppmp_node_rppmmmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rppmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rppmmmStage0SignData1 : List SignStep := (ppmp_node_rppmmmStage0.signs.drop 0).take 8
def ppmp_node_rppmmmStage0Facts1 : List SFact := ppmp_node_rppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmStage0Facts0
theorem ppmp_node_rppmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts0 ppmp_node_rppmmmStage0SignData1 = some ppmp_node_rppmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rppmmmStage0SignData2 : List SignStep := (ppmp_node_rppmmmStage0.signs.drop 8).take 8
def ppmp_node_rppmmmStage0Facts2 : List SFact := ppmp_node_rppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmStage0Facts1
theorem ppmp_node_rppmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts1 ppmp_node_rppmmmStage0SignData2 = some ppmp_node_rppmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rppmmmStage0SignData3 : List SignStep := (ppmp_node_rppmmmStage0.signs.drop 16).take 6
def ppmp_node_rppmmmStage0Facts3 : List SFact := ppmp_node_rppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmStage0Facts2
theorem ppmp_node_rppmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts2 ppmp_node_rppmmmStage0SignData3 = some ppmp_node_rppmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts0 ppmp_node_rppmmmStage0.signs = some ppmp_node_rppmmmStage0Facts3 := by
  let chunks := ppmp_node_rppmmmStage0SignData1 ++ (ppmp_node_rppmmmStage0SignData2 ++ (ppmp_node_rppmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts0 steps = some ppmp_node_rppmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rppmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rppmmmStage0Signs2_checked (ppmp_node_rppmmmStage0Signs3_checked)))

theorem ppmp_node_rppmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rppmmmStage0.area.seeds (32,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Seeds_checked : ppmp_node_rppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmStage0Seeds0_checked, ppmp_node_rppmmmStage0Seeds1_checked, ppmp_node_rppmmmStage0Seeds2_checked, ppmp_node_rppmmmStage0Seeds3_checked, ppmp_node_rppmmmStage0Seeds4_checked]

def ppmp_node_rppmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨19, true, ((mkRat (150080382441) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨18, true, ((mkRat (4201) 12500))⟩,
    ⟨49, false, ((mkRat (141499) 250000))⟩,
    ⟨16, true, ((mkRat (127439) 1000000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨134, true, ((mkRat (85451) 500000))⟩,
    ⟨349, true, ((mkRat (60409) 500000))⟩,
    ⟨19, true, ((mkRat (1119) 5000))⟩,
    ⟨389, true, ((mkRat (33489) 250000))⟩,
    ⟨18, true, ((mkRat (2049) 5000))⟩,
    ⟨49, true, ((mkRat (29373) 125000))⟩,
    ⟨348, true, ((mkRat (173887) 500000))⟩,
    ⟨346, true, ((mkRat (53833) 500000))⟩,
    ⟨49, false, ((mkRat (281913) 500000))⟩,
    ⟨16, true, ((mkRat (148197) 1000000))⟩,
    ⟨39, true, ((mkRat (283471) 500000))⟩,
    ⟨347, true, ((mkRat (194991) 1000000))⟩,
    ⟨134, true, ((mkRat (44037) 250000))⟩,
    ⟨349, true, ((mkRat (34419) 250000))⟩,
    ⟨19, true, ((mkRat (62259) 250000))⟩,
    ⟨389, true, ((mkRat (8493) 62500))⟩,
    ⟨18, true, ((mkRat (108759) 250000))⟩,
    ⟨49, true, ((mkRat (125921) 500000))⟩,
    ⟨348, true, ((mkRat (91641) 250000))⟩,
    ⟨346, true, ((mkRat (108171) 1000000))⟩,
    ⟨16, true, ((mkRat (593) 4000))⟩,
    ⟨347, true, ((mkRat (200513) 1000000))⟩,
    ⟨134, true, ((mkRat (178929) 1000000))⟩,
    ⟨349, true, ((mkRat (71243) 500000))⟩,
    ⟨19, true, ((mkRat (129027) 500000))⟩,
    ⟨389, true, ((mkRat (4263) 31250))⟩,
    ⟨18, true, ((mkRat (222027) 500000))⟩,
    ⟨49, true, ((mkRat (64163) 250000))⟩,
    ⟨348, true, ((mkRat (185951) 500000))⟩,
    ⟨346, true, ((mkRat (108439) 1000000))⟩,
    ⟨16, true, ((mkRat (74139) 500000))⟩,
    ⟨347, true, ((mkRat (101041) 500000))⟩,
    ⟨134, true, ((mkRat (89861) 500000))⟩,
    ⟨349, true, ((mkRat (35973) 250000))⟩,
    ⟨19, true, ((mkRat (261123) 1000000))⟩,
    ⟨389, true, ((mkRat (136567) 1000000))⟩,
    ⟨18, true, ((mkRat (447123) 1000000))⟩,
    ⟨49, true, ((mkRat (129029) 500000))⟩,
    ⟨348, true, ((mkRat (373459) 1000000))⟩,
    ⟨346, true, ((mkRat (21703) 200000))⟩,
    ⟨16, true, ((mkRat (74143) 500000))⟩,
    ⟨347, true, ((mkRat (202539) 1000000))⟩,
    ⟨134, true, ((mkRat (89977) 500000))⟩,
    ⟨349, true, ((mkRat (28861) 200000))⟩,
    ⟨19, true, ((mkRat (131063) 500000))⟩,
    ⟨389, true, ((mkRat (13661) 100000))⟩,
    ⟨18, true, ((mkRat (224063) 500000))⟩,
    ⟨49, true, ((mkRat (258471) 1000000))⟩,
    ⟨348, true, ((mkRat (74783) 200000))⟩,
    ⟨346, true, ((mkRat (108537) 1000000))⟩,
    ⟨16, true, ((mkRat (2317) 15625))⟩,
    ⟨347, true, ((mkRat (202673) 1000000))⟩,
    ⟨134, true, ((mkRat (90011) 500000))⟩,
    ⟨349, true, ((mkRat (144427) 1000000))⟩,
    ⟨19, true, ((mkRat (52489) 200000))⟩,
    ⟨389, true, ((mkRat (136623) 1000000))⟩,
    ⟨18, true, ((mkRat (89689) 200000))⟩,
    ⟨49, true, ((mkRat (258593) 1000000))⟩,
    ⟨348, true, ((mkRat (7481) 20000))⟩,
    ⟨346, true, ((mkRat (1696) 15625))⟩,
    ⟨16, true, ((mkRat (148289) 1000000))⟩,
    ⟨347, true, ((mkRat (202713) 1000000))⟩,
    ⟨134, true, ((mkRat (90021) 500000))⟩,
    ⟨349, true, ((mkRat (144463) 1000000))⟩,
    ⟨19, true, ((mkRat (16409) 62500))⟩,
    ⟨389, true, ((mkRat (136627) 1000000))⟩,
    ⟨18, true, ((mkRat (14017) 31250))⟩,
    ⟨49, true, ((mkRat (258629) 1000000))⟩,
    ⟨348, true, ((mkRat (37409) 100000))⟩,
    ⟨689, true, ((mkRat (6289) 62500))⟩,
    ⟨347, true, ((mkRat (8109) 40000))⟩,
    ⟨134, true, ((mkRat (11253) 62500))⟩,
    ⟨349, true, ((mkRat (144473) 1000000))⟩,
    ⟨19, true, ((mkRat (131287) 500000))⟩,
    ⟨389, true, ((mkRat (34157) 250000))⟩,
    ⟨18, true, ((mkRat (224287) 500000))⟩,
    ⟨49, true, ((mkRat (258639) 1000000))⟩,
    ⟨348, true, ((mkRat (374101) 1000000))⟩,
    ⟨349, false, ((mkRat (360971) 1000000))⟩,
    ⟨347, true, ((mkRat (25341) 125000))⟩,
    ⟨134, true, ((mkRat (3601) 20000))⟩,
    ⟨349, true, ((mkRat (36119) 250000))⟩,
    ⟨19, true, ((mkRat (262583) 1000000))⟩,
    ⟨18, true, ((mkRat (448583) 1000000))⟩,
    ⟨49, true, ((mkRat (129321) 500000))⟩,
    ⟨348, true, ((mkRat (46763) 125000))⟩,
    ⟨346, true, ((mkRat (108547) 1000000))⟩,
    ⟨234, true, ((mkRat (294547) 1000000))⟩,
    ⟨347, true, ((mkRat (202729) 1000000))⟩,
    ⟨349, true, ((mkRat (144477) 1000000))⟩,
    ⟨19, true, ((mkRat (52517) 200000))⟩,
    ⟨18, true, ((mkRat (89717) 200000))⟩,
    ⟨49, true, ((mkRat (258643) 1000000))⟩,
    ⟨48, true, ((mkRat (444643) 1000000))⟩,
    ⟨348, true, ((mkRat (74821) 200000))⟩,
    ⟨468, true, ((mkRat (324567) 1000000))⟩,
    ⟨379, true, ((mkRat (129573) 1000000))⟩]
theorem ppmp_node_rppmmmStage0Records_eq : ppmp_node_rppmmmStage0Records = ppmp_node_rppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmmmStage0Area0_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area1_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area2_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area3_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area4_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area5_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area6_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area7_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area8_checked :
    ppmp_node_rppmmmStage0.area.checkSlice .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records (96,5) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Area_checked :
    ppmp_node_rppmmmStage0.area.check .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 5)] ppmp_node_rppmmmStage0Records_eq (by decide +kernel) ppmp_node_rppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmStage0Area0_checked, ppmp_node_rppmmmStage0Area1_checked, ppmp_node_rppmmmStage0Area2_checked, ppmp_node_rppmmmStage0Area3_checked, ppmp_node_rppmmmStage0Area4_checked, ppmp_node_rppmmmStage0Area5_checked, ppmp_node_rppmmmStage0Area6_checked, ppmp_node_rppmmmStage0Area7_checked, ppmp_node_rppmmmStage0Area8_checked]

theorem ppmp_node_rppmmmStage0Factors0_checked :
    (listSlice ppmp_node_rppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Factors1_checked :
    (listSlice ppmp_node_rppmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Factors2_checked :
    (listSlice ppmp_node_rppmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Factors3_checked :
    (listSlice ppmp_node_rppmmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Factors_checked : ppmp_node_rppmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmStage0Factors0_checked, ppmp_node_rppmmmStage0Factors1_checked, ppmp_node_rppmmmStage0Factors2_checked, ppmp_node_rppmmmStage0Factors3_checked]

def ppmp_node_rppmmmStage0CutData1 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rppmmmStage0CutBox1 : Box := [((mkRat (548857) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (613113) 1000000)), ((mkRat (254977) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0CutData1 = some ppmp_node_rppmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData2 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rppmmmStage0CutBox2 : Box := [((mkRat (548857) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (890949) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (613113) 1000000)), ((mkRat (513937) 1000000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox1 ppmp_node_rppmmmStage0CutData2 = some ppmp_node_rppmmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData3 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rppmmmStage0CutBox3 : Box := [((mkRat (548857) 1000000), (mkRat (14771) 15625)), ((mkRat (99601) 250000), (mkRat (890949) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (183009) 250000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmmStage0Cut3_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox2 ppmp_node_rppmmmStage0CutData3 = some ppmp_node_rppmmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData4 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rppmmmStage0CutBox4 : Box := [((mkRat (548857) 1000000), (mkRat (14771) 15625)), ((mkRat (99601) 250000), (mkRat (890949) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (78431) 500000), (mkRat (207699) 250000)), ((mkRat (104383) 1000000), (mkRat (137451) 250000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (183009) 250000), 1), ((mkRat (365717) 1000000), (mkRat (186331) 250000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmmmStage0Cut4_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox3 ppmp_node_rppmmmStage0CutData4 = some ppmp_node_rppmmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData5 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rppmmmStage0CutBox5 : Box := [((mkRat (548857) 1000000), (mkRat (14771) 15625)), ((mkRat (99601) 250000), (mkRat (890949) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (284023) 1000000), (mkRat (207699) 250000)), ((mkRat (104383) 1000000), (mkRat (137451) 250000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (183009) 250000), 1), ((mkRat (24233) 62500), (mkRat (186331) 250000)), ((mkRat (26321) 50000), (mkRat (871003) 1000000))]
theorem ppmp_node_rppmmmStage0Cut5_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox4 ppmp_node_rppmmmStage0CutData5 = some ppmp_node_rppmmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData6 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rppmmmStage0CutBox6 : Box := [((mkRat (548857) 1000000), (mkRat (14771) 15625)), ((mkRat (99601) 250000), (mkRat (890949) 1000000)), ((mkRat (104233) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (65911) 200000), (mkRat (207699) 250000)), ((mkRat (2547) 20000), (mkRat (267869) 500000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (183009) 250000), 1), ((mkRat (24233) 62500), (mkRat (186331) 250000)), ((mkRat (151839) 250000), (mkRat (871003) 1000000))]
theorem ppmp_node_rppmmmStage0Cut6_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox5 ppmp_node_rppmmmStage0CutData6 = some ppmp_node_rppmmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData7 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rppmmmStage0CutBox7 : Box := [((mkRat (548857) 1000000), (mkRat (14771) 15625)), ((mkRat (99601) 250000), (mkRat (890949) 1000000)), ((mkRat (104233) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (65911) 200000), (mkRat (207699) 250000)), ((mkRat (2547) 20000), (mkRat (267869) 500000)), ((mkRat (816701) 1000000), 1), ((mkRat (21121) 50000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (183009) 250000), 1), ((mkRat (24233) 62500), (mkRat (186331) 250000)), ((mkRat (626569) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rppmmmStage0Cut7_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox6 ppmp_node_rppmmmStage0CutData7 = some ppmp_node_rppmmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData8 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rppmmmStage0CutBox8 : Box := [((mkRat (274449) 500000), (mkRat (14771) 15625)), ((mkRat (398597) 1000000), (mkRat (890949) 1000000)), ((mkRat (104383) 1000000), (mkRat (116659) 500000)), ((mkRat (12297) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (65911) 200000), (mkRat (207699) 250000)), ((mkRat (2547) 20000), (mkRat (267869) 500000)), ((mkRat (816701) 1000000), 1), ((mkRat (21121) 50000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (183009) 250000), 1), ((mkRat (24233) 62500), (mkRat (186331) 250000)), ((mkRat (26349) 40000), (mkRat (871003) 1000000))]
theorem ppmp_node_rppmmmStage0Cut8_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox7 ppmp_node_rppmmmStage0CutData8 = some ppmp_node_rppmmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData9 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rppmmmStage0CutBox9 : Box := [((mkRat (274449) 500000), (mkRat (14771) 15625)), ((mkRat (398597) 1000000), (mkRat (8677) 10000)), ((mkRat (104383) 1000000), (mkRat (116659) 500000)), ((mkRat (12297) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (65911) 200000), (mkRat (207699) 250000)), ((mkRat (2547) 20000), (mkRat (267869) 500000)), ((mkRat (816701) 1000000), 1), ((mkRat (21121) 50000), (mkRat (305921) 500000)), ((mkRat (23257) 40000), (mkRat (163431) 200000)), ((mkRat (405229) 500000), 1), ((mkRat (24233) 62500), (mkRat (186331) 250000)), ((mkRat (26349) 40000), (mkRat (871003) 1000000))]
theorem ppmp_node_rppmmmStage0Cut9_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox8 ppmp_node_rppmmmStage0CutData9 = some ppmp_node_rppmmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData10 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rppmmmStage0CutBox10 : Box := [((mkRat (274449) 500000), (mkRat (915237) 1000000)), ((mkRat (398597) 1000000), (mkRat (8677) 10000)), ((mkRat (104383) 1000000), (mkRat (116659) 500000)), ((mkRat (12297) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (65911) 200000), (mkRat (408367) 500000)), ((mkRat (2547) 20000), (mkRat (267869) 500000)), ((mkRat (816701) 1000000), 1), ((mkRat (21121) 50000), (mkRat (305921) 500000)), ((mkRat (23257) 40000), (mkRat (163431) 200000)), ((mkRat (405229) 500000), 1), ((mkRat (77989) 200000), (mkRat (93083) 125000)), ((mkRat (26349) 40000), (mkRat (435307) 500000))]
theorem ppmp_node_rppmmmStage0Cut10_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox9 ppmp_node_rppmmmStage0CutData10 = some ppmp_node_rppmmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData11 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rppmmmStage0CutBox11 : Box := [((mkRat (274449) 500000), (mkRat (915237) 1000000)), ((mkRat (398597) 1000000), (mkRat (8677) 10000)), ((mkRat (104383) 1000000), (mkRat (116659) 500000)), ((mkRat (12297) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (42761) 125000), (mkRat (408367) 500000)), ((mkRat (32177) 250000), (mkRat (248997) 500000)), ((mkRat (816701) 1000000), 1), ((mkRat (21121) 50000), (mkRat (305921) 500000)), ((mkRat (23257) 40000), (mkRat (163431) 200000)), ((mkRat (405229) 500000), 1), ((mkRat (420307) 1000000), (mkRat (734277) 1000000)), ((mkRat (26349) 40000), (mkRat (435307) 500000))]
theorem ppmp_node_rppmmmStage0Cut11_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox10 ppmp_node_rppmmmStage0CutData11 = some ppmp_node_rppmmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData12 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rppmmmStage0CutBox12 : Box := [((mkRat (274449) 500000), (mkRat (915237) 1000000)), ((mkRat (398597) 1000000), (mkRat (8677) 10000)), ((mkRat (104383) 1000000), (mkRat (115777) 500000)), ((mkRat (12297) 125000), (mkRat (283) 1250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (42761) 125000), (mkRat (408367) 500000)), ((mkRat (32177) 250000), (mkRat (248997) 500000)), ((mkRat (409133) 500000), 1), ((mkRat (43719) 100000), (mkRat (305921) 500000)), ((mkRat (23257) 40000), (mkRat (163431) 200000)), ((mkRat (405229) 500000), 1), ((mkRat (420307) 1000000), (mkRat (355739) 500000)), ((mkRat (26349) 40000), (mkRat (435307) 500000))]
theorem ppmp_node_rppmmmStage0Cut12_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox11 ppmp_node_rppmmmStage0CutData12 = some ppmp_node_rppmmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData13 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rppmmmStage0CutBox13 : Box := [((mkRat (548959) 1000000), (mkRat (915237) 1000000)), ((mkRat (200817) 500000), (mkRat (8677) 10000)), ((mkRat (107179) 1000000), (mkRat (115777) 500000)), ((mkRat (101613) 1000000), (mkRat (283) 1250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (42761) 125000), (mkRat (408367) 500000)), ((mkRat (32177) 250000), (mkRat (248997) 500000)), ((mkRat (409133) 500000), 1), ((mkRat (43719) 100000), (mkRat (305921) 500000)), ((mkRat (23257) 40000), (mkRat (163431) 200000)), ((mkRat (405229) 500000), 1), ((mkRat (420307) 1000000), (mkRat (355739) 500000)), ((mkRat (662171) 1000000), (mkRat (435307) 500000))]
theorem ppmp_node_rppmmmStage0Cut13_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox12 ppmp_node_rppmmmStage0CutData13 = some ppmp_node_rppmmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData14 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rppmmmStage0CutBox14 : Box := [((mkRat (548959) 1000000), (mkRat (915237) 1000000)), ((mkRat (200817) 500000), (mkRat (173221) 200000)), ((mkRat (107179) 1000000), (mkRat (115777) 500000)), ((mkRat (101613) 1000000), (mkRat (283) 1250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (42761) 125000), (mkRat (408367) 500000)), ((mkRat (32177) 250000), (mkRat (248997) 500000)), ((mkRat (415937) 500000), 1), ((mkRat (43719) 100000), (mkRat (304651) 500000)), ((mkRat (597339) 1000000), (mkRat (815719) 1000000)), ((mkRat (405229) 500000), 1), ((mkRat (420307) 1000000), (mkRat (355739) 500000)), ((mkRat (662171) 1000000), (mkRat (435307) 500000))]
theorem ppmp_node_rppmmmStage0Cut14_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox13 ppmp_node_rppmmmStage0CutData14 = some ppmp_node_rppmmmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData15 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rppmmmStage0CutBox15 : Box := [((mkRat (548959) 1000000), (mkRat (906849) 1000000)), ((mkRat (200817) 500000), (mkRat (173221) 200000)), ((mkRat (107179) 1000000), (mkRat (115777) 500000)), ((mkRat (101613) 1000000), (mkRat (283) 1250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (42761) 125000), (mkRat (814787) 1000000)), ((mkRat (32177) 250000), (mkRat (248997) 500000)), ((mkRat (415937) 500000), 1), ((mkRat (43719) 100000), (mkRat (304651) 500000)), ((mkRat (597339) 1000000), (mkRat (815719) 1000000)), ((mkRat (166339) 200000), 1), ((mkRat (217917) 500000), (mkRat (355739) 500000)), ((mkRat (662171) 1000000), (mkRat (108721) 125000))]
theorem ppmp_node_rppmmmStage0Cut15_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox14 ppmp_node_rppmmmStage0CutData15 = some ppmp_node_rppmmmStage0CutBox15 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData16 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rppmmmStage0CutBox16 : Box := [((mkRat (548959) 1000000), (mkRat (906849) 1000000)), ((mkRat (200817) 500000), (mkRat (173221) 200000)), ((mkRat (107179) 1000000), (mkRat (45757) 200000)), ((mkRat (101613) 1000000), (mkRat (283) 1250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (174563) 500000), (mkRat (814787) 1000000)), ((mkRat (65209) 500000), (mkRat (484991) 1000000)), ((mkRat (415937) 500000), 1), ((mkRat (43719) 100000), (mkRat (304651) 500000)), ((mkRat (597339) 1000000), (mkRat (815719) 1000000)), ((mkRat (166339) 200000), 1), ((mkRat (217917) 500000), (mkRat (139973) 200000)), ((mkRat (662171) 1000000), (mkRat (108721) 125000))]
theorem ppmp_node_rppmmmStage0Cut16_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox15 ppmp_node_rppmmmStage0CutData16 = some ppmp_node_rppmmmStage0CutBox16 := by
  decide +kernel

def ppmp_node_rppmmmStage0CutData17 : List Cut := (ppmp_node_rppmmmStage0.coordinate.updates.drop 80).take 3
def ppmp_node_rppmmmStage0CutBox17 : Box := [((mkRat (548959) 1000000), (mkRat (906849) 1000000)), ((mkRat (200817) 500000), (mkRat (173221) 200000)), ((mkRat (107179) 1000000), (mkRat (45757) 200000)), ((mkRat (101613) 1000000), (mkRat (223977) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (174563) 500000), (mkRat (814787) 1000000)), ((mkRat (65209) 500000), (mkRat (484991) 1000000)), ((mkRat (415937) 500000), 1), ((mkRat (27573) 62500), (mkRat (304651) 500000)), ((mkRat (597339) 1000000), (mkRat (815719) 1000000)), ((mkRat (166339) 200000), 1), ((mkRat (217917) 500000), (mkRat (139973) 200000)), ((mkRat (664773) 1000000), (mkRat (108721) 125000))]
theorem ppmp_node_rppmmmStage0Cut17_checked : fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0CutBox16 ppmp_node_rppmmmStage0CutData17 = some ppmp_node_rppmmmStage0CutBox17 := by
  decide +kernel

theorem ppmp_node_rppmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0.coordinate.updates = some ppmp_node_rppmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rppmmmStage0CutData1 ++ (ppmp_node_rppmmmStage0CutData2 ++ (ppmp_node_rppmmmStage0CutData3 ++ (ppmp_node_rppmmmStage0CutData4 ++ (ppmp_node_rppmmmStage0CutData5 ++ (ppmp_node_rppmmmStage0CutData6 ++ (ppmp_node_rppmmmStage0CutData7 ++ (ppmp_node_rppmmmStage0CutData8 ++ (ppmp_node_rppmmmStage0CutData9 ++ (ppmp_node_rppmmmStage0CutData10 ++ (ppmp_node_rppmmmStage0CutData11 ++ (ppmp_node_rppmmmStage0CutData12 ++ (ppmp_node_rppmmmStage0CutData13 ++ (ppmp_node_rppmmmStage0CutData14 ++ (ppmp_node_rppmmmStage0CutData15 ++ (ppmp_node_rppmmmStage0CutData16 ++ (ppmp_node_rppmmmStage0CutData17))))))))))))))))
  have hUpdates : chunks = ppmp_node_rppmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rppmmmStage0CutBox17 = ppmp_node_rppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0Input updates = some ppmp_node_rppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rppmmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut14_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut15_checked (fastRefineBox_compose ppmp_node_rppmmmStage0Cut16_checked (ppmp_node_rppmmmStage0Cut17_checked))))))))))))))))))

theorem ppmp_node_rppmmmStage0Coordinate_checked :
    ppmp_node_rppmmmStage0.coordinate.check .ppmp ppmp_node_rppmmmStage0Input ppmp_node_rppmmmStage0Facts3 ppmp_node_rppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rppmmmStage0Factors_checked ppmp_node_rppmmmStage0Cuts_checked

theorem ppmp_node_rppmmmStage0_checked : ppmp_node_rppmmmStage0.check .ppmp ppmp_node_rppmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rppmmmStage0Signs_checked ppmp_node_rppmmmStage0Area_checked (ppmp_node_rppmmmStage0Records_eq ▸ ppmp_node_rppmmmStage0Coordinate_checked)

def ppmp_node_rppmmmStage1Input : Box := [((mkRat (548959) 1000000), (mkRat (906849) 1000000)), ((mkRat (200817) 500000), (mkRat (173221) 200000)), ((mkRat (107179) 1000000), (mkRat (45757) 200000)), ((mkRat (101613) 1000000), (mkRat (223977) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (174563) 500000), (mkRat (814787) 1000000)), ((mkRat (65209) 500000), (mkRat (484991) 1000000)), ((mkRat (415937) 500000), 1), ((mkRat (27573) 62500), (mkRat (304651) 500000)), ((mkRat (597339) 1000000), (mkRat (815719) 1000000)), ((mkRat (166339) 200000), 1), ((mkRat (217917) 500000), (mkRat (139973) 200000)), ((mkRat (664773) 1000000), (mkRat (108721) 125000))]

def ppmp_node_rppmmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rppmmmStage1SignData1 : List SignStep := (ppmp_node_rppmmmStage1.signs.drop 0).take 8
def ppmp_node_rppmmmStage1Facts1 : List SFact := ppmp_node_rppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmStage1Facts0
theorem ppmp_node_rppmmmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts0 ppmp_node_rppmmmStage1SignData1 = some ppmp_node_rppmmmStage1Facts1 := by
  decide +kernel

def ppmp_node_rppmmmStage1SignData2 : List SignStep := (ppmp_node_rppmmmStage1.signs.drop 8).take 8
def ppmp_node_rppmmmStage1Facts2 : List SFact := ppmp_node_rppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmStage1Facts1
theorem ppmp_node_rppmmmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts1 ppmp_node_rppmmmStage1SignData2 = some ppmp_node_rppmmmStage1Facts2 := by
  decide +kernel

def ppmp_node_rppmmmStage1SignData3 : List SignStep := (ppmp_node_rppmmmStage1.signs.drop 16).take 6
def ppmp_node_rppmmmStage1Facts3 : List SFact := ppmp_node_rppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmStage1Facts2
theorem ppmp_node_rppmmmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts2 ppmp_node_rppmmmStage1SignData3 = some ppmp_node_rppmmmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts0 ppmp_node_rppmmmStage1.signs = some ppmp_node_rppmmmStage1Facts3 := by
  let chunks := ppmp_node_rppmmmStage1SignData1 ++ (ppmp_node_rppmmmStage1SignData2 ++ (ppmp_node_rppmmmStage1SignData3))
  have hSteps : chunks = ppmp_node_rppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts0 steps = some ppmp_node_rppmmmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rppmmmStage1Signs1_checked (replaySigns_compose ppmp_node_rppmmmStage1Signs2_checked (ppmp_node_rppmmmStage1Signs3_checked)))

theorem ppmp_node_rppmmmStage1Seeds0_checked :
    (listSlice ppmp_node_rppmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Seeds1_checked :
    (listSlice ppmp_node_rppmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Seeds2_checked :
    (listSlice ppmp_node_rppmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Seeds3_checked :
    (listSlice ppmp_node_rppmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Seeds4_checked :
    (listSlice ppmp_node_rppmmmStage1.area.seeds (32,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Seeds_checked : ppmp_node_rppmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmStage1Seeds0_checked, ppmp_node_rppmmmStage1Seeds1_checked, ppmp_node_rppmmmStage1Seeds2_checked, ppmp_node_rppmmmStage1Seeds3_checked, ppmp_node_rppmmmStage1Seeds4_checked]

def ppmp_node_rppmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (548959) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (228332359583) 500000000000))⟩,
    ⟨19, true, ((mkRat (119627498403) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189751484411) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (129014145717) 200000000000))⟩,
    ⟨47, true, ((mkRat (347702182973) 500000000000))⟩,
    ⟨49, true, ((mkRat (30128246583) 125000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (906849) 1000000))⟩,
    ⟨18, false, ((mkRat (739733959431) 1000000000000))⟩,
    ⟨37, false, ((mkRat (260071288277) 500000000000))⟩,
    ⟨38, false, ((mkRat (935977803319) 1000000000000))⟩,
    ⟨39, false, ((mkRat (411527873857) 500000000000))⟩,
    ⟨47, false, ((mkRat (59698224751) 62500000000))⟩,
    ⟨48, false, ((mkRat (146241595193) 200000000000))⟩,
    ⟨78, false, ((mkRat (46029571753) 62500000000))⟩,
    ⟨348, false, ((mkRat (318784416513) 500000000000))⟩,
    ⟨478, false, ((mkRat (12470790131) 31250000000))⟩,
    ⟨18, true, ((mkRat (212627) 500000))⟩,
    ⟨48, true, ((mkRat (17081) 40000))⟩,
    ⟨49, false, ((mkRat (68151) 125000))⟩,
    ⟨134, true, ((mkRat (177699) 1000000))⟩,
    ⟨147, true, ((mkRat (134483) 1000000))⟩,
    ⟨49, true, ((mkRat (32697) 125000))⟩,
    ⟨137, true, ((mkRat (1021) 6250))⟩,
    ⟨347, true, ((mkRat (48377) 250000))⟩,
    ⟨78, true, ((mkRat (344571) 1000000))⟩,
    ⟨179, true, ((mkRat (14377) 125000))⟩,
    ⟨139, true, ((mkRat (189879) 1000000))⟩,
    ⟨19, true, ((mkRat (292503) 1000000))⟩,
    ⟨349, true, ((mkRat (3743) 25000))⟩,
    ⟨389, true, ((mkRat (138381) 1000000))⟩,
    ⟨18, true, ((mkRat (478503) 1000000))⟩,
    ⟨49, true, ((mkRat (275421) 1000000))⟩,
    ⟨138, true, ((mkRat (21063) 50000))⟩,
    ⟨348, true, ((mkRat (381101) 1000000))⟩,
    ⟨39, false, ((mkRat (203661) 250000))⟩,
    ⟨49, false, ((mkRat (26783) 50000))⟩,
    ⟨139, true, ((mkRat (226803) 1000000))⟩,
    ⟨47, true, ((mkRat (711759) 1000000))⟩,
    ⟨138, true, ((mkRat (57273) 125000))⟩,
    ⟨137, true, ((mkRat (95561) 500000))⟩,
    ⟨347, true, ((mkRat (207869) 1000000))⟩,
    ⟨134, true, ((mkRat (38143) 200000))⟩,
    ⟨147, true, ((mkRat (3493) 25000))⟩,
    ⟨349, true, ((mkRat (152313) 1000000))⟩,
    ⟨19, true, ((mkRat (61989) 200000))⟩,
    ⟨389, true, ((mkRat (139779) 1000000))⟩,
    ⟨18, true, ((mkRat (99189) 200000))⟩,
    ⟨49, true, ((mkRat (143213) 500000))⟩,
    ⟨138, true, ((mkRat (229791) 500000))⟩,
    ⟨348, true, ((mkRat (96273) 250000))⟩,
    ⟨139, true, ((mkRat (253467) 1000000))⟩,
    ⟨138, true, ((mkRat (243123) 500000))⟩,
    ⟨137, true, ((mkRat (199487) 1000000))⟩,
    ⟨347, true, ((mkRat (209059) 1000000))⟩,
    ⟨134, true, ((mkRat (38233) 200000))⟩,
    ⟨349, true, ((mkRat (31013) 200000))⟩,
    ⟨389, true, ((mkRat (14223) 100000))⟩,
    ⟨19, true, ((mkRat (314009) 1000000))⟩,
    ⟨18, true, ((mkRat (500009) 1000000))⟩,
    ⟨49, true, ((mkRat (144589) 500000))⟩,
    ⟨138, true, ((mkRat (488697) 1000000))⟩,
    ⟨389, true, ((mkRat (71269) 500000))⟩,
    ⟨139, true, ((mkRat (131221) 500000))⟩,
    ⟨138, true, ((mkRat (24899) 50000))⟩,
    ⟨348, true, ((mkRat (390603) 1000000))⟩,
    ⟨137, true, ((mkRat (40597) 200000))⟩,
    ⟨347, true, ((mkRat (105351) 500000))⟩,
    ⟨134, true, ((mkRat (95821) 500000))⟩,
    ⟨349, true, ((mkRat (31233) 200000))⟩,
    ⟨389, true, ((mkRat (28741) 200000))⟩,
    ⟨19, true, ((mkRat (78739) 250000))⟩,
    ⟨18, true, ((mkRat (125239) 250000))⟩,
    ⟨49, true, ((mkRat (145139) 500000))⟩,
    ⟨138, true, ((mkRat (499147) 1000000))⟩,
    ⟨389, true, ((mkRat (35963) 250000))⟩,
    ⟨139, true, ((mkRat (265947) 1000000))⟩,
    ⟨138, true, ((mkRat (502799) 1000000))⟩,
    ⟨348, true, ((mkRat (393017) 1000000))⟩,
    ⟨137, true, ((mkRat (204421) 1000000))⟩,
    ⟨347, true, ((mkRat (211421) 1000000))⟩,
    ⟨134, true, ((mkRat (191833) 1000000))⟩,
    ⟨349, true, ((mkRat (78313) 500000))⟩,
    ⟨389, true, ((mkRat (144311) 1000000))⟩,
    ⟨19, true, ((mkRat (315177) 1000000))⟩,
    ⟨18, true, ((mkRat (501177) 1000000))⟩,
    ⟨49, true, ((mkRat (290739) 1000000))⟩,
    ⟨138, true, ((mkRat (251629) 500000))⟩,
    ⟨389, true, ((mkRat (9023) 62500))⟩,
    ⟨139, true, ((mkRat (133671) 500000))⟩,
    ⟨138, true, ((mkRat (50471) 100000))⟩,
    ⟨348, true, ((mkRat (196997) 500000))⟩,
    ⟨137, true, ((mkRat (204991) 1000000))⟩,
    ⟨347, true, ((mkRat (211713) 1000000))⟩,
    ⟨134, true, ((mkRat (95957) 500000))⟩,
    ⟨349, true, ((mkRat (156817) 1000000))⟩,
    ⟨389, true, ((mkRat (144551) 1000000))⟩,
    ⟨19, true, ((mkRat (315229) 1000000))⟩,
    ⟨18, true, ((mkRat (501229) 1000000))⟩,
    ⟨49, true, ((mkRat (29093) 100000))⟩,
    ⟨138, true, ((mkRat (504893) 1000000))⟩,
    ⟨389, true, ((mkRat (72287) 500000))⟩,
    ⟨139, true, ((mkRat (267899) 1000000))⟩,
    ⟨138, true, ((mkRat (505473) 1000000))⟩,
    ⟨348, true, ((mkRat (394391) 1000000))⟩,
    ⟨137, true, ((mkRat (102609) 500000))⟩,
    ⟨347, true, ((mkRat (211831) 1000000))⟩,
    ⟨134, true, ((mkRat (191947) 1000000))⟩,
    ⟨349, true, ((mkRat (31379) 200000))⟩,
    ⟨389, true, ((mkRat (144647) 1000000))⟩,
    ⟨19, true, ((mkRat (315241) 1000000))⟩,
    ⟨18, true, ((mkRat (501241) 1000000))⟩,
    ⟨49, true, ((mkRat (4547) 15625))⟩,
    ⟨138, true, ((mkRat (252773) 500000))⟩,
    ⟨389, true, ((mkRat (9041) 62500))⟩,
    ⟨139, true, ((mkRat (134061) 500000))⟩,
    ⟨138, true, ((mkRat (252889) 500000))⟩,
    ⟨348, true, ((mkRat (394551) 1000000))⟩,
    ⟨137, true, ((mkRat (205309) 1000000))⟩,
    ⟨347, true, ((mkRat (211879) 1000000))⟩,
    ⟨134, true, ((mkRat (4799) 25000))⟩,
    ⟨349, true, ((mkRat (156927) 1000000))⟩,
    ⟨389, true, ((mkRat (28937) 200000))⟩,
    ⟨19, true, ((mkRat (78811) 250000))⟩,
    ⟨18, true, ((mkRat (125311) 250000))⟩,
    ⟨49, true, ((mkRat (1819) 6250))⟩,
    ⟨138, true, ((mkRat (505807) 1000000))⟩,
    ⟨389, true, ((mkRat (144689) 1000000))⟩,
    ⟨139, true, ((mkRat (268211) 1000000))⟩,
    ⟨138, true, ((mkRat (5059) 10000))⟩,
    ⟨348, true, ((mkRat (49327) 125000))⟩,
    ⟨137, true, ((mkRat (41069) 200000))⟩,
    ⟨347, true, ((mkRat (105949) 500000))⟩,
    ⟨134, true, ((mkRat (95983) 500000))⟩,
    ⟨349, true, ((mkRat (7847) 50000))⟩,
    ⟨389, true, ((mkRat (144701) 1000000))⟩,
    ⟨49, true, ((mkRat (291053) 1000000))⟩,
    ⟨138, true, ((mkRat (63239) 125000))⟩,
    ⟨349, false, ((mkRat (66769) 200000))⟩,
    ⟨389, true, ((mkRat (72351) 500000))⟩,
    ⟨139, true, ((mkRat (268247) 1000000))⟩,
    ⟨138, true, ((mkRat (505949) 1000000))⟩,
    ⟨348, true, ((mkRat (197321) 500000))⟩,
    ⟨347, true, ((mkRat (105953) 500000))⟩,
    ⟨349, true, ((mkRat (31389) 200000))⟩,
    ⟨389, true, ((mkRat (144707) 1000000))⟩,
    ⟨49, true, ((mkRat (145529) 500000))⟩,
    ⟨689, true, ((mkRat (20449) 200000))⟩,
    ⟨379, true, ((mkRat (6589) 50000))⟩]
theorem ppmp_node_rppmmmStage1Records_eq : ppmp_node_rppmmmStage1Records = ppmp_node_rppmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmmmStage1Area0_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area1_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area2_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area3_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area4_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area5_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area6_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area7_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area8_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area9_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area10_checked :
    ppmp_node_rppmmmStage1.area.checkSlice .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Area_checked :
    ppmp_node_rppmmmStage1.area.check .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12)] ppmp_node_rppmmmStage1Records_eq (by decide +kernel) ppmp_node_rppmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmStage1Area0_checked, ppmp_node_rppmmmStage1Area1_checked, ppmp_node_rppmmmStage1Area2_checked, ppmp_node_rppmmmStage1Area3_checked, ppmp_node_rppmmmStage1Area4_checked, ppmp_node_rppmmmStage1Area5_checked, ppmp_node_rppmmmStage1Area6_checked, ppmp_node_rppmmmStage1Area7_checked, ppmp_node_rppmmmStage1Area8_checked, ppmp_node_rppmmmStage1Area9_checked, ppmp_node_rppmmmStage1Area10_checked]

theorem ppmp_node_rppmmmStage1Factors0_checked :
    (listSlice ppmp_node_rppmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Factors1_checked :
    (listSlice ppmp_node_rppmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Factors2_checked :
    (listSlice ppmp_node_rppmmmStage1.coordinate.factors (16,1)).all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Factors_checked : ppmp_node_rppmmmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmStage1Factors0_checked, ppmp_node_rppmmmStage1Factors1_checked, ppmp_node_rppmmmStage1Factors2_checked]

def ppmp_node_rppmmmStage1CutData1 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rppmmmStage1CutBox1 : Box := [((mkRat (614481) 1000000), (mkRat (906849) 1000000)), ((mkRat (81299) 200000), (mkRat (428341) 500000)), ((mkRat (107377) 1000000), (mkRat (45757) 200000)), ((mkRat (12819) 125000), (mkRat (223977) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (174563) 500000), (mkRat (814787) 1000000)), ((mkRat (65209) 500000), (mkRat (484991) 1000000)), ((mkRat (415937) 500000), 1), ((mkRat (27573) 62500), (mkRat (304651) 500000)), ((mkRat (597339) 1000000), (mkRat (815719) 1000000)), ((mkRat (166339) 200000), 1), ((mkRat (217917) 500000), (mkRat (139973) 200000)), ((mkRat (664773) 1000000), (mkRat (108721) 125000))]
theorem ppmp_node_rppmmmStage1Cut1_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1CutData1 = some ppmp_node_rppmmmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData2 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rppmmmStage1CutBox2 : Box := [((mkRat (614481) 1000000), (mkRat (906849) 1000000)), ((mkRat (81299) 200000), (mkRat (428341) 500000)), ((mkRat (107377) 1000000), (mkRat (45757) 200000)), ((mkRat (12819) 125000), (mkRat (223977) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (174563) 500000), (mkRat (814787) 1000000)), ((mkRat (65209) 500000), (mkRat (484991) 1000000)), ((mkRat (849367) 1000000), 1), ((mkRat (27573) 62500), (mkRat (152059) 250000)), ((mkRat (601807) 1000000), (mkRat (407357) 500000)), ((mkRat (210171) 250000), 1), ((mkRat (217917) 500000), (mkRat (139973) 200000)), ((mkRat (664773) 1000000), (mkRat (108721) 125000))]
theorem ppmp_node_rppmmmStage1Cut2_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox1 ppmp_node_rppmmmStage1CutData2 = some ppmp_node_rppmmmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData3 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rppmmmStage1CutBox3 : Box := [((mkRat (614481) 1000000), (mkRat (451487) 500000)), ((mkRat (81299) 200000), (mkRat (428341) 500000)), ((mkRat (107377) 1000000), (mkRat (45757) 200000)), ((mkRat (12819) 125000), (mkRat (223977) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (174563) 500000), (mkRat (814319) 1000000)), ((mkRat (65209) 500000), (mkRat (484991) 1000000)), ((mkRat (849367) 1000000), 1), ((mkRat (27573) 62500), (mkRat (152059) 250000)), ((mkRat (601807) 1000000), (mkRat (407357) 500000)), ((mkRat (210171) 250000), 1), ((mkRat (221743) 500000), (mkRat (139973) 200000)), ((mkRat (677567) 1000000), (mkRat (217353) 250000))]
theorem ppmp_node_rppmmmStage1Cut3_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox2 ppmp_node_rppmmmStage1CutData3 = some ppmp_node_rppmmmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData4 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rppmmmStage1CutBox4 : Box := [((mkRat (614481) 1000000), (mkRat (451487) 500000)), ((mkRat (81299) 200000), (mkRat (428341) 500000)), ((mkRat (107377) 1000000), (mkRat (113989) 500000)), ((mkRat (12819) 125000), (mkRat (223977) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355533) 1000000), (mkRat (814319) 1000000)), ((mkRat (16397) 125000), (mkRat (94729) 200000)), ((mkRat (849367) 1000000), 1), ((mkRat (27573) 62500), (mkRat (152059) 250000)), ((mkRat (601807) 1000000), (mkRat (407357) 500000)), ((mkRat (210171) 250000), 1), ((mkRat (221743) 500000), (mkRat (696973) 1000000)), ((mkRat (677567) 1000000), (mkRat (217353) 250000))]
theorem ppmp_node_rppmmmStage1Cut4_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox3 ppmp_node_rppmmmStage1CutData4 = some ppmp_node_rppmmmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData5 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rppmmmStage1CutBox5 : Box := [((mkRat (614481) 1000000), (mkRat (451487) 500000)), ((mkRat (203967) 500000), (mkRat (428341) 500000)), ((mkRat (54279) 500000), (mkRat (113989) 500000)), ((mkRat (12819) 125000), (mkRat (44761) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355533) 1000000), (mkRat (814319) 1000000)), ((mkRat (16397) 125000), (mkRat (94729) 200000)), ((mkRat (849367) 1000000), 1), ((mkRat (111833) 250000), (mkRat (152059) 250000)), ((mkRat (601807) 1000000), (mkRat (407357) 500000)), ((mkRat (210171) 250000), 1), ((mkRat (221743) 500000), (mkRat (696973) 1000000)), ((mkRat (689489) 1000000), (mkRat (217353) 250000))]
theorem ppmp_node_rppmmmStage1Cut5_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox4 ppmp_node_rppmmmStage1CutData5 = some ppmp_node_rppmmmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData6 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rppmmmStage1CutBox6 : Box := [((mkRat (615239) 1000000), (mkRat (451487) 500000)), ((mkRat (203967) 500000), (mkRat (846607) 1000000)), ((mkRat (54279) 500000), (mkRat (113989) 500000)), ((mkRat (6437) 62500), (mkRat (44761) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355533) 1000000), (mkRat (814319) 1000000)), ((mkRat (16397) 125000), (mkRat (94729) 200000)), ((mkRat (855259) 1000000), 1), ((mkRat (111833) 250000), (mkRat (152059) 250000)), ((mkRat (601807) 1000000), (mkRat (813881) 1000000)), ((mkRat (210171) 250000), 1), ((mkRat (221743) 500000), (mkRat (696973) 1000000)), ((mkRat (689489) 1000000), (mkRat (217353) 250000))]
theorem ppmp_node_rppmmmStage1Cut6_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox5 ppmp_node_rppmmmStage1CutData6 = some ppmp_node_rppmmmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData7 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rppmmmStage1CutBox7 : Box := [((mkRat (615239) 1000000), (mkRat (899813) 1000000)), ((mkRat (203967) 500000), (mkRat (846607) 1000000)), ((mkRat (54279) 500000), (mkRat (113989) 500000)), ((mkRat (6437) 62500), (mkRat (44761) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355533) 1000000), (mkRat (813619) 1000000)), ((mkRat (16397) 125000), (mkRat (94729) 200000)), ((mkRat (855259) 1000000), 1), ((mkRat (111833) 250000), (mkRat (303767) 500000)), ((mkRat (121563) 200000), (mkRat (813881) 1000000)), ((mkRat (84861) 100000), 1), ((mkRat (221743) 500000), (mkRat (696973) 1000000)), ((mkRat (689489) 1000000), (mkRat (217353) 250000))]
theorem ppmp_node_rppmmmStage1Cut7_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox6 ppmp_node_rppmmmStage1CutData7 = some ppmp_node_rppmmmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData8 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rppmmmStage1CutBox8 : Box := [((mkRat (615239) 1000000), (mkRat (899813) 1000000)), ((mkRat (203967) 500000), (mkRat (846607) 1000000)), ((mkRat (54279) 500000), (mkRat (113989) 500000)), ((mkRat (6437) 62500), (mkRat (44761) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7157) 20000), (mkRat (813619) 1000000)), ((mkRat (131847) 1000000), (mkRat (14663) 31250)), ((mkRat (855259) 1000000), 1), ((mkRat (111833) 250000), (mkRat (303767) 500000)), ((mkRat (121563) 200000), (mkRat (813881) 1000000)), ((mkRat (84861) 100000), 1), ((mkRat (89867) 200000), (mkRat (696973) 1000000)), ((mkRat (689489) 1000000), (mkRat (434589) 500000))]
theorem ppmp_node_rppmmmStage1Cut8_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox7 ppmp_node_rppmmmStage1CutData8 = some ppmp_node_rppmmmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData9 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rppmmmStage1CutBox9 : Box := [((mkRat (615239) 1000000), (mkRat (899813) 1000000)), ((mkRat (203967) 500000), (mkRat (846607) 1000000)), ((mkRat (54279) 500000), (mkRat (227599) 1000000)), ((mkRat (6437) 62500), (mkRat (222777) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7157) 20000), (mkRat (813619) 1000000)), ((mkRat (131847) 1000000), (mkRat (14663) 31250)), ((mkRat (855259) 1000000), 1), ((mkRat (449939) 1000000), (mkRat (303767) 500000)), ((mkRat (121563) 200000), (mkRat (813881) 1000000)), ((mkRat (84861) 100000), 1), ((mkRat (89867) 200000), (mkRat (696069) 1000000)), ((mkRat (172637) 250000), (mkRat (434589) 500000))]
theorem ppmp_node_rppmmmStage1Cut9_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox8 ppmp_node_rppmmmStage1CutData9 = some ppmp_node_rppmmmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData10 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rppmmmStage1CutBox10 : Box := [((mkRat (153967) 250000), (mkRat (899813) 1000000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (227599) 1000000)), ((mkRat (51677) 500000), (mkRat (222777) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7157) 20000), (mkRat (813619) 1000000)), ((mkRat (131847) 1000000), (mkRat (14663) 31250)), ((mkRat (855259) 1000000), 1), ((mkRat (449939) 1000000), (mkRat (303767) 500000)), ((mkRat (121563) 200000), (mkRat (813881) 1000000)), ((mkRat (84861) 100000), 1), ((mkRat (89867) 200000), (mkRat (696069) 1000000)), ((mkRat (172637) 250000), (mkRat (434589) 500000))]
theorem ppmp_node_rppmmmStage1Cut10_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox9 ppmp_node_rppmmmStage1CutData10 = some ppmp_node_rppmmmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData11 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rppmmmStage1CutBox11 : Box := [((mkRat (153967) 250000), (mkRat (899813) 1000000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (227599) 1000000)), ((mkRat (51677) 500000), (mkRat (222777) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7157) 20000), (mkRat (813619) 1000000)), ((mkRat (131847) 1000000), (mkRat (14663) 31250)), ((mkRat (861681) 1000000), 1), ((mkRat (449939) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (89867) 200000), (mkRat (696069) 1000000)), ((mkRat (172637) 250000), (mkRat (434589) 500000))]
theorem ppmp_node_rppmmmStage1Cut11_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox10 ppmp_node_rppmmmStage1CutData11 = some ppmp_node_rppmmmStage1CutBox11 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData12 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rppmmmStage1CutBox12 : Box := [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (227599) 1000000)), ((mkRat (51677) 500000), (mkRat (222777) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7157) 20000), (mkRat (162581) 200000)), ((mkRat (131847) 1000000), (mkRat (14663) 31250)), ((mkRat (861681) 1000000), 1), ((mkRat (449939) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (696069) 1000000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))]
theorem ppmp_node_rppmmmStage1Cut12_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox11 ppmp_node_rppmmmStage1CutData12 = some ppmp_node_rppmmmStage1CutBox12 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData13 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rppmmmStage1CutBox13 : Box := [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (28411) 125000)), ((mkRat (51677) 500000), (mkRat (222777) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (359777) 1000000), (mkRat (162581) 200000)), ((mkRat (132521) 1000000), (mkRat (464639) 1000000)), ((mkRat (861681) 1000000), 1), ((mkRat (449939) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (173809) 250000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))]
theorem ppmp_node_rppmmmStage1Cut13_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox12 ppmp_node_rppmmmStage1CutData13 = some ppmp_node_rppmmmStage1CutBox13 := by
  decide +kernel

def ppmp_node_rppmmmStage1CutData14 : List Cut := (ppmp_node_rppmmmStage1.coordinate.updates.drop 65).take 2
def ppmp_node_rppmmmStage1CutBox14 : Box := [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (28411) 125000)), ((mkRat (51677) 500000), (mkRat (221649) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (359777) 1000000), (mkRat (162581) 200000)), ((mkRat (132521) 1000000), (mkRat (464639) 1000000)), ((mkRat (861681) 1000000), 1), ((mkRat (450823) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (173809) 250000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))]
theorem ppmp_node_rppmmmStage1Cut14_checked : fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1CutBox13 ppmp_node_rppmmmStage1CutData14 = some ppmp_node_rppmmmStage1CutBox14 := by
  decide +kernel

theorem ppmp_node_rppmmmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1.coordinate.updates = some ppmp_node_rppmmmStage1.coordinate.final := by
  let chunks := ppmp_node_rppmmmStage1CutData1 ++ (ppmp_node_rppmmmStage1CutData2 ++ (ppmp_node_rppmmmStage1CutData3 ++ (ppmp_node_rppmmmStage1CutData4 ++ (ppmp_node_rppmmmStage1CutData5 ++ (ppmp_node_rppmmmStage1CutData6 ++ (ppmp_node_rppmmmStage1CutData7 ++ (ppmp_node_rppmmmStage1CutData8 ++ (ppmp_node_rppmmmStage1CutData9 ++ (ppmp_node_rppmmmStage1CutData10 ++ (ppmp_node_rppmmmStage1CutData11 ++ (ppmp_node_rppmmmStage1CutData12 ++ (ppmp_node_rppmmmStage1CutData13 ++ (ppmp_node_rppmmmStage1CutData14)))))))))))))
  have hUpdates : chunks = ppmp_node_rppmmmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rppmmmStage1CutBox14 = ppmp_node_rppmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1Input updates = some ppmp_node_rppmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rppmmmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut10_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut11_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut12_checked (fastRefineBox_compose ppmp_node_rppmmmStage1Cut13_checked (ppmp_node_rppmmmStage1Cut14_checked)))))))))))))))

theorem ppmp_node_rppmmmStage1Coordinate_checked :
    ppmp_node_rppmmmStage1.coordinate.check .ppmp ppmp_node_rppmmmStage1Input ppmp_node_rppmmmStage1Facts3 ppmp_node_rppmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rppmmmStage1Factors_checked ppmp_node_rppmmmStage1Cuts_checked

theorem ppmp_node_rppmmmStage1_checked : ppmp_node_rppmmmStage1.check .ppmp ppmp_node_rppmmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rppmmmStage1Signs_checked ppmp_node_rppmmmStage1Area_checked (ppmp_node_rppmmmStage1Records_eq ▸ ppmp_node_rppmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
