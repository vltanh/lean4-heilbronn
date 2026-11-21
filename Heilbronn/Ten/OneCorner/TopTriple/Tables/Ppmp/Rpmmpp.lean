module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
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
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (309533927021) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (82358502983) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [44, 32, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 6, 38, 46, 44], ⟨areaIndex (0, 2, 4), true, ((mkRat (527397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 13, 7, 11, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [6, 14, 10, 12, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (84581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [24, 0, 17, 59, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (51893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [25, 17, 24, 18, 48], ⟨areaIndex (2, 6, 8), true, ((mkRat (146169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 28, 4, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (45441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [23, 9, 30, 4, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (34383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [29, 8, 30, 6, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [64, 11, 66, 59, 42], ⟨areaIndex (2, 4, 7), true, ((mkRat (52567) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [66, 12, 33, 6, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (159199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [66, 61, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (30241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [69, 12, 35, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (185007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [67, 19, 33, 16, 54], ⟨areaIndex (1, 4, 7), true, ((mkRat (67529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [30, 12, 33, 9, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (168567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [65, 21, 30, 18, 50], ⟨areaIndex (2, 7, 8), true, ((mkRat (122531) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [34, 7, 31, 60, 69, 13, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (1551) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [16, 13, 24, 3, 17, 11, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (52531) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [8, 18, 30, 0, 72, 15, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (319057) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [66, 62, 11, 22, 8, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (104477) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [71, 27, 34, 18, 20, 73, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (122719) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [8, 35, 30, 70, 9, 34, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (125041) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [76, 35, 73, 20, 18, 34, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (76313) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 12, 31, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (4276) 15625))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 65, 78, 18, 31, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (63917) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [16, 36, 19, 82, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (70983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [77, 62, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (301263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [26, 62, 74], ⟨areaIndex (0, 2, 9), true, ((mkRat (5921) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [68, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (316181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [79, 6, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (38603) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [81, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (28729) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 75], ⟨areaIndex (1, 2, 4), true, ((mkRat (99031) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [80, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (169313) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [89], ⟨areaIndex (2, 3, 4), false, ((mkRat (150969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 77, 13, 62, 5, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (205193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 63, 92, 62, 8, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (123471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [41, 27, 14, 85, 4, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (74173) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [41, 27, 14, 85, 2, 89, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (24919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 85, 8, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (112387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 93, 13, 7, 38, 53], ⟨areaIndex (2, 3, 6), false, ((mkRat (243753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [48, 24, 75, 17, 2, 39], ⟨areaIndex (0, 4, 6), false, ((mkRat (152547) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 75, 17, 18, 90], ⟨areaIndex (2, 6, 8), true, ((mkRat (155127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 8, false⟩, [48, 24, 75, 17, 51, 54], ⟨areaIndex (4, 6, 8), false, ((mkRat (71623) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 84, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (206457) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (509) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 8) false), ((mkRat (259889) 1000000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1798281) 1000000)⟩, [6, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (666827) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [93, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (309471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [59, 1, 38, 37, 42], ⟨areaIndex (0, 1, 2), true, ((mkRat (21573) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 13, 7, 102, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (70511) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 73, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (27763) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [91, 43, 66, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (322151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [68, 103, 30, 6, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (196577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [108, 86, 33, 6, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (839) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [108, 87, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (19123) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [106, 88, 30, 5, 44], ⟨areaIndex (2, 7, 8), true, ((mkRat (135201) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [89, 13, 24, 3, 17, 102, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (117459) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 97, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (110633) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [108, 113, 102, 22, 103, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (56841) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 35, 106, 95, 18, 110, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (22237) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 86, 96, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (291257) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 106, 83, 18, 96, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (73611) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [89, 36, 19, 117, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (159571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [114, 113, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (63463) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [109, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (333383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [110, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (179181) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [116, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (477257) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 112], ⟨areaIndex (1, 2, 4), true, ((mkRat (210459) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [115, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (45487) 125000))⟩⟩,
    ⟨.relation (.anchorQuad true), [123], ⟨areaIndex (2, 3, 4), false, ((mkRat (289541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 114, 13, 113, 5, 122], ⟨areaIndex (0, 6, 8), true, ((mkRat (26813) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 99, 126, 113, 103, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (32659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [41, 27, 14, 101, 2, 123, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (127179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 101, 103, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (115563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 127, 13, 7, 38, 107], ⟨areaIndex (2, 3, 6), false, ((mkRat (2379) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 112, 17, 18, 124], ⟨areaIndex (2, 6, 8), true, ((mkRat (158923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 119, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (211587) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [127, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (79159) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 111, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (140969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [125, 43, 108, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (306079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [110, 133, 129, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (53217) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [136, 120, 33, 6, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (172331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [136, 121, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (168999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [134, 122, 30, 5, 44], ⟨areaIndex (2, 7, 8), true, ((mkRat (138857) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [123, 13, 24, 3, 17, 102, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (239133) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 130, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (112577) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [136, 141, 102, 22, 133, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (58297) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 35, 134, 128, 18, 138, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (95941) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 120, 129, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (18493) 62500))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 134, 118, 18, 129, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (30633) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [123, 36, 19, 145, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (32707) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [142, 141, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (322171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [137, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (68489) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [138, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (374377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [144, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (15059) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 140], ⟨areaIndex (1, 2, 4), true, ((mkRat (425133) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [143, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (188941) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [138, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (354999) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [151], ⟨areaIndex (2, 3, 4), false, ((mkRat (574867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 142, 13, 141, 5, 150], ⟨areaIndex (0, 6, 8), true, ((mkRat (217153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 131, 155, 141, 133, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (132833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [41, 27, 14, 132, 2, 151, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (127619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 132, 133, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (11631) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 156, 13, 7, 38, 135], ⟨areaIndex (2, 3, 6), false, ((mkRat (114089) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 140, 17, 18, 152], ⟨areaIndex (2, 6, 8), true, ((mkRat (2516) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 147, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (213139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [156, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (318833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 139, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (14159) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [154, 43, 136, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (302111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [138, 162, 158, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (221159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [165, 149, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (10981) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [23, 150, 30, 147, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (140513) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [151, 13, 24, 3, 17, 102, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (4797) 20000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 159, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (23161) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [165, 169, 102, 22, 162, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (1851) 15625))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 35, 163, 157, 18, 166, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (12349) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 148, 158, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (59581) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 163, 146, 18, 158, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (154569) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [151, 36, 19, 173, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (164259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [170, 169, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (327269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [153, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (176391) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [166, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (190537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [172, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (96781) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 168], ⟨areaIndex (1, 2, 4), true, ((mkRat (8517) 20000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [171, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (11987) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [166, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (11303) 31250))⟩⟩,
    ⟨.relation (.anchorQuad true), [179], ⟨areaIndex (2, 3, 4), false, ((mkRat (11483) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 170, 13, 169, 5, 178], ⟨areaIndex (0, 6, 8), true, ((mkRat (27553) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 160, 183, 169, 162, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (33439) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [41, 27, 14, 161, 2, 179, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (127693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 161, 162, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (116539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 184, 13, 7, 38, 164], ⟨areaIndex (2, 3, 6), false, ((mkRat (225731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 168, 17, 18, 180], ⟨areaIndex (2, 6, 8), true, ((mkRat (4047) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 175, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (429537) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [184, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (79939) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 167, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (8867) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [182, 43, 165, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (150447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [166, 190, 186, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (224549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [193, 177, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (178547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [23, 178, 30, 175, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (141757) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [179, 13, 24, 3, 17, 102, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (59993) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 187, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (116617) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [193, 197, 102, 22, 190, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (119131) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 35, 191, 185, 18, 194, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (39999) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 176, 186, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (299891) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 191, 174, 18, 186, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (30987) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [179, 36, 19, 201, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (164399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [198, 197, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (82187) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [181, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (359479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [194, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (15357) 40000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [200, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (485891) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 196], ⟨areaIndex (1, 2, 4), true, ((mkRat (106493) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [199, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (77199) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [194, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (364547) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [207], ⟨areaIndex (2, 3, 4), false, ((mkRat (143507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 198, 13, 197, 5, 206], ⟨areaIndex (0, 6, 8), true, ((mkRat (110783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 188, 211, 197, 190, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (6707) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [41, 27, 14, 189, 2, 207, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (63853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 189, 190, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (23327) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 212, 13, 7, 38, 192], ⟨areaIndex (2, 3, 6), false, ((mkRat (112483) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 196, 17, 18, 208], ⟨areaIndex (2, 6, 8), true, ((mkRat (162243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 203, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (215241) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [212, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (16007) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 195, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (142083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [210, 43, 193, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (75123) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [194, 218, 214, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (225993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [221, 205, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (7191) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [23, 206, 30, 203, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (71181) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [207, 13, 24, 3, 17, 102, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (239993) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 215, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (116871) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [221, 225, 102, 22, 218, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (29849) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 35, 219, 213, 18, 222, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (50261) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 204, 214, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (301153) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 219, 202, 18, 214, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (155079) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [207, 36, 19, 229, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (164433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [226, 225, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (329267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [209, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (36233) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [222, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (385153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [228, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (487153) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 224], ⟨areaIndex (1, 2, 4), true, ((mkRat (425993) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [227, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (96761) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [222, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (14631) 40000))⟩⟩,
    ⟨.relation (.anchorQuad true), [235], ⟨areaIndex (2, 3, 4), false, ((mkRat (574007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 226, 13, 225, 5, 234], ⟨areaIndex (0, 6, 8), true, ((mkRat (222061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 216, 239, 225, 218, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (134303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [41, 27, 14, 217, 2, 235, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (31927) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 217, 218, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (4667) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 240, 13, 7, 38, 220], ⟨areaIndex (2, 3, 6), false, ((mkRat (224707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 224, 17, 18, 236], ⟨areaIndex (2, 6, 8), true, ((mkRat (203) 1250))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 231, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (215407) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [240, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (320303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 2, 232, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (21539) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 223, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (71093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [238, 43, 221, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (300339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [222, 246, 242, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (226613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [250, 233, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (90153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [23, 234, 30, 231, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (71337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [27, 247, 18, 14, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (23697) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [235, 13, 24, 3, 17, 102, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (59999) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 243, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (116957) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [250, 255, 102, 22, 246, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (7469) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 35, 248, 241, 18, 251, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (201499) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 232, 242, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (30169) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 248, 230, 18, 242, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (77569) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [235, 36, 19, 259, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (41111) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [256, 255, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (329461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [237, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (181779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [251, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (96421) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [258, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (48769) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 254], ⟨areaIndex (1, 2, 4), true, ((mkRat (106499) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [257, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (387499) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [251, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (183153) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [265], ⟨areaIndex (2, 3, 4), false, ((mkRat (143501) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 256, 13, 255, 5, 264], ⟨areaIndex (0, 6, 8), true, ((mkRat (55563) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 244, 269, 255, 246, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (33593) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 245, 246, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (29173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 270, 13, 7, 38, 249], ⟨areaIndex (2, 3, 6), false, ((mkRat (224607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 254, 17, 18, 266], ⟨areaIndex (2, 6, 8), true, ((mkRat (162469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 2, 3, false⟩, [52, 36, 253, 260, 15, 23, 248], ⟨areaIndex (2, 3, 9), true, ((mkRat (16211) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 261, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (215469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [270, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (80093) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 2, 262, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (215899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 252, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (142239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 250, 4, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (102557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [268, 43, 250, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (75069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [251, 276, 271, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (226881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [281, 263, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (22567) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [23, 264, 30, 261, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (142801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [27, 277, 18, 14, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (94841) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [265, 13, 24, 3, 17, 102, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (239997) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [279, 14, 282, 5, 274, 262, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (201739) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 272, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (11699) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [281, 287, 102, 22, 276, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (119549) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 262, 271, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (301921) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 278, 260, 18, 271, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (38791) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [265, 36, 19, 290, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (5139) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [288, 287, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (329539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [267, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (364089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [282, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (192957) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [289, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (487921) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [24, 17, 285], ⟨areaIndex (1, 2, 4), true, ((mkRat (425997) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [286, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (387739) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [282, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (45817) 125000))⟩⟩,
    ⟨.relation (.anchorQuad true), [296], ⟨areaIndex (2, 3, 4), false, ((mkRat (574003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 288, 13, 287, 5, 295], ⟨areaIndex (0, 6, 8), true, ((mkRat (222331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 273, 300, 287, 276, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (67201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 275, 276, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (116699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 301, 13, 7, 38, 280], ⟨areaIndex (2, 3, 6), false, ((mkRat (112283) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 285, 17, 18, 297], ⟨areaIndex (2, 6, 8), true, ((mkRat (32501) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 2, 3, false⟩, [52, 36, 284, 291, 15, 23, 278], ⟨areaIndex (2, 3, 9), true, ((mkRat (129701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 292, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (107747) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [301, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (160201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 2, 293, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (216119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 283, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (142261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 281, 4, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (205161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [299, 43, 281, 4, 6], ⟨areaIndex (2, 3, 7), false, ((mkRat (300249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [282, 307, 302, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (226997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [296, 6, 299, 37, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (12457) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [312, 294, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (45159) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [23, 295, 30, 292, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (28571) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [27, 308, 18, 14, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (5929) 62500))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [310, 14, 314, 5, 305, 293, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (40379) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 303, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (29251) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [312, 318, 102, 22, 307, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (119569) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 293, 302, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (302021) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 309, 291, 18, 302, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (6207) 40000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [296, 36, 19, 321, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (164449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [313, 42, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (7179) 8000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [319, 318, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (329573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [298, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (364319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [314, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (193007) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [320, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (488021) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [317, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (77579) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [314, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (91659) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 319, 13, 318, 5, 327], ⟨areaIndex (0, 6, 8), true, ((mkRat (44473) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 304, 330, 318, 307, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (134417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 306, 307, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (58351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [43, 331, 13, 7, 38, 311], ⟨areaIndex (2, 3, 6), false, ((mkRat (56137) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 24, 285, 17, 18, 328], ⟨areaIndex (2, 6, 8), true, ((mkRat (5079) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 2, 3, false⟩, [52, 36, 316, 322, 15, 23, 309], ⟨areaIndex (2, 3, 9), true, ((mkRat (64853) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [57, 36, 35, 34, 59, 324, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (431009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [331, 7, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (320417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 2, 325, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (108107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [23, 5, 315, 4, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (14227) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 6, 312, 4, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (205181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [314, 337, 332, 6, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (227047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [341, 326, 34, 6, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (180679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [23, 327, 30, 324, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (142879) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [340, 13, 24, 337, 22, 102, 40], ⟨areaIndex (3, 4, 6), true, ((mkRat (202719) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [340, 14, 342, 5, 335, 325, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (201961) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [337, 18, 30, 104, 327, 15, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (98643) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 24, 6, 17, 37, 333, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (11701) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [341, 347, 102, 22, 337, 24, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (59789) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 325, 332, 9, 34, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (18879) 62500))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [15, 36, 339, 322, 18, 332, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (7759) 50000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [296, 36, 19, 350, 18, 34, 54], ⟨areaIndex (1, 7, 9), true, ((mkRat (3289) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [348, 40, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (334461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [348, 347, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (82397) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [329, 6, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (364419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [342, 6, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (386057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [349, 14, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (7626) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [345, 27, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (387961) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [342, 32, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (366679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [39, 24, 105, 347, 356, 343, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (19671) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 348, 13, 347, 5, 356], ⟨areaIndex (0, 6, 8), true, ((mkRat (222379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [41, 334, 360, 347, 337, 23, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (67213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [41, 27, 14, 336, 6, 340, 56], ⟨areaIndex (3, 4, 9), false, ((mkRat (9781) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 27, 14, 336, 337, 23, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (3647) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 8, false⟩, [48, 24, 285, 17, 338, 41, 354], ⟨areaIndex (0, 6, 8), false, ((mkRat (536933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [57, 36, 35, 34, 296, 346, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (454261) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 353 (0, 2, 7) true, [((mkRat (-82397) 250000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 5 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 337 (0, 3, 7) true, [((mkRat (-320417) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 323 (0, 1, 3) false, [((mkRat (7179) 8000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 23 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 357 (2, 4, 8) false, [((mkRat (-387961) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 8) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 296 (1, 2, 4) true, [((mkRat (-425997) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 358 (3, 4, 8) false, [((mkRat (-1366679) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 344 (3, 4, 6) true, [((mkRat (797281) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 285 (1, 4, 6) false, [((mkRat (-239997) 1000000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 347 (0, 2, 6) true, [((mkRat (-11701) 100000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 352 (0, 2, 6) true, [((mkRat (334461) 1000000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 361 (3, 6, 7) false, [((mkRat (-67213) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 363 (3, 7, 9) true, [((mkRat (-3647) 31250), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 342 (3, 4, 9) false, [((mkRat (-1180679) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 34 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 13 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 24 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 27 (2, 8, 9) true, [((mkRat (-93) 1000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 355 (0, 4, 9) false, [((mkRat (-386057) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 351 (1, 7, 9) true, [((mkRat (-3289) 20000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 365 (1, 2, 9) true, [((mkRat (-454261) 1000000), []), (-1, [0, 1]), (1, [0, 12]), (1, [1, 13])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (1509) 2500)), ⟨.record 30, (mkRat (93) 1000)⟩, ⟨.record 33, (mkRat (279) 1000)⟩, ⟨.record 354, (mkRat (364419) 1000000)⟩, ⟨.record 337, (mkRat (320417) 1000000)⟩, ⟨.record 55, (mkRat (11500019431) 25000000000)⟩, ⟨.record 6, (mkRat (189421607373) 200000000000)⟩, ⟨.record 45, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 42, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-206410689) 100000000), []), ((mkRat (206410689) 100000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-206410689) 100000000), [3, 9]), ((mkRat (206410689) 100000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (283) 500), (mkRat (427) 1250), (mkRat (3049) 10000)), ⟨.record 337, (mkRat (320417) 1000000)⟩, ⟨.record 363, (mkRat (3647) 31250)⟩, ⟨.record 34, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (189421607373) 200000000000)⟩, ⟨.record 94, (mkRat (74173) 100000)⟩, ⟨.record 355, (mkRat (386057) 1000000)⟩, ⟨.record 362, (mkRat (9781) 25000)⟩⟩, true, ⟨.record 42, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-335106857373) 200000000000), []), ((mkRat (335106857373) 200000000000), [2, 3]), ((mkRat (-335106857373) 200000000000), [2, 12]), ((mkRat (-15468474559) 15625000000), [3, 13]), ((mkRat (15468474559) 15625000000), [12]), ((mkRat (335106857373) 200000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (3049) 10000), (mkRat (887) 2000), (mkRat (2641) 5000)), ⟨.record 13, (mkRat (93) 1000)⟩, ⟨.record 359, (mkRat (19671) 100000)⟩, ⟨.record 33, (mkRat (279) 1000)⟩, ⟨.record 105, (mkRat (70511) 250000)⟩, ⟨.record 364, (mkRat (536933) 1000000)⟩, ⟨.record 354, (mkRat (364419) 1000000)⟩, ⟨.record 100, (mkRat (71623) 125000)⟩⟩, true, ⟨.record 98, (mkRat (152547) 250000)⟩⟩, [((mkRat (40742689) 25000000), [3, 7]), ((mkRat (-152547) 250000), [3, 11]), ((mkRat (-40742689) 25000000), [6]), ((mkRat (40742689) 25000000), [6, 11]), ((mkRat (-40742689) 25000000), [7, 10]), ((mkRat (152547) 250000), [10])]⟩,
    ⟨.endpoint 14 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 98 (0, 4, 6) false, [((mkRat (152547) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 15 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (134391) 250000))⟩,
    ⟨1, 9, true, ((mkRat (369397) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (347) 500))⟩,
    ⟨2, 11, true, ((mkRat (31113) 40000))⟩,
    ⟨3, 9, true, ((mkRat (401409) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (7179) 8000))⟩,
    ⟨5, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (20727) 200000))⟩,
    ⟨6, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (122899) 250000))⟩,
    ⟨8, 11, true, ((mkRat (203083) 250000))⟩,
    ⟨9, 0, false, ((mkRat (700383) 1000000))⟩,
    ⟨10, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨11, 10, true, ((mkRat (512981) 1000000))⟩,
    ⟨12, 9, false, ((mkRat (609031) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (569729) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (881001) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (144697) 500000))⟩,
    ⟨15, 7, true, ((mkRat (32789) 250000))⟩,
    ⟨16, 7, false, ((mkRat (481933) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (91713) 125000))⟩,
    ⟨18, 12, false, ((mkRat (768811) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (869677) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (108937) 250000))⟩,
    ⟨20, 13, true, ((mkRat (134209) 250000))⟩,
    ⟨21, 13, true, ((mkRat (546821) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (80009) 250000))⟩,
    ⟨22, 7, false, ((mkRat (227693) 500000))⟩,
    ⟨23, 6, false, ((mkRat (14237) 20000))⟩,
    ⟨24, 12, false, ((mkRat (758187) 1000000))⟩,
    ⟨25, 12, true, ((mkRat (221363) 500000))⟩,
    ⟨26, 13, true, ((mkRat (568043) 1000000))⟩,
    ⟨27, 13, true, ((mkRat (570807) 1000000))⟩,
    ⟨28, 2, false, ((mkRat (45409) 200000))⟩,
    ⟨28, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨29, 9, true, ((mkRat (26429) 62500))⟩,
    ⟨30, 8, true, ((mkRat (800217) 1000000))⟩,
    ⟨31, 13, true, ((mkRat (660711) 1000000))⟩,
    ⟨32, 7, false, ((mkRat (23401) 62500))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (8299) 62500))⟩,
    ⟨6, 1, false, ((mkRat (875283) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (205027) 250000))⟩,
    ⟨9, 0, false, ((mkRat (692537) 1000000))⟩,
    ⟨10, 8, true, ((mkRat (826509) 1000000))⟩,
    ⟨10, 10, false, ((mkRat (163153) 200000))⟩,
    ⟨12, 9, false, ((mkRat (591497) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (123241) 200000))⟩,
    ⟨12, 11, true, ((mkRat (416989) 500000))⟩,
    ⟨15, 7, true, ((mkRat (66841) 500000))⟩,
    ⟨19, 13, false, ((mkRat (863833) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (466317) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (43003) 125000))⟩,
    ⟨33, 12, true, ((mkRat (500133) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (695557) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (742959) 1000000))⟩,
    ⟨34, 6, false, ((mkRat (139001) 200000))⟩,
    ⟨28, 2, false, ((mkRat (40213) 200000))⟩,
    ⟨29, 9, true, ((mkRat (439193) 1000000))⟩,
    ⟨31, 13, true, ((mkRat (677809) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (106251) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (8393) 62500))⟩,
    ⟨6, 1, false, ((mkRat (851147) 1000000))⟩,
    ⟨35, 0, true, ((mkRat (227877) 500000))⟩,
    ⟨35, 1, false, ((mkRat (420713) 500000))⟩,
    ⟨8, 11, true, ((mkRat (838689) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (84451) 125000))⟩,
    ⟨10, 8, true, ((mkRat (174541) 200000))⟩,
    ⟨10, 10, false, ((mkRat (161669) 200000))⟩,
    ⟨12, 9, false, ((mkRat (586089) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (126357) 200000))⟩,
    ⟨12, 11, true, ((mkRat (865907) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (139061) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (86203) 100000))⟩,
    ⟨22, 6, true, ((mkRat (73149) 200000))⟩,
    ⟨22, 7, false, ((mkRat (72037) 200000))⟩,
    ⟨33, 12, true, ((mkRat (521229) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (331459) 500000))⟩,
    ⟨24, 12, false, ((mkRat (181501) 250000))⟩,
    ⟨28, 2, false, ((mkRat (199677) 1000000))⟩,
    ⟨28, 3, false, ((mkRat (224783) 1000000))⟩,
    ⟨29, 9, true, ((mkRat (452323) 1000000))⟩,
    ⟨31, 13, true, ((mkRat (137709) 200000))⟩],
    [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (452323) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))]⟩⟩

def ppmp_node_rpmmppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3345761257) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-135894674823) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-56956307029) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-32745931051) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-2554741189) 100000000000)),
    .box (0, 6, 9) true ((mkRat (1932771943) 200000000000)),
    .box (0, 7, 9) true ((mkRat (-175393705869) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-45140595029) 125000000000)),
    .box (1, 3, 9) true ((mkRat (-261006039199) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-81129072487) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-4207809393) 20000000000)),
    .box (1, 6, 9) true ((mkRat (-33738869649) 250000000000)),
    .box (1, 7, 9) true ((mkRat (-14487520859) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-20877890887) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-38909999491) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-4505211599) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (8165633389) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-73745024361) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-81282027991) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-37352295497) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-34918750407) 200000000000)),
    .box (4, 6, 9) true ((mkRat (-10642252213) 200000000000)),
    .box (6, 7, 9) true ((mkRat (-6829284947) 125000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (79073319) 250000000))),
    (.floor (0, 1, 3) false, ((mkRat (227877) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (39773879457) 100000000000))),
    (.floor (0, 1, 8) false, ((mkRat (28793854089) 100000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (347) 500))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 2, 9) true, ((mkRat (47785023) 100000000))),
    (.floor (0, 3, 4) true, ((mkRat (955116004909) 1000000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 9) true, ((mkRat (135894674823) 250000000000))),
    (.floor (0, 4, 7) false, ((mkRat (740962156313) 1000000000000))),
    (.floor (0, 4, 8) false, ((mkRat (203501) 500000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (98197013367) 200000000000))),
    (.floor (1, 4, 6) false, ((mkRat (20125284483) 125000000000))),
    (.floor (1, 4, 7) false, ((mkRat (36889980979) 125000000000))),
    (.floor (1, 4, 8) false, ((mkRat (8251762049) 62500000000))),
    (.floor (1, 4, 9) false, ((mkRat (63589010671) 500000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (310200811689) 1000000000000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (18983149133) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (84006709701) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (420713) 500000))),
    (.cap (0, 2, 7) true .box, ((mkRat (246575261457) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (420713) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (61608235357) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (98672644209) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (186574442393) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (58703653061) 62500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (142845822689) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (172655943) 500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (280194243089) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (306740907) 500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (413174600963) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (622808332849) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (165353000507) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (545017230473) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (109403886339) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (13055050407) 31250000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (32071129809) 200000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (63684580911) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (19813782699) 31250000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (674057) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (12981297333) 31250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (602437769693) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (369165515589) 1000000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [41, 29, 15], ⟨areaIndex (0, 2, 9), false, ((mkRat (327713) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [32, 11, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (364789) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 32, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (746873) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [47, 17, 19], ⟨areaIndex (2, 3, 6), false, ((mkRat (9957) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [27, 17, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (173501) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [48, 27, 17], ⟨areaIndex (1, 4, 6), false, ((mkRat (374389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [26, 64, 30, 5, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (155057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [26, 20, 30, 16, 57], ⟨areaIndex (1, 3, 7), true, ((mkRat (44977) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 12, 33, 10, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (102733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [26, 33, 28, 30, 60], ⟨areaIndex (2, 7, 8), true, ((mkRat (13191) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [29, 4, 18, 15, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (10853) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [69, 15, 29, 64, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (3911) 40000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [27, 1, 17, 9, 68, 38, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (60947) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [19, 6, 17, 9, 66, 37, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (187039) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [67, 14, 27, 3, 17, 12, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (140089) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [71, 15, 34, 64, 31, 13, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (43687) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [9, 17, 6, 19, 38, 68, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (216547) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [71, 79, 12, 19, 10, 77, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (38869) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 27, 9, 17, 37, 66, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (171829) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [71, 81, 12, 25, 10, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (26409) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [22, 29, 34, 18, 24, 72, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (161357) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 8 9), [29, 10, 15, 26, 8, 30, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (93931) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 4 6), [27, 70, 77, 26, 17, 71, 48], ⟨areaIndex (3, 6, 7), true, ((mkRat (29479) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 13, 84, 64, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (323529) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [16, 36, 69, 83, 18, 84, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (35123) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [67, 36, 23, 87, 18, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (34229) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [82, 81, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (198437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [78, 9, 65], ⟨areaIndex (0, 4, 9), true, ((mkRat (382991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [85, 75, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (33281) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [74, 11, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (734353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [86, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (509529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 77], ⟨areaIndex (1, 2, 4), true, ((mkRat (233089) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [82, 17, 80], ⟨areaIndex (1, 2, 7), true, ((mkRat (41939) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [88, 73, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (14907) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [39, 27, 76, 81, 91, 26, 71], ⟨areaIndex (3, 6, 7), true, ((mkRat (17809) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, true⟩, [40, 82, 14, 81, 6, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (389051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 82, 14, 81, 4, 18, 96], ⟨areaIndex (1, 6, 8), true, ((mkRat (394039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 2, 3, true⟩, [40, 82, 14, 81, 38, 56], ⟨areaIndex (2, 3, 6), false, ((mkRat (133661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [41, 29, 15, 8, 5, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (716379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 7, true⟩, [41, 29, 15, 8, 89, 46], ⟨areaIndex (0, 7, 9), false, ((mkRat (256241) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 2, true⟩, [41, 29, 15, 8, 0, 50], ⟨areaIndex (1, 2, 9), false, ((mkRat (152181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [41, 29, 15, 8, 2, 94, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (15641) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 8, 91, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (23901) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 8, 92, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (98303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [48, 27, 77, 17, 1, 38, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (24379) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 35, 34, 6, 89, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (546577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 35, 34, 9, 91, 92], ⟨areaIndex (0, 3, 9), true, ((mkRat (590737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 35, 34, 94, 95, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (125089) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 35, 34, 77, 80, 99], ⟨areaIndex (1, 6, 9), true, ((mkRat (133137) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 7, 3, 2, 1), false, ((mkRat (38) 125), (mkRat (38) 125), (mkRat (66) 125)), ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 8) true .box), ((mkRat (68492705427) 200000000000))⟩, ⟨.seed (.cost (1, 2, 8) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 2, 7) true .box), ((mkRat (306740907) 500000000))⟩⟩) ⟨areaIndex (1, 7, 8), areaIndex (1, 2, 8), areaIndex (2, 7, 8), (mkRat (685507093) 500000000)⟩, [96, 50], ⟨areaIndex (2, 7, 8), true, ((mkRat (148053) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 108, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (732577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [97, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (357367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [106, 109, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (19551) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 110, 73], ⟨areaIndex (1, 2, 8), true, ((mkRat (350943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 116, 112, 16, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (173733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [78, 114, 105, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (30813) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [94, 12, 58, 37, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (148041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [26, 93, 30, 89, 43], ⟨areaIndex (2, 7, 8), true, ((mkRat (85429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [29, 4, 116, 15, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (109401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [117, 15, 29, 115, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (52819) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [94, 14, 27, 3, 17, 12, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (302653) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [118, 15, 34, 115, 105, 13, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (101013) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [118, 0, 12, 16, 114, 94, 42], ⟨areaIndex (1, 2, 7), true, ((mkRat (14307) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [118, 79, 12, 19, 114, 123, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (233783) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 27, 9, 17, 37, 100, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (44521) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [118, 127, 12, 25, 114, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (37039) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [124, 127, 90, 25, 109, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (25673) 200000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [119, 29, 34, 116, 104, 120, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (22167) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [125, 35, 120, 104, 116, 34, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (123009) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 13, 105, 115, 34, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (410149) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 13, 105, 115, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (174453) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [16, 36, 117, 130, 116, 105, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (85051) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [94, 36, 23, 134, 116, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (48619) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [128, 127, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (10481) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [132, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (54049) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [124, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (440763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [122, 109, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (1263) 1600))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [133, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (267453) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 123], ⟨areaIndex (1, 2, 4), true, ((mkRat (488653) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [128, 17, 126], ⟨areaIndex (1, 2, 7), true, ((mkRat (474939) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 110, 121], ⟨areaIndex (1, 2, 8), true, ((mkRat (702757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [135, 121, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (396877) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [131, 29, 35], ⟨areaIndex (2, 4, 8), true, ((mkRat (216009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [39, 27, 98, 127, 114, 26, 118], ⟨areaIndex (3, 6, 7), true, ((mkRat (38677) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 128, 14, 127, 4, 143, 144], ⟨areaIndex (1, 6, 8), true, ((mkRat (81101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 2, 3, true⟩, [40, 128, 14, 127, 38, 56], ⟨areaIndex (2, 3, 6), false, ((mkRat (33391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 7, true⟩, [41, 29, 15, 108, 136, 46], ⟨areaIndex (0, 7, 9), false, ((mkRat (51001) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 8, true⟩, [41, 29, 15, 108, 4, 143], ⟨areaIndex (1, 8, 9), true, ((mkRat (54749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 108, 114, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (122219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 108, 139, 117], ⟨areaIndex (3, 8, 9), true, ((mkRat (106449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [41, 29, 15, 108, 137, 145], ⟨areaIndex (4, 8, 9), true, ((mkRat (4777) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 4, 7, false⟩, [103, 129, 111, 17, 53, 58, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (7878) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 153, 34, 6, 136, 113], ⟨areaIndex (0, 2, 9), true, ((mkRat (567393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 153, 34, 9, 114, 139], ⟨areaIndex (0, 3, 9), true, ((mkRat (308391) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 153, 34, 141, 142, 143], ⟨areaIndex (1, 2, 9), true, ((mkRat (107157) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 153, 34, 123, 126, 147], ⟨areaIndex (1, 6, 9), true, ((mkRat (36799) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 155, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (753393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [146, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (369603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [152, 156, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (816231) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 157, 150], ⟨areaIndex (1, 2, 8), true, ((mkRat (738283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [159, 14, 127, 140, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (335239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 163, 107, 137, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (399731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 162, 120, 16, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (94811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 9⟩), [26, 157, 134, 16, 49], ⟨areaIndex (2, 3, 9), true, ((mkRat (7929) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [124, 160, 151, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (13359) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [167, 138, 34, 9, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (54987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [29, 4, 162, 15, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (7089) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [165, 140, 30, 159, 44], ⟨areaIndex (2, 7, 8), true, ((mkRat (36767) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [165, 15, 29, 161, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (111173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [166, 138, 168, 155, 101], ⟨areaIndex (2, 4, 9), true, ((mkRat (271773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [172, 15, 29, 138, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (101103) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [141, 14, 27, 3, 17, 12, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (306891) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [167, 79, 12, 19, 160, 174, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (243671) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 27, 9, 17, 37, 148, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (44527) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [167, 176, 12, 25, 160, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (153053) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [168, 176, 138, 25, 156, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (34879) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 29, 168, 159, 138, 165, 101], ⟨areaIndex (2, 4, 8), true, ((mkRat (117993) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 2 3 8), [5, 173, 165, 138, 159, 168, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (138651) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 137, 151, 161, 34, 149], ⟨areaIndex (3, 4, 8), true, ((mkRat (213311) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 137, 151, 161, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (22573) 62500))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [16, 36, 165, 135, 162, 151, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (92563) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [141, 36, 23, 183, 162, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (205541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [177, 176, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (424161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [40, 176, 14], ⟨areaIndex (2, 6, 7), false, ((mkRat (222043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [181, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (89773) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [168, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (91737) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [171, 156, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (164191) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [182, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (17099) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 174], ⟨areaIndex (1, 2, 4), true, ((mkRat (492891) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [179, 191, 50], ⟨areaIndex (1, 4, 8), true, ((mkRat (138513) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [177, 17, 175], ⟨areaIndex (1, 2, 7), true, ((mkRat (122431) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 157, 169], ⟨areaIndex (1, 2, 8), true, ((mkRat (742209) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [184, 169, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (82393) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 186, 154], ⟨areaIndex (2, 4, 7), false, ((mkRat (126647) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [39, 27, 164, 176, 160, 26, 167], ⟨areaIndex (3, 6, 7), true, ((mkRat (160441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 177, 14, 176, 4, 194, 195], ⟨areaIndex (1, 6, 8), true, ((mkRat (523) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 8, true⟩, [41, 29, 15, 155, 4, 194], ⟨areaIndex (1, 8, 9), true, ((mkRat (56929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 155, 160, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (30893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 155, 189, 165], ⟨areaIndex (3, 8, 9), true, ((mkRat (22339) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [41, 29, 15, 155, 187, 179], ⟨areaIndex (4, 8, 9), true, ((mkRat (101777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 8, false⟩, [48, 27, 174, 17, 50, 192], ⟨areaIndex (1, 6, 8), false, ((mkRat (529087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 4, 7, false⟩, [103, 178, 158, 17, 53, 196, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (502063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 202, 34, 6, 185, 159], ⟨areaIndex (0, 2, 9), true, ((mkRat (287539) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 202, 34, 9, 160, 189], ⟨areaIndex (0, 3, 9), true, ((mkRat (630809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 202, 34, 191, 193, 194], ⟨areaIndex (1, 2, 9), true, ((mkRat (554127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 202, 34, 174, 175, 198], ⟨areaIndex (1, 6, 9), true, ((mkRat (151807) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 205, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (380539) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [197, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (46917) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [201, 206, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (52219) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 207, 199], ⟨areaIndex (1, 2, 8), true, ((mkRat (152197) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [180, 29, 202], ⟨areaIndex (2, 4, 8), true, ((mkRat (472079) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [168, 201, 202], ⟨areaIndex (3, 4, 8), true, ((mkRat (21671) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [206, 2, 188, 1, 42], ⟨areaIndex (0, 1, 9), true, ((mkRat (271587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [209, 14, 176, 190, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (341143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 216, 107, 187, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (50991) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 212, 170, 16, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (39793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 9⟩), [26, 207, 183, 16, 49], ⟨areaIndex (2, 3, 9), true, ((mkRat (84097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [168, 210, 200, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (279991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [191, 187, 59, 37, 39], ⟨areaIndex (1, 4, 8), true, ((mkRat (70639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [220, 188, 34, 9, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (231303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [218, 190, 30, 209, 44], ⟨areaIndex (2, 7, 8), true, ((mkRat (96287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [218, 15, 29, 211, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (3573) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [29, 215, 207, 15, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (58581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [219, 188, 222, 205, 101], ⟨areaIndex (2, 4, 9), true, ((mkRat (293371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [226, 15, 29, 188, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (106711) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [191, 14, 27, 3, 17, 12, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (307691) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [210, 212, 30, 0, 190, 16, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (100271) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [220, 79, 12, 19, 210, 228, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (124287) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [214, 17, 213, 19, 218, 228, 203], ⟨areaIndex (2, 3, 4), true, ((mkRat (274871) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [220, 176, 12, 25, 210, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (38977) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [222, 176, 188, 25, 206, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (72291) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 29, 222, 209, 188, 218, 101], ⟨areaIndex (2, 4, 8), true, ((mkRat (497121) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [209, 222, 29, 9, 15, 231, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (443113) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 187, 200, 211, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (184247) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [16, 36, 218, 184, 212, 200, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (48647) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [191, 36, 221, 237, 212, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (106891) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [232, 176, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (53377) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [235, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (116339) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [222, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (11751) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [224, 206, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (167629) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [236, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (277247) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 228], ⟨areaIndex (1, 2, 4), true, ((mkRat (493691) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [234, 244, 50], ⟨areaIndex (1, 4, 8), true, ((mkRat (82231) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 207, 225], ⟨areaIndex (1, 2, 8), true, ((mkRat (764289) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [238, 225, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (52993) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 186, 204], ⟨areaIndex (2, 4, 7), false, ((mkRat (315553) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [222, 224, 227], ⟨areaIndex (3, 4, 8), true, ((mkRat (9047) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [39, 27, 217, 176, 210, 26, 220], ⟨areaIndex (3, 6, 7), true, ((mkRat (81893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [39, 27, 217, 176, 242, 218, 249], ⟨areaIndex (3, 6, 8), true, ((mkRat (161623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 232, 14, 176, 4, 246, 247], ⟨areaIndex (1, 6, 8), true, ((mkRat (42689) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 205, 210, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (24841) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 205, 242, 218], ⟨areaIndex (3, 8, 9), true, ((mkRat (28657) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 27, 228, 17, 246, 234], ⟨areaIndex (2, 6, 8), true, ((mkRat (104669) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 8, false⟩, [50, 255, 252, 17, 50], ⟨areaIndex (1, 6, 8), false, ((mkRat (131003) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [50, 255, 252, 17, 16, 218], ⟨areaIndex (2, 3, 6), true, ((mkRat (9307) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 4, 7, false⟩, [103, 233, 208, 17, 53, 248, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (500031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 227, 34, 6, 239, 209], ⟨areaIndex (0, 2, 9), true, ((mkRat (578431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 227, 34, 9, 210, 242], ⟨areaIndex (0, 3, 9), true, ((mkRat (19937) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 227, 34, 244, 229, 246], ⟨areaIndex (1, 2, 9), true, ((mkRat (22563) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 227, 34, 228, 230, 252], ⟨areaIndex (1, 6, 9), true, ((mkRat (77097) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 259, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (764431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [250, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (378681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [254, 260, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (211403) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [257, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (27907) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 261, 225], ⟨areaIndex (1, 2, 8), true, ((mkRat (774237) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [222, 254, 227], ⟨areaIndex (3, 4, 8), true, ((mkRat (226321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [265, 2, 240, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (147469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [260, 2, 241, 1, 42], ⟨areaIndex (0, 1, 9), true, ((mkRat (138757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [263, 14, 176, 243, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (172211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 271, 107, 240, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (1292) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 243, 264, 240, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (756617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 8⟩), [218, 244, 234, 266, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (286753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 267, 223, 266, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (20497) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 9⟩), [26, 261, 237, 266, 49], ⟨areaIndex (2, 3, 9), true, ((mkRat (174027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [234, 17, 27, 267, 48], ⟨areaIndex (2, 6, 8), true, ((mkRat (210989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [222, 264, 253, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (35983) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [278, 241, 34, 9, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (59657) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [277, 19, 251, 17, 256], ⟨areaIndex (2, 3, 6), true, ((mkRat (47407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [275, 243, 30, 263, 44], ⟨areaIndex (2, 7, 8), true, ((mkRat (4951) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [275, 15, 29, 265, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (116117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [29, 270, 261, 15, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (23883) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [276, 241, 279, 259, 101], ⟨areaIndex (2, 4, 9), true, ((mkRat (306861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [284, 15, 29, 241, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (27559) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [244, 14, 27, 3, 17, 273, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (155397) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [274, 15, 279, 263, 276, 240, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (310939) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [264, 267, 30, 0, 243, 266, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (102339) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [278, 79, 273, 19, 264, 286, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (254017) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [268, 17, 234, 19, 275, 286, 256], ⟨areaIndex (2, 3, 4), true, ((mkRat (290129) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [278, 176, 273, 280, 264, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (40129) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [279, 176, 241, 280, 260, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (148519) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 29, 279, 263, 241, 275, 101], ⟨areaIndex (2, 4, 8), true, ((mkRat (256557) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [263, 279, 29, 9, 15, 290, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (91001) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 240, 253, 265, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (186963) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [266, 36, 275, 238, 267, 253, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (40141) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [244, 36, 245, 296, 267, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (111953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [291, 176, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (53953) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [294, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (7457) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [279, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (95473) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [282, 260, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (847101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [295, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (279963) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [280, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (140407) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 286], ⟨areaIndex (1, 2, 4), true, ((mkRat (248397) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [293, 304, 50], ⟨areaIndex (1, 4, 8), true, ((mkRat (91779) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [292, 103, 17], ⟨areaIndex (1, 6, 9), false, ((mkRat (73441) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 261, 283], ⟨areaIndex (1, 2, 8), true, ((mkRat (77649) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [297, 283, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (436321) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 186, 258], ⟨areaIndex (2, 4, 7), false, ((mkRat (314537) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [287, 29, 285], ⟨areaIndex (2, 4, 8), true, ((mkRat (20567) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [39, 27, 272, 176, 260, 276, 279], ⟨areaIndex (3, 6, 9), true, ((mkRat (11949) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [40, 291, 14, 176, 259, 295], ⟨areaIndex (0, 6, 9), true, ((mkRat (24413) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 291, 14, 176, 269, 307, 308], ⟨areaIndex (1, 6, 8), true, ((mkRat (436813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 259, 264, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (4983) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 259, 301, 275], ⟨areaIndex (3, 8, 9), true, ((mkRat (116281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [63, 292, 312, 176, 264, 26, 314], ⟨areaIndex (3, 6, 7), true, ((mkRat (33263) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 9, false⟩, [48, 27, 286, 17, 270, 63, 300], ⟨areaIndex (0, 6, 9), false, ((mkRat (62521) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 27, 286, 17, 307, 310], ⟨areaIndex (2, 6, 8), true, ((mkRat (214193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [50, 318, 313, 17, 303, 275], ⟨areaIndex (2, 3, 6), true, ((mkRat (5991) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 4, 7, false⟩, [103, 292, 262, 17, 53, 309, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (498249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 285, 34, 6, 298, 263], ⟨areaIndex (0, 2, 9), true, ((mkRat (290781) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 285, 34, 9, 264, 301], ⟨areaIndex (0, 3, 9), true, ((mkRat (6419) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 285, 34, 304, 288, 307], ⟨areaIndex (1, 2, 9), true, ((mkRat (71463) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 285, 34, 286, 289, 313], ⟨areaIndex (1, 6, 9), true, ((mkRat (31437) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 321, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (383781) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [316, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (38121) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [315, 322, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (851181) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [319, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (4404) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 323, 283], ⟨areaIndex (1, 2, 8), true, ((mkRat (784119) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [279, 315, 285], ⟨areaIndex (3, 4, 8), true, ((mkRat (93029) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [327, 2, 299, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (300961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [322, 2, 300, 1, 42], ⟨areaIndex (0, 1, 9), true, ((mkRat (28127) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [325, 14, 176, 302, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (173487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 333, 107, 299, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (417607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 302, 326, 299, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (7683) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 8⟩), [275, 304, 310, 328, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (298603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 329, 281, 328, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (104927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 9⟩), [26, 323, 296, 328, 49], ⟨areaIndex (2, 3, 9), true, ((mkRat (178877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [279, 326, 314, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (18317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [339, 300, 34, 9, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (243519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [292, 19, 311, 17, 306], ⟨areaIndex (2, 3, 6), true, ((mkRat (98139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [337, 302, 30, 325, 44], ⟨areaIndex (2, 7, 8), true, ((mkRat (202477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [337, 15, 29, 327, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (14659) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [29, 332, 323, 15, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (12103) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [338, 300, 340, 321, 101], ⟨areaIndex (2, 4, 9), true, ((mkRat (158443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [345, 15, 29, 300, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (56349) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [304, 14, 27, 3, 17, 335, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (156791) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [336, 15, 340, 325, 338, 299, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (160823) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [326, 329, 30, 0, 302, 328, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (52113) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [339, 79, 335, 19, 326, 347, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (258139) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [339, 176, 335, 341, 326, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (165411) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [340, 176, 300, 341, 322, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (152087) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 29, 340, 325, 300, 337, 101], ⟨areaIndex (2, 4, 8), true, ((mkRat (131187) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [101, 320, 340, 14, 300, 316, 9], ⟨areaIndex (6, 7, 9), false, ((mkRat (133437) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 299, 314, 327, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (37753) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [328, 36, 337, 297, 329, 314, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (206687) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [304, 36, 305, 356, 329, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (58253) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [351, 176, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (436519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [330, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (121847) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [340, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (30141) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [343, 322, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (213043) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 317, 354], ⟨areaIndex (0, 7, 9), false, ((mkRat (486479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [355, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (56353) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [341, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (284139) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 347], ⟨areaIndex (1, 2, 4), true, ((mkRat (249791) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [353, 365, 50], ⟨areaIndex (1, 4, 8), true, ((mkRat (9899) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [348, 365, 103], ⟨areaIndex (1, 4, 9), true, ((mkRat (26563) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [352, 103, 17], ⟨areaIndex (1, 6, 9), false, ((mkRat (363637) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 323, 344], ⟨areaIndex (1, 2, 8), true, ((mkRat (392867) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [357, 344, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (223521) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 186, 320], ⟨areaIndex (2, 4, 7), false, ((mkRat (156823) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [348, 29, 346], ⟨areaIndex (2, 4, 8), true, ((mkRat (32959) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [39, 27, 334, 176, 322, 338, 340], ⟨areaIndex (3, 6, 9), true, ((mkRat (30467) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [40, 351, 14, 176, 321, 355], ⟨areaIndex (0, 6, 9), true, ((mkRat (246023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 351, 14, 176, 331, 369, 370], ⟨areaIndex (1, 6, 8), true, ((mkRat (22257) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 321, 326, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (62427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 321, 361, 337], ⟨areaIndex (3, 8, 9), true, ((mkRat (58691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [63, 352, 374, 176, 326, 26, 376], ⟨areaIndex (3, 6, 7), true, ((mkRat (168533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 9, false⟩, [48, 27, 347, 17, 332, 63, 360], ⟨areaIndex (0, 6, 9), false, ((mkRat (31117) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 27, 347, 17, 369, 372], ⟨areaIndex (2, 6, 8), true, ((mkRat (217913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [50, 380, 375, 17, 364, 337], ⟨areaIndex (2, 3, 6), true, ((mkRat (49273) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 4, 7, false⟩, [103, 352, 324, 17, 53, 371, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (496691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 346, 34, 6, 358, 325], ⟨areaIndex (0, 2, 9), true, ((mkRat (584779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 346, 34, 9, 326, 361], ⟨areaIndex (0, 3, 9), true, ((mkRat (40277) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 346, 34, 365, 349, 369], ⟨areaIndex (1, 2, 9), true, ((mkRat (578247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 346, 34, 347, 350, 375], ⟨areaIndex (1, 6, 9), true, ((mkRat (63843) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 383, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (770779) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [378, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (95857) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [377, 384, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (427407) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [381, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (142273) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 385, 344], ⟨areaIndex (1, 2, 8), true, ((mkRat (792277) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [340, 377, 346], ⟨areaIndex (3, 4, 8), true, ((mkRat (473599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [389, 2, 359, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (38249) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [384, 2, 360, 1, 42], ⟨areaIndex (0, 1, 9), true, ((mkRat (283771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [388, 393, 1, 363, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (10027) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [387, 14, 176, 363, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (174441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 396, 107, 359, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (210443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 363, 388, 359, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (194323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 391, 342, 390, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (214017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 9⟩), [26, 385, 356, 390, 49], ⟨areaIndex (2, 3, 9), true, ((mkRat (45881) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [340, 388, 376, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (296801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [401, 360, 34, 9, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (3087) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [352, 19, 373, 17, 368], ⟨areaIndex (2, 3, 6), true, ((mkRat (101231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [399, 363, 30, 387, 44], ⟨areaIndex (2, 7, 8), true, ((mkRat (51531) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [399, 15, 29, 389, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (59067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [29, 394, 385, 15, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (122313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [400, 360, 402, 383, 101], ⟨areaIndex (2, 4, 9), true, ((mkRat (162569) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [407, 15, 29, 360, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (114563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [376, 360, 34, 384, 362], ⟨areaIndex (3, 4, 9), true, ((mkRat (49393) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [365, 14, 27, 395, 17, 398, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (158217) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [388, 391, 30, 0, 363, 390, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (529061) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 7 9), [34, 0, 355, 365, 360, 411, 103], ⟨areaIndex (0, 4, 7), true, ((mkRat (388653) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [401, 79, 412, 19, 388, 410, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (261623) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [401, 176, 412, 403, 388, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (169629) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [409, 176, 360, 403, 384, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (38737) 250000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 29, 409, 387, 360, 399, 101], ⟨areaIndex (2, 4, 8), true, ((mkRat (66723) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [390, 408, 399, 367, 391, 409, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (3311) 10000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [101, 382, 409, 14, 360, 378, 9], ⟨areaIndex (6, 7, 9), false, ((mkRat (131699) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 359, 376, 389, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (190207) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [390, 36, 399, 357, 391, 376, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (211971) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [365, 36, 366, 420, 391, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (240497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [414, 176, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (440737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [392, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (247921) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [409, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (242851) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [405, 384, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (427783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 379, 418], ⟨areaIndex (0, 7, 9), false, ((mkRat (15049) 31250))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [419, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (283207) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [403, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (287231) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 410], ⟨areaIndex (1, 2, 4), true, ((mkRat (251217) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [416, 429, 50], ⟨areaIndex (1, 4, 8), true, ((mkRat (52467) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [417, 429, 103], ⟨areaIndex (1, 4, 9), true, ((mkRat (22481) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [415, 103, 17], ⟨areaIndex (1, 6, 9), false, ((mkRat (45097) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 385, 406], ⟨areaIndex (1, 2, 8), true, ((mkRat (19839) 25000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [421, 406, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (45581) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 186, 382], ⟨areaIndex (2, 4, 7), false, ((mkRat (312867) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [417, 29, 408], ⟨areaIndex (2, 4, 8), true, ((mkRat (538663) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [409, 405, 408], ⟨areaIndex (3, 4, 8), true, ((mkRat (239831) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 408, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (300563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [39, 27, 397, 176, 425, 399, 437], ⟨areaIndex (3, 6, 8), true, ((mkRat (68231) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [39, 27, 397, 176, 384, 400, 409], ⟨areaIndex (3, 6, 9), true, ((mkRat (49579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [40, 414, 14, 176, 387, 427], ⟨areaIndex (0, 6, 8), true, ((mkRat (87481) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [40, 414, 14, 176, 383, 419], ⟨areaIndex (0, 6, 9), true, ((mkRat (247671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 414, 14, 176, 393, 433, 434], ⟨areaIndex (1, 6, 8), true, ((mkRat (28253) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 8, true⟩, [40, 414, 14, 176, 423, 436, 438], ⟨areaIndex (4, 6, 8), true, ((mkRat (206317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 3, true⟩, [41, 29, 15, 383, 1, 428, 52], ⟨areaIndex (1, 3, 9), false, ((mkRat (561887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 383, 388, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (1251) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 383, 425, 399], ⟨areaIndex (3, 8, 9), true, ((mkRat (118217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [63, 415, 442, 176, 388, 26, 446], ⟨areaIndex (3, 6, 7), true, ((mkRat (85191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [44, 439, 441, 107, 9, 423], ⟨areaIndex (0, 4, 6), true, ((mkRat (423057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 9, false⟩, [48, 27, 410, 17, 394, 63, 424], ⟨areaIndex (0, 6, 9), false, ((mkRat (310183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 27, 410, 17, 433, 436], ⟨areaIndex (2, 6, 8), true, ((mkRat (22109) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 8, false⟩, [50, 451, 443, 17, 50], ⟨areaIndex (1, 6, 8), false, ((mkRat (25613) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 7, false⟩, [103, 415, 386, 17, 49, 421], ⟨areaIndex (1, 6, 7), false, ((mkRat (163427) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 4, 7, false⟩, [103, 415, 386, 17, 53, 435, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (495381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 408, 34, 6, 422, 387], ⟨areaIndex (0, 2, 9), true, ((mkRat (293841) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 408, 34, 9, 388, 425], ⟨areaIndex (0, 3, 9), true, ((mkRat (161597) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 408, 34, 429, 411, 433], ⟨areaIndex (1, 2, 9), true, ((mkRat (584037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 408, 34, 410, 413, 443], ⟨areaIndex (1, 6, 9), true, ((mkRat (161701) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [27, 176, 449], ⟨areaIndex (0, 2, 4), true, ((mkRat (138833) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 455, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (386841) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [448, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (385277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [447, 456, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (171521) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 457, 406], ⟨areaIndex (1, 2, 8), true, ((mkRat (15987) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [462, 2, 423, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (77541) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [456, 2, 424, 1, 42], ⟨areaIndex (0, 1, 9), true, ((mkRat (71387) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [461, 464, 1, 427, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (404819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [460, 14, 176, 427, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (350471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 427, 461, 423, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (392351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 463, 404, 428, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (217683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 9⟩), [26, 457, 420, 428, 49], ⟨areaIndex (2, 3, 9), true, ((mkRat (9389) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [409, 461, 446, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (29961) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [471, 424, 34, 9, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (124751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [415, 19, 440, 17, 432], ⟨areaIndex (2, 3, 6), true, ((mkRat (103843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [469, 15, 29, 462, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (118847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [29, 465, 457, 15, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (123387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [470, 424, 472, 455, 101], ⟨areaIndex (2, 4, 9), true, ((mkRat (331993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [476, 15, 29, 424, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (14503) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [446, 424, 34, 456, 426], ⟨areaIndex (3, 4, 9), true, ((mkRat (251003) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [429, 14, 27, 466, 17, 468, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (159537) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [44, 49, 30, 0, 427, 428, 463], ⟨areaIndex (0, 3, 7), false, ((mkRat (118907) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [461, 463, 30, 0, 427, 428, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (268031) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [444, 0, 467, 429, 423, 17, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (85367) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 7 9), [34, 0, 419, 429, 424, 481, 103], ⟨areaIndex (0, 4, 7), true, ((mkRat (790037) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 8 9), [477, 428, 474, 429, 478, 463, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (30153) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [9, 17, 459, 19, 38, 68, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (27073) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [471, 485, 483, 19, 461, 479, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (132539) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [484, 17, 436, 19, 469, 479, 452], ⟨areaIndex (2, 3, 4), true, ((mkRat (32097) 100000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 7 9), [26, 458, 446, 17, 420, 19, 453], ⟨areaIndex (2, 3, 9), true, ((mkRat (46981) 250000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [26, 475, 30, 457, 469, 421, 445], ⟨areaIndex (2, 7, 8), true, ((mkRat (10513) 50000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [471, 176, 483, 473, 461, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (10857) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [478, 176, 424, 473, 456, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (157503) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [9, 29, 478, 460, 424, 469, 101], ⟨areaIndex (2, 4, 8), true, ((mkRat (542661) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [428, 477, 469, 431, 463, 478, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (342179) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [101, 454, 478, 14, 424, 448, 9], ⟨areaIndex (6, 7, 9), false, ((mkRat (130237) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 423, 446, 462, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (382799) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [428, 36, 469, 421, 463, 446, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (216583) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [429, 36, 430, 496, 463, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (247041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [487, 38, 42], ⟨areaIndex (0, 2, 4), false, ((mkRat (104097) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 176, 482], ⟨areaIndex (0, 2, 4), true, ((mkRat (697943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [490, 176, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (22241) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [484, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (504691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [478, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (24487) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [474, 456, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (171647) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 450, 494], ⟨areaIndex (0, 7, 9), false, ((mkRat (477657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [495, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (568799) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [473, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (289843) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 479], ⟨areaIndex (1, 2, 4), true, ((mkRat (252537) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 8)), [492, 507, 50], ⟨areaIndex (1, 4, 8), true, ((mkRat (44277) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [493, 507, 103], ⟨areaIndex (1, 4, 9), true, ((mkRat (238529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [491, 103, 17], ⟨areaIndex (1, 6, 9), false, ((mkRat (358221) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 457, 475], ⟨areaIndex (1, 2, 8), true, ((mkRat (100053) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [497, 475, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (115857) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [27, 186, 454], ⟨areaIndex (2, 4, 7), false, ((mkRat (78053) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [493, 29, 477], ⟨areaIndex (2, 4, 8), true, ((mkRat (551203) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 477, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (37753) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [498, 27, 482, 176, 456, 488, 478], ⟨areaIndex (3, 6, 9), true, ((mkRat (252613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [40, 490, 14, 176, 455, 495], ⟨areaIndex (0, 6, 9), true, ((mkRat (6227) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 490, 14, 176, 464, 511, 512], ⟨areaIndex (1, 6, 8), true, ((mkRat (114493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 9, true⟩, [40, 490, 14, 176, 465, 457, 497], ⟨areaIndex (1, 6, 9), true, ((mkRat (81039) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 8, true⟩, [40, 490, 14, 176, 501, 514, 515], ⟨areaIndex (4, 6, 8), true, ((mkRat (105101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 3, true⟩, [41, 29, 15, 455, 1, 506, 52], ⟨areaIndex (1, 3, 9), false, ((mkRat (280799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 455, 461, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (15663) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 455, 503, 469], ⟨areaIndex (3, 8, 9), true, ((mkRat (118917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [41, 29, 15, 455, 501, 514], ⟨areaIndex (4, 8, 9), true, ((mkRat (3647) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [63, 491, 517, 176, 461, 26, 522], ⟨areaIndex (3, 6, 7), true, ((mkRat (86007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [480, 525, 14, 107, 38, 56], ⟨areaIndex (2, 3, 6), false, ((mkRat (333) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 9, false⟩, [48, 27, 479, 17, 465, 63, 502], ⟨areaIndex (0, 6, 9), false, ((mkRat (154609) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [48, 27, 479, 17, 511, 514], ⟨areaIndex (2, 6, 8), true, ((mkRat (224311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 8, false⟩, [50, 528, 518, 17, 50], ⟨areaIndex (1, 6, 8), false, ((mkRat (509039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 7, false⟩, [103, 491, 519, 17, 49, 497], ⟨areaIndex (1, 6, 7), false, ((mkRat (323279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 4, 7, false⟩, [103, 491, 519, 17, 53, 513, 34], ⟨areaIndex (4, 6, 7), false, ((mkRat (7723) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 524, 34, 499, 500, 460], ⟨areaIndex (0, 2, 9), true, ((mkRat (591433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 524, 34, 9, 461, 503], ⟨areaIndex (0, 3, 9), true, ((mkRat (647977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 524, 34, 507, 481, 511], ⟨areaIndex (1, 2, 9), true, ((mkRat (294637) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [62, 36, 524, 34, 479, 486, 518], ⟨areaIndex (1, 6, 9), true, ((mkRat (163637) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 532, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (777433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [525, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (386909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [523, 533, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (429947) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 534, 475], ⟨areaIndex (1, 2, 8), true, ((mkRat (805661) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [50, 29, 534], ⟨areaIndex (1, 8, 9), false, ((mkRat (36019) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [493, 29, 524], ⟨areaIndex (2, 4, 8), true, ((mkRat (551883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [538, 2, 501, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (39309) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [533, 2, 502, 1, 42], ⟨areaIndex (0, 1, 9), true, ((mkRat (57513) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [537, 542, 1, 505, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (408313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [536, 14, 176, 505, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (8801) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 505, 537, 501, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (395841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 539, 489, 506, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (221471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [478, 537, 522, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (151313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [491, 19, 516, 17, 510], ⟨areaIndex (2, 3, 6), true, ((mkRat (13309) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [547, 15, 29, 538, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (119519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [29, 543, 534, 15, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (1944) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [493, 15, 29, 502, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (118043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [522, 502, 34, 533, 504], ⟨areaIndex (3, 4, 9), true, ((mkRat (50927) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [507, 14, 27, 544, 17, 546, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (321547) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [44, 49, 30, 0, 505, 506, 539], ⟨areaIndex (0, 3, 7), false, ((mkRat (58651) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [537, 539, 30, 0, 505, 506, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (108481) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [520, 0, 545, 507, 501, 17, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (108221) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 7 9), [34, 0, 495, 507, 502, 556, 103], ⟨areaIndex (0, 4, 7), true, ((mkRat (32093) 40000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 8 9), [552, 506, 550, 507, 553, 539, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (492389) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [559, 17, 541, 19, 547, 554, 529], ⟨areaIndex (2, 3, 4), true, ((mkRat (330683) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 7 9), [26, 535, 522, 17, 496, 19, 530], ⟨areaIndex (2, 3, 9), true, ((mkRat (96251) 500000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [26, 551, 30, 534, 547, 497, 521], ⟨areaIndex (2, 7, 8), true, ((mkRat (215609) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 27, 9, 17, 37, 526, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (44549) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [548, 563, 558, 549, 537, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (11117) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [553, 563, 502, 549, 533, 27, 42], ⟨areaIndex (2, 6, 9), true, ((mkRat (2501) 15625))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [506, 552, 547, 509, 539, 553, 52], ⟨areaIndex (2, 4, 9), true, ((mkRat (176707) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [101, 531, 553, 14, 502, 525, 9], ⟨areaIndex (6, 7, 9), false, ((mkRat (257731) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 501, 522, 538, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (385161) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [506, 36, 547, 497, 539, 522, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (44177) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [507, 36, 508, 569, 539, 34, 59], ⟨areaIndex (1, 7, 9), true, ((mkRat (253389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [560, 38, 42], ⟨areaIndex (0, 2, 4), false, ((mkRat (823063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 563, 557], ⟨areaIndex (0, 2, 4), true, ((mkRat (8801) 12500))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [564, 563, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (112267) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [559, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (64329) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [553, 9, 101], ⟨areaIndex (0, 4, 9), true, ((mkRat (123343) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [550, 533, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (53781) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 527, 567], ⟨areaIndex (0, 7, 9), false, ((mkRat (473949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [568, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (571161) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [549, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (36559) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 17, 554], ⟨areaIndex (1, 2, 4), true, ((mkRat (507547) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [565, 103, 17], ⟨areaIndex (1, 6, 9), false, ((mkRat (17783) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [29, 534, 551], ⟨areaIndex (1, 2, 8), true, ((mkRat (80669) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [570, 551, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (94161) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [566, 29, 552], ⟨areaIndex (2, 4, 8), true, ((mkRat (564457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [571, 27, 557, 563, 533, 561, 553], ⟨areaIndex (3, 6, 9), true, ((mkRat (257419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 3, true⟩, [40, 564, 14, 563, 5, 555], ⟨areaIndex (0, 3, 6), false, ((mkRat (193949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [40, 564, 14, 563, 532, 568], ⟨areaIndex (0, 6, 9), true, ((mkRat (250709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [40, 564, 14, 563, 542, 582, 583], ⟨areaIndex (1, 6, 8), true, ((mkRat (92757) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 9, true⟩, [40, 564, 14, 563, 543, 534, 570], ⟨areaIndex (1, 6, 9), true, ((mkRat (164529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [41, 29, 15, 532, 537, 26, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (31371) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [41, 29, 15, 532, 576, 547], ⟨areaIndex (3, 8, 9), true, ((mkRat (59793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [41, 29, 15, 532, 574, 584], ⟨areaIndex (4, 8, 9), true, ((mkRat (29817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [63, 565, 587, 563, 537, 26, 590], ⟨areaIndex (3, 6, 7), true, ((mkRat (21701) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [555, 593, 14, 107, 38, 56], ⟨areaIndex (2, 3, 6), false, ((mkRat (132723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 7, false⟩, [103, 565, 589, 17, 49, 570], ⟨areaIndex (1, 6, 7), false, ((mkRat (19983) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, false⟩, [103, 565, 589, 17, 50, 540], ⟨areaIndex (1, 6, 8), false, ((mkRat (63103) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [62, 36, 592, 34, 572, 573, 536], ⟨areaIndex (0, 2, 9), true, ((mkRat (9313) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [62, 36, 592, 34, 9, 537, 576], ⟨areaIndex (0, 3, 9), true, ((mkRat (649357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [62, 36, 592, 34, 580, 556, 582], ⟨areaIndex (1, 2, 9), true, ((mkRat (74271) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [29, 597, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (48877) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [593, 107, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (388503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [591, 598, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (861943) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [29, 599, 551], ⟨areaIndex (1, 2, 8), true, ((mkRat (12681) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [50, 29, 599], ⟨areaIndex (1, 8, 9), false, ((mkRat (69591) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [566, 29, 592], ⟨areaIndex (2, 4, 8), true, ((mkRat (282841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [602, 2, 574, 1, 42], ⟨areaIndex (0, 1, 8), true, ((mkRat (319261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [601, 606, 1, 578, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (411999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 8, 9⟩), [29, 0, 599, 600, 50], ⟨areaIndex (0, 2, 9), true, ((mkRat (597899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 7, 8⟩), [26, 603, 562, 579, 49], ⟨areaIndex (2, 3, 8), true, ((mkRat (11291) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [553, 601, 590, 9, 101], ⟨areaIndex (3, 4, 7), true, ((mkRat (152697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [565, 19, 585, 17, 581], ⟨areaIndex (2, 3, 6), true, ((mkRat (21833) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [609, 15, 29, 602, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (60113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [609, 583, 30, 603, 52], ⟨areaIndex (2, 7, 8), true, ((mkRat (109943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 8⟩), [604, 63, 599, 15, 29], ⟨areaIndex (0, 1, 9), false, ((mkRat (38673) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [566, 15, 29, 575, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (15019) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [590, 575, 34, 598, 577], ⟨areaIndex (3, 4, 9), true, ((mkRat (51609) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [580, 14, 27, 607, 17, 558, 40], ⟨areaIndex (1, 4, 6), true, ((mkRat (81179) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [601, 603, 30, 0, 578, 579, 44], ⟨areaIndex (1, 2, 7), true, ((mkRat (34287) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 7 9), [34, 0, 568, 580, 575, 618, 103], ⟨areaIndex (0, 4, 7), true, ((mkRat (8141) 10000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 8 9), [615, 579, 612, 580, 616, 603, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (502011) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 8), [620, 17, 605, 19, 609, 617, 596], ⟨areaIndex (2, 3, 4), true, ((mkRat (170973) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 7 8), [26, 588, 30, 17, 613, 19, 595], ⟨areaIndex (2, 3, 8), true, ((mkRat (28239) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 27, 9, 17, 37, 594, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (178313) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [610, 623, 619, 611, 601, 27, 42], ⟨areaIndex (2, 6, 7), true, ((mkRat (36411) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 36, 574, 590, 602, 34, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (387699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 9)), [599, 63, 614], ⟨areaIndex (0, 1, 2), false, ((mkRat (111997) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [621, 38, 42], ⟨areaIndex (0, 2, 4), false, ((mkRat (4059) 5000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [611, 623, 586], ⟨areaIndex (0, 2, 3), true, ((mkRat (93529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [624, 623, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (56671) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [29, 608, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (783899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [620, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (262127) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [612, 598, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (862583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [625, 15, 36], ⟨areaIndex (0, 7, 8), true, ((mkRat (573699) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 628 (0, 2, 3) true, [((mkRat (-93529) 1000000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 629 (0, 2, 7) true, [((mkRat (-56671) 125000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 630 (0, 2, 8) true, [((mkRat (-783899) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 627 (0, 2, 4) true, [((mkRat (4059) 5000), []), (-1, [1])]⟩,
    ⟨.endpoint 626 (0, 1, 2) false, [((mkRat (111997) 250000), []), (-1, [0, 1])]⟩,
    ⟨.endpoint 632 (0, 3, 8) true, [((mkRat (-862583) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 633 (0, 7, 8) true, [((mkRat (-573699) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 631 (0, 4, 8) false, [((mkRat (-262127) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 622 (2, 3, 8) true, [((mkRat (-28239) 125000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 621 (2, 3, 4) true, [((mkRat (329027) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩],
    [⟨0, 2, true, ((mkRat (22231) 200000))⟩,
    ⟨1, 1, true, ((mkRat (193387) 250000))⟩,
    ⟨1, 9, true, ((mkRat (538809) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (783899) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (931631) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (4059) 5000))⟩,
    ⟨4, 0, false, ((mkRat (571487) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (932809) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (91411) 100000))⟩,
    ⟨6, 10, false, ((mkRat (98899) 125000))⟩,
    ⟨7, 10, true, ((mkRat (649519) 1000000))⟩,
    ⟨8, 3, true, ((mkRat (162733) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (50323) 62500))⟩,
    ⟨9, 10, false, ((mkRat (146953) 200000))⟩],
    [((mkRat (227877) 500000), (mkRat (571487) 1000000)), ((mkRat (783899) 1000000), (mkRat (50323) 62500)), ((mkRat (22231) 200000), (mkRat (199677) 1000000)), ((mkRat (162733) 1000000), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (91411) 100000), 1), ((mkRat (538809) 1000000), (mkRat (586089) 1000000)), ((mkRat (649519) 1000000), (mkRat (146953) 200000)), ((mkRat (932809) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))]⟩⟩

def ppmp_node_rpmmppEnd : CoordinateLeaf := ⟨ppmp_node_rpmmppStage1, 10⟩

def ppmp_node_rpmmppStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpmmppStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmmppStage0SignData1 : List SignStep := (ppmp_node_rpmmppStage0.signs.drop 0).take 8
def ppmp_node_rpmmppStage0Facts1 : List SFact := ppmp_node_rpmmppStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmppStage0Facts0
theorem ppmp_node_rpmmppStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts0 ppmp_node_rpmmppStage0SignData1 = some ppmp_node_rpmmppStage0Facts1 := by
  decide +kernel

def ppmp_node_rpmmppStage0SignData2 : List SignStep := (ppmp_node_rpmmppStage0.signs.drop 8).take 8
def ppmp_node_rpmmppStage0Facts2 : List SFact := ppmp_node_rpmmppStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmppStage0Facts1
theorem ppmp_node_rpmmppStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts1 ppmp_node_rpmmppStage0SignData2 = some ppmp_node_rpmmppStage0Facts2 := by
  decide +kernel

def ppmp_node_rpmmppStage0SignData3 : List SignStep := (ppmp_node_rpmmppStage0.signs.drop 16).take 8
def ppmp_node_rpmmppStage0Facts3 : List SFact := ppmp_node_rpmmppStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmppStage0Facts2
theorem ppmp_node_rpmmppStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts2 ppmp_node_rpmmppStage0SignData3 = some ppmp_node_rpmmppStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts0 ppmp_node_rpmmppStage0.signs = some ppmp_node_rpmmppStage0Facts3 := by
  let chunks := ppmp_node_rpmmppStage0SignData1 ++ (ppmp_node_rpmmppStage0SignData2 ++ (ppmp_node_rpmmppStage0SignData3))
  have hSteps : chunks = ppmp_node_rpmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts0 steps = some ppmp_node_rpmmppStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rpmmppStage0Signs1_checked (replaySigns_compose ppmp_node_rpmmppStage0Signs2_checked (ppmp_node_rpmmppStage0Signs3_checked)))

theorem ppmp_node_rpmmppStage0Seeds0_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds1_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds2_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds3_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds4_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds5_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds6_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds7_checked :
    (listSlice ppmp_node_rpmmppStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Seeds_checked : ppmp_node_rpmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmppStage0Seeds0_checked, ppmp_node_rpmmppStage0Seeds1_checked, ppmp_node_rpmmppStage0Seeds2_checked, ppmp_node_rpmmppStage0Seeds3_checked, ppmp_node_rpmmppStage0Seeds4_checked, ppmp_node_rpmmppStage0Seeds5_checked, ppmp_node_rpmmppStage0Seeds6_checked, ppmp_node_rpmmppStage0Seeds7_checked]

def ppmp_node_rpmmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨24, false, ((mkRat (892231) 1000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨124, false, ((mkRat (309533927021) 500000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨237, false, ((mkRat (82358502983) 250000000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨39, false, ((mkRat (30533) 40000))⟩,
    ⟨24, true, ((mkRat (527397) 1000000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨49, true, ((mkRat (84581) 500000))⟩,
    ⟨26, true, ((mkRat (51893) 500000))⟩,
    ⟨268, true, ((mkRat (146169) 1000000))⟩,
    ⟨234, true, ((mkRat (45441) 250000))⟩,
    ⟨238, true, ((mkRat (34383) 250000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨247, true, ((mkRat (52567) 250000))⟩,
    ⟨348, true, ((mkRat (159199) 500000))⟩,
    ⟨349, true, ((mkRat (30241) 250000))⟩,
    ⟨49, true, ((mkRat (185007) 1000000))⟩,
    ⟨147, true, ((mkRat (67529) 500000))⟩,
    ⟨78, true, ((mkRat (168567) 500000))⟩,
    ⟨278, true, ((mkRat (122531) 1000000))⟩,
    ⟨69, true, ((mkRat (1551) 15625))⟩,
    ⟨146, true, ((mkRat (52531) 250000))⟩,
    ⟨127, true, ((mkRat (319057) 1000000))⟩,
    ⟨267, true, ((mkRat (104477) 1000000))⟩,
    ⟨179, true, ((mkRat (122719) 1000000))⟩,
    ⟨349, true, ((mkRat (125041) 1000000))⟩,
    ⟨249, true, ((mkRat (76313) 500000))⟩,
    ⟨79, true, ((mkRat (4276) 15625))⟩,
    ⟨279, true, ((mkRat (63917) 500000))⟩,
    ⟨179, true, ((mkRat (70983) 500000))⟩,
    ⟨27, true, ((mkRat (301263) 1000000))⟩,
    ⟨29, true, ((mkRat (5921) 20000))⟩,
    ⟨48, true, ((mkRat (316181) 1000000))⟩,
    ⟨49, true, ((mkRat (38603) 125000))⟩,
    ⟨78, true, ((mkRat (28729) 62500))⟩,
    ⟨124, true, ((mkRat (99031) 250000))⟩,
    ⟨248, true, ((mkRat (169313) 500000))⟩,
    ⟨234, false, ((mkRat (150969) 250000))⟩,
    ⟨68, true, ((mkRat (205193) 1000000))⟩,
    ⟨367, true, ((mkRat (123471) 1000000))⟩,
    ⟨39, false, ((mkRat (74173) 100000))⟩,
    ⟨149, true, ((mkRat (24919) 200000))⟩,
    ⟨379, true, ((mkRat (112387) 1000000))⟩,
    ⟨236, false, ((mkRat (243753) 1000000))⟩,
    ⟨46, false, ((mkRat (152547) 250000))⟩,
    ⟨268, true, ((mkRat (155127) 1000000))⟩,
    ⟨468, false, ((mkRat (71623) 125000))⟩,
    ⟨29, true, ((mkRat (206457) 500000))⟩,
    ⟨47, true, ((mkRat (666827) 1000000))⟩,
    ⟨37, true, ((mkRat (309471) 1000000))⟩,
    ⟨12, true, ((mkRat (21573) 125000))⟩,
    ⟨46, true, ((mkRat (70511) 250000))⟩,
    ⟨238, true, ((mkRat (27763) 200000))⟩,
    ⟨237, false, ((mkRat (322151) 1000000))⟩,
    ⟨347, true, ((mkRat (196577) 1000000))⟩,
    ⟨348, true, ((mkRat (839) 2500))⟩,
    ⟨349, true, ((mkRat (19123) 125000))⟩,
    ⟨278, true, ((mkRat (135201) 1000000))⟩,
    ⟨146, true, ((mkRat (117459) 500000))⟩,
    ⟨26, true, ((mkRat (110633) 1000000))⟩,
    ⟨267, true, ((mkRat (56841) 500000))⟩,
    ⟨249, true, ((mkRat (22237) 125000))⟩,
    ⟨79, true, ((mkRat (291257) 1000000))⟩,
    ⟨279, true, ((mkRat (73611) 500000))⟩,
    ⟨179, true, ((mkRat (159571) 1000000))⟩,
    ⟨27, true, ((mkRat (63463) 200000))⟩,
    ⟨48, true, ((mkRat (333383) 1000000))⟩,
    ⟨49, true, ((mkRat (179181) 500000))⟩,
    ⟨78, true, ((mkRat (477257) 1000000))⟩,
    ⟨124, true, ((mkRat (210459) 500000))⟩,
    ⟨248, true, ((mkRat (45487) 125000))⟩,
    ⟨234, false, ((mkRat (289541) 500000))⟩,
    ⟨68, true, ((mkRat (26813) 125000))⟩,
    ⟨367, true, ((mkRat (32659) 250000))⟩,
    ⟨149, true, ((mkRat (127179) 1000000))⟩,
    ⟨379, true, ((mkRat (115563) 1000000))⟩,
    ⟨236, false, ((mkRat (2379) 10000))⟩,
    ⟨268, true, ((mkRat (158923) 1000000))⟩,
    ⟨29, true, ((mkRat (211587) 500000))⟩,
    ⟨37, true, ((mkRat (79159) 250000))⟩,
    ⟨238, true, ((mkRat (140969) 1000000))⟩,
    ⟨237, false, ((mkRat (306079) 1000000))⟩,
    ⟨347, true, ((mkRat (53217) 250000))⟩,
    ⟨348, true, ((mkRat (172331) 500000))⟩,
    ⟨349, true, ((mkRat (168999) 1000000))⟩,
    ⟨278, true, ((mkRat (138857) 1000000))⟩,
    ⟨146, true, ((mkRat (239133) 1000000))⟩,
    ⟨26, true, ((mkRat (112577) 1000000))⟩,
    ⟨267, true, ((mkRat (58297) 500000))⟩,
    ⟨249, true, ((mkRat (95941) 500000))⟩,
    ⟨79, true, ((mkRat (18493) 62500))⟩,
    ⟨279, true, ((mkRat (30633) 200000))⟩,
    ⟨179, true, ((mkRat (32707) 200000))⟩,
    ⟨27, true, ((mkRat (322171) 1000000))⟩,
    ⟨48, true, ((mkRat (68489) 200000))⟩,
    ⟨49, true, ((mkRat (374377) 1000000))⟩,
    ⟨78, true, ((mkRat (15059) 31250))⟩,
    ⟨124, true, ((mkRat (425133) 1000000))⟩,
    ⟨248, true, ((mkRat (188941) 500000))⟩,
    ⟨348, true, ((mkRat (354999) 1000000))⟩,
    ⟨234, false, ((mkRat (574867) 1000000))⟩,
    ⟨68, true, ((mkRat (217153) 1000000))⟩,
    ⟨367, true, ((mkRat (132833) 1000000))⟩,
    ⟨149, true, ((mkRat (127619) 1000000))⟩,
    ⟨379, true, ((mkRat (11631) 100000))⟩,
    ⟨236, false, ((mkRat (114089) 500000))⟩,
    ⟨268, true, ((mkRat (2516) 15625))⟩,
    ⟨29, true, ((mkRat (213139) 500000))⟩,
    ⟨37, true, ((mkRat (318833) 1000000))⟩,
    ⟨238, true, ((mkRat (14159) 100000))⟩,
    ⟨237, false, ((mkRat (302111) 1000000))⟩,
    ⟨347, true, ((mkRat (221159) 1000000))⟩,
    ⟨349, true, ((mkRat (10981) 62500))⟩,
    ⟨278, true, ((mkRat (140513) 1000000))⟩,
    ⟨146, true, ((mkRat (4797) 20000))⟩,
    ⟨26, true, ((mkRat (23161) 200000))⟩,
    ⟨267, true, ((mkRat (1851) 15625))⟩,
    ⟨249, true, ((mkRat (12349) 62500))⟩,
    ⟨79, true, ((mkRat (59581) 200000))⟩,
    ⟨279, true, ((mkRat (154569) 1000000))⟩,
    ⟨179, true, ((mkRat (164259) 1000000))⟩,
    ⟨27, true, ((mkRat (327269) 1000000))⟩,
    ⟨48, true, ((mkRat (176391) 500000))⟩,
    ⟨49, true, ((mkRat (190537) 500000))⟩,
    ⟨78, true, ((mkRat (96781) 200000))⟩,
    ⟨124, true, ((mkRat (8517) 20000))⟩,
    ⟨248, true, ((mkRat (11987) 31250))⟩,
    ⟨348, true, ((mkRat (11303) 31250))⟩,
    ⟨234, false, ((mkRat (11483) 20000))⟩,
    ⟨68, true, ((mkRat (27553) 125000))⟩,
    ⟨367, true, ((mkRat (33439) 250000))⟩,
    ⟨149, true, ((mkRat (127693) 1000000))⟩,
    ⟨379, true, ((mkRat (116539) 1000000))⟩,
    ⟨236, false, ((mkRat (225731) 1000000))⟩,
    ⟨268, true, ((mkRat (4047) 25000))⟩,
    ⟨29, true, ((mkRat (429537) 1000000))⟩,
    ⟨37, true, ((mkRat (79939) 250000))⟩,
    ⟨238, true, ((mkRat (8867) 62500))⟩,
    ⟨237, false, ((mkRat (150447) 500000))⟩,
    ⟨347, true, ((mkRat (224549) 1000000))⟩,
    ⟨349, true, ((mkRat (178547) 1000000))⟩,
    ⟨278, true, ((mkRat (141757) 1000000))⟩,
    ⟨146, true, ((mkRat (59993) 250000))⟩,
    ⟨26, true, ((mkRat (116617) 1000000))⟩,
    ⟨267, true, ((mkRat (119131) 1000000))⟩,
    ⟨249, true, ((mkRat (39999) 200000))⟩,
    ⟨79, true, ((mkRat (299891) 1000000))⟩,
    ⟨279, true, ((mkRat (30987) 200000))⟩,
    ⟨179, true, ((mkRat (164399) 1000000))⟩,
    ⟨27, true, ((mkRat (82187) 250000))⟩,
    ⟨48, true, ((mkRat (359479) 1000000))⟩,
    ⟨49, true, ((mkRat (15357) 40000))⟩,
    ⟨78, true, ((mkRat (485891) 1000000))⟩,
    ⟨124, true, ((mkRat (106493) 250000))⟩,
    ⟨248, true, ((mkRat (77199) 200000))⟩,
    ⟨348, true, ((mkRat (364547) 1000000))⟩,
    ⟨234, false, ((mkRat (143507) 250000))⟩,
    ⟨68, true, ((mkRat (110783) 500000))⟩,
    ⟨367, true, ((mkRat (6707) 50000))⟩,
    ⟨149, true, ((mkRat (63853) 500000))⟩,
    ⟨379, true, ((mkRat (23327) 200000))⟩,
    ⟨236, false, ((mkRat (112483) 500000))⟩,
    ⟨268, true, ((mkRat (162243) 1000000))⟩,
    ⟨29, true, ((mkRat (215241) 500000))⟩,
    ⟨37, true, ((mkRat (16007) 50000))⟩,
    ⟨238, true, ((mkRat (142083) 1000000))⟩,
    ⟨237, false, ((mkRat (75123) 250000))⟩,
    ⟨347, true, ((mkRat (225993) 1000000))⟩,
    ⟨349, true, ((mkRat (7191) 40000))⟩,
    ⟨278, true, ((mkRat (71181) 500000))⟩,
    ⟨146, true, ((mkRat (239993) 1000000))⟩,
    ⟨26, true, ((mkRat (116871) 1000000))⟩,
    ⟨267, true, ((mkRat (29849) 250000))⟩,
    ⟨249, true, ((mkRat (50261) 250000))⟩,
    ⟨79, true, ((mkRat (301153) 1000000))⟩,
    ⟨279, true, ((mkRat (155079) 1000000))⟩,
    ⟨179, true, ((mkRat (164433) 1000000))⟩,
    ⟨27, true, ((mkRat (329267) 1000000))⟩,
    ⟨48, true, ((mkRat (36233) 100000))⟩,
    ⟨49, true, ((mkRat (385153) 1000000))⟩,
    ⟨78, true, ((mkRat (487153) 1000000))⟩,
    ⟨124, true, ((mkRat (425993) 1000000))⟩,
    ⟨248, true, ((mkRat (96761) 250000))⟩,
    ⟨348, true, ((mkRat (14631) 40000))⟩,
    ⟨234, false, ((mkRat (574007) 1000000))⟩,
    ⟨68, true, ((mkRat (222061) 1000000))⟩,
    ⟨367, true, ((mkRat (134303) 1000000))⟩,
    ⟨149, true, ((mkRat (31927) 250000))⟩,
    ⟨379, true, ((mkRat (4667) 40000))⟩,
    ⟨236, false, ((mkRat (224707) 1000000))⟩,
    ⟨268, true, ((mkRat (203) 1250))⟩,
    ⟨29, true, ((mkRat (215407) 500000))⟩,
    ⟨37, true, ((mkRat (320303) 1000000))⟩,
    ⟨18, true, ((mkRat (21539) 100000))⟩,
    ⟨238, true, ((mkRat (71093) 500000))⟩,
    ⟨237, false, ((mkRat (300339) 1000000))⟩,
    ⟨347, true, ((mkRat (226613) 1000000))⟩,
    ⟨349, true, ((mkRat (90153) 500000))⟩,
    ⟨278, true, ((mkRat (71337) 500000))⟩,
    ⟨189, true, ((mkRat (23697) 250000))⟩,
    ⟨146, true, ((mkRat (59999) 250000))⟩,
    ⟨26, true, ((mkRat (116957) 1000000))⟩,
    ⟨267, true, ((mkRat (7469) 62500))⟩,
    ⟨249, true, ((mkRat (201499) 1000000))⟩,
    ⟨79, true, ((mkRat (30169) 100000))⟩,
    ⟨279, true, ((mkRat (77569) 500000))⟩,
    ⟨179, true, ((mkRat (41111) 250000))⟩,
    ⟨27, true, ((mkRat (329461) 1000000))⟩,
    ⟨48, true, ((mkRat (181779) 500000))⟩,
    ⟨49, true, ((mkRat (96421) 250000))⟩,
    ⟨78, true, ((mkRat (48769) 100000))⟩,
    ⟨124, true, ((mkRat (106499) 250000))⟩,
    ⟨248, true, ((mkRat (387499) 1000000))⟩,
    ⟨348, true, ((mkRat (183153) 500000))⟩,
    ⟨234, false, ((mkRat (143501) 250000))⟩,
    ⟨68, true, ((mkRat (55563) 250000))⟩,
    ⟨367, true, ((mkRat (33593) 250000))⟩,
    ⟨379, true, ((mkRat (29173) 250000))⟩,
    ⟨236, false, ((mkRat (224607) 1000000))⟩,
    ⟨268, true, ((mkRat (162469) 1000000))⟩,
    ⟨239, true, ((mkRat (16211) 125000))⟩,
    ⟨29, true, ((mkRat (215469) 500000))⟩,
    ⟨37, true, ((mkRat (80093) 250000))⟩,
    ⟨18, true, ((mkRat (215899) 1000000))⟩,
    ⟨238, true, ((mkRat (142239) 1000000))⟩,
    ⟨234, true, ((mkRat (102557) 500000))⟩,
    ⟨237, false, ((mkRat (75069) 250000))⟩,
    ⟨347, true, ((mkRat (226881) 1000000))⟩,
    ⟨349, true, ((mkRat (22567) 125000))⟩,
    ⟨278, true, ((mkRat (142801) 1000000))⟩,
    ⟨189, true, ((mkRat (94841) 1000000))⟩,
    ⟨146, true, ((mkRat (239997) 1000000))⟩,
    ⟨249, true, ((mkRat (201739) 1000000))⟩,
    ⟨26, true, ((mkRat (11699) 100000))⟩,
    ⟨267, true, ((mkRat (119549) 1000000))⟩,
    ⟨79, true, ((mkRat (301921) 1000000))⟩,
    ⟨279, true, ((mkRat (38791) 250000))⟩,
    ⟨179, true, ((mkRat (5139) 31250))⟩,
    ⟨27, true, ((mkRat (329539) 1000000))⟩,
    ⟨48, true, ((mkRat (364089) 1000000))⟩,
    ⟨49, true, ((mkRat (192957) 500000))⟩,
    ⟨78, true, ((mkRat (487921) 1000000))⟩,
    ⟨124, true, ((mkRat (425997) 1000000))⟩,
    ⟨248, true, ((mkRat (387739) 1000000))⟩,
    ⟨348, true, ((mkRat (45817) 125000))⟩,
    ⟨234, false, ((mkRat (574003) 1000000))⟩,
    ⟨68, true, ((mkRat (222331) 1000000))⟩,
    ⟨367, true, ((mkRat (67201) 500000))⟩,
    ⟨379, true, ((mkRat (116699) 1000000))⟩,
    ⟨236, false, ((mkRat (112283) 500000))⟩,
    ⟨268, true, ((mkRat (32501) 200000))⟩,
    ⟨239, true, ((mkRat (129701) 1000000))⟩,
    ⟨29, true, ((mkRat (107747) 250000))⟩,
    ⟨37, true, ((mkRat (160201) 500000))⟩,
    ⟨18, true, ((mkRat (216119) 1000000))⟩,
    ⟨238, true, ((mkRat (142261) 1000000))⟩,
    ⟨234, true, ((mkRat (205161) 1000000))⟩,
    ⟨237, false, ((mkRat (300249) 1000000))⟩,
    ⟨347, true, ((mkRat (226997) 1000000))⟩,
    ⟨134, true, ((mkRat (12457) 40000))⟩,
    ⟨349, true, ((mkRat (45159) 250000))⟩,
    ⟨278, true, ((mkRat (28571) 200000))⟩,
    ⟨189, true, ((mkRat (5929) 62500))⟩,
    ⟨249, true, ((mkRat (40379) 200000))⟩,
    ⟨26, true, ((mkRat (29251) 250000))⟩,
    ⟨267, true, ((mkRat (119569) 1000000))⟩,
    ⟨79, true, ((mkRat (302021) 1000000))⟩,
    ⟨279, true, ((mkRat (6207) 40000))⟩,
    ⟨179, true, ((mkRat (164449) 1000000))⟩,
    ⟨13, false, ((mkRat (7179) 8000))⟩,
    ⟨27, true, ((mkRat (329573) 1000000))⟩,
    ⟨48, true, ((mkRat (364319) 1000000))⟩,
    ⟨49, true, ((mkRat (193007) 500000))⟩,
    ⟨78, true, ((mkRat (488021) 1000000))⟩,
    ⟨248, true, ((mkRat (77579) 200000))⟩,
    ⟨348, true, ((mkRat (91659) 250000))⟩,
    ⟨68, true, ((mkRat (44473) 200000))⟩,
    ⟨367, true, ((mkRat (134417) 1000000))⟩,
    ⟨379, true, ((mkRat (58351) 500000))⟩,
    ⟨236, false, ((mkRat (56137) 250000))⟩,
    ⟨268, true, ((mkRat (5079) 31250))⟩,
    ⟨239, true, ((mkRat (64853) 500000))⟩,
    ⟨29, true, ((mkRat (431009) 1000000))⟩,
    ⟨37, true, ((mkRat (320417) 1000000))⟩,
    ⟨18, true, ((mkRat (108107) 500000))⟩,
    ⟨238, true, ((mkRat (14227) 100000))⟩,
    ⟨234, true, ((mkRat (205181) 1000000))⟩,
    ⟨347, true, ((mkRat (227047) 1000000))⟩,
    ⟨349, true, ((mkRat (180679) 1000000))⟩,
    ⟨278, true, ((mkRat (142879) 1000000))⟩,
    ⟨346, true, ((mkRat (202719) 1000000))⟩,
    ⟨249, true, ((mkRat (201961) 1000000))⟩,
    ⟨127, true, ((mkRat (98643) 250000))⟩,
    ⟨26, true, ((mkRat (11701) 100000))⟩,
    ⟨267, true, ((mkRat (59789) 500000))⟩,
    ⟨79, true, ((mkRat (18879) 62500))⟩,
    ⟨279, true, ((mkRat (7759) 50000))⟩,
    ⟨179, true, ((mkRat (3289) 20000))⟩,
    ⟨26, false, ((mkRat (334461) 1000000))⟩,
    ⟨27, true, ((mkRat (82397) 250000))⟩,
    ⟨48, true, ((mkRat (364419) 1000000))⟩,
    ⟨49, true, ((mkRat (386057) 1000000))⟩,
    ⟨78, true, ((mkRat (7626) 15625))⟩,
    ⟨248, true, ((mkRat (387961) 1000000))⟩,
    ⟨348, true, ((mkRat (366679) 1000000))⟩,
    ⟨678, true, ((mkRat (19671) 100000))⟩,
    ⟨68, true, ((mkRat (222379) 1000000))⟩,
    ⟨367, true, ((mkRat (67213) 500000))⟩,
    ⟨349, false, ((mkRat (9781) 25000))⟩,
    ⟨379, true, ((mkRat (3647) 31250))⟩,
    ⟨68, false, ((mkRat (536933) 1000000))⟩,
    ⟨129, true, ((mkRat (454261) 1000000))⟩]
theorem ppmp_node_rpmmppStage0Records_eq : ppmp_node_rpmmppStage0Records = ppmp_node_rpmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmppStage0Area0_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area1_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area2_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area3_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area4_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area5_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area6_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area7_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area8_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area9_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area10_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area11_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area12_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area13_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area14_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area15_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area16_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area17_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area18_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area19_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area20_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area21_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area22_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area23_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area24_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area25_checked :
    ppmp_node_rpmmppStage0.area.checkSlice .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records (300,8) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Area_checked :
    ppmp_node_rpmmppStage0.area.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 8)] ppmp_node_rpmmppStage0Records_eq (by decide +kernel) ppmp_node_rpmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmppStage0Area0_checked, ppmp_node_rpmmppStage0Area1_checked, ppmp_node_rpmmppStage0Area2_checked, ppmp_node_rpmmppStage0Area3_checked, ppmp_node_rpmmppStage0Area4_checked, ppmp_node_rpmmppStage0Area5_checked, ppmp_node_rpmmppStage0Area6_checked, ppmp_node_rpmmppStage0Area7_checked, ppmp_node_rpmmppStage0Area8_checked, ppmp_node_rpmmppStage0Area9_checked, ppmp_node_rpmmppStage0Area10_checked, ppmp_node_rpmmppStage0Area11_checked, ppmp_node_rpmmppStage0Area12_checked, ppmp_node_rpmmppStage0Area13_checked, ppmp_node_rpmmppStage0Area14_checked, ppmp_node_rpmmppStage0Area15_checked, ppmp_node_rpmmppStage0Area16_checked, ppmp_node_rpmmppStage0Area17_checked, ppmp_node_rpmmppStage0Area18_checked, ppmp_node_rpmmppStage0Area19_checked, ppmp_node_rpmmppStage0Area20_checked, ppmp_node_rpmmppStage0Area21_checked, ppmp_node_rpmmppStage0Area22_checked, ppmp_node_rpmmppStage0Area23_checked, ppmp_node_rpmmppStage0Area24_checked, ppmp_node_rpmmppStage0Area25_checked]

theorem ppmp_node_rpmmppStage0Factors0_checked :
    (listSlice ppmp_node_rpmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Factors1_checked :
    (listSlice ppmp_node_rpmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Factors2_checked :
    (listSlice ppmp_node_rpmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Factors3_checked :
    (listSlice ppmp_node_rpmmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Factors4_checked :
    (listSlice ppmp_node_rpmmppStage0.coordinate.factors (32,4)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Factors_checked : ppmp_node_rpmmppStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmppStage0Factors0_checked, ppmp_node_rpmmppStage0Factors1_checked, ppmp_node_rpmmppStage0Factors2_checked, ppmp_node_rpmmppStage0Factors3_checked, ppmp_node_rpmmppStage0Factors4_checked]

def ppmp_node_rpmmppStage0CutData1 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rpmmppStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (347) 500), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (369397) 1000000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmmppStage0Cut1_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0CutData1 = some ppmp_node_rpmmppStage0CutBox1 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData2 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rpmmppStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (7179) 8000)), ((mkRat (347) 500), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (20727) 200000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (401409) 1000000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (31113) 40000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmmppStage0Cut2_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox1 ppmp_node_rpmmppStage0CutData2 = some ppmp_node_rpmmppStage0CutBox2 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData3 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rpmmppStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (700383) 1000000)), ((mkRat (347) 500), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (20727) 200000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (401409) 1000000), (mkRat (613113) 1000000)), ((mkRat (122899) 250000), (mkRat (408623) 500000)), ((mkRat (203083) 250000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmmppStage0Cut3_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox2 ppmp_node_rpmmppStage0CutData3 = some ppmp_node_rpmmppStage0CutBox3 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData4 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rpmmppStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (700383) 1000000)), ((mkRat (347) 500), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (20727) 200000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (144697) 500000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (881001) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (401409) 1000000), (mkRat (609031) 1000000)), ((mkRat (569729) 1000000), (mkRat (408623) 500000)), ((mkRat (203083) 250000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmmppStage0Cut4_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox3 ppmp_node_rpmmppStage0CutData4 = some ppmp_node_rpmmppStage0CutBox4 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData5 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rpmmppStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (700383) 1000000)), ((mkRat (347) 500), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (20727) 200000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (144697) 500000), (mkRat (91713) 125000)), ((mkRat (32789) 250000), (mkRat (481933) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (401409) 1000000), (mkRat (609031) 1000000)), ((mkRat (569729) 1000000), (mkRat (408623) 500000)), ((mkRat (203083) 250000), 1), ((mkRat (365717) 1000000), (mkRat (768811) 1000000)), ((mkRat (211741) 500000), (mkRat (869677) 1000000))]
theorem ppmp_node_rpmmppStage0Cut5_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox4 ppmp_node_rpmmppStage0CutData5 = some ppmp_node_rpmmppStage0CutBox5 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData6 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rpmmppStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (700383) 1000000)), ((mkRat (347) 500), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (20727) 200000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (80009) 250000), (mkRat (91713) 125000)), ((mkRat (32789) 250000), (mkRat (227693) 500000)), ((mkRat (777031) 1000000), 1), ((mkRat (401409) 1000000), (mkRat (609031) 1000000)), ((mkRat (569729) 1000000), (mkRat (408623) 500000)), ((mkRat (203083) 250000), 1), ((mkRat (108937) 250000), (mkRat (768811) 1000000)), ((mkRat (546821) 1000000), (mkRat (869677) 1000000))]
theorem ppmp_node_rpmmppStage0Cut6_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox5 ppmp_node_rpmmppStage0CutData6 = some ppmp_node_rpmmppStage0CutBox6 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData7 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rpmmppStage0CutBox7 : Box := [((mkRat (410441) 1000000), (mkRat (700383) 1000000)), ((mkRat (347) 500), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (20727) 200000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (80009) 250000), (mkRat (14237) 20000)), ((mkRat (32789) 250000), (mkRat (227693) 500000)), ((mkRat (777031) 1000000), 1), ((mkRat (401409) 1000000), (mkRat (609031) 1000000)), ((mkRat (569729) 1000000), (mkRat (408623) 500000)), ((mkRat (203083) 250000), 1), ((mkRat (221363) 500000), (mkRat (758187) 1000000)), ((mkRat (570807) 1000000), (mkRat (869677) 1000000))]
theorem ppmp_node_rpmmppStage0Cut7_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox6 ppmp_node_rpmmppStage0CutData7 = some ppmp_node_rpmmppStage0CutBox7 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData8 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rpmmppStage0CutBox8 : Box := [((mkRat (410441) 1000000), (mkRat (700383) 1000000)), ((mkRat (347) 500), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (45409) 200000)), ((mkRat (20727) 200000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (80009) 250000), (mkRat (14237) 20000)), ((mkRat (32789) 250000), (mkRat (227693) 500000)), ((mkRat (800217) 1000000), 1), ((mkRat (26429) 62500), (mkRat (609031) 1000000)), ((mkRat (569729) 1000000), (mkRat (408623) 500000)), ((mkRat (203083) 250000), 1), ((mkRat (221363) 500000), (mkRat (758187) 1000000)), ((mkRat (660711) 1000000), (mkRat (869677) 1000000))]
theorem ppmp_node_rpmmppStage0Cut8_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox7 ppmp_node_rpmmppStage0CutData8 = some ppmp_node_rpmmppStage0CutBox8 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData9 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rpmmppStage0CutBox9 : Box := [((mkRat (410543) 1000000), (mkRat (700383) 1000000)), ((mkRat (347) 500), (mkRat (875283) 1000000)), ((mkRat (104243) 1000000), (mkRat (45409) 200000)), ((mkRat (8299) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (80009) 250000), (mkRat (14237) 20000)), ((mkRat (32789) 250000), (mkRat (23401) 62500)), ((mkRat (800217) 1000000), 1), ((mkRat (26429) 62500), (mkRat (609031) 1000000)), ((mkRat (569729) 1000000), (mkRat (408623) 500000)), ((mkRat (203083) 250000), 1), ((mkRat (221363) 500000), (mkRat (758187) 1000000)), ((mkRat (660711) 1000000), (mkRat (869677) 1000000))]
theorem ppmp_node_rpmmppStage0Cut9_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox8 ppmp_node_rpmmppStage0CutData9 = some ppmp_node_rpmmppStage0CutBox9 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData10 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rpmmppStage0CutBox10 : Box := [((mkRat (410543) 1000000), (mkRat (692537) 1000000)), ((mkRat (347) 500), (mkRat (875283) 1000000)), ((mkRat (104243) 1000000), (mkRat (45409) 200000)), ((mkRat (8299) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (80009) 250000), (mkRat (14237) 20000)), ((mkRat (32789) 250000), (mkRat (23401) 62500)), ((mkRat (826509) 1000000), 1), ((mkRat (26429) 62500), (mkRat (591497) 1000000)), ((mkRat (569729) 1000000), (mkRat (163153) 200000)), ((mkRat (205027) 250000), 1), ((mkRat (221363) 500000), (mkRat (758187) 1000000)), ((mkRat (660711) 1000000), (mkRat (869677) 1000000))]
theorem ppmp_node_rpmmppStage0Cut10_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox9 ppmp_node_rpmmppStage0CutData10 = some ppmp_node_rpmmppStage0CutBox10 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData11 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rpmmppStage0CutBox11 : Box := [((mkRat (410543) 1000000), (mkRat (692537) 1000000)), ((mkRat (347) 500), (mkRat (875283) 1000000)), ((mkRat (104243) 1000000), (mkRat (45409) 200000)), ((mkRat (8299) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (80009) 250000), (mkRat (14237) 20000)), ((mkRat (66841) 500000), (mkRat (23401) 62500)), ((mkRat (826509) 1000000), 1), ((mkRat (26429) 62500), (mkRat (591497) 1000000)), ((mkRat (123241) 200000), (mkRat (163153) 200000)), ((mkRat (416989) 500000), 1), ((mkRat (466317) 1000000), (mkRat (758187) 1000000)), ((mkRat (660711) 1000000), (mkRat (863833) 1000000))]
theorem ppmp_node_rpmmppStage0Cut11_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox10 ppmp_node_rpmmppStage0CutData11 = some ppmp_node_rpmmppStage0CutBox11 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData12 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rpmmppStage0CutBox12 : Box := [((mkRat (410543) 1000000), (mkRat (692537) 1000000)), ((mkRat (347) 500), (mkRat (875283) 1000000)), ((mkRat (104243) 1000000), (mkRat (45409) 200000)), ((mkRat (8299) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43003) 125000), (mkRat (139001) 200000)), ((mkRat (66841) 500000), (mkRat (23401) 62500)), ((mkRat (826509) 1000000), 1), ((mkRat (26429) 62500), (mkRat (591497) 1000000)), ((mkRat (123241) 200000), (mkRat (163153) 200000)), ((mkRat (416989) 500000), 1), ((mkRat (500133) 1000000), (mkRat (742959) 1000000)), ((mkRat (660711) 1000000), (mkRat (863833) 1000000))]
theorem ppmp_node_rpmmppStage0Cut12_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox11 ppmp_node_rpmmppStage0CutData12 = some ppmp_node_rpmmppStage0CutBox12 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData13 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rpmmppStage0CutBox13 : Box := [((mkRat (410543) 1000000), (mkRat (692537) 1000000)), ((mkRat (347) 500), (mkRat (875283) 1000000)), ((mkRat (106251) 1000000), (mkRat (40213) 200000)), ((mkRat (8393) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43003) 125000), (mkRat (139001) 200000)), ((mkRat (66841) 500000), (mkRat (23401) 62500)), ((mkRat (826509) 1000000), 1), ((mkRat (439193) 1000000), (mkRat (591497) 1000000)), ((mkRat (123241) 200000), (mkRat (163153) 200000)), ((mkRat (416989) 500000), 1), ((mkRat (500133) 1000000), (mkRat (742959) 1000000)), ((mkRat (677809) 1000000), (mkRat (863833) 1000000))]
theorem ppmp_node_rpmmppStage0Cut13_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox12 ppmp_node_rpmmppStage0CutData13 = some ppmp_node_rpmmppStage0CutBox13 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData14 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rpmmppStage0CutBox14 : Box := [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (40213) 200000)), ((mkRat (8393) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43003) 125000), (mkRat (139001) 200000)), ((mkRat (66841) 500000), (mkRat (23401) 62500)), ((mkRat (826509) 1000000), 1), ((mkRat (439193) 1000000), (mkRat (591497) 1000000)), ((mkRat (123241) 200000), (mkRat (163153) 200000)), ((mkRat (838689) 1000000), 1), ((mkRat (500133) 1000000), (mkRat (742959) 1000000)), ((mkRat (677809) 1000000), (mkRat (863833) 1000000))]
theorem ppmp_node_rpmmppStage0Cut14_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox13 ppmp_node_rpmmppStage0CutData14 = some ppmp_node_rpmmppStage0CutBox14 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData15 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rpmmppStage0CutBox15 : Box := [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (40213) 200000)), ((mkRat (8393) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (43003) 125000), (mkRat (139001) 200000)), ((mkRat (66841) 500000), (mkRat (23401) 62500)), ((mkRat (174541) 200000), 1), ((mkRat (439193) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (500133) 1000000), (mkRat (742959) 1000000)), ((mkRat (677809) 1000000), (mkRat (863833) 1000000))]
theorem ppmp_node_rpmmppStage0Cut15_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox14 ppmp_node_rpmmppStage0CutData15 = some ppmp_node_rpmmppStage0CutBox15 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData16 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rpmmppStage0CutBox16 : Box := [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (40213) 200000)), ((mkRat (8393) 62500), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (139001) 200000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (439193) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (742959) 1000000)), ((mkRat (677809) 1000000), (mkRat (86203) 100000))]
theorem ppmp_node_rpmmppStage0Cut16_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox15 ppmp_node_rpmmppStage0CutData16 = some ppmp_node_rpmmppStage0CutBox16 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData17 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 80).take 5
def ppmp_node_rpmmppStage0CutBox17 : Box := [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (452323) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (677809) 1000000), (mkRat (86203) 100000))]
theorem ppmp_node_rpmmppStage0Cut17_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox16 ppmp_node_rpmmppStage0CutData17 = some ppmp_node_rpmmppStage0CutBox17 := by
  decide +kernel

def ppmp_node_rpmmppStage0CutData18 : List Cut := (ppmp_node_rpmmppStage0.coordinate.updates.drop 85).take 1
def ppmp_node_rpmmppStage0CutBox18 : Box := [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (452323) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))]
theorem ppmp_node_rpmmppStage0Cut18_checked : fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0CutBox17 ppmp_node_rpmmppStage0CutData18 = some ppmp_node_rpmmppStage0CutBox18 := by
  decide +kernel

theorem ppmp_node_rpmmppStage0Cuts_checked :
    fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0.coordinate.updates = some ppmp_node_rpmmppStage0.coordinate.final := by
  let chunks := ppmp_node_rpmmppStage0CutData1 ++ (ppmp_node_rpmmppStage0CutData2 ++ (ppmp_node_rpmmppStage0CutData3 ++ (ppmp_node_rpmmppStage0CutData4 ++ (ppmp_node_rpmmppStage0CutData5 ++ (ppmp_node_rpmmppStage0CutData6 ++ (ppmp_node_rpmmppStage0CutData7 ++ (ppmp_node_rpmmppStage0CutData8 ++ (ppmp_node_rpmmppStage0CutData9 ++ (ppmp_node_rpmmppStage0CutData10 ++ (ppmp_node_rpmmppStage0CutData11 ++ (ppmp_node_rpmmppStage0CutData12 ++ (ppmp_node_rpmmppStage0CutData13 ++ (ppmp_node_rpmmppStage0CutData14 ++ (ppmp_node_rpmmppStage0CutData15 ++ (ppmp_node_rpmmppStage0CutData16 ++ (ppmp_node_rpmmppStage0CutData17 ++ (ppmp_node_rpmmppStage0CutData18)))))))))))))))))
  have hUpdates : chunks = ppmp_node_rpmmppStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rpmmppStage0CutBox18 = ppmp_node_rpmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0Input updates = some ppmp_node_rpmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rpmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rpmmppStage0Cut1_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut2_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut3_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut4_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut5_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut6_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut7_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut8_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut9_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut10_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut11_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut12_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut13_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut14_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut15_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut16_checked (fastRefineBox_compose ppmp_node_rpmmppStage0Cut17_checked (ppmp_node_rpmmppStage0Cut18_checked)))))))))))))))))))

theorem ppmp_node_rpmmppStage0Coordinate_checked :
    ppmp_node_rpmmppStage0.coordinate.check .ppmp ppmp_node_rpmmppStage0Input ppmp_node_rpmmppStage0Facts3 ppmp_node_rpmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rpmmppStage0Factors_checked ppmp_node_rpmmppStage0Cuts_checked

theorem ppmp_node_rpmmppStage0_checked : ppmp_node_rpmmppStage0.check .ppmp ppmp_node_rpmmppStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rpmmppStage0Signs_checked ppmp_node_rpmmppStage0Area_checked (ppmp_node_rpmmppStage0Records_eq ▸ ppmp_node_rpmmppStage0Coordinate_checked)

def ppmp_node_rpmmppStage1Input : Box := [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (452323) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))]

def ppmp_node_rpmmppStage1Facts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmmppStage1SignData1 : List SignStep := (ppmp_node_rpmmppStage1.signs.drop 0).take 8
def ppmp_node_rpmmppStage1Facts1 : List SFact := ppmp_node_rpmmppStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmppStage1Facts0
theorem ppmp_node_rpmmppStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts0 ppmp_node_rpmmppStage1SignData1 = some ppmp_node_rpmmppStage1Facts1 := by
  decide +kernel

def ppmp_node_rpmmppStage1SignData2 : List SignStep := (ppmp_node_rpmmppStage1.signs.drop 8).take 8
def ppmp_node_rpmmppStage1Facts2 : List SFact := ppmp_node_rpmmppStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmppStage1Facts1
theorem ppmp_node_rpmmppStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts1 ppmp_node_rpmmppStage1SignData2 = some ppmp_node_rpmmppStage1Facts2 := by
  decide +kernel

def ppmp_node_rpmmppStage1SignData3 : List SignStep := (ppmp_node_rpmmppStage1.signs.drop 16).take 8
def ppmp_node_rpmmppStage1Facts3 : List SFact := ppmp_node_rpmmppStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmppStage1Facts2
theorem ppmp_node_rpmmppStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts2 ppmp_node_rpmmppStage1SignData3 = some ppmp_node_rpmmppStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts0 ppmp_node_rpmmppStage1.signs = some ppmp_node_rpmmppStage1Facts3 := by
  let chunks := ppmp_node_rpmmppStage1SignData1 ++ (ppmp_node_rpmmppStage1SignData2 ++ (ppmp_node_rpmmppStage1SignData3))
  have hSteps : chunks = ppmp_node_rpmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts0 steps = some ppmp_node_rpmmppStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rpmmppStage1Signs1_checked (replaySigns_compose ppmp_node_rpmmppStage1Signs2_checked (ppmp_node_rpmmppStage1Signs3_checked)))

theorem ppmp_node_rpmmppStage1Seeds0_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds1_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds2_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds3_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds4_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds5_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds6_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds7_checked :
    (listSlice ppmp_node_rpmmppStage1.area.seeds (56,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Seeds_checked : ppmp_node_rpmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmppStage1Seeds0_checked, ppmp_node_rpmmppStage1Seeds1_checked, ppmp_node_rpmmppStage1Seeds2_checked, ppmp_node_rpmmppStage1Seeds3_checked, ppmp_node_rpmmppStage1Seeds4_checked, ppmp_node_rpmmppStage1Seeds5_checked, ppmp_node_rpmmppStage1Seeds6_checked, ppmp_node_rpmmppStage1Seeds7_checked]

def ppmp_node_rpmmppStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (79073319) 250000000))⟩,
    ⟨13, true, ((mkRat (227877) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (39773879457) 100000000000))⟩,
    ⟨18, true, ((mkRat (28793854089) 100000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨29, true, ((mkRat (47785023) 100000000))⟩,
    ⟨34, true, ((mkRat (955116004909) 1000000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (135894674823) 250000000000))⟩,
    ⟨47, true, ((mkRat (740962156313) 1000000000000))⟩,
    ⟨48, true, ((mkRat (203501) 500000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (98197013367) 200000000000))⟩,
    ⟨146, true, ((mkRat (20125284483) 125000000000))⟩,
    ⟨147, true, ((mkRat (36889980979) 125000000000))⟩,
    ⟨148, true, ((mkRat (8251762049) 62500000000))⟩,
    ⟨149, true, ((mkRat (63589010671) 500000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (310200811689) 1000000000000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (18983149133) 125000000000))⟩,
    ⟨23, false, ((mkRat (84006709701) 500000000000))⟩,
    ⟨24, false, ((mkRat (420713) 500000))⟩,
    ⟨27, false, ((mkRat (246575261457) 500000000000))⟩,
    ⟨28, false, ((mkRat (420713) 500000))⟩,
    ⟨34, false, ((mkRat (61608235357) 62500000000))⟩,
    ⟨37, false, ((mkRat (98672644209) 200000000000))⟩,
    ⟨38, false, ((mkRat (186574442393) 200000000000))⟩,
    ⟨47, false, ((mkRat (58703653061) 62500000000))⟩,
    ⟨78, false, ((mkRat (142845822689) 200000000000))⟩,
    ⟨123, false, ((mkRat (172655943) 500000000))⟩,
    ⟨124, false, ((mkRat (280194243089) 500000000000))⟩,
    ⟨127, false, ((mkRat (306740907) 500000000))⟩,
    ⟨128, false, ((mkRat (413174600963) 500000000000))⟩,
    ⟨134, false, ((mkRat (622808332849) 1000000000000))⟩,
    ⟨138, false, ((mkRat (165353000507) 200000000000))⟩,
    ⟨147, false, ((mkRat (545017230473) 1000000000000))⟩,
    ⟨178, false, ((mkRat (109403886339) 200000000000))⟩,
    ⟨234, false, ((mkRat (13055050407) 31250000000))⟩,
    ⟨237, false, ((mkRat (32071129809) 200000000000))⟩,
    ⟨238, false, ((mkRat (63684580911) 200000000000))⟩,
    ⟨247, false, ((mkRat (19813782699) 31250000000))⟩,
    ⟨248, false, ((mkRat (674057) 1000000))⟩,
    ⟨347, false, ((mkRat (12981297333) 31250000000))⟩,
    ⟨348, false, ((mkRat (602437769693) 1000000000000))⟩,
    ⟨478, false, ((mkRat (369165515589) 1000000000000))⟩,
    ⟨29, false, ((mkRat (327713) 500000))⟩,
    ⟨38, true, ((mkRat (364789) 500000))⟩,
    ⟨39, false, ((mkRat (746873) 1000000))⟩,
    ⟨236, false, ((mkRat (9957) 62500))⟩,
    ⟨124, true, ((mkRat (173501) 500000))⟩,
    ⟨146, false, ((mkRat (374389) 1000000))⟩,
    ⟨238, true, ((mkRat (155057) 1000000))⟩,
    ⟨137, true, ((mkRat (44977) 200000))⟩,
    ⟨347, true, ((mkRat (102733) 500000))⟩,
    ⟨278, true, ((mkRat (13191) 100000))⟩,
    ⟨189, true, ((mkRat (10853) 100000))⟩,
    ⟨389, true, ((mkRat (3911) 40000))⟩,
    ⟨36, true, ((mkRat (60947) 500000))⟩,
    ⟨46, true, ((mkRat (187039) 500000))⟩,
    ⟨146, true, ((mkRat (140089) 500000))⟩,
    ⟨349, true, ((mkRat (43687) 250000))⟩,
    ⟨16, true, ((mkRat (216547) 1000000))⟩,
    ⟨167, true, ((mkRat (38869) 200000))⟩,
    ⟨26, true, ((mkRat (171829) 1000000))⟩,
    ⟨267, true, ((mkRat (26409) 200000))⟩,
    ⟨179, true, ((mkRat (161357) 1000000))⟩,
    ⟨379, true, ((mkRat (93931) 1000000))⟩,
    ⟨367, true, ((mkRat (29479) 250000))⟩,
    ⟨79, true, ((mkRat (323529) 1000000))⟩,
    ⟨279, true, ((mkRat (35123) 250000))⟩,
    ⟨179, true, ((mkRat (34229) 200000))⟩,
    ⟨27, true, ((mkRat (198437) 500000))⟩,
    ⟨49, true, ((mkRat (382991) 1000000))⟩,
    ⟨37, true, ((mkRat (33281) 100000))⟩,
    ⟨38, true, ((mkRat (734353) 1000000))⟩,
    ⟨78, true, ((mkRat (509529) 1000000))⟩,
    ⟨124, true, ((mkRat (233089) 500000))⟩,
    ⟨127, true, ((mkRat (41939) 100000))⟩,
    ⟨178, true, ((mkRat (14907) 40000))⟩,
    ⟨367, true, ((mkRat (17809) 125000))⟩,
    ⟨46, true, ((mkRat (389051) 1000000))⟩,
    ⟨168, true, ((mkRat (394039) 1000000))⟩,
    ⟨236, false, ((mkRat (133661) 1000000))⟩,
    ⟨39, false, ((mkRat (716379) 1000000))⟩,
    ⟨79, false, ((mkRat (256241) 500000))⟩,
    ⟨129, false, ((mkRat (152181) 250000))⟩,
    ⟨149, true, ((mkRat (15641) 100000))⟩,
    ⟨379, true, ((mkRat (23901) 200000))⟩,
    ⟨389, true, ((mkRat (98303) 1000000))⟩,
    ⟨36, true, ((mkRat (24379) 200000))⟩,
    ⟨29, true, ((mkRat (546577) 1000000))⟩,
    ⟨39, true, ((mkRat (590737) 1000000))⟩,
    ⟨129, true, ((mkRat (125089) 250000))⟩,
    ⟨169, true, ((mkRat (133137) 500000))⟩,
    ⟨278, true, ((mkRat (148053) 1000000))⟩,
    ⟨28, true, ((mkRat (732577) 1000000))⟩,
    ⟨37, true, ((mkRat (357367) 1000000))⟩,
    ⟨38, true, ((mkRat (19551) 25000))⟩,
    ⟨128, true, ((mkRat (350943) 500000))⟩,
    ⟨238, true, ((mkRat (173733) 1000000))⟩,
    ⟨347, true, ((mkRat (30813) 125000))⟩,
    ⟨147, true, ((mkRat (148041) 500000))⟩,
    ⟨278, true, ((mkRat (85429) 500000))⟩,
    ⟨189, true, ((mkRat (109401) 1000000))⟩,
    ⟨389, true, ((mkRat (52819) 500000))⟩,
    ⟨146, true, ((mkRat (302653) 1000000))⟩,
    ⟨349, true, ((mkRat (101013) 500000))⟩,
    ⟨127, true, ((mkRat (14307) 31250))⟩,
    ⟨167, true, ((mkRat (233783) 1000000))⟩,
    ⟨26, true, ((mkRat (44521) 250000))⟩,
    ⟨267, true, ((mkRat (37039) 250000))⟩,
    ⟨269, true, ((mkRat (25673) 200000))⟩,
    ⟨179, true, ((mkRat (22167) 125000))⟩,
    ⟨249, true, ((mkRat (123009) 500000))⟩,
    ⟨348, true, ((mkRat (410149) 1000000))⟩,
    ⟨79, true, ((mkRat (174453) 500000))⟩,
    ⟨279, true, ((mkRat (85051) 500000))⟩,
    ⟨179, true, ((mkRat (48619) 250000))⟩,
    ⟨27, true, ((mkRat (10481) 25000))⟩,
    ⟨48, true, ((mkRat (54049) 125000))⟩,
    ⟨49, true, ((mkRat (440763) 1000000))⟩,
    ⟨38, true, ((mkRat (1263) 1600))⟩,
    ⟨78, true, ((mkRat (267453) 500000))⟩,
    ⟨124, true, ((mkRat (488653) 1000000))⟩,
    ⟨127, true, ((mkRat (474939) 1000000))⟩,
    ⟨128, true, ((mkRat (702757) 1000000))⟩,
    ⟨178, true, ((mkRat (396877) 1000000))⟩,
    ⟨248, true, ((mkRat (216009) 500000))⟩,
    ⟨367, true, ((mkRat (38677) 250000))⟩,
    ⟨168, true, ((mkRat (81101) 200000))⟩,
    ⟨236, false, ((mkRat (33391) 250000))⟩,
    ⟨79, false, ((mkRat (51001) 100000))⟩,
    ⟨189, true, ((mkRat (54749) 500000))⟩,
    ⟨379, true, ((mkRat (122219) 1000000))⟩,
    ⟨389, true, ((mkRat (106449) 1000000))⟩,
    ⟨489, true, ((mkRat (4777) 50000))⟩,
    ⟨467, false, ((mkRat (7878) 15625))⟩,
    ⟨29, true, ((mkRat (567393) 1000000))⟩,
    ⟨39, true, ((mkRat (308391) 500000))⟩,
    ⟨129, true, ((mkRat (107157) 200000))⟩,
    ⟨169, true, ((mkRat (36799) 125000))⟩,
    ⟨28, true, ((mkRat (753393) 1000000))⟩,
    ⟨37, true, ((mkRat (369603) 1000000))⟩,
    ⟨38, true, ((mkRat (816231) 1000000))⟩,
    ⟨128, true, ((mkRat (738283) 1000000))⟩,
    ⟨68, true, ((mkRat (335239) 1000000))⟩,
    ⟨46, true, ((mkRat (399731) 1000000))⟩,
    ⟨238, true, ((mkRat (94811) 500000))⟩,
    ⟨239, true, ((mkRat (7929) 50000))⟩,
    ⟨347, true, ((mkRat (13359) 50000))⟩,
    ⟨349, true, ((mkRat (54987) 250000))⟩,
    ⟨189, true, ((mkRat (7089) 62500))⟩,
    ⟨278, true, ((mkRat (36767) 200000))⟩,
    ⟨389, true, ((mkRat (111173) 1000000))⟩,
    ⟨249, true, ((mkRat (271773) 1000000))⟩,
    ⟨489, true, ((mkRat (101103) 1000000))⟩,
    ⟨146, true, ((mkRat (306891) 1000000))⟩,
    ⟨167, true, ((mkRat (243671) 1000000))⟩,
    ⟨26, true, ((mkRat (44527) 250000))⟩,
    ⟨267, true, ((mkRat (153053) 1000000))⟩,
    ⟨269, true, ((mkRat (34879) 250000))⟩,
    ⟨248, true, ((mkRat (117993) 250000))⟩,
    ⟨249, true, ((mkRat (138651) 500000))⟩,
    ⟨348, true, ((mkRat (213311) 500000))⟩,
    ⟨79, true, ((mkRat (22573) 62500))⟩,
    ⟨279, true, ((mkRat (92563) 500000))⟩,
    ⟨179, true, ((mkRat (205541) 1000000))⟩,
    ⟨27, true, ((mkRat (424161) 1000000))⟩,
    ⟨267, false, ((mkRat (222043) 1000000))⟩,
    ⟨48, true, ((mkRat (89773) 200000))⟩,
    ⟨49, true, ((mkRat (91737) 200000))⟩,
    ⟨38, true, ((mkRat (164191) 200000))⟩,
    ⟨78, true, ((mkRat (17099) 31250))⟩,
    ⟨124, true, ((mkRat (492891) 1000000))⟩,
    ⟨148, true, ((mkRat (138513) 1000000))⟩,
    ⟨127, true, ((mkRat (122431) 250000))⟩,
    ⟨128, true, ((mkRat (742209) 1000000))⟩,
    ⟨178, true, ((mkRat (82393) 200000))⟩,
    ⟨247, false, ((mkRat (126647) 200000))⟩,
    ⟨367, true, ((mkRat (160441) 1000000))⟩,
    ⟨168, true, ((mkRat (523) 1250))⟩,
    ⟨189, true, ((mkRat (56929) 500000))⟩,
    ⟨379, true, ((mkRat (30893) 250000))⟩,
    ⟨389, true, ((mkRat (22339) 200000))⟩,
    ⟨489, true, ((mkRat (101777) 1000000))⟩,
    ⟨168, false, ((mkRat (529087) 1000000))⟩,
    ⟨467, false, ((mkRat (502063) 1000000))⟩,
    ⟨29, true, ((mkRat (287539) 500000))⟩,
    ⟨39, true, ((mkRat (630809) 1000000))⟩,
    ⟨129, true, ((mkRat (554127) 1000000))⟩,
    ⟨169, true, ((mkRat (151807) 500000))⟩,
    ⟨28, true, ((mkRat (380539) 500000))⟩,
    ⟨37, true, ((mkRat (46917) 125000))⟩,
    ⟨38, true, ((mkRat (52219) 62500))⟩,
    ⟨128, true, ((mkRat (152197) 200000))⟩,
    ⟨248, true, ((mkRat (472079) 1000000))⟩,
    ⟨348, true, ((mkRat (21671) 50000))⟩,
    ⟨19, true, ((mkRat (271587) 1000000))⟩,
    ⟨68, true, ((mkRat (341143) 1000000))⟩,
    ⟨46, true, ((mkRat (50991) 125000))⟩,
    ⟨238, true, ((mkRat (39793) 200000))⟩,
    ⟨239, true, ((mkRat (84097) 500000))⟩,
    ⟨347, true, ((mkRat (279991) 1000000))⟩,
    ⟨148, true, ((mkRat (70639) 500000))⟩,
    ⟨349, true, ((mkRat (231303) 1000000))⟩,
    ⟨278, true, ((mkRat (96287) 500000))⟩,
    ⟨389, true, ((mkRat (3573) 31250))⟩,
    ⟨189, true, ((mkRat (58581) 500000))⟩,
    ⟨249, true, ((mkRat (293371) 1000000))⟩,
    ⟨489, true, ((mkRat (106711) 1000000))⟩,
    ⟨146, true, ((mkRat (307691) 1000000))⟩,
    ⟨127, true, ((mkRat (100271) 200000))⟩,
    ⟨167, true, ((mkRat (124287) 500000))⟩,
    ⟨234, true, ((mkRat (274871) 1000000))⟩,
    ⟨267, true, ((mkRat (38977) 250000))⟩,
    ⟨269, true, ((mkRat (72291) 500000))⟩,
    ⟨248, true, ((mkRat (497121) 1000000))⟩,
    ⟨348, true, ((mkRat (443113) 1000000))⟩,
    ⟨79, true, ((mkRat (184247) 500000))⟩,
    ⟨279, true, ((mkRat (48647) 250000))⟩,
    ⟨179, true, ((mkRat (106891) 500000))⟩,
    ⟨27, true, ((mkRat (53377) 125000))⟩,
    ⟨48, true, ((mkRat (116339) 250000))⟩,
    ⟨49, true, ((mkRat (11751) 25000))⟩,
    ⟨38, true, ((mkRat (167629) 200000))⟩,
    ⟨78, true, ((mkRat (277247) 500000))⟩,
    ⟨124, true, ((mkRat (493691) 1000000))⟩,
    ⟨148, true, ((mkRat (82231) 500000))⟩,
    ⟨128, true, ((mkRat (764289) 1000000))⟩,
    ⟨178, true, ((mkRat (52993) 125000))⟩,
    ⟨247, false, ((mkRat (315553) 500000))⟩,
    ⟨348, true, ((mkRat (9047) 20000))⟩,
    ⟨367, true, ((mkRat (81893) 500000))⟩,
    ⟨368, true, ((mkRat (161623) 500000))⟩,
    ⟨168, true, ((mkRat (42689) 100000))⟩,
    ⟨379, true, ((mkRat (24841) 200000))⟩,
    ⟨389, true, ((mkRat (28657) 250000))⟩,
    ⟨268, true, ((mkRat (104669) 500000))⟩,
    ⟨168, false, ((mkRat (131003) 250000))⟩,
    ⟨236, true, ((mkRat (9307) 100000))⟩,
    ⟨467, false, ((mkRat (500031) 1000000))⟩,
    ⟨29, true, ((mkRat (578431) 1000000))⟩,
    ⟨39, true, ((mkRat (19937) 31250))⟩,
    ⟨129, true, ((mkRat (22563) 40000))⟩,
    ⟨169, true, ((mkRat (77097) 250000))⟩,
    ⟨28, true, ((mkRat (764431) 1000000))⟩,
    ⟨37, true, ((mkRat (378681) 1000000))⟩,
    ⟨38, true, ((mkRat (211403) 250000))⟩,
    ⟨123, true, ((mkRat (27907) 100000))⟩,
    ⟨128, true, ((mkRat (774237) 1000000))⟩,
    ⟨348, true, ((mkRat (226321) 500000))⟩,
    ⟨18, true, ((mkRat (147469) 500000))⟩,
    ⟨19, true, ((mkRat (138757) 500000))⟩,
    ⟨68, true, ((mkRat (172211) 500000))⟩,
    ⟨46, true, ((mkRat (1292) 3125))⟩,
    ⟨47, true, ((mkRat (756617) 1000000))⟩,
    ⟨234, true, ((mkRat (286753) 1000000))⟩,
    ⟨238, true, ((mkRat (20497) 100000))⟩,
    ⟨239, true, ((mkRat (174027) 1000000))⟩,
    ⟨268, true, ((mkRat (210989) 1000000))⟩,
    ⟨347, true, ((mkRat (35983) 125000))⟩,
    ⟨349, true, ((mkRat (59657) 250000))⟩,
    ⟨236, true, ((mkRat (47407) 500000))⟩,
    ⟨278, true, ((mkRat (4951) 25000))⟩,
    ⟨389, true, ((mkRat (116117) 1000000))⟩,
    ⟨189, true, ((mkRat (23883) 200000))⟩,
    ⟨249, true, ((mkRat (306861) 1000000))⟩,
    ⟨489, true, ((mkRat (27559) 250000))⟩,
    ⟨146, true, ((mkRat (155397) 500000))⟩,
    ⟨249, true, ((mkRat (310939) 1000000))⟩,
    ⟨127, true, ((mkRat (102339) 200000))⟩,
    ⟨167, true, ((mkRat (254017) 1000000))⟩,
    ⟨234, true, ((mkRat (290129) 1000000))⟩,
    ⟨267, true, ((mkRat (40129) 250000))⟩,
    ⟨269, true, ((mkRat (148519) 1000000))⟩,
    ⟨248, true, ((mkRat (256557) 500000))⟩,
    ⟨348, true, ((mkRat (91001) 200000))⟩,
    ⟨79, true, ((mkRat (186963) 500000))⟩,
    ⟨279, true, ((mkRat (40141) 200000))⟩,
    ⟨179, true, ((mkRat (111953) 500000))⟩,
    ⟨27, true, ((mkRat (53953) 125000))⟩,
    ⟨48, true, ((mkRat (7457) 15625))⟩,
    ⟨49, true, ((mkRat (95473) 200000))⟩,
    ⟨38, true, ((mkRat (847101) 1000000))⟩,
    ⟨78, true, ((mkRat (279963) 500000))⟩,
    ⟨123, true, ((mkRat (140407) 500000))⟩,
    ⟨124, true, ((mkRat (248397) 500000))⟩,
    ⟨148, true, ((mkRat (91779) 500000))⟩,
    ⟨169, false, ((mkRat (73441) 200000))⟩,
    ⟨128, true, ((mkRat (77649) 100000))⟩,
    ⟨178, true, ((mkRat (436321) 1000000))⟩,
    ⟨247, false, ((mkRat (314537) 500000))⟩,
    ⟨248, true, ((mkRat (20567) 40000))⟩,
    ⟨369, true, ((mkRat (11949) 50000))⟩,
    ⟨69, true, ((mkRat (24413) 100000))⟩,
    ⟨168, true, ((mkRat (436813) 1000000))⟩,
    ⟨379, true, ((mkRat (4983) 40000))⟩,
    ⟨389, true, ((mkRat (116281) 1000000))⟩,
    ⟨367, true, ((mkRat (33263) 200000))⟩,
    ⟨69, false, ((mkRat (62521) 200000))⟩,
    ⟨268, true, ((mkRat (214193) 1000000))⟩,
    ⟨236, true, ((mkRat (5991) 62500))⟩,
    ⟨467, false, ((mkRat (498249) 1000000))⟩,
    ⟨29, true, ((mkRat (290781) 500000))⟩,
    ⟨39, true, ((mkRat (6419) 10000))⟩,
    ⟨129, true, ((mkRat (71463) 125000))⟩,
    ⟨169, true, ((mkRat (31437) 100000))⟩,
    ⟨28, true, ((mkRat (383781) 500000))⟩,
    ⟨37, true, ((mkRat (38121) 100000))⟩,
    ⟨38, true, ((mkRat (851181) 1000000))⟩,
    ⟨123, true, ((mkRat (4404) 15625))⟩,
    ⟨128, true, ((mkRat (784119) 1000000))⟩,
    ⟨348, true, ((mkRat (93029) 200000))⟩,
    ⟨18, true, ((mkRat (300961) 1000000))⟩,
    ⟨19, true, ((mkRat (28127) 100000))⟩,
    ⟨68, true, ((mkRat (173487) 500000))⟩,
    ⟨46, true, ((mkRat (417607) 1000000))⟩,
    ⟨47, true, ((mkRat (7683) 10000))⟩,
    ⟨234, true, ((mkRat (298603) 1000000))⟩,
    ⟨238, true, ((mkRat (104927) 500000))⟩,
    ⟨239, true, ((mkRat (178877) 1000000))⟩,
    ⟨347, true, ((mkRat (18317) 62500))⟩,
    ⟨349, true, ((mkRat (243519) 1000000))⟩,
    ⟨236, true, ((mkRat (98139) 1000000))⟩,
    ⟨278, true, ((mkRat (202477) 1000000))⟩,
    ⟨389, true, ((mkRat (14659) 125000))⟩,
    ⟨189, true, ((mkRat (12103) 100000))⟩,
    ⟨249, true, ((mkRat (158443) 500000))⟩,
    ⟨489, true, ((mkRat (56349) 500000))⟩,
    ⟨146, true, ((mkRat (156791) 500000))⟩,
    ⟨249, true, ((mkRat (160823) 500000))⟩,
    ⟨127, true, ((mkRat (52113) 100000))⟩,
    ⟨167, true, ((mkRat (258139) 1000000))⟩,
    ⟨267, true, ((mkRat (165411) 1000000))⟩,
    ⟨269, true, ((mkRat (152087) 1000000))⟩,
    ⟨248, true, ((mkRat (131187) 250000))⟩,
    ⟨679, false, ((mkRat (133437) 500000))⟩,
    ⟨79, true, ((mkRat (37753) 100000))⟩,
    ⟨279, true, ((mkRat (206687) 1000000))⟩,
    ⟨179, true, ((mkRat (58253) 250000))⟩,
    ⟨27, true, ((mkRat (436519) 1000000))⟩,
    ⟨48, true, ((mkRat (121847) 250000))⟩,
    ⟨49, true, ((mkRat (30141) 62500))⟩,
    ⟨38, true, ((mkRat (213043) 250000))⟩,
    ⟨79, false, ((mkRat (486479) 1000000))⟩,
    ⟨78, true, ((mkRat (56353) 100000))⟩,
    ⟨123, true, ((mkRat (284139) 1000000))⟩,
    ⟨124, true, ((mkRat (249791) 500000))⟩,
    ⟨148, true, ((mkRat (9899) 50000))⟩,
    ⟨149, true, ((mkRat (26563) 125000))⟩,
    ⟨169, false, ((mkRat (363637) 1000000))⟩,
    ⟨128, true, ((mkRat (392867) 500000))⟩,
    ⟨178, true, ((mkRat (223521) 500000))⟩,
    ⟨247, false, ((mkRat (156823) 250000))⟩,
    ⟨248, true, ((mkRat (32959) 62500))⟩,
    ⟨369, true, ((mkRat (30467) 125000))⟩,
    ⟨69, true, ((mkRat (246023) 1000000))⟩,
    ⟨168, true, ((mkRat (22257) 50000))⟩,
    ⟨379, true, ((mkRat (62427) 500000))⟩,
    ⟨389, true, ((mkRat (58691) 500000))⟩,
    ⟨367, true, ((mkRat (168533) 1000000))⟩,
    ⟨69, false, ((mkRat (31117) 100000))⟩,
    ⟨268, true, ((mkRat (217913) 1000000))⟩,
    ⟨236, true, ((mkRat (49273) 500000))⟩,
    ⟨467, false, ((mkRat (496691) 1000000))⟩,
    ⟨29, true, ((mkRat (584779) 1000000))⟩,
    ⟨39, true, ((mkRat (40277) 62500))⟩,
    ⟨129, true, ((mkRat (578247) 1000000))⟩,
    ⟨169, true, ((mkRat (63843) 200000))⟩,
    ⟨28, true, ((mkRat (770779) 1000000))⟩,
    ⟨37, true, ((mkRat (95857) 250000))⟩,
    ⟨38, true, ((mkRat (427407) 500000))⟩,
    ⟨123, true, ((mkRat (142273) 500000))⟩,
    ⟨128, true, ((mkRat (792277) 1000000))⟩,
    ⟨348, true, ((mkRat (473599) 1000000))⟩,
    ⟨18, true, ((mkRat (38249) 125000))⟩,
    ⟨19, true, ((mkRat (283771) 1000000))⟩,
    ⟨17, true, ((mkRat (10027) 25000))⟩,
    ⟨68, true, ((mkRat (174441) 500000))⟩,
    ⟨46, true, ((mkRat (210443) 500000))⟩,
    ⟨47, true, ((mkRat (194323) 250000))⟩,
    ⟨238, true, ((mkRat (214017) 1000000))⟩,
    ⟨239, true, ((mkRat (45881) 250000))⟩,
    ⟨347, true, ((mkRat (296801) 1000000))⟩,
    ⟨349, true, ((mkRat (3087) 12500))⟩,
    ⟨236, true, ((mkRat (101231) 1000000))⟩,
    ⟨278, true, ((mkRat (51531) 250000))⟩,
    ⟨389, true, ((mkRat (59067) 500000))⟩,
    ⟨189, true, ((mkRat (122313) 1000000))⟩,
    ⟨249, true, ((mkRat (162569) 500000))⟩,
    ⟨489, true, ((mkRat (114563) 1000000))⟩,
    ⟨349, true, ((mkRat (49393) 200000))⟩,
    ⟨146, true, ((mkRat (158217) 500000))⟩,
    ⟨127, true, ((mkRat (529061) 1000000))⟩,
    ⟨47, true, ((mkRat (388653) 500000))⟩,
    ⟨167, true, ((mkRat (261623) 1000000))⟩,
    ⟨267, true, ((mkRat (169629) 1000000))⟩,
    ⟨269, true, ((mkRat (38737) 250000))⟩,
    ⟨248, true, ((mkRat (66723) 125000))⟩,
    ⟨249, true, ((mkRat (3311) 10000))⟩,
    ⟨679, false, ((mkRat (131699) 500000))⟩,
    ⟨79, true, ((mkRat (190207) 500000))⟩,
    ⟨279, true, ((mkRat (211971) 1000000))⟩,
    ⟨179, true, ((mkRat (240497) 1000000))⟩,
    ⟨27, true, ((mkRat (440737) 1000000))⟩,
    ⟨48, true, ((mkRat (247921) 500000))⟩,
    ⟨49, true, ((mkRat (242851) 500000))⟩,
    ⟨38, true, ((mkRat (427783) 500000))⟩,
    ⟨79, false, ((mkRat (15049) 31250))⟩,
    ⟨78, true, ((mkRat (283207) 500000))⟩,
    ⟨123, true, ((mkRat (287231) 1000000))⟩,
    ⟨124, true, ((mkRat (251217) 500000))⟩,
    ⟨148, true, ((mkRat (52467) 250000))⟩,
    ⟨149, true, ((mkRat (22481) 100000))⟩,
    ⟨169, false, ((mkRat (45097) 125000))⟩,
    ⟨128, true, ((mkRat (19839) 25000))⟩,
    ⟨178, true, ((mkRat (45581) 100000))⟩,
    ⟨247, false, ((mkRat (312867) 500000))⟩,
    ⟨248, true, ((mkRat (538663) 1000000))⟩,
    ⟨348, true, ((mkRat (239831) 500000))⟩,
    ⟨478, true, ((mkRat (300563) 1000000))⟩,
    ⟨368, true, ((mkRat (68231) 200000))⟩,
    ⟨369, true, ((mkRat (49579) 200000))⟩,
    ⟨68, true, ((mkRat (87481) 250000))⟩,
    ⟨69, true, ((mkRat (247671) 1000000))⟩,
    ⟨168, true, ((mkRat (28253) 62500))⟩,
    ⟨468, true, ((mkRat (206317) 500000))⟩,
    ⟨139, false, ((mkRat (561887) 1000000))⟩,
    ⟨379, true, ((mkRat (1251) 10000))⟩,
    ⟨389, true, ((mkRat (118217) 1000000))⟩,
    ⟨367, true, ((mkRat (85191) 500000))⟩,
    ⟨46, true, ((mkRat (423057) 1000000))⟩,
    ⟨69, false, ((mkRat (310183) 1000000))⟩,
    ⟨268, true, ((mkRat (22109) 100000))⟩,
    ⟨168, false, ((mkRat (25613) 50000))⟩,
    ⟨167, false, ((mkRat (163427) 500000))⟩,
    ⟨467, false, ((mkRat (495381) 1000000))⟩,
    ⟨29, true, ((mkRat (293841) 500000))⟩,
    ⟨39, true, ((mkRat (161597) 250000))⟩,
    ⟨129, true, ((mkRat (584037) 1000000))⟩,
    ⟨169, true, ((mkRat (161701) 500000))⟩,
    ⟨24, true, ((mkRat (138833) 200000))⟩,
    ⟨28, true, ((mkRat (386841) 500000))⟩,
    ⟨37, true, ((mkRat (385277) 1000000))⟩,
    ⟨38, true, ((mkRat (171521) 200000))⟩,
    ⟨128, true, ((mkRat (15987) 20000))⟩,
    ⟨18, true, ((mkRat (77541) 250000))⟩,
    ⟨19, true, ((mkRat (71387) 250000))⟩,
    ⟨17, true, ((mkRat (404819) 1000000))⟩,
    ⟨68, true, ((mkRat (350471) 1000000))⟩,
    ⟨47, true, ((mkRat (392351) 500000))⟩,
    ⟨238, true, ((mkRat (217683) 1000000))⟩,
    ⟨239, true, ((mkRat (9389) 50000))⟩,
    ⟨347, true, ((mkRat (29961) 100000))⟩,
    ⟨349, true, ((mkRat (124751) 500000))⟩,
    ⟨236, true, ((mkRat (103843) 1000000))⟩,
    ⟨389, true, ((mkRat (118847) 1000000))⟩,
    ⟨189, true, ((mkRat (123387) 1000000))⟩,
    ⟨249, true, ((mkRat (331993) 1000000))⟩,
    ⟨489, true, ((mkRat (14503) 125000))⟩,
    ⟨349, true, ((mkRat (251003) 1000000))⟩,
    ⟨146, true, ((mkRat (159537) 500000))⟩,
    ⟨37, false, ((mkRat (118907) 250000))⟩,
    ⟨127, true, ((mkRat (268031) 500000))⟩,
    ⟨46, true, ((mkRat (85367) 200000))⟩,
    ⟨47, true, ((mkRat (790037) 1000000))⟩,
    ⟨348, true, ((mkRat (30153) 62500))⟩,
    ⟨16, true, ((mkRat (27073) 125000))⟩,
    ⟨167, true, ((mkRat (132539) 500000))⟩,
    ⟨234, true, ((mkRat (32097) 100000))⟩,
    ⟨239, true, ((mkRat (46981) 250000))⟩,
    ⟨278, true, ((mkRat (10513) 50000))⟩,
    ⟨267, true, ((mkRat (10857) 62500))⟩,
    ⟨269, true, ((mkRat (157503) 1000000))⟩,
    ⟨248, true, ((mkRat (542661) 1000000))⟩,
    ⟨249, true, ((mkRat (342179) 1000000))⟩,
    ⟨679, false, ((mkRat (130237) 500000))⟩,
    ⟨79, true, ((mkRat (382799) 1000000))⟩,
    ⟨279, true, ((mkRat (216583) 1000000))⟩,
    ⟨179, true, ((mkRat (247041) 1000000))⟩,
    ⟨24, false, ((mkRat (104097) 125000))⟩,
    ⟨24, true, ((mkRat (697943) 1000000))⟩,
    ⟨27, true, ((mkRat (22241) 50000))⟩,
    ⟨48, true, ((mkRat (504691) 1000000))⟩,
    ⟨49, true, ((mkRat (24487) 50000))⟩,
    ⟨38, true, ((mkRat (171647) 200000))⟩,
    ⟨79, false, ((mkRat (477657) 1000000))⟩,
    ⟨78, true, ((mkRat (568799) 1000000))⟩,
    ⟨123, true, ((mkRat (289843) 1000000))⟩,
    ⟨124, true, ((mkRat (252537) 500000))⟩,
    ⟨148, true, ((mkRat (44277) 200000))⟩,
    ⟨149, true, ((mkRat (238529) 1000000))⟩,
    ⟨169, false, ((mkRat (358221) 1000000))⟩,
    ⟨128, true, ((mkRat (100053) 125000))⟩,
    ⟨178, true, ((mkRat (115857) 250000))⟩,
    ⟨247, false, ((mkRat (78053) 125000))⟩,
    ⟨248, true, ((mkRat (551203) 1000000))⟩,
    ⟨478, true, ((mkRat (37753) 125000))⟩,
    ⟨369, true, ((mkRat (252613) 1000000))⟩,
    ⟨69, true, ((mkRat (6227) 25000))⟩,
    ⟨168, true, ((mkRat (114493) 250000))⟩,
    ⟨169, true, ((mkRat (81039) 250000))⟩,
    ⟨468, true, ((mkRat (105101) 250000))⟩,
    ⟨139, false, ((mkRat (280799) 500000))⟩,
    ⟨379, true, ((mkRat (15663) 125000))⟩,
    ⟨389, true, ((mkRat (118917) 1000000))⟩,
    ⟨489, true, ((mkRat (3647) 31250))⟩,
    ⟨367, true, ((mkRat (86007) 500000))⟩,
    ⟨236, false, ((mkRat (333) 2500))⟩,
    ⟨69, false, ((mkRat (154609) 500000))⟩,
    ⟨268, true, ((mkRat (224311) 1000000))⟩,
    ⟨168, false, ((mkRat (509039) 1000000))⟩,
    ⟨167, false, ((mkRat (323279) 1000000))⟩,
    ⟨467, false, ((mkRat (7723) 15625))⟩,
    ⟨29, true, ((mkRat (591433) 1000000))⟩,
    ⟨39, true, ((mkRat (647977) 1000000))⟩,
    ⟨129, true, ((mkRat (294637) 500000))⟩,
    ⟨169, true, ((mkRat (163637) 500000))⟩,
    ⟨28, true, ((mkRat (777433) 1000000))⟩,
    ⟨37, true, ((mkRat (386909) 1000000))⟩,
    ⟨38, true, ((mkRat (429947) 500000))⟩,
    ⟨128, true, ((mkRat (805661) 1000000))⟩,
    ⟨189, false, ((mkRat (36019) 250000))⟩,
    ⟨248, true, ((mkRat (551883) 1000000))⟩,
    ⟨18, true, ((mkRat (39309) 125000))⟩,
    ⟨19, true, ((mkRat (57513) 200000))⟩,
    ⟨17, true, ((mkRat (408313) 1000000))⟩,
    ⟨68, true, ((mkRat (8801) 25000))⟩,
    ⟨47, true, ((mkRat (395841) 500000))⟩,
    ⟨238, true, ((mkRat (221471) 1000000))⟩,
    ⟨347, true, ((mkRat (151313) 500000))⟩,
    ⟨236, true, ((mkRat (13309) 125000))⟩,
    ⟨389, true, ((mkRat (119519) 1000000))⟩,
    ⟨189, true, ((mkRat (1944) 15625))⟩,
    ⟨489, true, ((mkRat (118043) 1000000))⟩,
    ⟨349, true, ((mkRat (50927) 200000))⟩,
    ⟨146, true, ((mkRat (321547) 1000000))⟩,
    ⟨37, false, ((mkRat (58651) 125000))⟩,
    ⟨127, true, ((mkRat (108481) 200000))⟩,
    ⟨46, true, ((mkRat (108221) 250000))⟩,
    ⟨47, true, ((mkRat (32093) 40000))⟩,
    ⟨348, true, ((mkRat (492389) 1000000))⟩,
    ⟨234, true, ((mkRat (330683) 1000000))⟩,
    ⟨239, true, ((mkRat (96251) 500000))⟩,
    ⟨278, true, ((mkRat (215609) 1000000))⟩,
    ⟨26, true, ((mkRat (44549) 250000))⟩,
    ⟨267, true, ((mkRat (11117) 62500))⟩,
    ⟨269, true, ((mkRat (2501) 15625))⟩,
    ⟨249, true, ((mkRat (176707) 500000))⟩,
    ⟨679, false, ((mkRat (257731) 1000000))⟩,
    ⟨79, true, ((mkRat (385161) 1000000))⟩,
    ⟨279, true, ((mkRat (44177) 200000))⟩,
    ⟨179, true, ((mkRat (253389) 1000000))⟩,
    ⟨24, false, ((mkRat (823063) 1000000))⟩,
    ⟨24, true, ((mkRat (8801) 12500))⟩,
    ⟨27, true, ((mkRat (112267) 250000))⟩,
    ⟨48, true, ((mkRat (64329) 125000))⟩,
    ⟨49, true, ((mkRat (123343) 250000))⟩,
    ⟨38, true, ((mkRat (53781) 62500))⟩,
    ⟨79, false, ((mkRat (473949) 1000000))⟩,
    ⟨78, true, ((mkRat (571161) 1000000))⟩,
    ⟨123, true, ((mkRat (36559) 125000))⟩,
    ⟨124, true, ((mkRat (507547) 1000000))⟩,
    ⟨169, false, ((mkRat (17783) 50000))⟩,
    ⟨128, true, ((mkRat (80669) 100000))⟩,
    ⟨178, true, ((mkRat (94161) 200000))⟩,
    ⟨248, true, ((mkRat (564457) 1000000))⟩,
    ⟨369, true, ((mkRat (257419) 1000000))⟩,
    ⟨36, false, ((mkRat (193949) 1000000))⟩,
    ⟨69, true, ((mkRat (250709) 1000000))⟩,
    ⟨168, true, ((mkRat (92757) 200000))⟩,
    ⟨169, true, ((mkRat (164529) 500000))⟩,
    ⟨379, true, ((mkRat (31371) 250000))⟩,
    ⟨389, true, ((mkRat (59793) 500000))⟩,
    ⟨489, true, ((mkRat (29817) 250000))⟩,
    ⟨367, true, ((mkRat (21701) 125000))⟩,
    ⟨236, false, ((mkRat (132723) 1000000))⟩,
    ⟨167, false, ((mkRat (19983) 62500))⟩,
    ⟨168, false, ((mkRat (63103) 125000))⟩,
    ⟨29, true, ((mkRat (9313) 15625))⟩,
    ⟨39, true, ((mkRat (649357) 1000000))⟩,
    ⟨129, true, ((mkRat (74271) 125000))⟩,
    ⟨28, true, ((mkRat (48877) 62500))⟩,
    ⟨37, true, ((mkRat (388503) 1000000))⟩,
    ⟨38, true, ((mkRat (861943) 1000000))⟩,
    ⟨128, true, ((mkRat (12681) 15625))⟩,
    ⟨189, false, ((mkRat (69591) 500000))⟩,
    ⟨248, true, ((mkRat (282841) 500000))⟩,
    ⟨18, true, ((mkRat (319261) 1000000))⟩,
    ⟨17, true, ((mkRat (411999) 1000000))⟩,
    ⟨29, true, ((mkRat (597899) 1000000))⟩,
    ⟨238, true, ((mkRat (11291) 50000))⟩,
    ⟨347, true, ((mkRat (152697) 500000))⟩,
    ⟨236, true, ((mkRat (21833) 200000))⟩,
    ⟨389, true, ((mkRat (60113) 500000))⟩,
    ⟨278, true, ((mkRat (109943) 500000))⟩,
    ⟨19, false, ((mkRat (38673) 100000))⟩,
    ⟨489, true, ((mkRat (15019) 125000))⟩,
    ⟨349, true, ((mkRat (51609) 200000))⟩,
    ⟨146, true, ((mkRat (81179) 250000))⟩,
    ⟨127, true, ((mkRat (34287) 62500))⟩,
    ⟨47, true, ((mkRat (8141) 10000))⟩,
    ⟨348, true, ((mkRat (502011) 1000000))⟩,
    ⟨234, true, ((mkRat (170973) 500000))⟩,
    ⟨238, true, ((mkRat (28239) 125000))⟩,
    ⟨26, true, ((mkRat (178313) 1000000))⟩,
    ⟨267, true, ((mkRat (36411) 200000))⟩,
    ⟨79, true, ((mkRat (387699) 1000000))⟩,
    ⟨12, false, ((mkRat (111997) 250000))⟩,
    ⟨24, false, ((mkRat (4059) 5000))⟩,
    ⟨23, true, ((mkRat (93529) 1000000))⟩,
    ⟨27, true, ((mkRat (56671) 125000))⟩,
    ⟨28, true, ((mkRat (783899) 1000000))⟩,
    ⟨48, true, ((mkRat (262127) 500000))⟩,
    ⟨38, true, ((mkRat (862583) 1000000))⟩,
    ⟨78, true, ((mkRat (573699) 1000000))⟩]
theorem ppmp_node_rpmmppStage1Records_eq : ppmp_node_rpmmppStage1Records = ppmp_node_rpmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmppStage1Area0_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area1_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area2_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area3_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area4_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area5_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area6_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area7_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area8_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area9_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area10_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area11_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area12_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area13_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area14_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area15_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area16_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area17_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area18_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area19_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area20_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area21_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area22_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area23_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area24_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area25_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area26_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area27_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area28_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area29_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area30_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area31_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area32_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area33_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area34_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area35_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area36_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area37_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area38_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area39_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area40_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area41_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (492,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area42_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (504,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area43_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (516,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area44_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (528,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area45_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (540,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area46_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (552,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area47_checked :
    ppmp_node_rpmmppStage1.area.checkSlice .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records (564,7) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Area_checked :
    ppmp_node_rpmmppStage1.area.check .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 7)] ppmp_node_rpmmppStage1Records_eq (by decide +kernel) ppmp_node_rpmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmppStage1Area0_checked, ppmp_node_rpmmppStage1Area1_checked, ppmp_node_rpmmppStage1Area2_checked, ppmp_node_rpmmppStage1Area3_checked, ppmp_node_rpmmppStage1Area4_checked, ppmp_node_rpmmppStage1Area5_checked, ppmp_node_rpmmppStage1Area6_checked, ppmp_node_rpmmppStage1Area7_checked, ppmp_node_rpmmppStage1Area8_checked, ppmp_node_rpmmppStage1Area9_checked, ppmp_node_rpmmppStage1Area10_checked, ppmp_node_rpmmppStage1Area11_checked, ppmp_node_rpmmppStage1Area12_checked, ppmp_node_rpmmppStage1Area13_checked, ppmp_node_rpmmppStage1Area14_checked, ppmp_node_rpmmppStage1Area15_checked, ppmp_node_rpmmppStage1Area16_checked, ppmp_node_rpmmppStage1Area17_checked, ppmp_node_rpmmppStage1Area18_checked, ppmp_node_rpmmppStage1Area19_checked, ppmp_node_rpmmppStage1Area20_checked, ppmp_node_rpmmppStage1Area21_checked, ppmp_node_rpmmppStage1Area22_checked, ppmp_node_rpmmppStage1Area23_checked, ppmp_node_rpmmppStage1Area24_checked, ppmp_node_rpmmppStage1Area25_checked, ppmp_node_rpmmppStage1Area26_checked, ppmp_node_rpmmppStage1Area27_checked, ppmp_node_rpmmppStage1Area28_checked, ppmp_node_rpmmppStage1Area29_checked, ppmp_node_rpmmppStage1Area30_checked, ppmp_node_rpmmppStage1Area31_checked, ppmp_node_rpmmppStage1Area32_checked, ppmp_node_rpmmppStage1Area33_checked, ppmp_node_rpmmppStage1Area34_checked, ppmp_node_rpmmppStage1Area35_checked, ppmp_node_rpmmppStage1Area36_checked, ppmp_node_rpmmppStage1Area37_checked, ppmp_node_rpmmppStage1Area38_checked, ppmp_node_rpmmppStage1Area39_checked, ppmp_node_rpmmppStage1Area40_checked, ppmp_node_rpmmppStage1Area41_checked, ppmp_node_rpmmppStage1Area42_checked, ppmp_node_rpmmppStage1Area43_checked, ppmp_node_rpmmppStage1Area44_checked, ppmp_node_rpmmppStage1Area45_checked, ppmp_node_rpmmppStage1Area46_checked, ppmp_node_rpmmppStage1Area47_checked]

theorem ppmp_node_rpmmppStage1Factors0_checked :
    (listSlice ppmp_node_rpmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Factors1_checked :
    (listSlice ppmp_node_rpmmppStage1.coordinate.factors (8,3)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Factors_checked : ppmp_node_rpmmppStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmppStage1Factors0_checked, ppmp_node_rpmmppStage1Factors1_checked]

def ppmp_node_rpmmppStage1CutData1 : List Cut := (ppmp_node_rpmmppStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rpmmppStage1CutBox1 : Box := [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (783899) 1000000), (mkRat (420713) 500000)), ((mkRat (22231) 200000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (538809) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (931631) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))]
theorem ppmp_node_rpmmppStage1Cut1_checked : fastRefineBox (ppmp_node_rpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1CutData1 = some ppmp_node_rpmmppStage1CutBox1 := by
  decide +kernel

def ppmp_node_rpmmppStage1CutData2 : List Cut := (ppmp_node_rpmmppStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rpmmppStage1CutBox2 : Box := [((mkRat (227877) 500000), (mkRat (571487) 1000000)), ((mkRat (783899) 1000000), (mkRat (4059) 5000)), ((mkRat (22231) 200000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (91411) 100000), 1), ((mkRat (538809) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (98899) 125000)), ((mkRat (932809) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))]
theorem ppmp_node_rpmmppStage1Cut2_checked : fastRefineBox (ppmp_node_rpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage1CutBox1 ppmp_node_rpmmppStage1CutData2 = some ppmp_node_rpmmppStage1CutBox2 := by
  decide +kernel

def ppmp_node_rpmmppStage1CutData3 : List Cut := (ppmp_node_rpmmppStage1.coordinate.updates.drop 10).take 4
def ppmp_node_rpmmppStage1CutBox3 : Box := [((mkRat (227877) 500000), (mkRat (571487) 1000000)), ((mkRat (783899) 1000000), (mkRat (50323) 62500)), ((mkRat (22231) 200000), (mkRat (199677) 1000000)), ((mkRat (162733) 1000000), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (91411) 100000), 1), ((mkRat (538809) 1000000), (mkRat (586089) 1000000)), ((mkRat (649519) 1000000), (mkRat (146953) 200000)), ((mkRat (932809) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))]
theorem ppmp_node_rpmmppStage1Cut3_checked : fastRefineBox (ppmp_node_rpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage1CutBox2 ppmp_node_rpmmppStage1CutData3 = some ppmp_node_rpmmppStage1CutBox3 := by
  decide +kernel

theorem ppmp_node_rpmmppStage1Cuts_checked :
    fastRefineBox (ppmp_node_rpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1.coordinate.updates = some ppmp_node_rpmmppStage1.coordinate.final := by
  let chunks := ppmp_node_rpmmppStage1CutData1 ++ (ppmp_node_rpmmppStage1CutData2 ++ (ppmp_node_rpmmppStage1CutData3))
  have hUpdates : chunks = ppmp_node_rpmmppStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rpmmppStage1CutBox3 = ppmp_node_rpmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage1Input updates = some ppmp_node_rpmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rpmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rpmmppStage1Cut1_checked (fastRefineBox_compose ppmp_node_rpmmppStage1Cut2_checked (ppmp_node_rpmmppStage1Cut3_checked))))

theorem ppmp_node_rpmmppStage1Coordinate_checked :
    ppmp_node_rpmmppStage1.coordinate.check .ppmp ppmp_node_rpmmppStage1Input ppmp_node_rpmmppStage1Facts3 ppmp_node_rpmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rpmmppStage1Factors_checked ppmp_node_rpmmppStage1Cuts_checked

theorem ppmp_node_rpmmppStage1_checked : ppmp_node_rpmmppStage1.check .ppmp ppmp_node_rpmmppStage1Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rpmmppStage1Signs_checked ppmp_node_rpmmppStage1Area_checked (ppmp_node_rpmmppStage1Records_eq ▸ ppmp_node_rpmmppStage1Coordinate_checked)

theorem ppmp_node_rpmmppEnd_checked : ppmp_node_rpmmppEnd.check .ppmp [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (452323) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rpmmppStage1_checked
  decide +kernel

def ppmp_node_rpmmpp : Branch :=
  .refine ppmp_node_rpmmppStage0 (.coordinateEnd ppmp_node_rpmmppEnd)

theorem ppmp_node_rpmmpp_checked : ppmp_node_rpmmpp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpmmppStage0.check .ppmp ppmp_node_rpmmppStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) && (ppmp_node_rpmmppEnd.check .ppmp [((mkRat (227877) 500000), (mkRat (84451) 125000)), ((mkRat (347) 500), (mkRat (420713) 500000)), ((mkRat (106251) 1000000), (mkRat (199677) 1000000)), ((mkRat (8393) 62500), (mkRat (224783) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (73149) 200000), (mkRat (331459) 500000)), ((mkRat (139061) 1000000), (mkRat (72037) 200000)), ((mkRat (174541) 200000), 1), ((mkRat (452323) 1000000), (mkRat (586089) 1000000)), ((mkRat (126357) 200000), (mkRat (161669) 200000)), ((mkRat (865907) 1000000), 1), ((mkRat (521229) 1000000), (mkRat (181501) 250000)), ((mkRat (137709) 200000), (mkRat (86203) 100000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))) = true
  rw [ppmp_node_rpmmppStage0_checked, ppmp_node_rpmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
