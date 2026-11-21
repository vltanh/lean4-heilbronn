module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (4512376511) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-1945793121) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2240285613) 6250000000)),
    .box (0, 4, 6) false ((mkRat (45127052383) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-96980054881) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48003155567) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-6469580279) 40000000000)),
    .box (1, 2, 9) true ((mkRat (988290331) 50000000000)),
    .box (1, 3, 8) true ((mkRat (9985691) 3125000000)),
    .box (2, 4, 8) false ((mkRat (-647739997) 40000000000)),
    .box (2, 7, 9) true ((mkRat (257490661) 6250000000)),
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [9], 8, ((1, 7, 8), false)⟩ false ((mkRat (136074867739) 250000000000)),
    .quadrilateral ⟨(0, 7, 4, 1), [6, 9], 8, ((0, 7, 8), false), ((mkRat (20195899709) 20000000000))⟩,
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 7, 8, 9⟩ ((1, 8, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (14277728157) 40000000000))),
    (.floor (0, 1, 9) false, ((mkRat (7757956437) 50000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (14277588353) 40000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (48003155567) 250000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (1118256607) 2000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (22365207091) 40000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (573) 625))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (7864269583) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (33768915839) 40000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (986153559) 2000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (31764212129) 50000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (1, 4, 7) false .box, ((mkRat (136074867739) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (565280619589) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (5572720417) 10000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [41, 30, 15], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [44, 34, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (472223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [2, 14, 3, 12, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (24147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [7, 16, 8, 11, 43], ⟨areaIndex (0, 3, 9), true, ((mkRat (426393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [8, 14, 55, 12, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (202287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [28, 8, 30, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [27, 1, 23, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (90271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 10, 34, 7, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (32341) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 10, 34, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (27017) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [29, 24, 34, 58, 50], ⟨areaIndex (1, 4, 9), true, ((mkRat (52653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [27, 34, 29, 33, 50], ⟨areaIndex (4, 7, 9), true, ((mkRat (129477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [30, 2, 21, 15, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (93479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [27, 16, 62, 8, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (38031) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 6⟩), [59, 13, 31, 57, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (145503) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [21, 60, 64, 1, 25, 7, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (18347) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 7 8 9), [63, 60, 36, 1, 25, 10, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (108019) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [18, 12, 20, 6, 19, 8, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (130051) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [58, 12, 22, 8, 20, 9, 39], ⟨areaIndex (3, 4, 6), true, ((mkRat (172569) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [59, 16, 34, 8, 29, 15, 43], ⟨areaIndex (3, 8, 9), true, ((mkRat (43607) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [12, 66, 16, 20, 14, 21, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (114797) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 0 6 7 9), [12, 61, 71, 1, 14, 23, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (11767) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [27, 54, 9, 20, 8, 72, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (48599) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [59, 54, 10, 20, 57, 72, 40], ⟨areaIndex (1, 6, 8), true, ((mkRat (64199) 500000))⟩⟩,
    ⟨.relation (.six 1 7 4 6 8 9), [31, 25, 34, 73, 32, 63, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (96857) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 29, 16, 69, 14, 27, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (122599) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 36, 29, 15, 60, 30, 42], ⟨areaIndex (4, 7, 8), true, ((mkRat (77537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [58, 40, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (26167) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [74, 54, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (158993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 7, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 7, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [59, 7, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (213679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 14, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (308599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [13, 14, 75], ⟨areaIndex (0, 8, 9), true, ((mkRat (282857) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [68, 19, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (316051) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [62, 61, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (327783) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 61, 67], ⟨areaIndex (1, 4, 8), true, ((mkRat (12253) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 70, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (90107) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 65, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (331503) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 70, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (90107) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 9, 7) false)) ⟨areaIndex (3, 6, 7), areaIndex (3, 7, 9), areaIndex (3, 6, 9), (mkRat (1023) 1000)⟩, [89, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (150919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [78, 20, 56, 54, 10, 87, 88], ⟨areaIndex (4, 6, 8), true, ((mkRat (355623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [78, 20, 56, 54, 60, 61, 29], ⟨areaIndex (4, 6, 9), true, ((mkRat (2313) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [78, 20, 56, 54, 83, 25, 90], ⟨areaIndex (6, 7, 9), true, ((mkRat (147793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [41, 30, 15, 82, 7, 49], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [42, 91, 14, 56, 7, 60], ⟨areaIndex (0, 4, 6), true, ((mkRat (181621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [43, 62, 83, 60, 1, 86], ⟨areaIndex (1, 4, 9), true, ((mkRat (110381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [43, 62, 83, 60, 6, 26], ⟨areaIndex (2, 7, 9), true, ((mkRat (60009) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [44, 92, 13, 96, 82, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (109863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 7, true⟩, [44, 34, 84, 60, 43, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (489553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [44, 34, 84, 60, 81, 27, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (2917) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [44, 34, 84, 60, 80, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (32533) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [100, 94, 14, 12, 1, 86, 97], ⟨areaIndex (1, 4, 6), true, ((mkRat (140903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 4, true⟩, [100, 94, 14, 12, 40, 27, 29], ⟨areaIndex (3, 4, 6), false, ((mkRat (464177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 7, true⟩, [100, 94, 14, 12, 41, 51], ⟨areaIndex (3, 6, 7), false, ((mkRat (67097) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [46, 68, 20, 19, 25, 98, 101], ⟨areaIndex (6, 7, 9), true, ((mkRat (9643) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [48, 102, 25, 97, 74, 92, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (29267) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [49, 77, 30, 88, 7, 81], ⟨areaIndex (0, 3, 8), true, ((mkRat (108859) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [49, 77, 30, 88, 40, 43], ⟨areaIndex (0, 4, 8), false, ((mkRat (105093) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [49, 102, 101, 29, 20, 103, 73], ⟨areaIndex (1, 6, 9), true, ((mkRat (126311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [95, 34, 70, 29, 0, 1, 79], ⟨areaIndex (0, 1, 9), true, ((mkRat (92541) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [95, 34, 70, 29, 40, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [95, 34, 70, 29, 7, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (279771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [95, 34, 70, 29, 81, 43, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (460487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [95, 34, 70, 29, 58, 87], ⟨areaIndex (1, 4, 9), true, ((mkRat (14213) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [95, 34, 70, 29, 27, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (72327) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [105, 35, 30, 99, 66, 110, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (62707) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [116, 113, 83], ⟨areaIndex (0, 4, 7), true, ((mkRat (22907) 31250))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 14, 106], ⟨areaIndex (0, 7, 9), true, ((mkRat (5317) 15625))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [13, 14, 107], ⟨areaIndex (0, 8, 9), true, ((mkRat (66467) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [116, 115, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (175679) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 115, 117], ⟨areaIndex (1, 4, 8), true, ((mkRat (166059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 118, 5, 81, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (370517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [7, 119, 81, 113, 43], ⟨areaIndex (0, 3, 9), true, ((mkRat (9037) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [81, 14, 124, 12, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (264399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [118, 14, 113, 12, 114], ⟨areaIndex (0, 4, 6), true, ((mkRat (3196) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [27, 1, 121, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (109091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [29, 122, 34, 127, 95], ⟨areaIndex (1, 4, 9), true, ((mkRat (32731) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 4⟩), [20, 126, 103, 125, 104], ⟨areaIndex (0, 1, 6), true, ((mkRat (3031) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [47, 43, 121, 81, 27], ⟨areaIndex (0, 1, 7), false, ((mkRat (810019) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [85, 12, 20, 123, 19, 81, 130], ⟨areaIndex (2, 3, 6), true, ((mkRat (162731) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [127, 12, 103, 81, 20, 118, 130], ⟨areaIndex (3, 4, 6), true, ((mkRat (130691) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [132, 119, 93, 81, 29, 12, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (199821) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [88, 119, 34, 81, 29, 15, 43], ⟨areaIndex (3, 8, 9), true, ((mkRat (2733) 12500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [27, 129, 118, 20, 81, 103, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (257937) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [88, 129, 10, 20, 108, 103, 40], ⟨areaIndex (1, 6, 8), true, ((mkRat (171357) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 25, 27, 111, 81, 128, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (342677) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 29, 119, 132, 14, 27, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (163821) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 36, 29, 15, 113, 30, 112], ⟨areaIndex (4, 7, 8), true, ((mkRat (19787) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [127, 40, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (47629) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 125, 129], ⟨areaIndex (0, 1, 3), true, ((mkRat (478639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [121, 43, 38], ⟨areaIndex (0, 1, 7), false, ((mkRat (76873) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [136, 129, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (385597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [88, 7, 109], ⟨areaIndex (0, 3, 8), true, ((mkRat (93571) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [116, 113, 119], ⟨areaIndex (0, 4, 7), true, ((mkRat (764713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 113, 120], ⟨areaIndex (0, 4, 8), true, ((mkRat (352553) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 14, 138], ⟨areaIndex (0, 7, 9), true, ((mkRat (349821) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [116, 128, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (184289) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 128, 117], ⟨areaIndex (1, 4, 8), true, ((mkRat (174669) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 134, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (2529) 6250))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 134, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (2529) 6250))⟩⟩,
    ⟨.relation (.anchorQuad false), [127], ⟨areaIndex (1, 2, 3), false, ((mkRat (140909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [140, 20, 125, 129, 7, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (66777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [140, 20, 125, 129, 145, 148, 27], ⟨areaIndex (4, 6, 7), true, ((mkRat (468693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [140, 20, 125, 129, 146, 149, 150], ⟨areaIndex (4, 6, 8), true, ((mkRat (401553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [140, 20, 125, 129, 147, 25, 151], ⟨areaIndex (6, 7, 9), true, ((mkRat (173921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [112, 133, 14, 125, 7, 113], ⟨areaIndex (0, 4, 6), true, ((mkRat (10447) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [43, 154, 12, 157, 146, 15], ⟨areaIndex (0, 6, 8), true, ((mkRat (93273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [43, 116, 147, 113, 123, 26], ⟨areaIndex (2, 7, 9), true, ((mkRat (10937) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 7, false⟩, [43, 116, 147, 113, 43], ⟨areaIndex (4, 7, 9), false, ((mkRat (281779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [109, 155, 158, 157, 144, 150], ⟨areaIndex (3, 6, 8), true, ((mkRat (134173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [114, 156, 14, 12, 1, 148, 128], ⟨areaIndex (1, 4, 6), true, ((mkRat (78157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 4, true⟩, [114, 156, 14, 12, 40, 27, 29], ⟨areaIndex (3, 4, 6), false, ((mkRat (86201) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 7, true⟩, [114, 156, 14, 12, 41, 51], ⟨areaIndex (3, 6, 7), false, ((mkRat (163949) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 7, false⟩, [114, 156, 14, 12, 43, 160], ⟨areaIndex (4, 6, 7), false, ((mkRat (300079) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [152, 131, 20, 19, 25, 159, 151], ⟨areaIndex (6, 7, 9), true, ((mkRat (17419) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [48, 116, 25, 128, 141, 7, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (309759) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [48, 116, 25, 128, 136, 155, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (10409) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [49, 139, 30, 150, 7, 81], ⟨areaIndex (0, 3, 8), true, ((mkRat (475453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [49, 139, 30, 150, 40, 43], ⟨areaIndex (0, 4, 8), false, ((mkRat (167291) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [49, 116, 151, 29, 20, 162, 135], ⟨areaIndex (1, 6, 9), true, ((mkRat (143727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [95, 34, 134, 29, 141, 1, 143], ⟨areaIndex (0, 1, 9), true, ((mkRat (208549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [95, 34, 134, 29, 7, 146], ⟨areaIndex (0, 4, 9), true, ((mkRat (4401) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [95, 34, 134, 29, 127, 149], ⟨areaIndex (1, 4, 9), true, ((mkRat (133857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [95, 34, 134, 29, 27, 139], ⟨areaIndex (4, 7, 9), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [164, 35, 30, 161, 20, 47], ⟨areaIndex (1, 3, 8), false, ((mkRat (315261) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [164, 35, 30, 161, 137, 171, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (135601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 4, false⟩, [164, 35, 30, 161, 153, 49], ⟨areaIndex (3, 4, 8), false, ((mkRat (270269) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 4, 7, true⟩, [164, 35, 30, 161, 27, 154], ⟨areaIndex (4, 7, 8), true, ((mkRat (41221) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [175, 173, 147], ⟨areaIndex (0, 4, 7), true, ((mkRat (48543) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 173, 120], ⟨areaIndex (0, 4, 8), true, ((mkRat (706999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 14, 166], ⟨areaIndex (0, 7, 9), true, ((mkRat (36019) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [158, 14, 168], ⟨areaIndex (0, 8, 9), true, ((mkRat (352817) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [175, 174, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (18603) 50000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 174, 177], ⟨areaIndex (1, 4, 8), true, ((mkRat (181229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [81, 14, 167, 12, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (27271) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [180, 14, 173, 12, 114], ⟨areaIndex (0, 4, 6), true, ((mkRat (13359) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [27, 1, 184, 7, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (228951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 181, 34, 7, 178], ⟨areaIndex (0, 4, 9), true, ((mkRat (284773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [29, 185, 34, 188, 178], ⟨areaIndex (1, 4, 9), true, ((mkRat (141143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [27, 34, 29, 179, 178], ⟨areaIndex (4, 7, 9), true, ((mkRat (147771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 4⟩), [20, 187, 162, 186, 163], ⟨areaIndex (0, 1, 6), true, ((mkRat (5801) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [155, 12, 187, 35, 165], ⟨areaIndex (0, 6, 8), true, ((mkRat (19069) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [188, 12, 162, 81, 20, 180, 142], ⟨areaIndex (3, 4, 6), true, ((mkRat (7449) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [188, 12, 162, 81, 20, 180, 163], ⟨areaIndex (0, 1, 7), true, ((mkRat (265717) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [150, 182, 34, 81, 29, 15, 43], ⟨areaIndex (3, 8, 9), true, ((mkRat (15249) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [27, 192, 180, 20, 81, 162, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (145049) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [150, 192, 181, 20, 169, 162, 40], ⟨areaIndex (1, 6, 8), true, ((mkRat (200819) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 25, 27, 172, 81, 190, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (368741) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 29, 182, 194, 14, 27, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (182389) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 4 7), [1, 30, 184, 169, 195, 150, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (439541) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 1 3 4 6), [188, 35, 162, 30, 20, 179, 163], ⟨areaIndex (1, 7, 8), true, ((mkRat (16811) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [188, 40, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (370263) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [20, 186, 192], ⟨areaIndex (0, 1, 3), true, ((mkRat (102147) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [198, 192, 193], ⟨areaIndex (0, 1, 8), true, ((mkRat (441189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [150, 7, 170], ⟨areaIndex (0, 3, 8), true, ((mkRat (129089) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [191, 189, 182], ⟨areaIndex (0, 4, 7), true, ((mkRat (396367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 189, 183], ⟨areaIndex (0, 4, 8), true, ((mkRat (73059) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 14, 200], ⟨areaIndex (0, 7, 9), true, ((mkRat (368389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [193, 14, 168], ⟨areaIndex (0, 8, 9), true, ((mkRat (354889) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [191, 190, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (190957) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 190, 177], ⟨areaIndex (1, 4, 8), true, ((mkRat (23109) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 196, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (13437) 31250))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 196, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (13437) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [203, 20, 186, 192, 207, 211, 27], ⟨areaIndex (4, 6, 7), true, ((mkRat (247313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [203, 20, 186, 192, 208, 212, 213], ⟨areaIndex (4, 6, 8), true, ((mkRat (213429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [203, 20, 186, 192, 209, 25, 214], ⟨areaIndex (6, 7, 9), true, ((mkRat (9679) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 8, 9, false⟩, [203, 20, 186, 192, 210, 177, 196], ⟨areaIndex (6, 8, 9), true, ((mkRat (92183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [43, 215, 12, 187, 208, 15], ⟨areaIndex (0, 6, 8), true, ((mkRat (96363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 7, false⟩, [43, 191, 209, 189, 43], ⟨areaIndex (4, 7, 9), false, ((mkRat (258209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [170, 216, 219, 187, 206, 213], ⟨areaIndex (3, 6, 8), true, ((mkRat (313041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [114, 217, 14, 12, 195, 172], ⟨areaIndex (0, 1, 6), true, ((mkRat (149447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [114, 217, 14, 12, 1, 211, 190], ⟨areaIndex (1, 4, 6), true, ((mkRat (10067) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 7, false⟩, [114, 217, 14, 12, 43, 220], ⟨areaIndex (4, 6, 7), false, ((mkRat (297699) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [47, 30, 202, 201, 188, 49], ⟨areaIndex (3, 4, 8), false, ((mkRat (131351) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [47, 30, 202, 201, 211, 27], ⟨areaIndex (4, 7, 8), true, ((mkRat (33873) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [48, 191, 25, 190, 204, 7, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (642541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [49, 226, 30, 213, 40, 43], ⟨areaIndex (0, 4, 8), false, ((mkRat (208499) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [49, 191, 214, 29, 20, 223, 197], ⟨areaIndex (1, 6, 9), true, ((mkRat (151953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [225, 34, 196, 29, 204, 1, 205], ⟨areaIndex (0, 1, 9), true, ((mkRat (228573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [225, 34, 196, 29, 7, 208], ⟨areaIndex (0, 4, 9), true, ((mkRat (297151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [225, 34, 196, 29, 81, 43, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (110729) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [225, 34, 196, 29, 188, 212], ⟨areaIndex (1, 4, 9), true, ((mkRat (73249) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [225, 34, 196, 29, 27, 226], ⟨areaIndex (4, 7, 9), true, ((mkRat (152821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [164, 35, 30, 221, 199, 229, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (140463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [197, 222, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (106509) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [234, 231, 209], ⟨areaIndex (0, 4, 7), true, ((mkRat (818361) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 231, 210], ⟨areaIndex (0, 4, 8), true, ((mkRat (9313) 12500))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 14, 217], ⟨areaIndex (0, 7, 9), true, ((mkRat (18979) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [232, 12, 14], ⟨areaIndex (6, 7, 9), false, ((mkRat (64229) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [219, 14, 218], ⟨areaIndex (0, 8, 9), true, ((mkRat (373729) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [234, 233, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (392319) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 233, 235], ⟨areaIndex (1, 4, 8), true, ((mkRat (379961) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [30, 221, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (499041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [81, 14, 227, 12, 232], ⟨areaIndex (0, 3, 6), true, ((mkRat (288363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [237, 14, 231, 12, 232], ⟨areaIndex (0, 4, 6), true, ((mkRat (117113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [27, 20, 244, 188, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (65227) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [213, 1, 243, 7, 228], ⟨areaIndex (1, 3, 4), true, ((mkRat (239963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 238, 34, 7, 225], ⟨areaIndex (0, 4, 9), true, ((mkRat (299709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [29, 243, 34, 248, 225], ⟨areaIndex (1, 4, 9), true, ((mkRat (30441) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [197, 14, 229, 12, 240], ⟨areaIndex (0, 1, 6), true, ((mkRat (10001) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [216, 12, 246, 35, 224], ⟨areaIndex (0, 6, 8), true, ((mkRat (5163) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [27, 236, 242, 81, 43], ⟨areaIndex (1, 3, 7), true, ((mkRat (180029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [213, 202, 30, 243, 176], ⟨areaIndex (4, 7, 8), true, ((mkRat (34137) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 7 8 9), [202, 249, 36, 1, 25, 238, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (88) 625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [248, 12, 223, 81, 20, 237, 163], ⟨areaIndex (0, 1, 7), true, ((mkRat (276623) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [248, 239, 29, 256, 250, 81, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (37839) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [213, 239, 34, 81, 29, 15, 43], ⟨areaIndex (3, 8, 9), true, ((mkRat (263149) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [12, 257, 239, 20, 14, 253, 240], ⟨areaIndex (0, 1, 3), true, ((mkRat (267523) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [27, 251, 237, 20, 81, 223, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (308039) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 25, 27, 230, 81, 250, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (19643) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [12, 29, 239, 247, 14, 27, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (199033) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 4 7), [1, 30, 242, 206, 256, 213, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (492787) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 7), [259, 254, 81, 243, 256, 213, 228], ⟨areaIndex (1, 3, 7), true, ((mkRat (145537) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [264, 34, 30, 250, 202, 29, 176], ⟨areaIndex (4, 7, 9), true, ((mkRat (9661) 62500))⟩⟩,
    ⟨.relation (.six 7 8 1 3 4 6), [248, 35, 223, 30, 20, 254, 163], ⟨areaIndex (1, 7, 8), true, ((mkRat (8757) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [248, 40, 38], ⟨areaIndex (0, 1, 3), false, ((mkRat (359251) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [213, 7, 228], ⟨areaIndex (0, 3, 8), true, ((mkRat (544159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [265, 249, 239], ⟨areaIndex (0, 4, 7), true, ((mkRat (166773) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [34, 249, 241], ⟨areaIndex (0, 4, 8), true, ((mkRat (383219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 14, 262], ⟨areaIndex (0, 7, 9), true, ((mkRat (385033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [252, 14, 218], ⟨areaIndex (0, 8, 9), true, ((mkRat (190313) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [265, 250, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (399781) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [34, 250, 255], ⟨areaIndex (1, 4, 8), true, ((mkRat (77201) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 258, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (449149) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 258, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (449149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [267, 20, 245, 251, 269, 273, 27], ⟨areaIndex (4, 6, 7), true, ((mkRat (521491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [267, 20, 245, 251, 270, 274, 275], ⟨areaIndex (4, 6, 8), true, ((mkRat (449309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [267, 20, 245, 251, 249, 250, 29], ⟨areaIndex (4, 6, 9), true, ((mkRat (35879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [267, 20, 245, 251, 271, 25, 276], ⟨areaIndex (6, 7, 9), true, ((mkRat (52529) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 8, 9, false⟩, [267, 20, 245, 251, 272, 255, 258], ⟨areaIndex (6, 8, 9), true, ((mkRat (19909) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 7, false⟩, [43, 265, 271, 249, 43], ⟨areaIndex (4, 7, 9), false, ((mkRat (226629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [228, 278, 252, 246, 268, 275], ⟨areaIndex (3, 6, 8), true, ((mkRat (87193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [228, 34, 272, 249, 268, 275], ⟨areaIndex (3, 8, 9), true, ((mkRat (132833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 4, true⟩, [232, 280, 14, 12, 269, 249], ⟨areaIndex (0, 4, 6), true, ((mkRat (119009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [232, 280, 14, 12, 1, 273, 250], ⟨areaIndex (1, 4, 6), true, ((mkRat (84923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 4, true⟩, [232, 280, 14, 12, 40, 27, 29], ⟨areaIndex (3, 4, 6), false, ((mkRat (10221) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 3, 7, true⟩, [232, 280, 14, 12, 41, 51], ⟨areaIndex (3, 6, 7), false, ((mkRat (645657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 7, false⟩, [232, 280, 14, 12, 43, 282], ⟨areaIndex (4, 6, 7), false, ((mkRat (72029) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [47, 30, 266, 263, 248, 49], ⟨areaIndex (3, 4, 8), false, ((mkRat (64601) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 6, true⟩, [47, 30, 266, 263, 286, 287, 289], ⟨areaIndex (4, 6, 8), false, ((mkRat (116597) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [47, 30, 266, 263, 273, 27], ⟨areaIndex (4, 7, 8), true, ((mkRat (44161) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [47, 30, 266, 263, 25, 276], ⟨areaIndex (7, 8, 9), true, ((mkRat (97169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [49, 292, 30, 275, 40, 43], ⟨areaIndex (0, 4, 8), false, ((mkRat (104017) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [49, 265, 276, 29, 20, 286, 260], ⟨areaIndex (1, 6, 9), true, ((mkRat (40129) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [290, 34, 284, 29, 7, 270], ⟨areaIndex (0, 4, 9), true, ((mkRat (61709) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [290, 34, 284, 29, 81, 43, 15], ⟨areaIndex (0, 7, 9), false, ((mkRat (108781) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [290, 34, 284, 29, 248, 274], ⟨areaIndex (1, 4, 9), true, ((mkRat (9739) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [288, 35, 30, 283, 20, 47], ⟨areaIndex (1, 3, 8), false, ((mkRat (78289) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [288, 35, 30, 283, 261, 295, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (36479) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 6, 8, true⟩, [291, 281, 34, 279, 291], ⟨areaIndex (6, 8, 9), false, ((mkRat (14367) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [277, 285, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (852509) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [278, 285, 252], ⟨areaIndex (0, 4, 8), true, ((mkRat (790587) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 14, 280], ⟨areaIndex (0, 7, 9), true, ((mkRat (99029) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [297, 12, 14], ⟨areaIndex (6, 7, 9), false, ((mkRat (62281) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [34, 298, 300], ⟨areaIndex (1, 4, 8), true, ((mkRat (19737) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [275, 30, 292], ⟨areaIndex (3, 4, 7), true, ((mkRat (718793) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 284, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (225833) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [30, 283, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (133693) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [30, 284, 293], ⟨areaIndex (3, 7, 9), true, ((mkRat (91167) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [302, 14, 296, 12, 297], ⟨areaIndex (0, 4, 6), true, ((mkRat (124077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [307, 20, 309, 248, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (360017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [287, 47, 307, 20, 309], ⟨areaIndex (1, 3, 4), false, ((mkRat (561963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [287, 299, 308, 20, 248], ⟨areaIndex (3, 6, 8), false, ((mkRat (22301) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [310, 20, 309, 261, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (35123) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [313, 43, 307, 1, 7], ⟨areaIndex (1, 4, 7), false, ((mkRat (9393) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [308, 1, 306, 7, 294], ⟨areaIndex (1, 3, 4), true, ((mkRat (250131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 303, 34, 7, 290], ⟨areaIndex (0, 4, 9), true, ((mkRat (31289) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [29, 306, 34, 317, 290], ⟨areaIndex (1, 4, 9), true, ((mkRat (5033) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 8, 9⟩), [29, 278, 312, 34, 290], ⟨areaIndex (4, 6, 9), true, ((mkRat (72819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 9⟩), [309, 14, 315, 12, 305], ⟨areaIndex (0, 3, 6), true, ((mkRat (19033) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [278, 12, 311, 35, 289], ⟨areaIndex (0, 6, 8), true, ((mkRat (22513) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 8, 9⟩), [278, 14, 320, 322, 301], ⟨areaIndex (0, 4, 6), true, ((mkRat (50619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [309, 286, 277, 20, 287], ⟨areaIndex (1, 6, 7), true, ((mkRat (340787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [283, 286, 278, 20, 287], ⟨areaIndex (1, 6, 8), true, ((mkRat (247097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [310, 324, 309, 25, 305], ⟨areaIndex (1, 3, 7), true, ((mkRat (82319) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [308, 266, 30, 306, 299], ⟨areaIndex (4, 7, 8), true, ((mkRat (46229) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 6, 7⟩), [327, 325, 306, 35, 291], ⟨areaIndex (1, 7, 8), true, ((mkRat (176683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [308, 35, 30, 278, 314], ⟨areaIndex (4, 7, 8), true, ((mkRat (187863) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [20, 302, 309, 1, 326, 323, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (340869) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [326, 318, 310, 1, 25, 7, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (212943) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [312, 304, 320, 81, 29, 12, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (282749) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [12, 331, 304, 20, 14, 326, 305], ⟨areaIndex (0, 1, 3), true, ((mkRat (614163) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 6 8 9), [278, 25, 34, 330, 320, 328, 316], ⟨areaIndex (6, 8, 9), true, ((mkRat (10563) 50000))⟩⟩,
    ⟨.relation (.six 1 7 4 6 8 9), [278, 25, 34, 330, 320, 328, 301], ⟨areaIndex (1, 4, 7), true, ((mkRat (53953) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 7), [1, 309, 335, 321, 302, 20, 287], ⟨areaIndex (0, 1, 7), true, ((mkRat (637067) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 9), [1, 332, 319, 321, 318, 20, 287], ⟨areaIndex (0, 1, 9), true, ((mkRat (51091) 200000))⟩⟩,
    ⟨.relation (.six 3 7 4 6 8 9), [334, 307, 34, 309, 320, 30, 291], ⟨areaIndex (3, 7, 9), true, ((mkRat (461269) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [336, 34, 25, 303, 337, 329, 297], ⟨areaIndex (1, 4, 8), true, ((mkRat (415427) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 6 7), [20, 329, 309, 339, 330, 308, 291], ⟨areaIndex (1, 3, 7), true, ((mkRat (210977) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [340, 34, 30, 319, 328, 29, 299], ⟨areaIndex (4, 7, 9), true, ((mkRat (8773) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [333, 341, 7, 25, 1, 338, 297], ⟨areaIndex (1, 3, 4), true, ((mkRat (274449) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [313, 297, 333, 341, 7, 25, 338], ⟨areaIndex (0, 1, 4), false, ((mkRat (26331) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [342, 40, 343], ⟨areaIndex (0, 1, 3), false, ((mkRat (273069) 500000))⟩⟩]⟩, .interval 333 344⟩

def mmmm_node_rmmpmpEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rmmpmpEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmpmpEndSignData1 : List SignStep := (mmmm_node_rmmpmpEnd.signs.drop 0).take 8
def mmmm_node_rmmpmpEndFacts1 : List SFact := mmmm_node_rmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmpEndFacts0
theorem mmmm_node_rmmpmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts0 mmmm_node_rmmpmpEndSignData1 = some mmmm_node_rmmpmpEndFacts1 := by
  decide +kernel

def mmmm_node_rmmpmpEndSignData2 : List SignStep := (mmmm_node_rmmpmpEnd.signs.drop 8).take 8
def mmmm_node_rmmpmpEndFacts2 : List SFact := mmmm_node_rmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmpEndFacts1
theorem mmmm_node_rmmpmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts1 mmmm_node_rmmpmpEndSignData2 = some mmmm_node_rmmpmpEndFacts2 := by
  decide +kernel

def mmmm_node_rmmpmpEndSignData3 : List SignStep := (mmmm_node_rmmpmpEnd.signs.drop 16).take 8
def mmmm_node_rmmpmpEndFacts3 : List SFact := mmmm_node_rmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmpEndFacts2
theorem mmmm_node_rmmpmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts2 mmmm_node_rmmpmpEndSignData3 = some mmmm_node_rmmpmpEndFacts3 := by
  decide +kernel

def mmmm_node_rmmpmpEndSignData4 : List SignStep := (mmmm_node_rmmpmpEnd.signs.drop 24).take 7
def mmmm_node_rmmpmpEndFacts4 : List SFact := mmmm_node_rmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmpEndFacts3
theorem mmmm_node_rmmpmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts3 mmmm_node_rmmpmpEndSignData4 = some mmmm_node_rmmpmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts0 mmmm_node_rmmpmpEnd.signs = some mmmm_node_rmmpmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts0 (mmmm_node_rmmpmpEndSignData1 ++ (mmmm_node_rmmpmpEndSignData2 ++ (mmmm_node_rmmpmpEndSignData3 ++ (mmmm_node_rmmpmpEndSignData4)))) = some mmmm_node_rmmpmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmpmpEndSigns1_checked, mmmm_node_rmmpmpEndSigns2_checked, mmmm_node_rmmpmpEndSigns3_checked, mmmm_node_rmmpmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmpmpEndSeeds0_checked :
    (listSlice mmmm_node_rmmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSeeds1_checked :
    (listSlice mmmm_node_rmmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSeeds2_checked :
    (listSlice mmmm_node_rmmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSeeds3_checked :
    (listSlice mmmm_node_rmmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSeeds4_checked :
    (listSlice mmmm_node_rmmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSeeds5_checked :
    (listSlice mmmm_node_rmmpmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSeeds6_checked :
    (listSlice mmmm_node_rmmpmpEnd.area.seeds (48,4)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndSeeds_checked : mmmm_node_rmmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpmpEndSeeds0_checked, mmmm_node_rmmpmpEndSeeds1_checked, mmmm_node_rmmpmpEndSeeds2_checked, mmmm_node_rmmpmpEndSeeds3_checked, mmmm_node_rmmpmpEndSeeds4_checked, mmmm_node_rmmpmpEndSeeds5_checked, mmmm_node_rmmpmpEndSeeds6_checked]

def mmmm_node_rmmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (14277728157) 40000000000))⟩,
    ⟨19, true, ((mkRat (7757956437) 50000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨27, true, ((mkRat (14277588353) 40000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (48003155567) 250000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (1118256607) 2000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (22365207091) 40000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (573) 625))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨17, false, ((mkRat (573) 625))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (7864269583) 10000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (33768915839) 40000000000))⟩,
    ⟨79, false, ((mkRat (986153559) 2000000000))⟩,
    ⟨123, false, ((mkRat (31764212129) 50000000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨147, false, ((mkRat (136074867739) 250000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (565280619589) 1000000000000))⟩,
    ⟨379, false, ((mkRat (5572720417) 10000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨49, false, ((mkRat (472223) 1000000))⟩,
    ⟨16, true, ((mkRat (24147) 250000))⟩,
    ⟨39, true, ((mkRat (426393) 1000000))⟩,
    ⟨36, true, ((mkRat (202287) 1000000))⟩,
    ⟨38, true, ((mkRat (332473) 1000000))⟩,
    ⟨134, true, ((mkRat (90271) 250000))⟩,
    ⟨348, true, ((mkRat (32341) 100000))⟩,
    ⟨49, true, ((mkRat (27017) 100000))⟩,
    ⟨149, true, ((mkRat (52653) 500000))⟩,
    ⟨479, true, ((mkRat (129477) 1000000))⟩,
    ⟨178, true, ((mkRat (93479) 1000000))⟩,
    ⟨379, true, ((mkRat (38031) 125000))⟩,
    ⟨368, true, ((mkRat (145503) 1000000))⟩,
    ⟨139, true, ((mkRat (18347) 62500))⟩,
    ⟨189, true, ((mkRat (108019) 1000000))⟩,
    ⟨236, true, ((mkRat (130051) 1000000))⟩,
    ⟨346, true, ((mkRat (172569) 1000000))⟩,
    ⟨389, true, ((mkRat (43607) 250000))⟩,
    ⟨679, true, ((mkRat (114797) 1000000))⟩,
    ⟨146, true, ((mkRat (11767) 125000))⟩,
    ⟨167, true, ((mkRat (48599) 250000))⟩,
    ⟨168, true, ((mkRat (64199) 500000))⟩,
    ⟨689, true, ((mkRat (96857) 1000000))⟩,
    ⟨679, true, ((mkRat (122599) 1000000))⟩,
    ⟨478, true, ((mkRat (77537) 500000))⟩,
    ⟨13, false, ((mkRat (26167) 31250))⟩,
    ⟨18, true, ((mkRat (158993) 500000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (213679) 500000))⟩,
    ⟨79, true, ((mkRat (308599) 1000000))⟩,
    ⟨89, true, ((mkRat (282857) 1000000))⟩,
    ⟨123, true, ((mkRat (316051) 1000000))⟩,
    ⟨147, true, ((mkRat (327783) 1000000))⟩,
    ⟨148, true, ((mkRat (12253) 40000))⟩,
    ⟨348, true, ((mkRat (90107) 250000))⟩,
    ⟨367, true, ((mkRat (331503) 1000000))⟩,
    ⟨379, true, ((mkRat (90107) 250000))⟩,
    ⟨369, true, ((mkRat (150919) 1000000))⟩,
    ⟨468, true, ((mkRat (355623) 1000000))⟩,
    ⟨469, true, ((mkRat (2313) 20000))⟩,
    ⟨679, true, ((mkRat (147793) 1000000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨46, true, ((mkRat (181621) 1000000))⟩,
    ⟨149, true, ((mkRat (110381) 1000000))⟩,
    ⟨279, true, ((mkRat (60009) 250000))⟩,
    ⟨368, true, ((mkRat (109863) 500000))⟩,
    ⟨79, false, ((mkRat (489553) 1000000))⟩,
    ⟨379, true, ((mkRat (2917) 8000))⟩,
    ⟨479, true, ((mkRat (32533) 250000))⟩,
    ⟨146, true, ((mkRat (140903) 1000000))⟩,
    ⟨346, false, ((mkRat (464177) 1000000))⟩,
    ⟨367, false, ((mkRat (67097) 100000))⟩,
    ⟨679, true, ((mkRat (9643) 62500))⟩,
    ⟨689, true, ((mkRat (29267) 200000))⟩,
    ⟨38, true, ((mkRat (108859) 250000))⟩,
    ⟨48, false, ((mkRat (105093) 125000))⟩,
    ⟨169, true, ((mkRat (126311) 1000000))⟩,
    ⟨19, true, ((mkRat (92541) 500000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨49, true, ((mkRat (279771) 1000000))⟩,
    ⟨79, false, ((mkRat (460487) 1000000))⟩,
    ⟨149, true, ((mkRat (14213) 125000))⟩,
    ⟨479, true, ((mkRat (72327) 500000))⟩,
    ⟨189, true, ((mkRat (62707) 500000))⟩,
    ⟨47, true, ((mkRat (22907) 31250))⟩,
    ⟨79, true, ((mkRat (5317) 15625))⟩,
    ⟨89, true, ((mkRat (66467) 200000))⟩,
    ⟨147, true, ((mkRat (175679) 500000))⟩,
    ⟨148, true, ((mkRat (166059) 500000))⟩,
    ⟨27, true, ((mkRat (370517) 1000000))⟩,
    ⟨39, true, ((mkRat (9037) 15625))⟩,
    ⟨36, true, ((mkRat (264399) 1000000))⟩,
    ⟨46, true, ((mkRat (3196) 15625))⟩,
    ⟨134, true, ((mkRat (109091) 250000))⟩,
    ⟨149, true, ((mkRat (32731) 250000))⟩,
    ⟨16, true, ((mkRat (3031) 25000))⟩,
    ⟨17, false, ((mkRat (810019) 1000000))⟩,
    ⟨236, true, ((mkRat (162731) 1000000))⟩,
    ⟨346, true, ((mkRat (130691) 500000))⟩,
    ⟨369, true, ((mkRat (199821) 1000000))⟩,
    ⟨389, true, ((mkRat (2733) 12500))⟩,
    ⟨167, true, ((mkRat (257937) 1000000))⟩,
    ⟨168, true, ((mkRat (171357) 1000000))⟩,
    ⟨139, true, ((mkRat (342677) 1000000))⟩,
    ⟨679, true, ((mkRat (163821) 1000000))⟩,
    ⟨478, true, ((mkRat (19787) 125000))⟩,
    ⟨13, false, ((mkRat (47629) 62500))⟩,
    ⟨13, true, ((mkRat (478639) 1000000))⟩,
    ⟨17, false, ((mkRat (76873) 100000))⟩,
    ⟨18, true, ((mkRat (385597) 1000000))⟩,
    ⟨38, true, ((mkRat (93571) 200000))⟩,
    ⟨47, true, ((mkRat (764713) 1000000))⟩,
    ⟨48, true, ((mkRat (352553) 500000))⟩,
    ⟨79, true, ((mkRat (349821) 1000000))⟩,
    ⟨147, true, ((mkRat (184289) 500000))⟩,
    ⟨148, true, ((mkRat (174669) 500000))⟩,
    ⟨348, true, ((mkRat (2529) 6250))⟩,
    ⟨379, true, ((mkRat (2529) 6250))⟩,
    ⟨123, false, ((mkRat (140909) 250000))⟩,
    ⟨346, true, ((mkRat (66777) 250000))⟩,
    ⟨467, true, ((mkRat (468693) 1000000))⟩,
    ⟨468, true, ((mkRat (401553) 1000000))⟩,
    ⟨679, true, ((mkRat (173921) 1000000))⟩,
    ⟨46, true, ((mkRat (10447) 50000))⟩,
    ⟨68, true, ((mkRat (93273) 1000000))⟩,
    ⟨279, true, ((mkRat (10937) 40000))⟩,
    ⟨479, false, ((mkRat (281779) 1000000))⟩,
    ⟨368, true, ((mkRat (134173) 500000))⟩,
    ⟨146, true, ((mkRat (78157) 500000))⟩,
    ⟨346, false, ((mkRat (86201) 200000))⟩,
    ⟨367, false, ((mkRat (163949) 250000))⟩,
    ⟨467, false, ((mkRat (300079) 500000))⟩,
    ⟨679, true, ((mkRat (17419) 100000))⟩,
    ⟨39, true, ((mkRat (309759) 500000))⟩,
    ⟨689, true, ((mkRat (10409) 62500))⟩,
    ⟨38, true, ((mkRat (475453) 1000000))⟩,
    ⟨48, false, ((mkRat (167291) 200000))⟩,
    ⟨169, true, ((mkRat (143727) 1000000))⟩,
    ⟨19, true, ((mkRat (208549) 1000000))⟩,
    ⟨49, true, ((mkRat (4401) 15625))⟩,
    ⟨149, true, ((mkRat (133857) 1000000))⟩,
    ⟨479, true, ((mkRat (145203) 1000000))⟩,
    ⟨138, false, ((mkRat (315261) 500000))⟩,
    ⟨189, true, ((mkRat (135601) 1000000))⟩,
    ⟨348, false, ((mkRat (270269) 500000))⟩,
    ⟨478, true, ((mkRat (41221) 250000))⟩,
    ⟨47, true, ((mkRat (48543) 62500))⟩,
    ⟨48, true, ((mkRat (706999) 1000000))⟩,
    ⟨79, true, ((mkRat (36019) 100000))⟩,
    ⟨89, true, ((mkRat (352817) 1000000))⟩,
    ⟨147, true, ((mkRat (18603) 50000))⟩,
    ⟨148, true, ((mkRat (181229) 500000))⟩,
    ⟨36, true, ((mkRat (27271) 100000))⟩,
    ⟨46, true, ((mkRat (13359) 62500))⟩,
    ⟨134, true, ((mkRat (228951) 500000))⟩,
    ⟨49, true, ((mkRat (284773) 1000000))⟩,
    ⟨149, true, ((mkRat (141143) 1000000))⟩,
    ⟨479, true, ((mkRat (147771) 1000000))⟩,
    ⟨16, true, ((mkRat (5801) 40000))⟩,
    ⟨68, true, ((mkRat (19069) 200000))⟩,
    ⟨346, true, ((mkRat (7449) 25000))⟩,
    ⟨17, true, ((mkRat (265717) 500000))⟩,
    ⟨389, true, ((mkRat (15249) 62500))⟩,
    ⟨167, true, ((mkRat (145049) 500000))⟩,
    ⟨168, true, ((mkRat (200819) 1000000))⟩,
    ⟨139, true, ((mkRat (368741) 1000000))⟩,
    ⟨679, true, ((mkRat (182389) 1000000))⟩,
    ⟨138, true, ((mkRat (439541) 1000000))⟩,
    ⟨178, true, ((mkRat (16811) 100000))⟩,
    ⟨13, false, ((mkRat (370263) 500000))⟩,
    ⟨13, true, ((mkRat (102147) 200000))⟩,
    ⟨18, true, ((mkRat (441189) 1000000))⟩,
    ⟨38, true, ((mkRat (129089) 250000))⟩,
    ⟨47, true, ((mkRat (396367) 500000))⟩,
    ⟨48, true, ((mkRat (73059) 100000))⟩,
    ⟨79, true, ((mkRat (368389) 1000000))⟩,
    ⟨89, true, ((mkRat (354889) 1000000))⟩,
    ⟨147, true, ((mkRat (190957) 500000))⟩,
    ⟨148, true, ((mkRat (23109) 62500))⟩,
    ⟨348, true, ((mkRat (13437) 31250))⟩,
    ⟨379, true, ((mkRat (13437) 31250))⟩,
    ⟨467, true, ((mkRat (247313) 500000))⟩,
    ⟨468, true, ((mkRat (213429) 500000))⟩,
    ⟨679, true, ((mkRat (9679) 50000))⟩,
    ⟨689, true, ((mkRat (92183) 500000))⟩,
    ⟨68, true, ((mkRat (96363) 1000000))⟩,
    ⟨479, false, ((mkRat (258209) 1000000))⟩,
    ⟨368, true, ((mkRat (313041) 1000000))⟩,
    ⟨16, true, ((mkRat (149447) 1000000))⟩,
    ⟨146, true, ((mkRat (10067) 62500))⟩,
    ⟨467, false, ((mkRat (297699) 500000))⟩,
    ⟨348, false, ((mkRat (131351) 250000))⟩,
    ⟨478, true, ((mkRat (33873) 200000))⟩,
    ⟨39, true, ((mkRat (642541) 1000000))⟩,
    ⟨48, false, ((mkRat (208499) 250000))⟩,
    ⟨169, true, ((mkRat (151953) 1000000))⟩,
    ⟨19, true, ((mkRat (228573) 1000000))⟩,
    ⟨49, true, ((mkRat (297151) 1000000))⟩,
    ⟨79, false, ((mkRat (110729) 250000))⟩,
    ⟨149, true, ((mkRat (73249) 500000))⟩,
    ⟨479, true, ((mkRat (152821) 1000000))⟩,
    ⟨189, true, ((mkRat (140463) 1000000))⟩,
    ⟨17, true, ((mkRat (106509) 200000))⟩,
    ⟨47, true, ((mkRat (818361) 1000000))⟩,
    ⟨48, true, ((mkRat (9313) 12500))⟩,
    ⟨79, true, ((mkRat (18979) 50000))⟩,
    ⟨679, false, ((mkRat (64229) 250000))⟩,
    ⟨89, true, ((mkRat (373729) 1000000))⟩,
    ⟨147, true, ((mkRat (392319) 1000000))⟩,
    ⟨148, true, ((mkRat (379961) 1000000))⟩,
    ⟨367, true, ((mkRat (499041) 1000000))⟩,
    ⟨36, true, ((mkRat (288363) 1000000))⟩,
    ⟨46, true, ((mkRat (117113) 500000))⟩,
    ⟨346, true, ((mkRat (65227) 200000))⟩,
    ⟨134, true, ((mkRat (239963) 500000))⟩,
    ⟨49, true, ((mkRat (299709) 1000000))⟩,
    ⟨149, true, ((mkRat (30441) 200000))⟩,
    ⟨16, true, ((mkRat (10001) 62500))⟩,
    ⟨68, true, ((mkRat (5163) 50000))⟩,
    ⟨137, true, ((mkRat (180029) 250000))⟩,
    ⟨478, true, ((mkRat (34137) 200000))⟩,
    ⟨189, true, ((mkRat (88) 625))⟩,
    ⟨17, true, ((mkRat (276623) 500000))⟩,
    ⟨139, true, ((mkRat (37839) 100000))⟩,
    ⟨389, true, ((mkRat (263149) 1000000))⟩,
    ⟨13, true, ((mkRat (267523) 500000))⟩,
    ⟨167, true, ((mkRat (308039) 1000000))⟩,
    ⟨139, true, ((mkRat (19643) 50000))⟩,
    ⟨679, true, ((mkRat (199033) 1000000))⟩,
    ⟨138, true, ((mkRat (492787) 1000000))⟩,
    ⟨137, true, ((mkRat (145537) 200000))⟩,
    ⟨479, true, ((mkRat (9661) 62500))⟩,
    ⟨178, true, ((mkRat (8757) 50000))⟩,
    ⟨13, false, ((mkRat (359251) 500000))⟩,
    ⟨38, true, ((mkRat (544159) 1000000))⟩,
    ⟨47, true, ((mkRat (166773) 200000))⟩,
    ⟨48, true, ((mkRat (383219) 500000))⟩,
    ⟨79, true, ((mkRat (385033) 1000000))⟩,
    ⟨89, true, ((mkRat (190313) 500000))⟩,
    ⟨147, true, ((mkRat (399781) 1000000))⟩,
    ⟨148, true, ((mkRat (77201) 200000))⟩,
    ⟨348, true, ((mkRat (449149) 1000000))⟩,
    ⟨379, true, ((mkRat (449149) 1000000))⟩,
    ⟨467, true, ((mkRat (521491) 1000000))⟩,
    ⟨468, true, ((mkRat (449309) 1000000))⟩,
    ⟨469, true, ((mkRat (35879) 250000))⟩,
    ⟨679, true, ((mkRat (52529) 250000))⟩,
    ⟨689, true, ((mkRat (19909) 100000))⟩,
    ⟨479, false, ((mkRat (226629) 1000000))⟩,
    ⟨368, true, ((mkRat (87193) 250000))⟩,
    ⟨389, true, ((mkRat (132833) 500000))⟩,
    ⟨46, true, ((mkRat (119009) 500000))⟩,
    ⟨146, true, ((mkRat (84923) 500000))⟩,
    ⟨346, false, ((mkRat (10221) 25000))⟩,
    ⟨367, false, ((mkRat (645657) 1000000))⟩,
    ⟨467, false, ((mkRat (72029) 125000))⟩,
    ⟨348, false, ((mkRat (64601) 125000))⟩,
    ⟨468, false, ((mkRat (116597) 250000))⟩,
    ⟨478, true, ((mkRat (44161) 250000))⟩,
    ⟨789, true, ((mkRat (97169) 1000000))⟩,
    ⟨48, false, ((mkRat (104017) 125000))⟩,
    ⟨169, true, ((mkRat (40129) 250000))⟩,
    ⟨49, true, ((mkRat (61709) 200000))⟩,
    ⟨79, false, ((mkRat (108781) 250000))⟩,
    ⟨149, true, ((mkRat (9739) 62500))⟩,
    ⟨138, false, ((mkRat (78289) 125000))⟩,
    ⟨189, true, ((mkRat (36479) 250000))⟩,
    ⟨689, false, ((mkRat (14367) 62500))⟩,
    ⟨47, true, ((mkRat (852509) 1000000))⟩,
    ⟨48, true, ((mkRat (790587) 1000000))⟩,
    ⟨79, true, ((mkRat (99029) 250000))⟩,
    ⟨679, false, ((mkRat (62281) 250000))⟩,
    ⟨148, true, ((mkRat (19737) 50000))⟩,
    ⟨347, true, ((mkRat (718793) 1000000))⟩,
    ⟨348, true, ((mkRat (225833) 500000))⟩,
    ⟨367, true, ((mkRat (133693) 250000))⟩,
    ⟨379, true, ((mkRat (91167) 200000))⟩,
    ⟨46, true, ((mkRat (124077) 500000))⟩,
    ⟨346, true, ((mkRat (360017) 1000000))⟩,
    ⟨134, false, ((mkRat (561963) 1000000))⟩,
    ⟨368, false, ((mkRat (22301) 50000))⟩,
    ⟨369, true, ((mkRat (35123) 125000))⟩,
    ⟨147, false, ((mkRat (9393) 20000))⟩,
    ⟨134, true, ((mkRat (250131) 500000))⟩,
    ⟨49, true, ((mkRat (31289) 100000))⟩,
    ⟨149, true, ((mkRat (5033) 31250))⟩,
    ⟨469, true, ((mkRat (72819) 500000))⟩,
    ⟨36, true, ((mkRat (19033) 62500))⟩,
    ⟨68, true, ((mkRat (22513) 200000))⟩,
    ⟨46, true, ((mkRat (50619) 200000))⟩,
    ⟨167, true, ((mkRat (340787) 1000000))⟩,
    ⟨168, true, ((mkRat (247097) 1000000))⟩,
    ⟨137, true, ((mkRat (82319) 100000))⟩,
    ⟨478, true, ((mkRat (46229) 250000))⟩,
    ⟨178, true, ((mkRat (176683) 1000000))⟩,
    ⟨478, true, ((mkRat (187863) 1000000))⟩,
    ⟨167, true, ((mkRat (340869) 1000000))⟩,
    ⟨139, true, ((mkRat (212943) 500000))⟩,
    ⟨369, true, ((mkRat (282749) 1000000))⟩,
    ⟨13, true, ((mkRat (614163) 1000000))⟩,
    ⟨689, true, ((mkRat (10563) 50000))⟩,
    ⟨147, true, ((mkRat (53953) 125000))⟩,
    ⟨17, true, ((mkRat (637067) 1000000))⟩,
    ⟨19, true, ((mkRat (51091) 200000))⟩,
    ⟨379, true, ((mkRat (461269) 1000000))⟩,
    ⟨148, true, ((mkRat (415427) 1000000))⟩,
    ⟨137, true, ((mkRat (210977) 250000))⟩,
    ⟨479, true, ((mkRat (8773) 50000))⟩,
    ⟨134, true, ((mkRat (274449) 500000))⟩,
    ⟨14, false, ((mkRat (26331) 250000))⟩,
    ⟨13, false, ((mkRat (273069) 500000))⟩]
theorem mmmm_node_rmmpmpEndRecords_eq : mmmm_node_rmmpmpEndRecords = mmmm_node_rmmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmpmpEndArea0_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea1_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea2_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea3_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea4_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea5_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea6_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea7_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea8_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea9_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea10_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea11_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea12_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea13_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea14_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea15_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (180,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea16_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (192,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea17_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (204,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea18_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (216,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea19_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (228,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea20_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (240,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea21_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (252,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea22_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (264,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea23_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (276,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea24_checked :
    mmmm_node_rmmpmpEnd.area.checkSlice .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 mmmm_node_rmmpmpEndRecords (288,5) = true := by
  decide +kernel

theorem mmmm_node_rmmpmpEndArea_checked :
    mmmm_node_rmmpmpEnd.area.check .mmmm mmmm_node_rmmpmpEndInput mmmm_node_rmmpmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 5)] mmmm_node_rmmpmpEndRecords_eq (by decide +kernel) mmmm_node_rmmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpmpEndArea0_checked, mmmm_node_rmmpmpEndArea1_checked, mmmm_node_rmmpmpEndArea2_checked, mmmm_node_rmmpmpEndArea3_checked, mmmm_node_rmmpmpEndArea4_checked, mmmm_node_rmmpmpEndArea5_checked, mmmm_node_rmmpmpEndArea6_checked, mmmm_node_rmmpmpEndArea7_checked, mmmm_node_rmmpmpEndArea8_checked, mmmm_node_rmmpmpEndArea9_checked, mmmm_node_rmmpmpEndArea10_checked, mmmm_node_rmmpmpEndArea11_checked, mmmm_node_rmmpmpEndArea12_checked, mmmm_node_rmmpmpEndArea13_checked, mmmm_node_rmmpmpEndArea14_checked, mmmm_node_rmmpmpEndArea15_checked, mmmm_node_rmmpmpEndArea16_checked, mmmm_node_rmmpmpEndArea17_checked, mmmm_node_rmmpmpEndArea18_checked, mmmm_node_rmmpmpEndArea19_checked, mmmm_node_rmmpmpEndArea20_checked, mmmm_node_rmmpmpEndArea21_checked, mmmm_node_rmmpmpEndArea22_checked, mmmm_node_rmmpmpEndArea23_checked, mmmm_node_rmmpmpEndArea24_checked]

theorem mmmm_node_rmmpmpEnd_checked : mmmm_node_rmmpmpEnd.check .mmmm mmmm_node_rmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmpmpEndSigns_checked mmmm_node_rmmpmpEndArea_checked
  rw [← mmmm_node_rmmpmpEndRecords_eq]
  decide +kernel

def mmmm_node_rmmpmp : Branch :=
  .area mmmm_node_rmmpmpEnd

theorem mmmm_node_rmmpmp_checked : mmmm_node_rmmpmp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  change mmmm_node_rmmpmpEnd.check .mmmm mmmm_node_rmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true
  rw [mmmm_node_rmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
