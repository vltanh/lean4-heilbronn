module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmpppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 4, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 4, 8) 6), [35, 24, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (94999) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [35, 27, 11], ⟨areaIndex (0, 4, 9), false, ((mkRat (94999) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [38, 13, 18], ⟨areaIndex (3, 6, 8), false, ((mkRat (653891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [13, 2, 17, 0, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (26651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 0, 13, 4, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 21, 3, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [22, 48, 23, 4, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [49, 8, 26, 4, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (56973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [50, 7, 27, 4, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (219949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [50, 7, 27, 4, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (258753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [41, 44, 27, 4, 7], ⟨areaIndex (3, 4, 9), false, ((mkRat (226807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [26, 7, 27, 6, 44], ⟨areaIndex (4, 7, 8), true, ((mkRat (326019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [23, 7, 54, 5, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (346361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [54, 9, 24, 55, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (168823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [54, 11, 27, 55, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (10237) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [45, 29, 38, 43, 13, 7, 4], ⟨areaIndex (1, 6, 8), false, ((mkRat (83981) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [38, 34, 14, 7, 23, 1, 4], ⟨areaIndex (1, 7, 8), false, ((mkRat (81113) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [13, 55, 17, 5, 14, 9, 31], ⟨areaIndex (3, 6, 7), true, ((mkRat (131227) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [20, 11, 25, 5, 50, 9, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (108991) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [54, 0, 55, 12, 7, 14, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (436007) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [56, 0, 55, 13, 9, 14, 38], ⟨areaIndex (0, 6, 7), true, ((mkRat (37933) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [54, 13, 23, 15, 51, 17, 58], ⟨areaIndex (3, 4, 7), true, ((mkRat (190231) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [54, 13, 23, 15, 51, 17, 40], ⟨areaIndex (1, 6, 8), true, ((mkRat (3473) 20000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [27, 48, 11, 64, 52, 23, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (60187) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [48, 27, 23, 52, 5, 26, 53], ⟨areaIndex (0, 7, 8), true, ((mkRat (365351) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [14, 27, 23, 16, 62, 26, 59], ⟨areaIndex (3, 4, 9), true, ((mkRat (57901) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 57, 7, 66, 5, 26, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (439747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 46, 63], ⟨areaIndex (0, 1, 7), true, ((mkRat (377987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [64, 4, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (41191) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [51, 4, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (63501) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [68, 4, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (341457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 35, 52], ⟨areaIndex (0, 8, 9), false, ((mkRat (400243) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (317227) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 57], ⟨areaIndex (4, 7, 8), true, ((mkRat (10931) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [30, 17, 63, 46, 52, 16, 26], ⟨areaIndex (4, 6, 9), true, ((mkRat (54481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [31, 65, 9, 46, 71, 75, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (16901) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [33, 61, 10, 47, 1, 12, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (113767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 11, 52, 4, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (41863) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [35, 27, 11, 52, 72, 51], ⟨areaIndex (3, 8, 9), true, ((mkRat (12087) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 11, 52, 67, 76], ⟨areaIndex (7, 8, 9), true, ((mkRat (2187) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 7, false⟩, [74, 28, 10, 9, 67, 69], ⟨areaIndex (0, 6, 7), true, ((mkRat (187071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [37, 78, 17, 13, 0, 70], ⟨areaIndex (0, 1, 6), true, ((mkRat (144057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 8, true⟩, [37, 78, 17, 13, 38, 23], ⟨areaIndex (3, 6, 8), false, ((mkRat (515949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 81, 68, 4, 7], ⟨areaIndex (0, 4, 9), true, ((mkRat (260747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 8, true⟩, [42, 82, 27, 26, 41, 23], ⟨areaIndex (3, 8, 9), false, ((mkRat (198071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [17, 84, 83], ⟨areaIndex (0, 1, 7), true, ((mkRat (6627) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [35, 27, 86], ⟨areaIndex (0, 8, 9), false, ((mkRat (398249) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 79], ⟨areaIndex (1, 3, 4), true, ((mkRat (299767) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [78, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (40151) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [68, 81, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (225271) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 82], ⟨areaIndex (4, 7, 8), true, ((mkRat (1128) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [72, 10, 73, 9, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (76941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [7, 10, 86, 9, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (111477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [13, 88, 17, 0, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (152489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [92, 91, 23, 90, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (102749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [97, 7, 93, 4, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (99629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 34, 93, 4, 7], ⟨areaIndex (3, 4, 7), false, ((mkRat (41273) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 34, 97, 7, 4], ⟨areaIndex (4, 7, 8), false, ((mkRat (512811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [97, 86, 26, 4, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (72829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [101, 7, 27, 4, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (14641) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [97, 16, 26, 90, 80], ⟨areaIndex (1, 4, 7), true, ((mkRat (56123) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [23, 103, 93, 91, 59], ⟨areaIndex (3, 4, 7), true, ((mkRat (210849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [23, 103, 93, 91, 99], ⟨areaIndex (1, 7, 8), true, ((mkRat (165751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [23, 7, 93, 72, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (90943) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [93, 11, 27, 106, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (38031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [101, 11, 27, 73, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (1713) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [27, 10, 77, 11, 44], ⟨areaIndex (6, 8, 9), true, ((mkRat (51381) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [85, 29, 38, 43, 13, 7, 4], ⟨areaIndex (1, 6, 8), false, ((mkRat (97009) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [38, 34, 91, 7, 23, 1, 4], ⟨areaIndex (1, 7, 8), false, ((mkRat (77247) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [91, 7, 23, 1, 105, 4, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (280459) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [104, 9, 93, 94, 23, 95, 41], ⟨areaIndex (0, 6, 7), true, ((mkRat (234411) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [98, 10, 27, 94, 101, 9, 87], ⟨areaIndex (0, 4, 6), true, ((mkRat (223393) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [13, 106, 17, 72, 91, 9, 31], ⟨areaIndex (3, 6, 7), true, ((mkRat (166247) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [20, 11, 77, 72, 101, 9, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (144529) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [93, 13, 23, 79, 98, 17, 110], ⟨areaIndex (3, 4, 7), true, ((mkRat (116583) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [71, 27, 23, 102, 72, 26, 80], ⟨areaIndex (0, 7, 8), true, ((mkRat (242723) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [91, 27, 23, 16, 112, 26, 111], ⟨areaIndex (3, 4, 9), true, ((mkRat (146747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [117, 4, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (207699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [98, 4, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (693257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [119, 4, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (713859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 10, 109], ⟨areaIndex (0, 8, 9), true, ((mkRat (144381) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [115, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (352247) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [119, 108, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (513827) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [27, 77, 109], ⟨areaIndex (4, 6, 8), true, ((mkRat (76181) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 107], ⟨areaIndex (4, 7, 8), true, ((mkRat (75231) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [30, 17, 113, 96, 102, 16, 26], ⟨areaIndex (4, 6, 9), true, ((mkRat (56121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [33, 116, 10, 94, 1, 90, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (58043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [35, 126, 9, 114, 35], ⟨areaIndex (0, 4, 6), false, ((mkRat (11071) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [35, 27, 123, 102, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (185117) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 123, 102, 4, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (6279) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [35, 27, 123, 102, 120, 117, 23], ⟨areaIndex (3, 7, 9), true, ((mkRat (161007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [35, 27, 123, 102, 121, 125], ⟨areaIndex (3, 8, 9), true, ((mkRat (141521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 123, 102, 118, 127], ⟨areaIndex (7, 8, 9), true, ((mkRat (204477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 134, 119, 4, 7], ⟨areaIndex (0, 4, 9), true, ((mkRat (29399) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 8, true⟩, [100, 135, 27, 26, 41, 23], ⟨areaIndex (3, 8, 9), false, ((mkRat (197419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [35, 27, 136], ⟨areaIndex (0, 8, 9), false, ((mkRat (182503) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 129], ⟨areaIndex (1, 3, 4), true, ((mkRat (151043) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [119, 134, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (522789) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 135], ⟨areaIndex (4, 7, 8), true, ((mkRat (390477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [121, 10, 122, 9, 138], ⟨areaIndex (0, 3, 6), true, ((mkRat (358519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [140, 124, 23, 139, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (50541) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [128, 4, 132, 130, 131], ⟨areaIndex (3, 4, 6), true, ((mkRat (5929) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [143, 7, 141, 4, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (280287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 136, 26, 4, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (20869) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [132, 34, 26, 4, 136], ⟨areaIndex (3, 4, 7), false, ((mkRat (365103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [146, 7, 27, 4, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (63139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [143, 16, 26, 139, 132], ⟨areaIndex (1, 4, 7), true, ((mkRat (128393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [23, 149, 141, 124, 147], ⟨areaIndex (1, 7, 8), true, ((mkRat (55267) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [23, 7, 141, 121, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (64867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [133, 148, 26, 122, 132], ⟨areaIndex (0, 7, 9), true, ((mkRat (583383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [27, 10, 128, 123, 131], ⟨areaIndex (6, 8, 9), true, ((mkRat (110903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [26, 123, 27, 152, 131], ⟨areaIndex (7, 8, 9), true, ((mkRat (54769) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [85, 29, 38, 130, 13, 7, 4], ⟨areaIndex (1, 6, 8), false, ((mkRat (45653) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [38, 34, 124, 7, 23, 1, 4], ⟨areaIndex (1, 7, 8), false, ((mkRat (18601) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [124, 7, 23, 1, 150, 4, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (172701) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [145, 10, 27, 142, 146, 9, 137], ⟨areaIndex (0, 4, 6), true, ((mkRat (127903) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [13, 151, 17, 121, 124, 9, 31], ⟨areaIndex (3, 6, 7), true, ((mkRat (92167) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [144, 123, 128, 121, 146, 9, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (160549) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [141, 13, 23, 129, 145, 17, 155], ⟨areaIndex (3, 4, 7), true, ((mkRat (271733) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [124, 27, 23, 16, 157, 26, 156], ⟨areaIndex (3, 4, 9), true, ((mkRat (88749) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 154, 161, 123, 120, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (156939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [145, 4, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (377843) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 148, 123], ⟨areaIndex (0, 4, 8), true, ((mkRat (697457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 10, 153], ⟨areaIndex (0, 8, 9), true, ((mkRat (296903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [144, 13, 129], ⟨areaIndex (1, 3, 4), true, ((mkRat (6079) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [159, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (185167) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [162, 163, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (73047) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [27, 128, 153], ⟨areaIndex (4, 6, 8), true, ((mkRat (63229) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [33, 160, 10, 142, 1, 167, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (116553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, false⟩, [35, 170, 9, 158, 4, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (51819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 166, 148, 4, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (38787) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [35, 27, 166, 148, 164, 169], ⟨areaIndex (3, 8, 9), true, ((mkRat (324179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 174, 162, 4, 165], ⟨areaIndex (0, 4, 9), true, ((mkRat (13119) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 175, 166], ⟨areaIndex (0, 4, 8), true, ((mkRat (358939) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [172, 13, 171], ⟨areaIndex (1, 3, 4), true, ((mkRat (313191) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [162, 174, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (594677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [178, 168, 23, 177, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (29689) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [179, 175, 26, 4, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (190683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [173, 34, 26, 4, 179], ⟨areaIndex (0, 4, 9), false, ((mkRat (338629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [180, 176, 27, 4, 181], ⟨areaIndex (3, 4, 8), true, ((mkRat (13287) 20000))⟩⟩]⟩, .interval 182 41⟩

def ppmp_node_rmmpppEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmmpppEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmpppEndSignData1 : List SignStep := (ppmp_node_rmmpppEnd.signs.drop 0).take 8
def ppmp_node_rmmpppEndFacts1 : List SFact := ppmp_node_rmmpppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmpppEndFacts0
theorem ppmp_node_rmmpppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts0 ppmp_node_rmmpppEndSignData1 = some ppmp_node_rmmpppEndFacts1 := by
  decide +kernel

def ppmp_node_rmmpppEndSignData2 : List SignStep := (ppmp_node_rmmpppEnd.signs.drop 8).take 8
def ppmp_node_rmmpppEndFacts2 : List SFact := ppmp_node_rmmpppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmpppEndFacts1
theorem ppmp_node_rmmpppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts1 ppmp_node_rmmpppEndSignData2 = some ppmp_node_rmmpppEndFacts2 := by
  decide +kernel

def ppmp_node_rmmpppEndSignData3 : List SignStep := (ppmp_node_rmmpppEnd.signs.drop 16).take 6
def ppmp_node_rmmpppEndFacts3 : List SFact := ppmp_node_rmmpppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmpppEndFacts2
theorem ppmp_node_rmmpppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts2 ppmp_node_rmmpppEndSignData3 = some ppmp_node_rmmpppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmpppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts0 ppmp_node_rmmpppEnd.signs = some ppmp_node_rmmpppEndFacts3 := by
  let chunks := ppmp_node_rmmpppEndSignData1 ++ (ppmp_node_rmmpppEndSignData2 ++ (ppmp_node_rmmpppEndSignData3))
  have hSteps : chunks = ppmp_node_rmmpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts0 steps = some ppmp_node_rmmpppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmpppEndSigns1_checked (replaySigns_compose ppmp_node_rmmpppEndSigns2_checked (ppmp_node_rmmpppEndSigns3_checked)))

theorem ppmp_node_rmmpppEndSeeds0_checked :
    (listSlice ppmp_node_rmmpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndSeeds1_checked :
    (listSlice ppmp_node_rmmpppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndSeeds2_checked :
    (listSlice ppmp_node_rmmpppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndSeeds3_checked :
    (listSlice ppmp_node_rmmpppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndSeeds4_checked :
    (listSlice ppmp_node_rmmpppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndSeeds5_checked :
    (listSlice ppmp_node_rmmpppEnd.area.seeds (40,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndSeeds_checked : ppmp_node_rmmpppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmpppEndSeeds0_checked, ppmp_node_rmmpppEndSeeds1_checked, ppmp_node_rmmpppEndSeeds2_checked, ppmp_node_rmmpppEndSeeds3_checked, ppmp_node_rmmpppEndSeeds4_checked, ppmp_node_rmmpppEndSeeds5_checked]

def ppmp_node_rmmpppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨17, false, ((mkRat (241429) 250000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨46, false, ((mkRat (94999) 250000))⟩,
    ⟨49, false, ((mkRat (94999) 250000))⟩,
    ⟨368, false, ((mkRat (653891) 1000000))⟩,
    ⟨16, true, ((mkRat (26651) 200000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨349, true, ((mkRat (56973) 500000))⟩,
    ⟨348, true, ((mkRat (219949) 500000))⟩,
    ⟨49, true, ((mkRat (258753) 1000000))⟩,
    ⟨349, false, ((mkRat (226807) 1000000))⟩,
    ⟨478, true, ((mkRat (326019) 1000000))⟩,
    ⟨78, true, ((mkRat (346361) 1000000))⟩,
    ⟨678, true, ((mkRat (168823) 1000000))⟩,
    ⟨789, true, ((mkRat (10237) 62500))⟩,
    ⟨168, false, ((mkRat (83981) 200000))⟩,
    ⟨178, false, ((mkRat (81113) 125000))⟩,
    ⟨367, true, ((mkRat (131227) 1000000))⟩,
    ⟨369, true, ((mkRat (108991) 1000000))⟩,
    ⟨138, true, ((mkRat (436007) 1000000))⟩,
    ⟨67, true, ((mkRat (37933) 250000))⟩,
    ⟨347, true, ((mkRat (190231) 1000000))⟩,
    ⟨168, true, ((mkRat (3473) 20000))⟩,
    ⟨379, true, ((mkRat (60187) 500000))⟩,
    ⟨78, true, ((mkRat (365351) 1000000))⟩,
    ⟨349, true, ((mkRat (57901) 500000))⟩,
    ⟨79, true, ((mkRat (439747) 1000000))⟩,
    ⟨17, true, ((mkRat (377987) 1000000))⟩,
    ⟨37, true, ((mkRat (41191) 250000))⟩,
    ⟨38, true, ((mkRat (63501) 100000))⟩,
    ⟨39, true, ((mkRat (341457) 500000))⟩,
    ⟨89, false, ((mkRat (400243) 1000000))⟩,
    ⟨137, true, ((mkRat (317227) 1000000))⟩,
    ⟨478, true, ((mkRat (10931) 31250))⟩,
    ⟨469, true, ((mkRat (54481) 500000))⟩,
    ⟨367, true, ((mkRat (16901) 125000))⟩,
    ⟨146, true, ((mkRat (113767) 1000000))⟩,
    ⟨349, false, ((mkRat (41863) 200000))⟩,
    ⟨389, true, ((mkRat (12087) 50000))⟩,
    ⟨789, true, ((mkRat (2187) 12500))⟩,
    ⟨67, true, ((mkRat (187071) 1000000))⟩,
    ⟨16, true, ((mkRat (144057) 1000000))⟩,
    ⟨368, false, ((mkRat (515949) 1000000))⟩,
    ⟨49, true, ((mkRat (260747) 1000000))⟩,
    ⟨389, false, ((mkRat (198071) 500000))⟩,
    ⟨17, true, ((mkRat (6627) 15625))⟩,
    ⟨89, false, ((mkRat (398249) 1000000))⟩,
    ⟨134, true, ((mkRat (299767) 1000000))⟩,
    ⟨137, true, ((mkRat (40151) 125000))⟩,
    ⟨348, true, ((mkRat (225271) 500000))⟩,
    ⟨478, true, ((mkRat (1128) 3125))⟩,
    ⟨36, true, ((mkRat (76941) 250000))⟩,
    ⟨46, true, ((mkRat (111477) 500000))⟩,
    ⟨16, true, ((mkRat (152489) 1000000))⟩,
    ⟨347, true, ((mkRat (102749) 500000))⟩,
    ⟨348, true, ((mkRat (99629) 200000))⟩,
    ⟨347, false, ((mkRat (41273) 100000))⟩,
    ⟨478, false, ((mkRat (512811) 1000000))⟩,
    ⟨349, true, ((mkRat (72829) 500000))⟩,
    ⟨49, true, ((mkRat (14641) 50000))⟩,
    ⟨147, true, ((mkRat (56123) 250000))⟩,
    ⟨347, true, ((mkRat (210849) 1000000))⟩,
    ⟨178, true, ((mkRat (165751) 500000))⟩,
    ⟨78, true, ((mkRat (90943) 200000))⟩,
    ⟨789, true, ((mkRat (38031) 200000))⟩,
    ⟨389, true, ((mkRat (1713) 6250))⟩,
    ⟨689, true, ((mkRat (51381) 500000))⟩,
    ⟨168, false, ((mkRat (97009) 250000))⟩,
    ⟨178, false, ((mkRat (77247) 125000))⟩,
    ⟨138, true, ((mkRat (280459) 500000))⟩,
    ⟨67, true, ((mkRat (234411) 1000000))⟩,
    ⟨46, true, ((mkRat (223393) 1000000))⟩,
    ⟨367, true, ((mkRat (166247) 1000000))⟩,
    ⟨369, true, ((mkRat (144529) 1000000))⟩,
    ⟨347, true, ((mkRat (116583) 500000))⟩,
    ⟨78, true, ((mkRat (242723) 500000))⟩,
    ⟨349, true, ((mkRat (146747) 1000000))⟩,
    ⟨37, true, ((mkRat (207699) 1000000))⟩,
    ⟨38, true, ((mkRat (693257) 1000000))⟩,
    ⟨39, true, ((mkRat (713859) 1000000))⟩,
    ⟨89, true, ((mkRat (144381) 500000))⟩,
    ⟨137, true, ((mkRat (352247) 1000000))⟩,
    ⟨348, true, ((mkRat (513827) 1000000))⟩,
    ⟨468, true, ((mkRat (76181) 250000))⟩,
    ⟨478, true, ((mkRat (75231) 200000))⟩,
    ⟨469, true, ((mkRat (56121) 500000))⟩,
    ⟨146, true, ((mkRat (58043) 500000))⟩,
    ⟨46, false, ((mkRat (11071) 31250))⟩,
    ⟨49, false, ((mkRat (185117) 500000))⟩,
    ⟨349, false, ((mkRat (6279) 31250))⟩,
    ⟨379, true, ((mkRat (161007) 1000000))⟩,
    ⟨389, true, ((mkRat (141521) 500000))⟩,
    ⟨789, true, ((mkRat (204477) 1000000))⟩,
    ⟨49, true, ((mkRat (29399) 100000))⟩,
    ⟨389, false, ((mkRat (197419) 500000))⟩,
    ⟨89, false, ((mkRat (182503) 500000))⟩,
    ⟨134, true, ((mkRat (151043) 500000))⟩,
    ⟨348, true, ((mkRat (522789) 1000000))⟩,
    ⟨478, true, ((mkRat (390477) 1000000))⟩,
    ⟨36, true, ((mkRat (358519) 1000000))⟩,
    ⟨347, true, ((mkRat (50541) 200000))⟩,
    ⟨346, true, ((mkRat (5929) 62500))⟩,
    ⟨348, true, ((mkRat (280287) 500000))⟩,
    ⟨349, true, ((mkRat (20869) 125000))⟩,
    ⟨347, false, ((mkRat (365103) 1000000))⟩,
    ⟨49, true, ((mkRat (63139) 200000))⟩,
    ⟨147, true, ((mkRat (128393) 500000))⟩,
    ⟨178, true, ((mkRat (55267) 125000))⟩,
    ⟨78, true, ((mkRat (64867) 125000))⟩,
    ⟨79, true, ((mkRat (583383) 1000000))⟩,
    ⟨689, true, ((mkRat (110903) 1000000))⟩,
    ⟨789, true, ((mkRat (54769) 250000))⟩,
    ⟨168, false, ((mkRat (45653) 125000))⟩,
    ⟨178, false, ((mkRat (18601) 31250))⟩,
    ⟨138, true, ((mkRat (172701) 250000))⟩,
    ⟨46, true, ((mkRat (127903) 500000))⟩,
    ⟨367, true, ((mkRat (92167) 500000))⟩,
    ⟨369, true, ((mkRat (160549) 1000000))⟩,
    ⟨347, true, ((mkRat (271733) 1000000))⟩,
    ⟨349, true, ((mkRat (88749) 500000))⟩,
    ⟨389, true, ((mkRat (156939) 500000))⟩,
    ⟨38, true, ((mkRat (377843) 500000))⟩,
    ⟨48, true, ((mkRat (697457) 1000000))⟩,
    ⟨89, true, ((mkRat (296903) 1000000))⟩,
    ⟨134, true, ((mkRat (6079) 20000))⟩,
    ⟨137, true, ((mkRat (185167) 500000))⟩,
    ⟨348, true, ((mkRat (73047) 125000))⟩,
    ⟨468, true, ((mkRat (63229) 200000))⟩,
    ⟨146, true, ((mkRat (116553) 1000000))⟩,
    ⟨346, true, ((mkRat (51819) 500000))⟩,
    ⟨349, false, ((mkRat (38787) 200000))⟩,
    ⟨389, true, ((mkRat (324179) 1000000))⟩,
    ⟨49, true, ((mkRat (13119) 40000))⟩,
    ⟨48, true, ((mkRat (358939) 500000))⟩,
    ⟨134, true, ((mkRat (313191) 1000000))⟩,
    ⟨348, true, ((mkRat (594677) 1000000))⟩,
    ⟨347, true, ((mkRat (29689) 100000))⟩,
    ⟨349, true, ((mkRat (190683) 1000000))⟩,
    ⟨49, false, ((mkRat (338629) 1000000))⟩,
    ⟨348, true, ((mkRat (13287) 20000))⟩]
theorem ppmp_node_rmmpppEndRecords_eq : ppmp_node_rmmpppEndRecords = ppmp_node_rmmpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmpppEndArea0_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea1_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea2_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea3_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea4_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea5_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea6_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea7_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea8_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea9_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea10_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea11_checked :
    ppmp_node_rmmpppEnd.area.checkSlice .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 ppmp_node_rmmpppEndRecords (132,8) = true := by
  decide +kernel

theorem ppmp_node_rmmpppEndArea_checked :
    ppmp_node_rmmpppEnd.area.check .ppmp ppmp_node_rmmpppEndInput ppmp_node_rmmpppEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmpppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 8)] ppmp_node_rmmpppEndRecords_eq (by decide +kernel) ppmp_node_rmmpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmpppEndArea0_checked, ppmp_node_rmmpppEndArea1_checked, ppmp_node_rmmpppEndArea2_checked, ppmp_node_rmmpppEndArea3_checked, ppmp_node_rmmpppEndArea4_checked, ppmp_node_rmmpppEndArea5_checked, ppmp_node_rmmpppEndArea6_checked, ppmp_node_rmmpppEndArea7_checked, ppmp_node_rmmpppEndArea8_checked, ppmp_node_rmmpppEndArea9_checked, ppmp_node_rmmpppEndArea10_checked, ppmp_node_rmmpppEndArea11_checked]

theorem ppmp_node_rmmpppEnd_checked : ppmp_node_rmmpppEnd.check .ppmp ppmp_node_rmmpppEndInput (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmmpppEndSigns_checked ppmp_node_rmmpppEndArea_checked
  rw [← ppmp_node_rmmpppEndRecords_eq]
  decide +kernel

def ppmp_node_rmmppp : Branch :=
  .area ppmp_node_rmmpppEnd

theorem ppmp_node_rmmppp_checked : ppmp_node_rmmppp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  change ppmp_node_rmmpppEnd.check .ppmp ppmp_node_rmmpppEndInput (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true
  rw [ppmp_node_rmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
