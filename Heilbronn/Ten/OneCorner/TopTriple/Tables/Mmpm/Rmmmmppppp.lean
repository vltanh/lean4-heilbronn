module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmppppp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-4476120851) 15625000000)),
    .box (0, 3, 8) true ((mkRat (-21109577333) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-13432384123) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-11171980579) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-13024109123) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-14881577333) 62500000000)),
    .box (0, 8, 9) true ((mkRat (811025557) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-37914765183) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-116125776621) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-3372909151) 31250000000)),
    .box (1, 3, 9) true ((mkRat (-873050093) 7812500000)),
    .box (1, 7, 8) false ((mkRat (-7862391613) 100000000000)),
    .box (1, 8, 9) true ((mkRat (4642616491) 62500000000)),
    .box (2, 4, 8) false ((mkRat (-2474777927) 15625000000)),
    .box (2, 4, 9) false ((mkRat (-232555697) 12500000000)),
    .box (2, 6, 7) false ((mkRat (-119599859) 1250000000)),
    .box (2, 6, 8) false ((mkRat (-955562131) 25000000000)),
    .box (2, 6, 9) false ((mkRat (4710772469) 62500000000)),
    .box (2, 7, 9) true ((mkRat (-5583105389) 100000000000)),
    .box (2, 8, 9) true ((mkRat (9044521089) 125000000000)),
    .box (3, 6, 8) false ((mkRat (4079972041) 500000000000)),
    .box (3, 6, 9) false ((mkRat (14699767881) 250000000000)),
    .box (4, 6, 8) true ((mkRat (6656309979) 250000000000)),
    .box (4, 6, 9) true ((mkRat (4020948991) 125000000000)),
    .box (6, 7, 8) false ((mkRat (7698971423) 125000000000)),
    .box (6, 8, 9) true ((mkRat (1188561943) 50000000000)),
    .support ⟨(6, 8, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (513653) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (114024288511) 250000000000))),
    (.floor (0, 1, 8) false, ((mkRat (172796464771) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (237781129479) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (66687) 100000))),
    (.floor (0, 3, 8) true, ((mkRat (21109577333) 62500000000))),
    (.floor (0, 3, 9) true, ((mkRat (13432384123) 25000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (13024109123) 25000000000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (47143004337) 250000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (47746051299) 62500000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (14646705669) 25000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247028332831) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (112898822669) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (153376445209) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (106009611149) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (112898822669) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (287900563953) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (445487) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (66950081531) 125000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (32994655061) 50000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (44553911333) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (198458667169) 250000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (72878554791) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (62801638851) 125000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (51703666707) 125000000000)))], #[⟨.relation (.fan (1, 3, 8) 6), [39, 12, 16], ⟨areaIndex (3, 6, 8), false, ((mkRat (349601) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [41, 25, 18], ⟨areaIndex (1, 4, 9), false, ((mkRat (12977) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 3, 16, 0, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (37299) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [19, 22, 20, 21, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (72839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 1, 15, 4, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (365267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [24, 1, 15, 9, 36], ⟨areaIndex (1, 4, 8), true, ((mkRat (23707) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 7, 8, 9⟩), [25, 51, 26, 15, 45], ⟨areaIndex (1, 4, 9), true, ((mkRat (26343) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [19, 26, 49, 25, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (23599) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [24, 2, 15, 11, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (84809) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [25, 2, 18, 8, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (120033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [19, 18, 25, 13, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (11589) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 8, 9⟩), [24, 18, 25, 54, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (46821) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [12, 9, 16, 4, 46, 29, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (66261) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [25, 3, 18, 9, 52, 11, 41], ⟨areaIndex (0, 8, 9), true, ((mkRat (50719) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 59, 16, 7, 14, 10, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (80891) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [27, 0, 55, 12, 10, 13, 40], ⟨areaIndex (0, 6, 7), true, ((mkRat (204029) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [28, 0, 59, 12, 10, 14, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (140301) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [5, 16, 21, 48, 11, 12, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (137803) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 27, 19, 10, 5, 23, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (119031) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [0, 24, 50, 11, 1, 21, 32], ⟨areaIndex (1, 7, 8), true, ((mkRat (47041) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 25, 4, 18, 1, 56, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (17711) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 57, 8, 22, 5, 26, 42], ⟨areaIndex (0, 8, 9), true, ((mkRat (2173) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [50, 32, 29], ⟨areaIndex (0, 1, 3), false, ((mkRat (811419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [15, 36, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (812763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 48, 62], ⟨areaIndex (0, 1, 8), true, ((mkRat (382497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 4, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (741933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 4, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (741933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [23, 58, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (159261) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [25, 36, 66], ⟨areaIndex (0, 4, 9), false, ((mkRat (105363) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [60, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (173891) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [25, 52, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (72843) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [25, 26, 57], ⟨areaIndex (4, 7, 8), true, ((mkRat (139821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [30, 16, 62, 48, 73, 52, 26], ⟨areaIndex (4, 6, 9), true, ((mkRat (61363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, false⟩, [30, 16, 62, 48, 66, 18, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (116301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [31, 17, 10, 48, 6, 75, 22], ⟨areaIndex (3, 6, 8), true, ((mkRat (34459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [33, 21, 11, 6, 1, 50, 76], ⟨areaIndex (1, 4, 8), true, ((mkRat (195217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 6, 9, true⟩, [33, 21, 11, 6, 10, 64, 79], ⟨areaIndex (6, 8, 9), true, ((mkRat (2333) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [36, 25, 66, 73, 1, 76], ⟨areaIndex (1, 4, 9), true, ((mkRat (28083) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [36, 25, 66, 73, 72, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (147069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [36, 25, 66, 73, 11, 77], ⟨areaIndex (7, 8, 9), true, ((mkRat (97313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [74, 78, 10, 58, 72, 19, 84], ⟨areaIndex (3, 6, 7), true, ((mkRat (117261) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [74, 78, 10, 58, 11, 77, 85], ⟨areaIndex (6, 7, 8), true, ((mkRat (127033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [38, 86, 63, 12, 0, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (6957) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [38, 21, 65, 75, 68, 69], ⟨areaIndex (0, 1, 8), false, ((mkRat (727643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [39, 80, 16, 12, 0, 70], ⟨areaIndex (0, 1, 6), true, ((mkRat (38901) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 7, true⟩, [39, 80, 16, 12, 69, 72, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (385537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [39, 80, 16, 12, 50, 81], ⟨areaIndex (1, 4, 6), true, ((mkRat (2433) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [39, 80, 16, 12, 13, 65], ⟨areaIndex (1, 6, 7), true, ((mkRat (19147) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, true⟩, [39, 80, 16, 12, 38, 43], ⟨areaIndex (3, 6, 7), false, ((mkRat (31609) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [39, 80, 16, 12, 76, 19, 77], ⟨areaIndex (4, 6, 7), true, ((mkRat (355363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [39, 80, 16, 12, 18, 84, 85], ⟨areaIndex (6, 7, 9), true, ((mkRat (128673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [41, 25, 18, 83, 29, 69], ⟨areaIndex (0, 1, 9), false, ((mkRat (25641) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [41, 25, 18, 83, 0, 4, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (165631) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [41, 25, 18, 83, 1, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (253361) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 1, 3, true⟩, [41, 25, 18, 83, 37, 38], ⟨areaIndex (1, 3, 9), false, ((mkRat (79901) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 7, 8, true⟩, [41, 25, 18, 83, 65, 77], ⟨areaIndex (7, 8, 9), true, ((mkRat (97647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 6, true⟩, [44, 101, 22, 21, 88, 61, 10], ⟨areaIndex (0, 6, 8), true, ((mkRat (163083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [44, 101, 22, 21, 19, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (16341) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [45, 101, 26, 25, 92, 93, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (107549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [45, 101, 26, 25, 19, 103], ⟨areaIndex (3, 4, 9), true, ((mkRat (192779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 7, true⟩, [45, 101, 26, 25, 42, 43], ⟨areaIndex (3, 7, 9), false, ((mkRat (502409) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 9, 8, 3), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (237781129479) 250000000000))⟩, ⟨.seed (.cap (0, 4, 8) false .box), ((mkRat (104651583293) 125000000000))⟩, ⟨.seed (.floor (0, 3, 8) true), ((mkRat (21109577333) 62500000000))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (105459692023) 250000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 8), areaIndex (0, 4, 8), (mkRat (351101962893) 250000000000)⟩, [4, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (33477) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [93, 90, 61], ⟨areaIndex (0, 1, 7), true, ((mkRat (512809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 90, 102], ⟨areaIndex (0, 1, 8), true, ((mkRat (411687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [104, 90, 10], ⟨areaIndex (0, 1, 9), true, ((mkRat (356153) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [86, 12, 93], ⟨areaIndex (1, 3, 7), true, ((mkRat (35761) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [80, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (71659) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [25, 83, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (74583) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [25, 26, 101], ⟨areaIndex (4, 7, 8), true, ((mkRat (283647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 109, 16, 0, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (160673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [21, 0, 112, 72, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (14079) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [105, 116, 22, 4, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (46077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 1, 113, 4, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (617) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 9⟩), [95, 10, 58, 96, 91], ⟨areaIndex (4, 6, 9), true, ((mkRat (2599) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [86, 16, 12, 87, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (79283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [19, 18, 25, 111, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (147077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [25, 67, 26, 66, 99], ⟨areaIndex (7, 8, 9), true, ((mkRat (5093) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [12, 107, 16, 4, 46, 29, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (135069) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [113, 10, 25, 115, 18, 123, 91], ⟨areaIndex (1, 4, 9), true, ((mkRat (143303) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 67, 16, 98, 112, 10, 97], ⟨areaIndex (3, 6, 8), true, ((mkRat (14649) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [96, 0, 66, 12, 10, 111, 100], ⟨areaIndex (0, 6, 7), true, ((mkRat (124343) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [82, 0, 67, 12, 10, 112, 100], ⟨areaIndex (0, 6, 8), true, ((mkRat (37077) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [114, 110, 11, 124, 107, 18, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (90879) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 7 8), [108, 26, 11, 124, 109, 25, 99], ⟨areaIndex (1, 7, 8), true, ((mkRat (7839) 40000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 4 7), [118, 87, 19, 16, 113, 125, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (102951) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 96, 19, 10, 72, 119, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (31371) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 25, 4, 18, 1, 121, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (71023) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 122, 71, 22, 72, 26, 42], ⟨areaIndex (0, 8, 9), true, ((mkRat (295881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [118, 32, 29], ⟨areaIndex (0, 1, 3), false, ((mkRat (791061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [113, 36, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (793431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 115, 127], ⟨areaIndex (0, 1, 8), true, ((mkRat (219529) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [119, 123, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (358019) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [86, 12, 120], ⟨areaIndex (1, 3, 7), true, ((mkRat (72061) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [125, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (13137) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [131, 12, 104], ⟨areaIndex (1, 3, 9), true, ((mkRat (514259) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [25, 124, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (329303) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [94, 125, 87], ⟨areaIndex (3, 7, 8), false, ((mkRat (270763) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [25, 26, 122], ⟨areaIndex (4, 7, 8), true, ((mkRat (14393) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [89, 16, 127, 115, 137, 124, 26], ⟨areaIndex (4, 6, 9), true, ((mkRat (139687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 6, 9, true⟩, [33, 21, 11, 116, 10, 131, 96], ⟨areaIndex (6, 8, 9), true, ((mkRat (129627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [36, 25, 132, 137, 72, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (9209) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [99, 144, 10, 123, 72, 19, 146], ⟨areaIndex (3, 6, 7), true, ((mkRat (98253) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [99, 144, 10, 123, 11, 143, 122], ⟨areaIndex (6, 7, 8), true, ((mkRat (32781) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [38, 21, 129, 139, 134, 135], ⟨areaIndex (0, 1, 8), false, ((mkRat (177523) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [38, 21, 129, 139, 0, 72], ⟨areaIndex (0, 3, 8), true, ((mkRat (403677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [38, 21, 129, 139, 41, 42], ⟨areaIndex (4, 7, 8), false, ((mkRat (382929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [39, 125, 16, 12, 0, 136], ⟨areaIndex (0, 1, 6), true, ((mkRat (6617) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 7, true⟩, [39, 125, 16, 12, 135, 72, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (372919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [39, 125, 16, 12, 138, 129], ⟨areaIndex (1, 6, 7), true, ((mkRat (9947) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 9, true⟩, [39, 125, 16, 12, 140, 128], ⟨areaIndex (1, 6, 9), true, ((mkRat (60427) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, true⟩, [39, 125, 16, 12, 38, 142], ⟨areaIndex (3, 6, 7), false, ((mkRat (628577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 9, true⟩, [39, 125, 16, 12, 100, 22], ⟨areaIndex (3, 6, 9), false, ((mkRat (10027) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [39, 125, 16, 12, 141, 19, 143], ⟨areaIndex (4, 6, 7), true, ((mkRat (94129) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [39, 125, 16, 12, 18, 146, 122], ⟨areaIndex (6, 7, 9), true, ((mkRat (64779) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [41, 25, 18, 124, 29, 135], ⟨areaIndex (0, 1, 9), false, ((mkRat (250779) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [41, 25, 18, 124, 0, 4, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (84799) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [42, 143, 21, 117, 37, 38], ⟨areaIndex (1, 3, 8), false, ((mkRat (265483) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 9, true⟩, [156, 148, 21, 125, 140, 155, 18], ⟨areaIndex (1, 8, 9), true, ((mkRat (184997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 3, 7, true⟩, [156, 148, 21, 125, 156], ⟨areaIndex (3, 7, 8), false, ((mkRat (263069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [106, 122, 22, 21, 4, 71, 137], ⟨areaIndex (0, 4, 8), true, ((mkRat (137333) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [151, 122, 26, 25, 19, 117], ⟨areaIndex (3, 4, 9), true, ((mkRat (21331) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 7, true⟩, [151, 122, 26, 25, 42, 164], ⟨areaIndex (3, 7, 9), false, ((mkRat (59017) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 4, 6, false⟩, [151, 122, 26, 25, 158, 130], ⟨areaIndex (4, 6, 9), true, ((mkRat (17681) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [154, 152, 126], ⟨areaIndex (0, 1, 7), true, ((mkRat (573263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 152, 127], ⟨areaIndex (0, 1, 8), true, ((mkRat (44381) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [155, 152, 10], ⟨areaIndex (0, 1, 9), true, ((mkRat (379279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [158, 123, 126], ⟨areaIndex (0, 4, 7), true, ((mkRat (760271) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [147, 12, 154], ⟨areaIndex (1, 3, 7), true, ((mkRat (743417) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [162, 12, 16], ⟨areaIndex (3, 6, 8), false, ((mkRat (172483) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [131, 12, 155], ⟨areaIndex (1, 3, 9), true, ((mkRat (131891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 170, 16, 0, 162], ⟨areaIndex (0, 1, 6), true, ((mkRat (167701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [175, 16, 12, 163, 162], ⟨areaIndex (1, 6, 9), true, ((mkRat (62403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [166, 150, 22, 4, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (205833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 1, 141, 4, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (418239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [147, 16, 12, 148, 174], ⟨areaIndex (1, 6, 7), true, ((mkRat (16779) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [143, 169, 141, 11, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (43323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [19, 126, 158, 72, 36], ⟨areaIndex (3, 6, 7), true, ((mkRat (500379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [19, 18, 25, 173, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (7501) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 7⟩), [183, 10, 161, 159, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (288707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [25, 133, 26, 184, 99], ⟨areaIndex (7, 8, 9), true, ((mkRat (10729) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [12, 165, 16, 4, 174, 29, 162], ⟨areaIndex (0, 4, 6), true, ((mkRat (70147) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [141, 10, 25, 176, 18, 186, 153], ⟨areaIndex (1, 4, 9), true, ((mkRat (158931) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 133, 16, 161, 139, 10, 160], ⟨areaIndex (3, 6, 8), true, ((mkRat (1293) 5000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [172, 139, 143, 0, 11, 179, 38], ⟨areaIndex (0, 4, 8), true, ((mkRat (142081) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [159, 0, 184, 12, 10, 173, 100], ⟨areaIndex (0, 6, 7), true, ((mkRat (63569) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [145, 0, 133, 12, 10, 139, 100], ⟨areaIndex (0, 6, 8), true, ((mkRat (26047) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [143, 171, 11, 187, 189, 18, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (39153) 200000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 4 7), [179, 148, 19, 16, 141, 188, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (22957) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 159, 19, 10, 72, 168, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (324087) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 185, 172, 22, 72, 26, 42], ⟨areaIndex (0, 8, 9), true, ((mkRat (60907) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [179, 32, 29], ⟨areaIndex (0, 1, 3), false, ((mkRat (758447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [141, 36, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (38123) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 176, 191], ⟨areaIndex (0, 1, 8), true, ((mkRat (469077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [158, 186, 190], ⟨areaIndex (0, 4, 7), true, ((mkRat (385543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [193, 186, 191], ⟨areaIndex (0, 4, 8), true, ((mkRat (1807) 3125))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [168, 186, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (187371) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [182, 12, 180], ⟨areaIndex (1, 3, 7), true, ((mkRat (761169) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [188, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (2223) 5000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [194, 12, 177], ⟨areaIndex (1, 3, 9), true, ((mkRat (541893) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [38, 203, 181], ⟨areaIndex (3, 7, 8), false, ((mkRat (229759) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [25, 187, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (344931) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [25, 26, 185], ⟨areaIndex (4, 7, 8), true, ((mkRat (29329) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [149, 16, 191, 176, 201, 187, 26], ⟨areaIndex (4, 6, 9), true, ((mkRat (74623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, true⟩, [36, 158, 190, 186, 32, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (112601) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [36, 158, 190, 186, 72, 19], ⟨areaIndex (3, 6, 7), true, ((mkRat (252337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [99, 208, 10, 186, 11, 207, 185], ⟨areaIndex (6, 7, 8), true, ((mkRat (33429) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [38, 21, 181, 203, 196, 197], ⟨areaIndex (0, 1, 8), false, ((mkRat (681899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 4, true⟩, [38, 21, 181, 203, 179, 206], ⟨areaIndex (1, 4, 8), true, ((mkRat (54761) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [38, 21, 181, 203, 41, 42], ⟨areaIndex (4, 7, 8), false, ((mkRat (361353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [162, 188, 16, 12, 0, 198], ⟨areaIndex (0, 1, 6), true, ((mkRat (172127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [162, 188, 16, 12, 29, 4, 200], ⟨areaIndex (0, 4, 6), true, ((mkRat (145357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 7, true⟩, [162, 188, 16, 12, 197, 72, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (174563) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [162, 188, 16, 12, 179, 213], ⟨areaIndex (1, 4, 6), true, ((mkRat (121213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [162, 188, 16, 12, 202, 181], ⟨areaIndex (1, 6, 7), true, ((mkRat (171261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 9, true⟩, [162, 188, 16, 12, 204, 192], ⟨areaIndex (1, 6, 9), true, ((mkRat (64601) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, true⟩, [162, 188, 16, 12, 38, 205], ⟨areaIndex (3, 6, 7), false, ((mkRat (123821) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 9, true⟩, [162, 188, 16, 12, 100, 22], ⟨areaIndex (3, 6, 9), false, ((mkRat (199501) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [162, 188, 16, 12, 206, 19, 207], ⟨areaIndex (4, 6, 7), true, ((mkRat (194313) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [162, 188, 16, 12, 18, 183, 185], ⟨areaIndex (6, 7, 9), true, ((mkRat (65883) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [41, 25, 18, 187, 29, 197], ⟨areaIndex (0, 1, 9), false, ((mkRat (483517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [41, 25, 18, 187, 0, 4, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (429) 625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 8, false⟩, [41, 25, 18, 187, 16, 193, 211], ⟨areaIndex (6, 8, 9), true, ((mkRat (136031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [42, 207, 21, 178, 37, 38], ⟨areaIndex (1, 3, 8), false, ((mkRat (65609) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 4, true⟩, [221, 211, 21, 188, 179, 218, 206], ⟨areaIndex (1, 4, 8), true, ((mkRat (69703) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [167, 185, 22, 21, 4, 199, 201], ⟨areaIndex (0, 4, 8), true, ((mkRat (36487) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 4, true⟩, [214, 185, 26, 25, 206, 229], ⟨areaIndex (1, 4, 9), true, ((mkRat (16053) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 4, 6, false⟩, [214, 185, 26, 25, 223, 193], ⟨areaIndex (4, 6, 9), true, ((mkRat (79551) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [219, 215, 190], ⟨areaIndex (0, 1, 7), true, ((mkRat (18677) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 215, 191], ⟨areaIndex (0, 1, 8), true, ((mkRat (473503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [220, 215, 10], ⟨areaIndex (0, 1, 9), true, ((mkRat (394329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [225, 220, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (52263) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [223, 216, 190], ⟨areaIndex (0, 4, 7), true, ((mkRat (788259) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [210, 12, 219], ⟨areaIndex (1, 3, 7), true, ((mkRat (153787) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [228, 12, 16], ⟨areaIndex (3, 6, 8), false, ((mkRat (42359) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [194, 12, 220], ⟨areaIndex (1, 3, 9), true, ((mkRat (546289) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [25, 231, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (34653) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 234, 16, 0, 228], ⟨areaIndex (0, 1, 6), true, ((mkRat (17491) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [240, 16, 12, 192, 228], ⟨areaIndex (1, 6, 9), true, ((mkRat (131481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 1, 241, 4, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (21819) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [207, 233, 241, 11, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (114879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [19, 18, 25, 238, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (305367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 7⟩), [246, 10, 226, 224, 222], ⟨areaIndex (0, 7, 9), true, ((mkRat (297851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [25, 195, 26, 247, 99], ⟨areaIndex (7, 8, 9), true, ((mkRat (110557) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [12, 230, 16, 4, 239, 29, 228], ⟨areaIndex (0, 4, 6), true, ((mkRat (75109) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [241, 10, 25, 242, 18, 249, 217], ⟨areaIndex (1, 4, 9), true, ((mkRat (35783) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 195, 16, 226, 203, 10, 225], ⟨areaIndex (3, 6, 8), true, ((mkRat (276111) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [237, 203, 207, 0, 11, 244, 38], ⟨areaIndex (0, 4, 8), true, ((mkRat (607977) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [224, 0, 247, 12, 10, 238, 100], ⟨areaIndex (0, 6, 7), true, ((mkRat (261093) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [227, 0, 195, 12, 10, 203, 100], ⟨areaIndex (0, 6, 8), true, ((mkRat (3411) 15625))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [4, 18, 19, 235, 72, 250, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (8561) 15625))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [207, 235, 11, 250, 252, 18, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (104537) 500000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 4 7), [244, 211, 19, 16, 241, 251, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (245319) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 7 9), [246, 16, 18, 251, 255, 211, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (142923) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 224, 19, 10, 72, 232, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (170457) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 248, 237, 22, 72, 26, 42], ⟨areaIndex (0, 8, 9), true, ((mkRat (311729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [12, 209, 236], ⟨areaIndex (0, 1, 3), false, ((mkRat (18283) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [241, 36, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (745233) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 242, 254], ⟨areaIndex (0, 1, 8), true, ((mkRat (243107) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [223, 249, 253], ⟨areaIndex (0, 4, 7), true, ((mkRat (799937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [232, 249, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (5029) 12500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [251, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (462111) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [259, 12, 243], ⟨areaIndex (1, 3, 9), true, ((mkRat (113079) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [21, 266, 245], ⟨areaIndex (1, 3, 7), true, ((mkRat (784869) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [38, 266, 245], ⟨areaIndex (3, 7, 8), false, ((mkRat (39821) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [25, 250, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (72983) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [25, 26, 248], ⟨areaIndex (4, 7, 8), true, ((mkRat (296557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [212, 16, 254, 242, 265, 250, 26], ⟨areaIndex (4, 6, 9), true, ((mkRat (162691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [36, 223, 253, 249, 72, 19], ⟨areaIndex (3, 6, 7), true, ((mkRat (25993) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [99, 272, 10, 249, 11, 271, 248], ⟨areaIndex (6, 7, 8), true, ((mkRat (33891) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [38, 21, 245, 266, 261, 262], ⟨areaIndex (0, 1, 8), false, ((mkRat (331929) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, true⟩, [38, 21, 245, 266, 29, 4, 264], ⟨areaIndex (0, 4, 8), true, ((mkRat (618023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 4, true⟩, [38, 21, 245, 266, 244, 270], ⟨areaIndex (1, 4, 8), true, ((mkRat (75449) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, true⟩, [38, 21, 245, 266, 37, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (9251) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [38, 21, 245, 266, 41, 42], ⟨areaIndex (4, 7, 8), false, ((mkRat (345751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [228, 251, 16, 12, 0, 263], ⟨areaIndex (0, 1, 6), true, ((mkRat (88581) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [228, 251, 16, 12, 29, 4, 276], ⟨areaIndex (0, 4, 6), true, ((mkRat (156283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 7, true⟩, [228, 251, 16, 12, 262, 72, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (66641) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [228, 251, 16, 12, 244, 277], ⟨areaIndex (1, 4, 6), true, ((mkRat (65397) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [228, 251, 16, 12, 268, 245], ⟨areaIndex (1, 6, 7), true, ((mkRat (179777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 9, true⟩, [228, 251, 16, 12, 267, 256], ⟨areaIndex (1, 6, 9), true, ((mkRat (5489) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, true⟩, [228, 251, 16, 12, 38, 269], ⟨areaIndex (3, 6, 7), false, ((mkRat (610517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 9, true⟩, [228, 251, 16, 12, 100, 22], ⟨areaIndex (3, 6, 9), false, ((mkRat (396213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [228, 251, 16, 12, 270, 19, 271], ⟨areaIndex (4, 6, 7), true, ((mkRat (201469) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [228, 251, 16, 12, 18, 246, 248], ⟨areaIndex (6, 7, 9), true, ((mkRat (133739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [41, 25, 18, 250, 29, 262], ⟨areaIndex (0, 1, 9), false, ((mkRat (236741) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [41, 25, 18, 250, 0, 4, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (696639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [42, 271, 21, 278, 37, 38], ⟨areaIndex (1, 3, 8), false, ((mkRat (104241) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 4, true⟩, [286, 274, 21, 251, 4, 281, 264], ⟨areaIndex (0, 4, 8), true, ((mkRat (623873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 4, true⟩, [286, 274, 21, 251, 244, 283, 270], ⟨areaIndex (1, 4, 8), true, ((mkRat (304531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 7, true⟩, [279, 248, 26, 25, 36, 11], ⟨areaIndex (0, 7, 9), false, ((mkRat (49037) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 4, true⟩, [279, 248, 26, 25, 270, 294], ⟨areaIndex (1, 4, 9), true, ((mkRat (180067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 4, 6, false⟩, [279, 248, 26, 25, 288, 257], ⟨areaIndex (4, 6, 9), true, ((mkRat (174367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [284, 280, 253], ⟨areaIndex (0, 1, 7), true, ((mkRat (38627) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 280, 254], ⟨areaIndex (0, 1, 8), true, ((mkRat (244233) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [285, 280, 10], ⟨areaIndex (0, 1, 9), true, ((mkRat (407387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [288, 281, 253], ⟨areaIndex (0, 4, 7), true, ((mkRat (410157) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [297, 281, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (8473) 20000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [273, 12, 284], ⟨areaIndex (1, 3, 7), true, ((mkRat (792637) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [292, 12, 16], ⟨areaIndex (3, 6, 8), false, ((mkRat (67041) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [259, 12, 285], ⟨areaIndex (1, 3, 9), true, ((mkRat (571139) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [25, 296, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (366067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 299, 16, 0, 292], ⟨areaIndex (0, 1, 6), true, ((mkRat (17881) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [305, 16, 12, 256, 292], ⟨areaIndex (1, 6, 9), true, ((mkRat (27843) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 1, 306, 4, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (228477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 9⟩), [288, 10, 281, 289, 282], ⟨areaIndex (4, 6, 9), true, ((mkRat (17519) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [271, 298, 306, 11, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (12031) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [19, 18, 25, 303, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (155157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [25, 300, 18, 302, 295], ⟨areaIndex (1, 4, 9), true, ((mkRat (19701) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 7⟩), [312, 10, 291, 289, 287], ⟨areaIndex (0, 7, 9), true, ((mkRat (307983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [25, 260, 26, 314, 99], ⟨areaIndex (7, 8, 9), true, ((mkRat (113737) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [12, 293, 16, 4, 304, 29, 292], ⟨areaIndex (0, 4, 6), true, ((mkRat (159753) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 260, 16, 291, 266, 10, 290], ⟨areaIndex (3, 6, 8), true, ((mkRat (288827) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 260, 16, 291, 266, 10, 304], ⟨areaIndex (0, 1, 9), true, ((mkRat (101993) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [301, 266, 271, 0, 11, 309, 38], ⟨areaIndex (0, 4, 8), true, ((mkRat (322063) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [289, 0, 314, 12, 10, 303, 100], ⟨areaIndex (0, 6, 7), true, ((mkRat (267601) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [258, 0, 260, 12, 10, 266, 100], ⟨areaIndex (0, 6, 8), true, ((mkRat (227437) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [271, 318, 11, 313, 319, 18, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (44113) 200000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 4 7), [309, 274, 19, 16, 306, 317, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (130317) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 289, 19, 10, 72, 310, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (356207) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 315, 301, 22, 72, 26, 42], ⟨areaIndex (0, 8, 9), true, ((mkRat (159647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [306, 36, 29], ⟨areaIndex (0, 1, 7), false, ((mkRat (11339) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [16, 307, 321], ⟨areaIndex (0, 1, 8), true, ((mkRat (499247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [288, 316, 320], ⟨areaIndex (0, 4, 7), true, ((mkRat (207573) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [310, 316, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (427943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [25, 36, 314], ⟨areaIndex (0, 4, 9), false, ((mkRat (7847) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [317, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (474827) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [324, 12, 308], ⟨areaIndex (1, 3, 9), true, ((mkRat (294211) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [21, 331, 311], ⟨areaIndex (1, 3, 7), true, ((mkRat (808447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [38, 331, 311], ⟨areaIndex (3, 7, 8), false, ((mkRat (175527) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [25, 313, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (38301) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [25, 26, 315], ⟨areaIndex (4, 7, 8), true, ((mkRat (299737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [275, 16, 321, 307, 329, 313, 26], ⟨areaIndex (4, 6, 9), true, ((mkRat (35111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [36, 288, 320, 316, 72, 19], ⟨areaIndex (3, 6, 7), true, ((mkRat (536617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 3, true⟩, [36, 25, 314, 329, 0, 37, 38], ⟨areaIndex (1, 3, 9), false, ((mkRat (63887) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [36, 25, 314, 329, 72, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (62609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [330, 337, 10, 316, 29, 47], ⟨areaIndex (1, 4, 6), false, ((mkRat (18667) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [330, 337, 10, 316, 11, 336, 315], ⟨areaIndex (6, 7, 8), true, ((mkRat (3447) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, true⟩, [38, 21, 311, 331, 29, 4, 328], ⟨areaIndex (0, 4, 8), true, ((mkRat (331101) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 4, true⟩, [38, 21, 311, 331, 309, 335], ⟨areaIndex (1, 4, 8), true, ((mkRat (81881) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, true⟩, [38, 21, 311, 331, 37, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (256417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [38, 21, 311, 331, 41, 42], ⟨areaIndex (4, 7, 8), false, ((mkRat (167211) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [292, 317, 16, 12, 0, 327], ⟨areaIndex (0, 1, 6), true, ((mkRat (90367) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [292, 317, 16, 12, 29, 4, 343], ⟨areaIndex (0, 4, 6), true, ((mkRat (2603) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 7, true⟩, [292, 317, 16, 12, 326, 72, 11], ⟨areaIndex (0, 6, 7), false, ((mkRat (317741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [292, 317, 16, 12, 309, 344], ⟨areaIndex (1, 4, 6), true, ((mkRat (17497) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [292, 317, 16, 12, 333, 311], ⟨areaIndex (1, 6, 7), true, ((mkRat (187187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 9, true⟩, [292, 317, 16, 12, 332, 322], ⟨areaIndex (1, 6, 9), true, ((mkRat (144349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, true⟩, [292, 317, 16, 12, 38, 334], ⟨areaIndex (3, 6, 7), false, ((mkRat (604337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 9, true⟩, [292, 317, 16, 12, 339, 22], ⟨areaIndex (3, 6, 9), false, ((mkRat (197143) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [292, 317, 16, 12, 335, 19, 336], ⟨areaIndex (4, 6, 7), true, ((mkRat (52029) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [292, 317, 16, 12, 18, 340, 315], ⟨areaIndex (6, 7, 9), true, ((mkRat (135963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 1, false⟩, [41, 25, 18, 313, 29, 326], ⟨areaIndex (0, 1, 9), false, ((mkRat (462101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [41, 25, 18, 313, 0, 4, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (70591) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [42, 336, 21, 345, 37, 38], ⟨areaIndex (1, 3, 8), false, ((mkRat (129409) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 4, true⟩, [353, 342, 21, 317, 4, 348, 328], ⟨areaIndex (0, 4, 8), true, ((mkRat (662781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 4, true⟩, [353, 342, 21, 317, 309, 350, 335], ⟨areaIndex (1, 4, 8), true, ((mkRat (164223) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 4, true⟩, [346, 315, 26, 25, 335, 361], ⟨areaIndex (1, 4, 9), true, ((mkRat (3957) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 4, 6, false⟩, [346, 315, 26, 25, 355, 323], ⟨areaIndex (4, 6, 9), true, ((mkRat (18823) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [351, 347, 320], ⟨areaIndex (0, 1, 7), true, ((mkRat (317761) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [16, 347, 321], ⟨areaIndex (0, 1, 8), true, ((mkRat (501171) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [338, 12, 351], ⟨areaIndex (1, 3, 7), true, ((mkRat (204201) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [359, 12, 16], ⟨areaIndex (3, 6, 8), false, ((mkRat (82909) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [324, 12, 352], ⟨areaIndex (1, 3, 9), true, ((mkRat (148389) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [25, 362, 18], ⟨areaIndex (1, 4, 7), true, ((mkRat (7677) 20000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [25, 363, 356], ⟨areaIndex (4, 6, 7), true, ((mkRat (417193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 320, 72, 348, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (418651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [12, 365, 16, 0, 359], ⟨areaIndex (0, 1, 6), true, ((mkRat (91163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [368, 16, 12, 322, 359], ⟨areaIndex (1, 6, 9), true, ((mkRat (146267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 9⟩), [370, 10, 348, 356, 349], ⟨areaIndex (4, 6, 9), true, ((mkRat (96697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [19, 18, 25, 366, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (315359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 7⟩), [375, 10, 358, 356, 354], ⟨areaIndex (0, 7, 9), true, ((mkRat (79451) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [12, 360, 16, 4, 367, 29, 359], ⟨areaIndex (0, 4, 6), true, ((mkRat (33829) 200000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [369, 10, 25, 372, 18, 377, 349], ⟨areaIndex (1, 4, 9), true, ((mkRat (215221) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 325, 16, 358, 331, 10, 357], ⟨areaIndex (3, 6, 8), true, ((mkRat (4717) 15625))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 8), [12, 325, 16, 358, 331, 10, 367], ⟨areaIndex (0, 1, 9), true, ((mkRat (8413) 20000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 6 9), [371, 322, 10, 331, 358, 16, 354], ⟨areaIndex (0, 1, 8), true, ((mkRat (256347) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [36, 339, 4, 18, 72, 378, 380], ⟨areaIndex (3, 4, 7), false, ((mkRat (156371) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 7 8), [364, 26, 11, 378, 381, 25, 330], ⟨areaIndex (1, 7, 8), true, ((mkRat (63121) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [36, 354, 4, 356, 19, 10, 72], ⟨areaIndex (4, 6, 9), false, ((mkRat (109347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [374, 377, 10], ⟨areaIndex (0, 4, 9), true, ((mkRat (455539) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [379, 12, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (30493) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [384, 341, 373], ⟨areaIndex (1, 4, 9), false, ((mkRat (259097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [36, 25, 376, 385, 4, 382], ⟨areaIndex (3, 4, 9), false, ((mkRat (20519) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 9, false⟩, [38, 21, 383, 386, 387, 388, 25], ⟨areaIndex (4, 8, 9), false, ((mkRat (90379) 1000000))⟩⟩]⟩, .interval 26 389⟩

def mmpm_node_rmmmmpppppEndInput : Box := [((mkRat (513653) 1000000), (mkRat (426483) 500000)), ((mkRat (210333) 500000), (mkRat (426483) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (999) 2500), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (336407) 500000), (mkRat (111953) 125000)), ((mkRat (133939) 250000), (mkRat (34343) 50000)), ((mkRat (109027) 250000), (mkRat (34343) 50000)), ((mkRat (137829) 200000), (mkRat (111953) 125000))]

def mmpm_node_rmmmmpppppEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))))

def mmpm_node_rmmmmpppppEndSignData1 : List SignStep := (mmpm_node_rmmmmpppppEnd.signs.drop 0).take 8
def mmpm_node_rmmmmpppppEndFacts1 : List SFact := mmpm_node_rmmmmpppppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppppEndFacts0
theorem mmpm_node_rmmmmpppppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts0 mmpm_node_rmmmmpppppEndSignData1 = some mmpm_node_rmmmmpppppEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmpppppEndSignData2 : List SignStep := (mmpm_node_rmmmmpppppEnd.signs.drop 8).take 8
def mmpm_node_rmmmmpppppEndFacts2 : List SFact := mmpm_node_rmmmmpppppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppppEndFacts1
theorem mmpm_node_rmmmmpppppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts1 mmpm_node_rmmmmpppppEndSignData2 = some mmpm_node_rmmmmpppppEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmpppppEndSignData3 : List SignStep := (mmpm_node_rmmmmpppppEnd.signs.drop 16).take 8
def mmpm_node_rmmmmpppppEndFacts3 : List SFact := mmpm_node_rmmmmpppppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppppEndFacts2
theorem mmpm_node_rmmmmpppppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts2 mmpm_node_rmmmmpppppEndSignData3 = some mmpm_node_rmmmmpppppEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmpppppEndSignData4 : List SignStep := (mmpm_node_rmmmmpppppEnd.signs.drop 24).take 4
def mmpm_node_rmmmmpppppEndFacts4 : List SFact := mmpm_node_rmmmmpppppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppppEndFacts3
theorem mmpm_node_rmmmmpppppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts3 mmpm_node_rmmmmpppppEndSignData4 = some mmpm_node_rmmmmpppppEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts0 mmpm_node_rmmmmpppppEnd.signs = some mmpm_node_rmmmmpppppEndFacts4 := by
  let chunks := mmpm_node_rmmmmpppppEndSignData1 ++ (mmpm_node_rmmmmpppppEndSignData2 ++ (mmpm_node_rmmmmpppppEndSignData3 ++ (mmpm_node_rmmmmpppppEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts0 steps = some mmpm_node_rmmmmpppppEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpppppEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmpppppEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmpppppEndSigns3_checked (mmpm_node_rmmmmpppppEndSigns4_checked))))

theorem mmpm_node_rmmmmpppppEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmpppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmpppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndSeeds2_checked :
    (listSlice mmpm_node_rmmmmpppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndSeeds3_checked :
    (listSlice mmpm_node_rmmmmpppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndSeeds4_checked :
    (listSlice mmpm_node_rmmmmpppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndSeeds5_checked :
    (listSlice mmpm_node_rmmmmpppppEnd.area.seeds (40,6)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndSeeds_checked : mmpm_node_rmmmmpppppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpppppEndSeeds0_checked, mmpm_node_rmmmmpppppEndSeeds1_checked, mmpm_node_rmmmmpppppEndSeeds2_checked, mmpm_node_rmmmmpppppEndSeeds3_checked, mmpm_node_rmmmmpppppEndSeeds4_checked, mmpm_node_rmmmmpppppEndSeeds5_checked]

def mmpm_node_rmmmmpppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (513653) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (114024288511) 250000000000))⟩,
    ⟨18, true, ((mkRat (172796464771) 500000000000))⟩,
    ⟨34, true, ((mkRat (237781129479) 250000000000))⟩,
    ⟨37, true, ((mkRat (66687) 100000))⟩,
    ⟨38, true, ((mkRat (21109577333) 62500000000))⟩,
    ⟨39, true, ((mkRat (13432384123) 25000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (13024109123) 25000000000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (47143004337) 250000000000))⟩,
    ⟨18, false, ((mkRat (47746051299) 62500000000))⟩,
    ⟨19, false, ((mkRat (14646705669) 25000000000))⟩,
    ⟨34, false, ((mkRat (247028332831) 250000000000))⟩,
    ⟨37, false, ((mkRat (112898822669) 125000000000))⟩,
    ⟨38, false, ((mkRat (153376445209) 250000000000))⟩,
    ⟨39, false, ((mkRat (106009611149) 125000000000))⟩,
    ⟨47, false, ((mkRat (112898822669) 125000000000))⟩,
    ⟨134, false, ((mkRat (287900563953) 500000000000))⟩,
    ⟨137, false, ((mkRat (445487) 500000))⟩,
    ⟨138, false, ((mkRat (66950081531) 125000000000))⟩,
    ⟨139, false, ((mkRat (32994655061) 50000000000))⟩,
    ⟨147, false, ((mkRat (44553911333) 100000000000))⟩,
    ⟨347, false, ((mkRat (198458667169) 250000000000))⟩,
    ⟨378, false, ((mkRat (72878554791) 250000000000))⟩,
    ⟨379, false, ((mkRat (62801638851) 125000000000))⟩,
    ⟨478, false, ((mkRat (51703666707) 125000000000))⟩,
    ⟨368, false, ((mkRat (349601) 1000000))⟩,
    ⟨149, false, ((mkRat (12977) 50000))⟩,
    ⟨16, true, ((mkRat (37299) 250000))⟩,
    ⟨348, true, ((mkRat (72839) 500000))⟩,
    ⟨134, true, ((mkRat (365267) 1000000))⟩,
    ⟨148, true, ((mkRat (23707) 125000))⟩,
    ⟨149, true, ((mkRat (26343) 250000))⟩,
    ⟨349, true, ((mkRat (23599) 125000))⟩,
    ⟨178, true, ((mkRat (84809) 500000))⟩,
    ⟨79, true, ((mkRat (120033) 500000))⟩,
    ⟨379, true, ((mkRat (11589) 40000))⟩,
    ⟨789, true, ((mkRat (46821) 500000))⟩,
    ⟨46, true, ((mkRat (66261) 500000))⟩,
    ⟨89, true, ((mkRat (50719) 250000))⟩,
    ⟨368, true, ((mkRat (80891) 500000))⟩,
    ⟨67, true, ((mkRat (204029) 1000000))⟩,
    ⟨68, true, ((mkRat (140301) 1000000))⟩,
    ⟨167, true, ((mkRat (137803) 1000000))⟩,
    ⟨369, true, ((mkRat (119031) 500000))⟩,
    ⟨178, true, ((mkRat (47041) 250000))⟩,
    ⟨79, true, ((mkRat (17711) 62500))⟩,
    ⟨89, true, ((mkRat (2173) 8000))⟩,
    ⟨13, false, ((mkRat (811419) 1000000))⟩,
    ⟨17, false, ((mkRat (812763) 1000000))⟩,
    ⟨18, true, ((mkRat (382497) 1000000))⟩,
    ⟨47, true, ((mkRat (741933) 1000000))⟩,
    ⟨37, true, ((mkRat (741933) 1000000))⟩,
    ⟨49, true, ((mkRat (159261) 500000))⟩,
    ⟨49, false, ((mkRat (105363) 200000))⟩,
    ⟨138, true, ((mkRat (173891) 500000))⟩,
    ⟨147, true, ((mkRat (72843) 250000))⟩,
    ⟨478, true, ((mkRat (139821) 500000))⟩,
    ⟨469, true, ((mkRat (61363) 500000))⟩,
    ⟨679, true, ((mkRat (116301) 1000000))⟩,
    ⟨368, true, ((mkRat (34459) 200000))⟩,
    ⟨148, true, ((mkRat (195217) 1000000))⟩,
    ⟨689, true, ((mkRat (2333) 20000))⟩,
    ⟨149, true, ((mkRat (28083) 250000))⟩,
    ⟨379, true, ((mkRat (147069) 500000))⟩,
    ⟨789, true, ((mkRat (97313) 1000000))⟩,
    ⟨367, true, ((mkRat (117261) 250000))⟩,
    ⟨678, true, ((mkRat (127033) 1000000))⟩,
    ⟨36, true, ((mkRat (6957) 20000))⟩,
    ⟨18, false, ((mkRat (727643) 1000000))⟩,
    ⟨16, true, ((mkRat (38901) 250000))⟩,
    ⟨67, false, ((mkRat (385537) 1000000))⟩,
    ⟨146, true, ((mkRat (2433) 25000))⟩,
    ⟨167, true, ((mkRat (19147) 125000))⟩,
    ⟨367, false, ((mkRat (31609) 50000))⟩,
    ⟨467, true, ((mkRat (355363) 1000000))⟩,
    ⟨679, true, ((mkRat (128673) 1000000))⟩,
    ⟨19, false, ((mkRat (25641) 50000))⟩,
    ⟨39, true, ((mkRat (165631) 250000))⟩,
    ⟨49, false, ((mkRat (253361) 500000))⟩,
    ⟨139, false, ((mkRat (79901) 125000))⟩,
    ⟨789, true, ((mkRat (97647) 1000000))⟩,
    ⟨68, true, ((mkRat (163083) 1000000))⟩,
    ⟨348, true, ((mkRat (16341) 100000))⟩,
    ⟨169, true, ((mkRat (107549) 1000000))⟩,
    ⟨349, true, ((mkRat (192779) 1000000))⟩,
    ⟨379, false, ((mkRat (502409) 1000000))⟩,
    ⟨48, true, ((mkRat (33477) 62500))⟩,
    ⟨17, true, ((mkRat (512809) 1000000))⟩,
    ⟨18, true, ((mkRat (411687) 1000000))⟩,
    ⟨19, true, ((mkRat (356153) 1000000))⟩,
    ⟨137, true, ((mkRat (35761) 50000))⟩,
    ⟨138, true, ((mkRat (71659) 200000))⟩,
    ⟨147, true, ((mkRat (74583) 250000))⟩,
    ⟨478, true, ((mkRat (283647) 1000000))⟩,
    ⟨16, true, ((mkRat (160673) 1000000))⟩,
    ⟨38, true, ((mkRat (14079) 40000))⟩,
    ⟨348, true, ((mkRat (46077) 250000))⟩,
    ⟨134, true, ((mkRat (617) 1600))⟩,
    ⟨469, true, ((mkRat (2599) 20000))⟩,
    ⟨167, true, ((mkRat (79283) 500000))⟩,
    ⟨379, true, ((mkRat (147077) 500000))⟩,
    ⟨789, true, ((mkRat (5093) 50000))⟩,
    ⟨46, true, ((mkRat (135069) 1000000))⟩,
    ⟨149, true, ((mkRat (143303) 1000000))⟩,
    ⟨368, true, ((mkRat (14649) 62500))⟩,
    ⟨67, true, ((mkRat (124343) 500000))⟩,
    ⟨68, true, ((mkRat (37077) 200000))⟩,
    ⟨189, true, ((mkRat (90879) 500000))⟩,
    ⟨178, true, ((mkRat (7839) 40000))⟩,
    ⟨468, true, ((mkRat (102951) 500000))⟩,
    ⟨369, true, ((mkRat (31371) 100000))⟩,
    ⟨79, true, ((mkRat (71023) 250000))⟩,
    ⟨89, true, ((mkRat (295881) 1000000))⟩,
    ⟨13, false, ((mkRat (791061) 1000000))⟩,
    ⟨17, false, ((mkRat (793431) 1000000))⟩,
    ⟨18, true, ((mkRat (219529) 500000))⟩,
    ⟨49, true, ((mkRat (358019) 1000000))⟩,
    ⟨137, true, ((mkRat (72061) 100000))⟩,
    ⟨138, true, ((mkRat (13137) 31250))⟩,
    ⟨139, true, ((mkRat (514259) 1000000))⟩,
    ⟨147, true, ((mkRat (329303) 1000000))⟩,
    ⟨378, false, ((mkRat (270763) 1000000))⟩,
    ⟨478, true, ((mkRat (14393) 50000))⟩,
    ⟨469, true, ((mkRat (139687) 1000000))⟩,
    ⟨689, true, ((mkRat (129627) 1000000))⟩,
    ⟨379, true, ((mkRat (9209) 31250))⟩,
    ⟨367, true, ((mkRat (98253) 200000))⟩,
    ⟨678, true, ((mkRat (32781) 250000))⟩,
    ⟨18, false, ((mkRat (177523) 250000))⟩,
    ⟨38, true, ((mkRat (403677) 1000000))⟩,
    ⟨478, false, ((mkRat (382929) 1000000))⟩,
    ⟨16, true, ((mkRat (6617) 40000))⟩,
    ⟨67, false, ((mkRat (372919) 1000000))⟩,
    ⟨167, true, ((mkRat (9947) 62500))⟩,
    ⟨169, true, ((mkRat (60427) 500000))⟩,
    ⟨367, false, ((mkRat (628577) 1000000))⟩,
    ⟨369, false, ((mkRat (10027) 25000))⟩,
    ⟨467, true, ((mkRat (94129) 250000))⟩,
    ⟨679, true, ((mkRat (64779) 500000))⟩,
    ⟨19, false, ((mkRat (250779) 500000))⟩,
    ⟨39, true, ((mkRat (84799) 125000))⟩,
    ⟨138, false, ((mkRat (265483) 500000))⟩,
    ⟨189, true, ((mkRat (184997) 1000000))⟩,
    ⟨378, false, ((mkRat (263069) 1000000))⟩,
    ⟨48, true, ((mkRat (137333) 250000))⟩,
    ⟨349, true, ((mkRat (21331) 100000))⟩,
    ⟨379, false, ((mkRat (59017) 125000))⟩,
    ⟨469, true, ((mkRat (17681) 125000))⟩,
    ⟨17, true, ((mkRat (573263) 1000000))⟩,
    ⟨18, true, ((mkRat (44381) 100000))⟩,
    ⟨19, true, ((mkRat (379279) 1000000))⟩,
    ⟨47, true, ((mkRat (760271) 1000000))⟩,
    ⟨137, true, ((mkRat (743417) 1000000))⟩,
    ⟨368, false, ((mkRat (172483) 500000))⟩,
    ⟨139, true, ((mkRat (131891) 250000))⟩,
    ⟨16, true, ((mkRat (167701) 1000000))⟩,
    ⟨169, true, ((mkRat (62403) 500000))⟩,
    ⟨348, true, ((mkRat (205833) 1000000))⟩,
    ⟨134, true, ((mkRat (418239) 1000000))⟩,
    ⟨167, true, ((mkRat (16779) 100000))⟩,
    ⟨178, true, ((mkRat (43323) 200000))⟩,
    ⟨367, true, ((mkRat (500379) 1000000))⟩,
    ⟨379, true, ((mkRat (7501) 25000))⟩,
    ⟨79, true, ((mkRat (288707) 1000000))⟩,
    ⟨789, true, ((mkRat (10729) 100000))⟩,
    ⟨46, true, ((mkRat (70147) 500000))⟩,
    ⟨149, true, ((mkRat (158931) 1000000))⟩,
    ⟨368, true, ((mkRat (1293) 5000))⟩,
    ⟨48, true, ((mkRat (142081) 250000))⟩,
    ⟨67, true, ((mkRat (63569) 250000))⟩,
    ⟨68, true, ((mkRat (26047) 125000))⟩,
    ⟨189, true, ((mkRat (39153) 200000))⟩,
    ⟨468, true, ((mkRat (22957) 100000))⟩,
    ⟨369, true, ((mkRat (324087) 1000000))⟩,
    ⟨89, true, ((mkRat (60907) 200000))⟩,
    ⟨13, false, ((mkRat (758447) 1000000))⟩,
    ⟨17, false, ((mkRat (38123) 50000))⟩,
    ⟨18, true, ((mkRat (469077) 1000000))⟩,
    ⟨47, true, ((mkRat (385543) 500000))⟩,
    ⟨48, true, ((mkRat (1807) 3125))⟩,
    ⟨49, true, ((mkRat (187371) 500000))⟩,
    ⟨137, true, ((mkRat (761169) 1000000))⟩,
    ⟨138, true, ((mkRat (2223) 5000))⟩,
    ⟨139, true, ((mkRat (541893) 1000000))⟩,
    ⟨378, false, ((mkRat (229759) 1000000))⟩,
    ⟨147, true, ((mkRat (344931) 1000000))⟩,
    ⟨478, true, ((mkRat (29329) 100000))⟩,
    ⟨469, true, ((mkRat (74623) 500000))⟩,
    ⟨36, false, ((mkRat (112601) 200000))⟩,
    ⟨367, true, ((mkRat (252337) 500000))⟩,
    ⟨678, true, ((mkRat (33429) 250000))⟩,
    ⟨18, false, ((mkRat (681899) 1000000))⟩,
    ⟨148, true, ((mkRat (54761) 200000))⟩,
    ⟨478, false, ((mkRat (361353) 1000000))⟩,
    ⟨16, true, ((mkRat (172127) 1000000))⟩,
    ⟨46, true, ((mkRat (145357) 1000000))⟩,
    ⟨67, false, ((mkRat (174563) 500000))⟩,
    ⟨146, true, ((mkRat (121213) 1000000))⟩,
    ⟨167, true, ((mkRat (171261) 1000000))⟩,
    ⟨169, true, ((mkRat (64601) 500000))⟩,
    ⟨367, false, ((mkRat (123821) 200000))⟩,
    ⟨369, false, ((mkRat (199501) 500000))⟩,
    ⟨467, true, ((mkRat (194313) 500000))⟩,
    ⟨679, true, ((mkRat (65883) 500000))⟩,
    ⟨19, false, ((mkRat (483517) 1000000))⟩,
    ⟨39, true, ((mkRat (429) 625))⟩,
    ⟨689, true, ((mkRat (136031) 1000000))⟩,
    ⟨138, false, ((mkRat (65609) 125000))⟩,
    ⟨148, true, ((mkRat (69703) 250000))⟩,
    ⟨48, true, ((mkRat (36487) 62500))⟩,
    ⟨149, true, ((mkRat (16053) 100000))⟩,
    ⟨469, true, ((mkRat (79551) 500000))⟩,
    ⟨17, true, ((mkRat (18677) 31250))⟩,
    ⟨18, true, ((mkRat (473503) 1000000))⟩,
    ⟨19, true, ((mkRat (394329) 1000000))⟩,
    ⟨16, false, ((mkRat (52263) 200000))⟩,
    ⟨47, true, ((mkRat (788259) 1000000))⟩,
    ⟨137, true, ((mkRat (153787) 200000))⟩,
    ⟨368, false, ((mkRat (42359) 125000))⟩,
    ⟨139, true, ((mkRat (546289) 1000000))⟩,
    ⟨147, true, ((mkRat (34653) 100000))⟩,
    ⟨16, true, ((mkRat (17491) 100000))⟩,
    ⟨169, true, ((mkRat (131481) 1000000))⟩,
    ⟨134, true, ((mkRat (21819) 50000))⟩,
    ⟨178, true, ((mkRat (114879) 500000))⟩,
    ⟨379, true, ((mkRat (305367) 1000000))⟩,
    ⟨79, true, ((mkRat (297851) 1000000))⟩,
    ⟨789, true, ((mkRat (110557) 1000000))⟩,
    ⟨46, true, ((mkRat (75109) 500000))⟩,
    ⟨149, true, ((mkRat (35783) 200000))⟩,
    ⟨368, true, ((mkRat (276111) 1000000))⟩,
    ⟨48, true, ((mkRat (607977) 1000000))⟩,
    ⟨67, true, ((mkRat (261093) 1000000))⟩,
    ⟨68, true, ((mkRat (3411) 15625))⟩,
    ⟨139, true, ((mkRat (8561) 15625))⟩,
    ⟨189, true, ((mkRat (104537) 500000))⟩,
    ⟨468, true, ((mkRat (245319) 1000000))⟩,
    ⟨689, true, ((mkRat (142923) 1000000))⟩,
    ⟨369, true, ((mkRat (170457) 500000))⟩,
    ⟨89, true, ((mkRat (311729) 1000000))⟩,
    ⟨13, false, ((mkRat (18283) 25000))⟩,
    ⟨17, false, ((mkRat (745233) 1000000))⟩,
    ⟨18, true, ((mkRat (243107) 500000))⟩,
    ⟨47, true, ((mkRat (799937) 1000000))⟩,
    ⟨49, true, ((mkRat (5029) 12500))⟩,
    ⟨138, true, ((mkRat (462111) 1000000))⟩,
    ⟨139, true, ((mkRat (113079) 200000))⟩,
    ⟨137, true, ((mkRat (784869) 1000000))⟩,
    ⟨378, false, ((mkRat (39821) 200000))⟩,
    ⟨147, true, ((mkRat (72983) 200000))⟩,
    ⟨478, true, ((mkRat (296557) 1000000))⟩,
    ⟨469, true, ((mkRat (162691) 1000000))⟩,
    ⟨367, true, ((mkRat (25993) 50000))⟩,
    ⟨678, true, ((mkRat (33891) 250000))⟩,
    ⟨18, false, ((mkRat (331929) 500000))⟩,
    ⟨48, true, ((mkRat (618023) 1000000))⟩,
    ⟨148, true, ((mkRat (75449) 250000))⟩,
    ⟨348, true, ((mkRat (9251) 40000))⟩,
    ⟨478, false, ((mkRat (345751) 1000000))⟩,
    ⟨16, true, ((mkRat (88581) 500000))⟩,
    ⟨46, true, ((mkRat (156283) 1000000))⟩,
    ⟨67, false, ((mkRat (66641) 200000))⟩,
    ⟨146, true, ((mkRat (65397) 500000))⟩,
    ⟨167, true, ((mkRat (179777) 1000000))⟩,
    ⟨169, true, ((mkRat (5489) 40000))⟩,
    ⟨367, false, ((mkRat (610517) 1000000))⟩,
    ⟨369, false, ((mkRat (396213) 1000000))⟩,
    ⟨467, true, ((mkRat (201469) 500000))⟩,
    ⟨679, true, ((mkRat (133739) 1000000))⟩,
    ⟨19, false, ((mkRat (236741) 500000))⟩,
    ⟨39, true, ((mkRat (696639) 1000000))⟩,
    ⟨138, false, ((mkRat (104241) 200000))⟩,
    ⟨48, true, ((mkRat (623873) 1000000))⟩,
    ⟨148, true, ((mkRat (304531) 1000000))⟩,
    ⟨79, false, ((mkRat (49037) 125000))⟩,
    ⟨149, true, ((mkRat (180067) 1000000))⟩,
    ⟨469, true, ((mkRat (174367) 1000000))⟩,
    ⟨17, true, ((mkRat (38627) 62500))⟩,
    ⟨18, true, ((mkRat (244233) 500000))⟩,
    ⟨19, true, ((mkRat (407387) 1000000))⟩,
    ⟨47, true, ((mkRat (410157) 500000))⟩,
    ⟨49, true, ((mkRat (8473) 20000))⟩,
    ⟨137, true, ((mkRat (792637) 1000000))⟩,
    ⟨368, false, ((mkRat (67041) 200000))⟩,
    ⟨139, true, ((mkRat (571139) 1000000))⟩,
    ⟨147, true, ((mkRat (366067) 1000000))⟩,
    ⟨16, true, ((mkRat (17881) 100000))⟩,
    ⟨169, true, ((mkRat (27843) 200000))⟩,
    ⟨134, true, ((mkRat (228477) 500000))⟩,
    ⟨469, true, ((mkRat (17519) 100000))⟩,
    ⟨178, true, ((mkRat (12031) 50000))⟩,
    ⟨379, true, ((mkRat (155157) 500000))⟩,
    ⟨149, true, ((mkRat (19701) 100000))⟩,
    ⟨79, true, ((mkRat (307983) 1000000))⟩,
    ⟨789, true, ((mkRat (113737) 1000000))⟩,
    ⟨46, true, ((mkRat (159753) 1000000))⟩,
    ⟨368, true, ((mkRat (288827) 1000000))⟩,
    ⟨19, true, ((mkRat (101993) 250000))⟩,
    ⟨48, true, ((mkRat (322063) 500000))⟩,
    ⟨67, true, ((mkRat (267601) 1000000))⟩,
    ⟨68, true, ((mkRat (227437) 1000000))⟩,
    ⟨189, true, ((mkRat (44113) 200000))⟩,
    ⟨468, true, ((mkRat (130317) 500000))⟩,
    ⟨369, true, ((mkRat (356207) 1000000))⟩,
    ⟨89, true, ((mkRat (159647) 500000))⟩,
    ⟨17, false, ((mkRat (11339) 15625))⟩,
    ⟨18, true, ((mkRat (499247) 1000000))⟩,
    ⟨47, true, ((mkRat (207573) 250000))⟩,
    ⟨49, true, ((mkRat (427943) 1000000))⟩,
    ⟨49, false, ((mkRat (7847) 15625))⟩,
    ⟨138, true, ((mkRat (474827) 1000000))⟩,
    ⟨139, true, ((mkRat (294211) 500000))⟩,
    ⟨137, true, ((mkRat (808447) 1000000))⟩,
    ⟨378, false, ((mkRat (175527) 1000000))⟩,
    ⟨147, true, ((mkRat (38301) 100000))⟩,
    ⟨478, true, ((mkRat (299737) 1000000))⟩,
    ⟨469, true, ((mkRat (35111) 200000))⟩,
    ⟨367, true, ((mkRat (536617) 1000000))⟩,
    ⟨139, false, ((mkRat (63887) 100000))⟩,
    ⟨379, true, ((mkRat (62609) 200000))⟩,
    ⟨146, false, ((mkRat (18667) 100000))⟩,
    ⟨678, true, ((mkRat (3447) 25000))⟩,
    ⟨48, true, ((mkRat (331101) 500000))⟩,
    ⟨148, true, ((mkRat (81881) 250000))⟩,
    ⟨348, true, ((mkRat (256417) 1000000))⟩,
    ⟨478, false, ((mkRat (167211) 500000))⟩,
    ⟨16, true, ((mkRat (90367) 500000))⟩,
    ⟨46, true, ((mkRat (2603) 15625))⟩,
    ⟨67, false, ((mkRat (317741) 1000000))⟩,
    ⟨146, true, ((mkRat (17497) 125000))⟩,
    ⟨167, true, ((mkRat (187187) 1000000))⟩,
    ⟨169, true, ((mkRat (144349) 1000000))⟩,
    ⟨367, false, ((mkRat (604337) 1000000))⟩,
    ⟨369, false, ((mkRat (197143) 500000))⟩,
    ⟨467, true, ((mkRat (52029) 125000))⟩,
    ⟨679, true, ((mkRat (135963) 1000000))⟩,
    ⟨19, false, ((mkRat (462101) 1000000))⟩,
    ⟨39, true, ((mkRat (70591) 100000))⟩,
    ⟨138, false, ((mkRat (129409) 250000))⟩,
    ⟨48, true, ((mkRat (662781) 1000000))⟩,
    ⟨148, true, ((mkRat (164223) 500000))⟩,
    ⟨149, true, ((mkRat (3957) 20000))⟩,
    ⟨469, true, ((mkRat (18823) 100000))⟩,
    ⟨17, true, ((mkRat (317761) 500000))⟩,
    ⟨18, true, ((mkRat (501171) 1000000))⟩,
    ⟨137, true, ((mkRat (204201) 250000))⟩,
    ⟨368, false, ((mkRat (82909) 250000))⟩,
    ⟨139, true, ((mkRat (148389) 250000))⟩,
    ⟨147, true, ((mkRat (7677) 20000))⟩,
    ⟨467, true, ((mkRat (417193) 1000000))⟩,
    ⟨36, true, ((mkRat (418651) 1000000))⟩,
    ⟨16, true, ((mkRat (91163) 500000))⟩,
    ⟨169, true, ((mkRat (146267) 1000000))⟩,
    ⟨469, true, ((mkRat (96697) 500000))⟩,
    ⟨379, true, ((mkRat (315359) 1000000))⟩,
    ⟨79, true, ((mkRat (79451) 250000))⟩,
    ⟨46, true, ((mkRat (33829) 200000))⟩,
    ⟨149, true, ((mkRat (215221) 1000000))⟩,
    ⟨368, true, ((mkRat (4717) 15625))⟩,
    ⟨19, true, ((mkRat (8413) 20000))⟩,
    ⟨18, true, ((mkRat (256347) 500000))⟩,
    ⟨347, false, ((mkRat (156371) 200000))⟩,
    ⟨178, true, ((mkRat (63121) 250000))⟩,
    ⟨469, false, ((mkRat (109347) 500000))⟩,
    ⟨49, true, ((mkRat (455539) 1000000))⟩,
    ⟨138, true, ((mkRat (30493) 62500))⟩,
    ⟨149, false, ((mkRat (259097) 1000000))⟩,
    ⟨349, false, ((mkRat (20519) 62500))⟩,
    ⟨489, false, ((mkRat (90379) 1000000))⟩]
theorem mmpm_node_rmmmmpppppEndRecords_eq : mmpm_node_rmmmmpppppEndRecords = mmpm_node_rmmmmpppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpppppEndArea0_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea1_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea2_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea3_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea4_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea5_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea6_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea7_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea8_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea9_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea10_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea11_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea12_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea13_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea14_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea15_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea16_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea17_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea18_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea19_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea20_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea21_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea22_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea23_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea24_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea25_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea26_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea27_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea28_checked :
    mmpm_node_rmmmmpppppEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 mmpm_node_rmmmmpppppEndRecords (336,8) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppppEndArea_checked :
    mmpm_node_rmmmmpppppEnd.area.check .mmpm mmpm_node_rmmmmpppppEndInput mmpm_node_rmmmmpppppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 8)] mmpm_node_rmmmmpppppEndRecords_eq (by decide +kernel) mmpm_node_rmmmmpppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpppppEndArea0_checked, mmpm_node_rmmmmpppppEndArea1_checked, mmpm_node_rmmmmpppppEndArea2_checked, mmpm_node_rmmmmpppppEndArea3_checked, mmpm_node_rmmmmpppppEndArea4_checked, mmpm_node_rmmmmpppppEndArea5_checked, mmpm_node_rmmmmpppppEndArea6_checked, mmpm_node_rmmmmpppppEndArea7_checked, mmpm_node_rmmmmpppppEndArea8_checked, mmpm_node_rmmmmpppppEndArea9_checked, mmpm_node_rmmmmpppppEndArea10_checked, mmpm_node_rmmmmpppppEndArea11_checked, mmpm_node_rmmmmpppppEndArea12_checked, mmpm_node_rmmmmpppppEndArea13_checked, mmpm_node_rmmmmpppppEndArea14_checked, mmpm_node_rmmmmpppppEndArea15_checked, mmpm_node_rmmmmpppppEndArea16_checked, mmpm_node_rmmmmpppppEndArea17_checked, mmpm_node_rmmmmpppppEndArea18_checked, mmpm_node_rmmmmpppppEndArea19_checked, mmpm_node_rmmmmpppppEndArea20_checked, mmpm_node_rmmmmpppppEndArea21_checked, mmpm_node_rmmmmpppppEndArea22_checked, mmpm_node_rmmmmpppppEndArea23_checked, mmpm_node_rmmmmpppppEndArea24_checked, mmpm_node_rmmmmpppppEndArea25_checked, mmpm_node_rmmmmpppppEndArea26_checked, mmpm_node_rmmmmpppppEndArea27_checked, mmpm_node_rmmmmpppppEndArea28_checked]

theorem mmpm_node_rmmmmpppppEnd_checked : mmpm_node_rmmmmpppppEnd.check .mmpm mmpm_node_rmmmmpppppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmpppppEndSigns_checked mmpm_node_rmmmmpppppEndArea_checked
  rw [← mmpm_node_rmmmmpppppEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmppppp : Branch :=
  .area mmpm_node_rmmmmpppppEnd

theorem mmpm_node_rmmmmppppp_checked : mmpm_node_rmmmmppppp.check .mmpm [((mkRat (513653) 1000000), (mkRat (426483) 500000)), ((mkRat (210333) 500000), (mkRat (426483) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (999) 2500), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (336407) 500000), (mkRat (111953) 125000)), ((mkRat (133939) 250000), (mkRat (34343) 50000)), ((mkRat (109027) 250000), (mkRat (34343) 50000)), ((mkRat (137829) 200000), (mkRat (111953) 125000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  change mmpm_node_rmmmmpppppEnd.check .mmpm mmpm_node_rmmmmpppppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmmmpppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
