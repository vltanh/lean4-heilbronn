module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpppmmmmmm in the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (29382051789) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-369484951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-82799610537) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-58834144827) 250000000000)),
    .box (0, 4, 8) false ((mkRat (-123466264893) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-14523400391) 50000000000)),
    .box (1, 2, 8) true ((mkRat (-79846553263) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-14220717183) 125000000000)),
    .box (1, 3, 8) true ((mkRat (-4780693489) 40000000000)),
    .box (1, 3, 9) true ((mkRat (1958311521) 50000000000)),
    .box (1, 6, 7) true ((mkRat (-20330465907) 100000000000)),
    .box (1, 6, 8) true ((mkRat (8430118433) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-928524821) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-8792001763) 50000000000)),
    .box (2, 4, 9) false ((mkRat (2269569817) 50000000000)),
    .box (2, 7, 9) true ((mkRat (-2544124359) 100000000000)),
    .box (2, 8, 9) true ((mkRat (2705107491) 62500000000)),
    .box (3, 6, 8) false ((mkRat (326035583) 6250000000)),
    .box (4, 6, 8) true ((mkRat (37654511893) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (17348458203) 250000000000)),
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (261602895969) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (639777) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (111050572329) 500000000000))),
    (.floor (0, 1, 7) false, ((mkRat (562800950691) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (73109237121) 250000000000))),
    (.floor (0, 2, 4) true, ((mkRat (408897) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (204803155611) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197804272609) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (35059753111) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (167492097259) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (158300016797) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (525620520161) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (24214646889) 50000000000)))], #[⟨.relation (.plucker ⟨1, 3, 7, 8, 9⟩), [14, 20, 16, 19, 38], ⟨areaIndex (1, 7, 9), true, ((mkRat (115589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [23, 2, 17, 7, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 43, 14, 28, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (155467) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [44, 12, 25, 4, 18, 9, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (5821) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [15, 12, 20, 9, 46, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (113741) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 24, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (15337) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [45, 25, 28, 44, 20, 23, 41], ⟨areaIndex (1, 7, 9), true, ((mkRat (90001) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [44, 28, 23, 20, 17, 47, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (50857) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [49, 5, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (282719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 5, 48], ⟨areaIndex (0, 1, 8), true, ((mkRat (269403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 7, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (369241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [23, 7, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 7, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (5333) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [47, 46, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (176133) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 47, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (61691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 13, 8, 3, 55, 18, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (473) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [31, 20, 48, 5, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (8878) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [31, 20, 48, 5, 1, 38], ⟨areaIndex (1, 3, 9), false, ((mkRat (185071) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [37, 27, 45, 56, 29, 30], ⟨areaIndex (0, 1, 8), false, ((mkRat (819209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [42, 28, 47, 27, 33, 34], ⟨areaIndex (0, 3, 8), false, ((mkRat (692089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 47, 27, 37, 60], ⟨areaIndex (1, 3, 8), false, ((mkRat (124103) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 47, 27, 14, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (41959) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (85317) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [65, 12, 25, 51, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (9379) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [56, 12, 20, 54, 66, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (125623) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [52, 25, 20, 7, 48, 65, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (313121) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 57, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (156789) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [64, 25, 28, 65, 20, 23, 41], ⟨areaIndex (1, 7, 9), true, ((mkRat (91339) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 28, 25, 11, 55, 27, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (11471) 62500))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [65, 28, 23, 20, 17, 67, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (2581) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [70, 68, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (588799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 68, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (56291) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [67, 66, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (368687) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [40, 27, 71], ⟨areaIndex (3, 4, 8), false, ((mkRat (524791) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 67, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (321863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [61, 20, 69, 68, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (564307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [61, 20, 69, 68, 1, 63], ⟨areaIndex (1, 3, 9), false, ((mkRat (358681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 67, 27, 37, 79], ⟨areaIndex (1, 3, 8), false, ((mkRat (309157) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 67, 27, 14, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (3367) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 78], ⟨areaIndex (1, 3, 4), true, ((mkRat (171809) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [82, 12, 25, 73, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (15257) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [75, 12, 20, 54, 83, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (31887) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [74, 25, 20, 7, 69, 82, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (319351) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 77, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (31669) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [81, 25, 28, 82, 20, 23, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (91633) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [82, 28, 23, 20, 17, 84, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (103563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [87, 85, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (595617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 85, 86], ⟨areaIndex (0, 1, 8), true, ((mkRat (71337) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [84, 83, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (186559) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 84, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (324111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [61, 20, 86, 85, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (28127) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [61, 20, 86, 85, 1, 80], ⟨areaIndex (1, 3, 9), false, ((mkRat (355977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 84, 27, 37, 94], ⟨areaIndex (1, 3, 8), false, ((mkRat (123559) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 84, 27, 14, 87], ⟨areaIndex (1, 7, 8), true, ((mkRat (168463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 93], ⟨areaIndex (1, 3, 4), true, ((mkRat (43087) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [97, 12, 25, 89, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (76661) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [91, 12, 20, 54, 98, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (5123) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [90, 25, 20, 7, 86, 97, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (160701) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 92, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (79303) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [96, 25, 28, 97, 20, 23, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (91691) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [97, 28, 23, 20, 17, 99, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (51837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [102, 100, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (74723) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 100, 101], ⟨areaIndex (0, 1, 8), true, ((mkRat (35813) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [99, 98, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (374397) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 99, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (324749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [61, 20, 101, 100, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (140561) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [61, 20, 101, 100, 1, 95], ⟨areaIndex (1, 3, 9), false, ((mkRat (17771) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 99, 27, 37, 109], ⟨areaIndex (1, 3, 8), false, ((mkRat (77211) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 99, 27, 14, 102], ⟨areaIndex (1, 7, 8), true, ((mkRat (33697) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 108], ⟨areaIndex (1, 3, 4), true, ((mkRat (172439) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [112, 12, 25, 104, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (9597) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [106, 12, 20, 54, 113, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (32057) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [105, 25, 20, 7, 101, 112, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (12877) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 107, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (3967) 25000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [111, 25, 28, 112, 20, 23, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (91701) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [112, 28, 23, 20, 17, 114, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (1037) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [117, 115, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (598327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 115, 116], ⟨areaIndex (0, 1, 8), true, ((mkRat (114721) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [114, 113, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (18739) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 114, 118], ⟨areaIndex (3, 4, 8), true, ((mkRat (5077) 15625))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 114, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (78557) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [61, 20, 116, 115, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (7027) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [61, 20, 116, 115, 1, 110], ⟨areaIndex (1, 3, 9), false, ((mkRat (35529) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [62, 26, 10, 8, 12, 123, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (122727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [110, 114, 20, 113, 17, 23, 71], ⟨areaIndex (4, 7, 9), true, ((mkRat (205993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 114, 27, 37, 125], ⟨areaIndex (1, 3, 8), false, ((mkRat (617663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 114, 27, 14, 117], ⟨areaIndex (1, 7, 8), true, ((mkRat (168489) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [127, 58, 126], ⟨areaIndex (4, 6, 7), true, ((mkRat (44697) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 124], ⟨areaIndex (1, 3, 4), true, ((mkRat (34493) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [131, 12, 25, 119, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (15361) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [121, 12, 20, 54, 132, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (128273) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [120, 25, 20, 7, 116, 131, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (322063) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 122, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (158701) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [129, 25, 28, 131, 20, 23, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (183407) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [131, 28, 23, 20, 17, 133, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (103707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [136, 134, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (59847) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 134, 135], ⟨areaIndex (0, 1, 8), true, ((mkRat (143441) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [133, 132, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (374883) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 133, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (16249) 50000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 133, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (314273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [61, 20, 135, 134, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (70267) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [61, 20, 135, 134, 1, 128], ⟨areaIndex (1, 3, 9), false, ((mkRat (355257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [62, 26, 10, 8, 12, 142, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (122733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [128, 133, 20, 132, 17, 23, 71], ⟨areaIndex (4, 7, 9), true, ((mkRat (103003) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [39, 130, 22, 21, 0, 2, 138], ⟨areaIndex (0, 1, 6), true, ((mkRat (229221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 133, 27, 37, 144], ⟨areaIndex (1, 3, 8), false, ((mkRat (617657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [42, 28, 133, 27, 14, 136], ⟨areaIndex (1, 7, 8), true, ((mkRat (16849) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [146, 58, 145], ⟨areaIndex (4, 6, 7), true, ((mkRat (446989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 143], ⟨areaIndex (1, 3, 4), true, ((mkRat (21559) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [21, 53, 150, 6, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (55983) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [151, 12, 25, 138, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (76813) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [140, 12, 20, 54, 153, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (25657) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [139, 25, 20, 7, 135, 151, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (3221) 10000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 141, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (158707) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [149, 25, 28, 151, 20, 23, 76], ⟨areaIndex (1, 7, 9), true, ((mkRat (183409) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [151, 28, 23, 20, 17, 154, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (103709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [157, 155, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (598509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 155, 156], ⟨areaIndex (0, 1, 8), true, ((mkRat (573807) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [154, 153, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (374911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 154, 158], ⟨areaIndex (3, 4, 8), true, ((mkRat (162497) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 154, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (62857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 13, 8, 147, 7, 151], ⟨areaIndex (3, 4, 6), true, ((mkRat (28523) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [61, 20, 156, 155, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (562129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [61, 20, 156, 155, 1, 148], ⟨areaIndex (1, 3, 9), false, ((mkRat (22203) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [32, 164, 152, 8, 54, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (149821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [62, 26, 10, 8, 12, 163, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (24547) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [42, 28, 154, 27, 37, 166], ⟨areaIndex (1, 3, 8), false, ((mkRat (123531) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 165], ⟨areaIndex (1, 3, 4), true, ((mkRat (86237) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [170, 12, 25, 159, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (15363) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [161, 12, 20, 54, 171, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (128289) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [160, 25, 20, 7, 156, 170, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (322111) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 162, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (39677) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [170, 28, 23, 20, 17, 172, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (10371) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [157, 173, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (14963) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 173, 174], ⟨areaIndex (0, 1, 8), true, ((mkRat (573819) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 172, 175], ⟨areaIndex (3, 4, 8), true, ((mkRat (324999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [61, 20, 174, 173, 2, 36], ⟨areaIndex (0, 4, 9), false, ((mkRat (35133) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [169, 172, 20, 171, 17, 23, 71], ⟨areaIndex (4, 7, 9), true, ((mkRat (206011) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [180, 58, 168], ⟨areaIndex (4, 6, 7), true, ((mkRat (111749) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 18, 7, 179], ⟨areaIndex (1, 3, 4), true, ((mkRat (6899) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [182, 12, 25, 176, 18, 54, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (153631) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [177, 25, 20, 7, 174, 182, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (322113) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [11, 25, 28, 7, 12, 178, 40], ⟨areaIndex (0, 8, 9), true, ((mkRat (158709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 184, 185], ⟨areaIndex (0, 1, 8), true, ((mkRat (286911) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [172, 183, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (9373) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [187, 12, 20, 54, 183, 11, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (12829) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [186, 25, 20, 7, 185, 182, 76], ⟨areaIndex (0, 1, 9), true, ((mkRat (161057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [20, 189, 185], ⟨areaIndex (0, 1, 8), true, ((mkRat (573823) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 188, 175], ⟨areaIndex (3, 4, 8), true, ((mkRat (13) 40))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 188, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (31429) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 167 (3, 6, 7) false, [((mkRat (-149821) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 181 (4, 6, 7) true, [((mkRat (-111749) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 71 (4, 7, 8) false, [((mkRat (-11471) 62500), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 191 (3, 4, 8) false, [((mkRat (-53) 40), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 190 (0, 1, 8) false, [((mkRat (-573823) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 192 (3, 7, 9) true, [((mkRat (-31429) 100000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 20 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 21 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 6, false, ((mkRat (416023) 500000))⟩,
    ⟨1, 7, false, ((mkRat (251203) 500000))⟩,
    ⟨2, 11, false, ((mkRat (795689) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (671771) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (143319) 250000))⟩,
    ⟨4, 0, true, ((mkRat (320303) 500000))⟩,
    ⟨5, 12, false, ((mkRat (647671) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (457153) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (561359) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (187517) 250000))⟩,
    ⟨8, 6, true, ((mkRat (10861) 31250))⟩,
    ⟨9, 7, true, ((mkRat (130523) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (457633) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (187501) 250000))⟩,
    ⟨6, 12, true, ((mkRat (228849) 500000))⟩],
    [((mkRat (320303) 500000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10861) 31250), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (251203) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (671771) 1000000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795689) 1000000)), ((mkRat (228849) 500000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (187501) 250000))]⟩⟩

def mmmm_node_rpppmmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (29359187143) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-369545951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-414052060089) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-29501982297) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-123781214811) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-18199631999) 62500000000)),
    .box (1, 2, 8) true ((mkRat (-80101131909) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-3573683081) 31250000000)),
    .box (1, 3, 8) true ((mkRat (-24060786133) 200000000000)),
    .box (1, 3, 9) true ((mkRat (3870583873) 100000000000)),
    .box (1, 6, 7) true ((mkRat (-25619521417) 125000000000)),
    .box (1, 6, 8) true ((mkRat (709024123) 100000000000)),
    .box (1, 7, 8) false ((mkRat (-3043477389) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-11058439779) 62500000000)),
    .box (2, 4, 9) false ((mkRat (11189316081) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-12752979087) 500000000000)),
    .box (2, 8, 9) true ((mkRat (265144747) 6250000000)),
    .box (3, 6, 8) false ((mkRat (10263226259) 200000000000)),
    .box (4, 6, 8) true ((mkRat (3651820181) 100000000000)),
    .box (6, 8, 9) true ((mkRat (6890611797) 100000000000)),
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (320303) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (3478810883) 15625000000))),
    (.floor (0, 1, 7) false, ((mkRat (281765103949) 500000000000))),
    (.floor (0, 1, 9) false, ((mkRat (73301021247) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (204803155611) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (70058863543) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (209363570847) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (632195643109) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (524795868827) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (48375236457) 100000000000)))], #[⟨.relation (.plucker ⟨1, 3, 7, 8, 9⟩), [12, 18, 14, 17, 34], ⟨areaIndex (1, 7, 9), true, ((mkRat (28943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 1, 15, 5, 31], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [24, 38, 12, 25, 37], ⟨areaIndex (1, 7, 8), true, ((mkRat (38919) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [39, 10, 22, 3, 16, 7, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (145599) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [13, 10, 18, 7, 41, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (28437) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 21, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (15337) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [40, 22, 25, 39, 18, 20, 36], ⟨areaIndex (1, 7, 9), true, ((mkRat (90161) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [39, 25, 20, 18, 15, 42, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (50857) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [44, 4, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (283263) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 4, 43], ⟨areaIndex (0, 1, 8), true, ((mkRat (269787) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 5, 31], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [22, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (170959) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [42, 41, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (352347) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 42, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (154231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [26, 11, 6, 2, 49, 16, 22], ⟨areaIndex (4, 6, 9), true, ((mkRat (14789) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [28, 18, 43, 4, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (142047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [28, 18, 43, 4, 0, 34], ⟨areaIndex (1, 3, 9), false, ((mkRat (184673) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [33, 24, 40, 50, 26, 27], ⟨areaIndex (0, 1, 8), false, ((mkRat (819209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [37, 25, 42, 24, 29, 30], ⟨areaIndex (0, 3, 8), false, ((mkRat (138347) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [37, 25, 42, 24, 33, 54], ⟨areaIndex (1, 3, 8), false, ((mkRat (620059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [37, 25, 42, 24, 12, 44], ⟨areaIndex (1, 7, 8), true, ((mkRat (33617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (34127) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [59, 10, 22, 46, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (6007) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [50, 10, 18, 48, 60, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (125643) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [47, 22, 18, 5, 43, 59, 36], ⟨areaIndex (0, 1, 9), true, ((mkRat (251) 800))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 51, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (15679) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [58, 22, 25, 59, 18, 20, 36], ⟨areaIndex (1, 7, 9), true, ((mkRat (18301) 100000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 25, 22, 9, 49, 24, 30], ⟨areaIndex (4, 7, 8), true, ((mkRat (5743) 31250))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [59, 25, 20, 18, 15, 61, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (51621) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [64, 62, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (1843) 3125))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 62, 63], ⟨areaIndex (0, 1, 8), true, ((mkRat (28177) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [61, 60, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (184409) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [35, 24, 65], ⟨areaIndex (3, 4, 8), false, ((mkRat (524551) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 61, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (64377) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [55, 18, 63, 62, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (282151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [55, 18, 63, 62, 0, 57], ⟨areaIndex (1, 3, 9), false, ((mkRat (358269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [37, 25, 61, 24, 33, 73], ⟨areaIndex (1, 3, 8), false, ((mkRat (617929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [37, 25, 61, 24, 12, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (84301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (17181) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [76, 10, 22, 67, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (38167) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [69, 10, 18, 48, 77, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (127571) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [68, 22, 18, 5, 63, 76, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (319609) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 71, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (39587) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [75, 22, 25, 76, 18, 20, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (36679) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [76, 25, 20, 18, 15, 78, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (20713) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [81, 79, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (149001) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 79, 80], ⟨areaIndex (0, 1, 8), true, ((mkRat (570957) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [78, 77, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (373239) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 78, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (40517) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [55, 18, 80, 79, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (140633) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [55, 18, 80, 79, 0, 74], ⟨areaIndex (1, 3, 9), false, ((mkRat (177807) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [37, 25, 78, 24, 33, 88], ⟨areaIndex (1, 3, 8), false, ((mkRat (617419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [37, 25, 78, 24, 12, 81], ⟨areaIndex (1, 7, 8), true, ((mkRat (42169) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 87], ⟨areaIndex (1, 3, 4), true, ((mkRat (172351) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [91, 10, 22, 83, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (153361) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [85, 10, 18, 48, 92, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (128091) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [84, 22, 18, 5, 80, 91, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (160799) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 86, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (158609) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [90, 22, 25, 91, 18, 20, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (11469) 62500))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [91, 25, 20, 18, 15, 93, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (25919) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [96, 94, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (299051) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 94, 95], ⟨areaIndex (0, 1, 8), true, ((mkRat (573207) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [93, 92, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (93613) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 93, 97], ⟨areaIndex (3, 4, 8), true, ((mkRat (324767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [55, 18, 95, 94, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (140559) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [55, 18, 95, 94, 0, 89], ⟨areaIndex (1, 3, 9), false, ((mkRat (355063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [37, 25, 93, 24, 33, 103], ⟨areaIndex (1, 3, 8), false, ((mkRat (617313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [37, 25, 93, 24, 12, 96], ⟨areaIndex (1, 7, 8), true, ((mkRat (168697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 102], ⟨areaIndex (1, 3, 4), true, ((mkRat (86221) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [106, 10, 22, 98, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (30717) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [100, 10, 18, 48, 107, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (128237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [99, 22, 18, 5, 95, 106, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (32211) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 101, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (79341) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [105, 22, 25, 106, 18, 20, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (45881) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [106, 25, 20, 18, 15, 108, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (103701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [111, 109, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (299317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 109, 110], ⟨areaIndex (0, 1, 8), true, ((mkRat (17931) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [108, 107, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (187411) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 108, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (162469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [55, 18, 110, 109, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (562153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [55, 18, 110, 109, 0, 104], ⟨areaIndex (1, 3, 9), false, ((mkRat (70987) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [37, 25, 108, 24, 33, 118], ⟨areaIndex (1, 3, 8), false, ((mkRat (77161) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [37, 25, 108, 24, 12, 111], ⟨areaIndex (1, 7, 8), true, ((mkRat (168701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 117], ⟨areaIndex (1, 3, 4), true, ((mkRat (172467) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [121, 10, 22, 113, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (76821) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [115, 10, 18, 48, 122, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (128281) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [114, 22, 18, 5, 110, 121, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (64449) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 116, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (79351) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [120, 22, 25, 121, 18, 20, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (183529) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [121, 25, 20, 18, 15, 123, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (25927) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [126, 124, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (299387) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 124, 125], ⟨areaIndex (0, 1, 8), true, ((mkRat (573947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [123, 122, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (374923) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 123, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (324989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [55, 18, 125, 124, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (56213) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [55, 18, 125, 124, 0, 119], ⟨areaIndex (1, 3, 9), false, ((mkRat (177451) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [37, 25, 123, 24, 33, 133], ⟨areaIndex (1, 3, 8), false, ((mkRat (308641) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [37, 25, 123, 24, 12, 126], ⟨areaIndex (1, 7, 8), true, ((mkRat (84351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 132], ⟨areaIndex (1, 3, 4), true, ((mkRat (86237) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [136, 10, 22, 128, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (153657) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [130, 10, 18, 48, 137, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (32073) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [129, 22, 18, 5, 125, 136, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (322281) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 131, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (39677) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [135, 22, 25, 136, 18, 20, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (18353) 100000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [136, 25, 20, 18, 15, 138, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (10371) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [141, 139, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (598811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 139, 140], ⟨areaIndex (0, 1, 8), true, ((mkRat (573989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [138, 137, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (374949) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 138, 142], ⟨areaIndex (3, 4, 8), true, ((mkRat (162501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [55, 18, 140, 139, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (140531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [55, 18, 140, 139, 0, 134], ⟨areaIndex (1, 3, 9), false, ((mkRat (177447) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [37, 25, 138, 24, 33, 148], ⟨areaIndex (1, 3, 8), false, ((mkRat (617281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 147], ⟨areaIndex (1, 3, 4), true, ((mkRat (43119) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [150, 10, 22, 143, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (153661) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [145, 10, 18, 48, 151, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (16037) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [144, 22, 18, 5, 140, 150, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (322291) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 146, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (158709) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [135, 22, 25, 150, 18, 20, 70], ⟨areaIndex (1, 7, 9), true, ((mkRat (183531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [155, 153, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (299411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 153, 154], ⟨areaIndex (0, 1, 8), true, ((mkRat (287) 500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 152, 142], ⟨areaIndex (3, 4, 8), true, ((mkRat (162503) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 152, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (39287) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [55, 18, 154, 153, 1, 32], ⟨areaIndex (0, 4, 9), false, ((mkRat (281061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [56, 23, 8, 6, 10, 159, 25], ⟨areaIndex (6, 7, 9), true, ((mkRat (1918) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [149, 152, 18, 151, 15, 20, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (3221) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [162, 52, 161], ⟨areaIndex (4, 6, 7), true, ((mkRat (55901) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [22, 1, 16, 5, 160], ⟨areaIndex (1, 3, 4), true, ((mkRat (172477) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [164, 10, 22, 156, 16, 48, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (76831) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [157, 22, 18, 5, 154, 164, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (161147) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [9, 22, 25, 5, 10, 158, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (15871) 100000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [164, 25, 20, 18, 15, 152, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (103711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 166, 167], ⟨areaIndex (0, 1, 8), true, ((mkRat (143501) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [152, 165, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (187479) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [170, 10, 18, 48, 165, 9, 27], ⟨areaIndex (3, 8, 9), true, ((mkRat (128297) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [169, 22, 18, 5, 167, 164, 70], ⟨areaIndex (0, 1, 9), true, ((mkRat (64459) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 172, 167], ⟨areaIndex (0, 1, 8), true, ((mkRat (114801) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 171, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (20313) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 163 (4, 6, 7) true, [((mkRat (-55901) 125000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 65 (4, 7, 8) false, [((mkRat (-5743) 31250), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 174 (3, 4, 8) false, [((mkRat (-82813) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 173 (0, 1, 8) false, [((mkRat (-114801) 200000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 18 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 19 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 22 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩],
    [⟨0, 7, false, ((mkRat (50217) 100000))⟩,
    ⟨1, 11, false, ((mkRat (795421) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (13441) 20000))⟩,
    ⟨3, 0, true, ((mkRat (64081) 100000))⟩,
    ⟨4, 13, false, ((mkRat (749859) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (2781) 8000))⟩,
    ⟨6, 12, true, ((mkRat (114461) 250000))⟩,
    ⟨4, 13, false, ((mkRat (749839) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (57233) 125000))⟩],
    [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (50217) 100000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (13441) 20000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795421) 1000000)), ((mkRat (57233) 125000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749839) 1000000))]⟩⟩

def mmmm_node_rpppmmmmmmStage0Input : Box := [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416029) 500000)), ((mkRat (1631) 12500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (796607) 1000000)), ((mkRat (114273) 250000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (150109) 200000))]

def mmmm_node_rpppmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))

def mmmm_node_rpppmmmmmmStage0SignData1 : List SignStep := (mmmm_node_rpppmmmmmmStage0.signs.drop 0).take 8
def mmmm_node_rpppmmmmmmStage0Facts1 : List SFact := mmmm_node_rpppmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage0Facts0
theorem mmmm_node_rpppmmmmmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts0 mmmm_node_rpppmmmmmmStage0SignData1 = some mmmm_node_rpppmmmmmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage0SignData2 : List SignStep := (mmmm_node_rpppmmmmmmStage0.signs.drop 8).take 8
def mmmm_node_rpppmmmmmmStage0Facts2 : List SFact := mmmm_node_rpppmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage0Facts1
theorem mmmm_node_rpppmmmmmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts1 mmmm_node_rpppmmmmmmStage0SignData2 = some mmmm_node_rpppmmmmmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage0SignData3 : List SignStep := (mmmm_node_rpppmmmmmmStage0.signs.drop 16).take 8
def mmmm_node_rpppmmmmmmStage0Facts3 : List SFact := mmmm_node_rpppmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage0Facts2
theorem mmmm_node_rpppmmmmmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts2 mmmm_node_rpppmmmmmmStage0SignData3 = some mmmm_node_rpppmmmmmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage0SignData4 : List SignStep := (mmmm_node_rpppmmmmmmStage0.signs.drop 24).take 2
def mmmm_node_rpppmmmmmmStage0Facts4 : List SFact := mmmm_node_rpppmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage0Facts3
theorem mmmm_node_rpppmmmmmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts3 mmmm_node_rpppmmmmmmStage0SignData4 = some mmmm_node_rpppmmmmmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts0 mmmm_node_rpppmmmmmmStage0.signs = some mmmm_node_rpppmmmmmmStage0Facts4 := by
  let chunks := mmmm_node_rpppmmmmmmStage0SignData1 ++ (mmmm_node_rpppmmmmmmStage0SignData2 ++ (mmmm_node_rpppmmmmmmStage0SignData3 ++ (mmmm_node_rpppmmmmmmStage0SignData4)))
  have hSteps : chunks = mmmm_node_rpppmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts0 steps = some mmmm_node_rpppmmmmmmStage0Facts4)
    hSteps (replaySigns_compose mmmm_node_rpppmmmmmmStage0Signs1_checked (replaySigns_compose mmmm_node_rpppmmmmmmStage0Signs2_checked (replaySigns_compose mmmm_node_rpppmmmmmmStage0Signs3_checked (mmmm_node_rpppmmmmmmStage0Signs4_checked))))

theorem mmmm_node_rpppmmmmmmStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Seeds5_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Seeds_checked : mmmm_node_rpppmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmStage0Seeds0_checked, mmmm_node_rpppmmmmmmStage0Seeds1_checked, mmmm_node_rpppmmmmmmStage0Seeds2_checked, mmmm_node_rpppmmmmmmStage0Seeds3_checked, mmmm_node_rpppmmmmmmStage0Seeds4_checked, mmmm_node_rpppmmmmmmStage0Seeds5_checked]

def mmmm_node_rpppmmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (261602895969) 1000000000000))⟩,
    ⟨13, true, ((mkRat (639777) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (111050572329) 500000000000))⟩,
    ⟨17, true, ((mkRat (562800950691) 1000000000000))⟩,
    ⟨19, true, ((mkRat (73109237121) 250000000000))⟩,
    ⟨24, true, ((mkRat (408897) 1000000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨17, false, ((mkRat (228639) 250000))⟩,
    ⟨18, false, ((mkRat (204803155611) 250000000000))⟩,
    ⟨34, false, ((mkRat (197804272609) 200000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨39, false, ((mkRat (35059753111) 50000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (167492097259) 200000000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨138, false, ((mkRat (158300016797) 250000000000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨348, false, ((mkRat (525620520161) 1000000000000))⟩,
    ⟨379, false, ((mkRat (24214646889) 50000000000))⟩,
    ⟨179, true, ((mkRat (115589) 1000000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨178, true, ((mkRat (155467) 1000000))⟩,
    ⟨139, true, ((mkRat (5821) 40000))⟩,
    ⟨389, true, ((mkRat (113741) 1000000))⟩,
    ⟨89, true, ((mkRat (15337) 100000))⟩,
    ⟨179, true, ((mkRat (90001) 500000))⟩,
    ⟨489, true, ((mkRat (50857) 500000))⟩,
    ⟨17, true, ((mkRat (282719) 500000))⟩,
    ⟨18, true, ((mkRat (269403) 500000))⟩,
    ⟨47, true, ((mkRat (369241) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨49, true, ((mkRat (5333) 15625))⟩,
    ⟨138, true, ((mkRat (176133) 500000))⟩,
    ⟨348, true, ((mkRat (61691) 200000))⟩,
    ⟨469, true, ((mkRat (473) 4000))⟩,
    ⟨49, false, ((mkRat (8878) 15625))⟩,
    ⟨139, false, ((mkRat (185071) 500000))⟩,
    ⟨18, false, ((mkRat (819209) 1000000))⟩,
    ⟨38, false, ((mkRat (692089) 1000000))⟩,
    ⟨138, false, ((mkRat (124103) 200000))⟩,
    ⟨178, true, ((mkRat (41959) 250000))⟩,
    ⟨134, true, ((mkRat (85317) 500000))⟩,
    ⟨139, true, ((mkRat (9379) 62500))⟩,
    ⟨389, true, ((mkRat (125623) 1000000))⟩,
    ⟨19, true, ((mkRat (313121) 1000000))⟩,
    ⟨89, true, ((mkRat (156789) 1000000))⟩,
    ⟨179, true, ((mkRat (91339) 500000))⟩,
    ⟨478, true, ((mkRat (11471) 62500))⟩,
    ⟨489, true, ((mkRat (2581) 25000))⟩,
    ⟨17, true, ((mkRat (588799) 1000000))⟩,
    ⟨18, true, ((mkRat (56291) 100000))⟩,
    ⟨138, true, ((mkRat (368687) 1000000))⟩,
    ⟨348, false, ((mkRat (524791) 1000000))⟩,
    ⟨348, true, ((mkRat (321863) 1000000))⟩,
    ⟨49, false, ((mkRat (564307) 1000000))⟩,
    ⟨139, false, ((mkRat (358681) 1000000))⟩,
    ⟨138, false, ((mkRat (309157) 500000))⟩,
    ⟨178, true, ((mkRat (3367) 20000))⟩,
    ⟨134, true, ((mkRat (171809) 1000000))⟩,
    ⟨139, true, ((mkRat (15257) 100000))⟩,
    ⟨389, true, ((mkRat (31887) 250000))⟩,
    ⟨19, true, ((mkRat (319351) 1000000))⟩,
    ⟨89, true, ((mkRat (31669) 200000))⟩,
    ⟨179, true, ((mkRat (91633) 500000))⟩,
    ⟨489, true, ((mkRat (103563) 1000000))⟩,
    ⟨17, true, ((mkRat (595617) 1000000))⟩,
    ⟨18, true, ((mkRat (71337) 125000))⟩,
    ⟨138, true, ((mkRat (186559) 500000))⟩,
    ⟨348, true, ((mkRat (324111) 1000000))⟩,
    ⟨49, false, ((mkRat (28127) 50000))⟩,
    ⟨139, false, ((mkRat (355977) 1000000))⟩,
    ⟨138, false, ((mkRat (123559) 200000))⟩,
    ⟨178, true, ((mkRat (168463) 1000000))⟩,
    ⟨134, true, ((mkRat (43087) 250000))⟩,
    ⟨139, true, ((mkRat (76661) 500000))⟩,
    ⟨389, true, ((mkRat (5123) 40000))⟩,
    ⟨19, true, ((mkRat (160701) 500000))⟩,
    ⟨89, true, ((mkRat (79303) 500000))⟩,
    ⟨179, true, ((mkRat (91691) 500000))⟩,
    ⟨489, true, ((mkRat (51837) 500000))⟩,
    ⟨17, true, ((mkRat (74723) 125000))⟩,
    ⟨18, true, ((mkRat (35813) 62500))⟩,
    ⟨138, true, ((mkRat (374397) 1000000))⟩,
    ⟨348, true, ((mkRat (324749) 1000000))⟩,
    ⟨49, false, ((mkRat (140561) 250000))⟩,
    ⟨139, false, ((mkRat (17771) 50000))⟩,
    ⟨138, false, ((mkRat (77211) 125000))⟩,
    ⟨178, true, ((mkRat (33697) 200000))⟩,
    ⟨134, true, ((mkRat (172439) 1000000))⟩,
    ⟨139, true, ((mkRat (9597) 62500))⟩,
    ⟨389, true, ((mkRat (32057) 250000))⟩,
    ⟨19, true, ((mkRat (12877) 40000))⟩,
    ⟨89, true, ((mkRat (3967) 25000))⟩,
    ⟨179, true, ((mkRat (91701) 500000))⟩,
    ⟨489, true, ((mkRat (1037) 10000))⟩,
    ⟨17, true, ((mkRat (598327) 1000000))⟩,
    ⟨18, true, ((mkRat (114721) 200000))⟩,
    ⟨138, true, ((mkRat (18739) 50000))⟩,
    ⟨348, true, ((mkRat (5077) 15625))⟩,
    ⟨379, true, ((mkRat (78557) 250000))⟩,
    ⟨49, false, ((mkRat (7027) 12500))⟩,
    ⟨139, false, ((mkRat (35529) 100000))⟩,
    ⟨679, true, ((mkRat (122727) 1000000))⟩,
    ⟨479, true, ((mkRat (205993) 1000000))⟩,
    ⟨138, false, ((mkRat (617663) 1000000))⟩,
    ⟨178, true, ((mkRat (168489) 1000000))⟩,
    ⟨467, true, ((mkRat (44697) 100000))⟩,
    ⟨134, true, ((mkRat (34493) 200000))⟩,
    ⟨139, true, ((mkRat (15361) 100000))⟩,
    ⟨389, true, ((mkRat (128273) 1000000))⟩,
    ⟨19, true, ((mkRat (322063) 1000000))⟩,
    ⟨89, true, ((mkRat (158701) 1000000))⟩,
    ⟨179, true, ((mkRat (183407) 1000000))⟩,
    ⟨489, true, ((mkRat (103707) 1000000))⟩,
    ⟨17, true, ((mkRat (59847) 100000))⟩,
    ⟨18, true, ((mkRat (143441) 250000))⟩,
    ⟨138, true, ((mkRat (374883) 1000000))⟩,
    ⟨348, true, ((mkRat (16249) 50000))⟩,
    ⟨379, true, ((mkRat (314273) 1000000))⟩,
    ⟨49, false, ((mkRat (70267) 125000))⟩,
    ⟨139, false, ((mkRat (355257) 1000000))⟩,
    ⟨679, true, ((mkRat (122733) 1000000))⟩,
    ⟨479, true, ((mkRat (103003) 500000))⟩,
    ⟨16, true, ((mkRat (229221) 1000000))⟩,
    ⟨138, false, ((mkRat (617657) 1000000))⟩,
    ⟨178, true, ((mkRat (16849) 100000))⟩,
    ⟨467, true, ((mkRat (446989) 1000000))⟩,
    ⟨134, true, ((mkRat (21559) 125000))⟩,
    ⟨46, true, ((mkRat (55983) 200000))⟩,
    ⟨139, true, ((mkRat (76813) 500000))⟩,
    ⟨389, true, ((mkRat (25657) 200000))⟩,
    ⟨19, true, ((mkRat (3221) 10000))⟩,
    ⟨89, true, ((mkRat (158707) 1000000))⟩,
    ⟨179, true, ((mkRat (183409) 1000000))⟩,
    ⟨489, true, ((mkRat (103709) 1000000))⟩,
    ⟨17, true, ((mkRat (598509) 1000000))⟩,
    ⟨18, true, ((mkRat (573807) 1000000))⟩,
    ⟨138, true, ((mkRat (374911) 1000000))⟩,
    ⟨348, true, ((mkRat (162497) 500000))⟩,
    ⟨379, true, ((mkRat (62857) 200000))⟩,
    ⟨346, true, ((mkRat (28523) 250000))⟩,
    ⟨49, false, ((mkRat (562129) 1000000))⟩,
    ⟨139, false, ((mkRat (22203) 62500))⟩,
    ⟨367, true, ((mkRat (149821) 1000000))⟩,
    ⟨679, true, ((mkRat (24547) 200000))⟩,
    ⟨138, false, ((mkRat (123531) 200000))⟩,
    ⟨134, true, ((mkRat (86237) 500000))⟩,
    ⟨139, true, ((mkRat (15363) 100000))⟩,
    ⟨389, true, ((mkRat (128289) 1000000))⟩,
    ⟨19, true, ((mkRat (322111) 1000000))⟩,
    ⟨89, true, ((mkRat (39677) 250000))⟩,
    ⟨489, true, ((mkRat (10371) 100000))⟩,
    ⟨17, true, ((mkRat (14963) 25000))⟩,
    ⟨18, true, ((mkRat (573819) 1000000))⟩,
    ⟨348, true, ((mkRat (324999) 1000000))⟩,
    ⟨49, false, ((mkRat (35133) 62500))⟩,
    ⟨479, true, ((mkRat (206011) 1000000))⟩,
    ⟨467, true, ((mkRat (111749) 250000))⟩,
    ⟨134, true, ((mkRat (6899) 40000))⟩,
    ⟨139, true, ((mkRat (153631) 1000000))⟩,
    ⟨19, true, ((mkRat (322113) 1000000))⟩,
    ⟨89, true, ((mkRat (158709) 1000000))⟩,
    ⟨18, true, ((mkRat (286911) 500000))⟩,
    ⟨138, true, ((mkRat (9373) 25000))⟩,
    ⟨389, true, ((mkRat (12829) 100000))⟩,
    ⟨19, true, ((mkRat (161057) 500000))⟩,
    ⟨18, true, ((mkRat (573823) 1000000))⟩,
    ⟨348, true, ((mkRat (13) 40))⟩,
    ⟨379, true, ((mkRat (31429) 100000))⟩]
theorem mmmm_node_rpppmmmmmmStage0Records_eq : mmmm_node_rpppmmmmmmStage0Records = mmmm_node_rpppmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmmmmStage0Area0_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area1_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area2_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area3_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area4_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area5_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area6_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area7_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area8_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area9_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area10_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area11_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area12_checked :
    mmmm_node_rpppmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records (144,6) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Area_checked :
    mmmm_node_rpppmmmmmmStage0.area.check .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 6)] mmmm_node_rpppmmmmmmStage0Records_eq (by decide +kernel) mmmm_node_rpppmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmStage0Area0_checked, mmmm_node_rpppmmmmmmStage0Area1_checked, mmmm_node_rpppmmmmmmStage0Area2_checked, mmmm_node_rpppmmmmmmStage0Area3_checked, mmmm_node_rpppmmmmmmStage0Area4_checked, mmmm_node_rpppmmmmmmStage0Area5_checked, mmmm_node_rpppmmmmmmStage0Area6_checked, mmmm_node_rpppmmmmmmStage0Area7_checked, mmmm_node_rpppmmmmmmStage0Area8_checked, mmmm_node_rpppmmmmmmStage0Area9_checked, mmmm_node_rpppmmmmmmStage0Area10_checked, mmmm_node_rpppmmmmmmStage0Area11_checked, mmmm_node_rpppmmmmmmStage0Area12_checked]

theorem mmmm_node_rpppmmmmmmStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmmmmmStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Factors_checked : mmmm_node_rpppmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmStage0Factors0_checked, mmmm_node_rpppmmmmmmStage0Factors1_checked]

def mmmm_node_rpppmmmmmmStage0CutData1 : List Cut := (mmmm_node_rpppmmmmmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmmmmmStage0CutBox1 : Box := [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416023) 500000)), ((mkRat (1631) 12500), (mkRat (251203) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (671771) 1000000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795689) 1000000)), ((mkRat (114273) 250000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (150109) 200000))]
theorem mmmm_node_rpppmmmmmmStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0CutData1 = some mmmm_node_rpppmmmmmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage0CutData2 : List Cut := (mmmm_node_rpppmmmmmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmmmmmStage0CutBox2 : Box := [((mkRat (320303) 500000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416023) 500000)), ((mkRat (1631) 12500), (mkRat (251203) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (671771) 1000000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795689) 1000000)), ((mkRat (457153) 1000000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (187517) 250000))]
theorem mmmm_node_rpppmmmmmmStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage0CutBox1 mmmm_node_rpppmmmmmmStage0CutData2 = some mmmm_node_rpppmmmmmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage0CutData3 : List Cut := (mmmm_node_rpppmmmmmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmmmmmStage0CutBox3 : Box := [((mkRat (320303) 500000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10861) 31250), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (251203) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (671771) 1000000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795689) 1000000)), ((mkRat (228849) 500000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (187501) 250000))]
theorem mmmm_node_rpppmmmmmmStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage0CutBox2 mmmm_node_rpppmmmmmmStage0CutData3 = some mmmm_node_rpppmmmmmmStage0CutBox3 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0.coordinate.updates = some mmmm_node_rpppmmmmmmStage0.coordinate.final := by
  let chunks := mmmm_node_rpppmmmmmmStage0CutData1 ++ (mmmm_node_rpppmmmmmmStage0CutData2 ++ (mmmm_node_rpppmmmmmmStage0CutData3))
  have hUpdates : chunks = mmmm_node_rpppmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmmmmmStage0CutBox3 = mmmm_node_rpppmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage0Input updates = some mmmm_node_rpppmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmmmmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmStage0Cut2_checked (mmmm_node_rpppmmmmmmStage0Cut3_checked))))

theorem mmmm_node_rpppmmmmmmStage0Coordinate_checked :
    mmmm_node_rpppmmmmmmStage0.coordinate.check .mmmm mmmm_node_rpppmmmmmmStage0Input mmmm_node_rpppmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmmmmmStage0Factors_checked mmmm_node_rpppmmmmmmStage0Cuts_checked

theorem mmmm_node_rpppmmmmmmStage0_checked : mmmm_node_rpppmmmmmmStage0.check .mmmm mmmm_node_rpppmmmmmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmmmmmStage0Signs_checked mmmm_node_rpppmmmmmmStage0Area_checked (mmmm_node_rpppmmmmmmStage0Records_eq ▸ mmmm_node_rpppmmmmmmStage0Coordinate_checked)

def mmmm_node_rpppmmmmmmStage1Input : Box := [((mkRat (320303) 500000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10861) 31250), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (251203) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (671771) 1000000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795689) 1000000)), ((mkRat (228849) 500000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (187501) 250000))]

def mmmm_node_rpppmmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))

def mmmm_node_rpppmmmmmmStage1SignData1 : List SignStep := (mmmm_node_rpppmmmmmmStage1.signs.drop 0).take 8
def mmmm_node_rpppmmmmmmStage1Facts1 : List SFact := mmmm_node_rpppmmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage1Facts0
theorem mmmm_node_rpppmmmmmmStage1Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts0 mmmm_node_rpppmmmmmmStage1SignData1 = some mmmm_node_rpppmmmmmmStage1Facts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage1SignData2 : List SignStep := (mmmm_node_rpppmmmmmmStage1.signs.drop 8).take 8
def mmmm_node_rpppmmmmmmStage1Facts2 : List SFact := mmmm_node_rpppmmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage1Facts1
theorem mmmm_node_rpppmmmmmmStage1Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts1 mmmm_node_rpppmmmmmmStage1SignData2 = some mmmm_node_rpppmmmmmmStage1Facts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage1SignData3 : List SignStep := (mmmm_node_rpppmmmmmmStage1.signs.drop 16).take 8
def mmmm_node_rpppmmmmmmStage1Facts3 : List SFact := mmmm_node_rpppmmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage1Facts2
theorem mmmm_node_rpppmmmmmmStage1Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts2 mmmm_node_rpppmmmmmmStage1SignData3 = some mmmm_node_rpppmmmmmmStage1Facts3 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage1SignData4 : List SignStep := (mmmm_node_rpppmmmmmmStage1.signs.drop 24).take 2
def mmmm_node_rpppmmmmmmStage1Facts4 : List SFact := mmmm_node_rpppmmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmStage1Facts3
theorem mmmm_node_rpppmmmmmmStage1Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts3 mmmm_node_rpppmmmmmmStage1SignData4 = some mmmm_node_rpppmmmmmmStage1Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts0 mmmm_node_rpppmmmmmmStage1.signs = some mmmm_node_rpppmmmmmmStage1Facts4 := by
  let chunks := mmmm_node_rpppmmmmmmStage1SignData1 ++ (mmmm_node_rpppmmmmmmStage1SignData2 ++ (mmmm_node_rpppmmmmmmStage1SignData3 ++ (mmmm_node_rpppmmmmmmStage1SignData4)))
  have hSteps : chunks = mmmm_node_rpppmmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts0 steps = some mmmm_node_rpppmmmmmmStage1Facts4)
    hSteps (replaySigns_compose mmmm_node_rpppmmmmmmStage1Signs1_checked (replaySigns_compose mmmm_node_rpppmmmmmmStage1Signs2_checked (replaySigns_compose mmmm_node_rpppmmmmmmStage1Signs3_checked (mmmm_node_rpppmmmmmmStage1Signs4_checked))))

theorem mmmm_node_rpppmmmmmmStage1Seeds0_checked :
    (listSlice mmmm_node_rpppmmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Seeds1_checked :
    (listSlice mmmm_node_rpppmmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Seeds2_checked :
    (listSlice mmmm_node_rpppmmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Seeds3_checked :
    (listSlice mmmm_node_rpppmmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Seeds4_checked :
    (listSlice mmmm_node_rpppmmmmmmStage1.area.seeds (32,6)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Seeds_checked : mmmm_node_rpppmmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmStage1Seeds0_checked, mmmm_node_rpppmmmmmmStage1Seeds1_checked, mmmm_node_rpppmmmmmmStage1Seeds2_checked, mmmm_node_rpppmmmmmmStage1Seeds3_checked, mmmm_node_rpppmmmmmmStage1Seeds4_checked]

def mmmm_node_rpppmmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (320303) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (3478810883) 15625000000))⟩,
    ⟨17, true, ((mkRat (281765103949) 500000000000))⟩,
    ⟨19, true, ((mkRat (73301021247) 250000000000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨17, false, ((mkRat (228639) 250000))⟩,
    ⟨18, false, ((mkRat (204803155611) 250000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨39, false, ((mkRat (70058863543) 100000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (209363570847) 250000000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨138, false, ((mkRat (632195643109) 1000000000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨348, false, ((mkRat (524795868827) 1000000000000))⟩,
    ⟨379, false, ((mkRat (48375236457) 100000000000))⟩,
    ⟨179, true, ((mkRat (28943) 250000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨178, true, ((mkRat (38919) 250000))⟩,
    ⟨139, true, ((mkRat (145599) 1000000))⟩,
    ⟨389, true, ((mkRat (28437) 250000))⟩,
    ⟨89, true, ((mkRat (15337) 100000))⟩,
    ⟨179, true, ((mkRat (90161) 500000))⟩,
    ⟨489, true, ((mkRat (50857) 500000))⟩,
    ⟨17, true, ((mkRat (283263) 500000))⟩,
    ⟨18, true, ((mkRat (269787) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨49, true, ((mkRat (170959) 500000))⟩,
    ⟨138, true, ((mkRat (352347) 1000000))⟩,
    ⟨348, true, ((mkRat (154231) 500000))⟩,
    ⟨469, true, ((mkRat (14789) 125000))⟩,
    ⟨49, false, ((mkRat (142047) 250000))⟩,
    ⟨139, false, ((mkRat (184673) 500000))⟩,
    ⟨18, false, ((mkRat (819209) 1000000))⟩,
    ⟨38, false, ((mkRat (138347) 200000))⟩,
    ⟨138, false, ((mkRat (620059) 1000000))⟩,
    ⟨178, true, ((mkRat (33617) 200000))⟩,
    ⟨134, true, ((mkRat (34127) 200000))⟩,
    ⟨139, true, ((mkRat (6007) 40000))⟩,
    ⟨389, true, ((mkRat (125643) 1000000))⟩,
    ⟨19, true, ((mkRat (251) 800))⟩,
    ⟨89, true, ((mkRat (15679) 100000))⟩,
    ⟨179, true, ((mkRat (18301) 100000))⟩,
    ⟨478, true, ((mkRat (5743) 31250))⟩,
    ⟨489, true, ((mkRat (51621) 500000))⟩,
    ⟨17, true, ((mkRat (1843) 3125))⟩,
    ⟨18, true, ((mkRat (28177) 50000))⟩,
    ⟨138, true, ((mkRat (184409) 500000))⟩,
    ⟨348, false, ((mkRat (524551) 1000000))⟩,
    ⟨348, true, ((mkRat (64377) 200000))⟩,
    ⟨49, false, ((mkRat (282151) 500000))⟩,
    ⟨139, false, ((mkRat (358269) 1000000))⟩,
    ⟨138, false, ((mkRat (617929) 1000000))⟩,
    ⟨178, true, ((mkRat (84301) 500000))⟩,
    ⟨134, true, ((mkRat (17181) 100000))⟩,
    ⟨139, true, ((mkRat (38167) 250000))⟩,
    ⟨389, true, ((mkRat (127571) 1000000))⟩,
    ⟨19, true, ((mkRat (319609) 1000000))⟩,
    ⟨89, true, ((mkRat (39587) 250000))⟩,
    ⟨179, true, ((mkRat (36679) 200000))⟩,
    ⟨489, true, ((mkRat (20713) 200000))⟩,
    ⟨17, true, ((mkRat (149001) 250000))⟩,
    ⟨18, true, ((mkRat (570957) 1000000))⟩,
    ⟨138, true, ((mkRat (373239) 1000000))⟩,
    ⟨348, true, ((mkRat (40517) 125000))⟩,
    ⟨49, false, ((mkRat (140633) 250000))⟩,
    ⟨139, false, ((mkRat (177807) 500000))⟩,
    ⟨138, false, ((mkRat (617419) 1000000))⟩,
    ⟨178, true, ((mkRat (42169) 250000))⟩,
    ⟨134, true, ((mkRat (172351) 1000000))⟩,
    ⟨139, true, ((mkRat (153361) 1000000))⟩,
    ⟨389, true, ((mkRat (128091) 1000000))⟩,
    ⟨19, true, ((mkRat (160799) 500000))⟩,
    ⟨89, true, ((mkRat (158609) 1000000))⟩,
    ⟨179, true, ((mkRat (11469) 62500))⟩,
    ⟨489, true, ((mkRat (25919) 250000))⟩,
    ⟨17, true, ((mkRat (299051) 500000))⟩,
    ⟨18, true, ((mkRat (573207) 1000000))⟩,
    ⟨138, true, ((mkRat (93613) 250000))⟩,
    ⟨348, true, ((mkRat (324767) 1000000))⟩,
    ⟨49, false, ((mkRat (140559) 250000))⟩,
    ⟨139, false, ((mkRat (355063) 1000000))⟩,
    ⟨138, false, ((mkRat (617313) 1000000))⟩,
    ⟨178, true, ((mkRat (168697) 1000000))⟩,
    ⟨134, true, ((mkRat (86221) 500000))⟩,
    ⟨139, true, ((mkRat (30717) 200000))⟩,
    ⟨389, true, ((mkRat (128237) 1000000))⟩,
    ⟨19, true, ((mkRat (32211) 100000))⟩,
    ⟨89, true, ((mkRat (79341) 500000))⟩,
    ⟨179, true, ((mkRat (45881) 250000))⟩,
    ⟨489, true, ((mkRat (103701) 1000000))⟩,
    ⟨17, true, ((mkRat (299317) 500000))⟩,
    ⟨18, true, ((mkRat (17931) 31250))⟩,
    ⟨138, true, ((mkRat (187411) 500000))⟩,
    ⟨348, true, ((mkRat (162469) 500000))⟩,
    ⟨49, false, ((mkRat (562153) 1000000))⟩,
    ⟨139, false, ((mkRat (70987) 200000))⟩,
    ⟨138, false, ((mkRat (77161) 125000))⟩,
    ⟨178, true, ((mkRat (168701) 1000000))⟩,
    ⟨134, true, ((mkRat (172467) 1000000))⟩,
    ⟨139, true, ((mkRat (76821) 500000))⟩,
    ⟨389, true, ((mkRat (128281) 1000000))⟩,
    ⟨19, true, ((mkRat (64449) 200000))⟩,
    ⟨89, true, ((mkRat (79351) 500000))⟩,
    ⟨179, true, ((mkRat (183529) 1000000))⟩,
    ⟨489, true, ((mkRat (25927) 250000))⟩,
    ⟨17, true, ((mkRat (299387) 500000))⟩,
    ⟨18, true, ((mkRat (573947) 1000000))⟩,
    ⟨138, true, ((mkRat (374923) 1000000))⟩,
    ⟨348, true, ((mkRat (324989) 1000000))⟩,
    ⟨49, false, ((mkRat (56213) 100000))⟩,
    ⟨139, false, ((mkRat (177451) 500000))⟩,
    ⟨138, false, ((mkRat (308641) 500000))⟩,
    ⟨178, true, ((mkRat (84351) 500000))⟩,
    ⟨134, true, ((mkRat (86237) 500000))⟩,
    ⟨139, true, ((mkRat (153657) 1000000))⟩,
    ⟨389, true, ((mkRat (32073) 250000))⟩,
    ⟨19, true, ((mkRat (322281) 1000000))⟩,
    ⟨89, true, ((mkRat (39677) 250000))⟩,
    ⟨179, true, ((mkRat (18353) 100000))⟩,
    ⟨489, true, ((mkRat (10371) 100000))⟩,
    ⟨17, true, ((mkRat (598811) 1000000))⟩,
    ⟨18, true, ((mkRat (573989) 1000000))⟩,
    ⟨138, true, ((mkRat (374949) 1000000))⟩,
    ⟨348, true, ((mkRat (162501) 500000))⟩,
    ⟨49, false, ((mkRat (140531) 250000))⟩,
    ⟨139, false, ((mkRat (177447) 500000))⟩,
    ⟨138, false, ((mkRat (617281) 1000000))⟩,
    ⟨134, true, ((mkRat (43119) 250000))⟩,
    ⟨139, true, ((mkRat (153661) 1000000))⟩,
    ⟨389, true, ((mkRat (16037) 125000))⟩,
    ⟨19, true, ((mkRat (322291) 1000000))⟩,
    ⟨89, true, ((mkRat (158709) 1000000))⟩,
    ⟨179, true, ((mkRat (183531) 1000000))⟩,
    ⟨17, true, ((mkRat (299411) 500000))⟩,
    ⟨18, true, ((mkRat (287) 500))⟩,
    ⟨348, true, ((mkRat (162503) 500000))⟩,
    ⟨379, true, ((mkRat (39287) 125000))⟩,
    ⟨49, false, ((mkRat (281061) 500000))⟩,
    ⟨679, true, ((mkRat (1918) 15625))⟩,
    ⟨479, true, ((mkRat (3221) 15625))⟩,
    ⟨467, true, ((mkRat (55901) 125000))⟩,
    ⟨134, true, ((mkRat (172477) 1000000))⟩,
    ⟨139, true, ((mkRat (76831) 500000))⟩,
    ⟨19, true, ((mkRat (161147) 500000))⟩,
    ⟨89, true, ((mkRat (15871) 100000))⟩,
    ⟨489, true, ((mkRat (103711) 1000000))⟩,
    ⟨18, true, ((mkRat (143501) 250000))⟩,
    ⟨138, true, ((mkRat (187479) 500000))⟩,
    ⟨389, true, ((mkRat (128297) 1000000))⟩,
    ⟨19, true, ((mkRat (64459) 200000))⟩,
    ⟨18, true, ((mkRat (114801) 200000))⟩,
    ⟨348, true, ((mkRat (20313) 62500))⟩]
theorem mmmm_node_rpppmmmmmmStage1Records_eq : mmmm_node_rpppmmmmmmStage1Records = mmmm_node_rpppmmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmmmmStage1Area0_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area1_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area2_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area3_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area4_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area5_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area6_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area7_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area8_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area9_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area10_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area11_checked :
    mmmm_node_rpppmmmmmmStage1.area.checkSlice .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records (132,5) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Area_checked :
    mmmm_node_rpppmmmmmmStage1.area.check .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 5)] mmmm_node_rpppmmmmmmStage1Records_eq (by decide +kernel) mmmm_node_rpppmmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmStage1Area0_checked, mmmm_node_rpppmmmmmmStage1Area1_checked, mmmm_node_rpppmmmmmmStage1Area2_checked, mmmm_node_rpppmmmmmmStage1Area3_checked, mmmm_node_rpppmmmmmmStage1Area4_checked, mmmm_node_rpppmmmmmmStage1Area5_checked, mmmm_node_rpppmmmmmmStage1Area6_checked, mmmm_node_rpppmmmmmmStage1Area7_checked, mmmm_node_rpppmmmmmmStage1Area8_checked, mmmm_node_rpppmmmmmmStage1Area9_checked, mmmm_node_rpppmmmmmmStage1Area10_checked, mmmm_node_rpppmmmmmmStage1Area11_checked]

theorem mmmm_node_rpppmmmmmmStage1Factors0_checked :
    (listSlice mmmm_node_rpppmmmmmmStage1.coordinate.factors (0,7)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Factors_checked : mmmm_node_rpppmmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmStage1Factors0_checked]

def mmmm_node_rpppmmmmmmStage1CutData1 : List Cut := (mmmm_node_rpppmmmmmmStage1.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmmmmmStage1CutBox1 : Box := [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10861) 31250), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (50217) 100000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (13441) 20000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795421) 1000000)), ((mkRat (228849) 500000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749859) 1000000))]
theorem mmmm_node_rpppmmmmmmStage1Cut1_checked : fastRefineBox (mmmm_node_rpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1CutData1 = some mmmm_node_rpppmmmmmmStage1CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmStage1CutData2 : List Cut := (mmmm_node_rpppmmmmmmStage1.coordinate.updates.drop 5).take 4
def mmmm_node_rpppmmmmmmStage1CutBox2 : Box := [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (50217) 100000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (13441) 20000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795421) 1000000)), ((mkRat (57233) 125000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749839) 1000000))]
theorem mmmm_node_rpppmmmmmmStage1Cut2_checked : fastRefineBox (mmmm_node_rpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage1CutBox1 mmmm_node_rpppmmmmmmStage1CutData2 = some mmmm_node_rpppmmmmmmStage1CutBox2 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmStage1Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1.coordinate.updates = some mmmm_node_rpppmmmmmmStage1.coordinate.final := by
  let chunks := mmmm_node_rpppmmmmmmStage1CutData1 ++ (mmmm_node_rpppmmmmmmStage1CutData2)
  have hUpdates : chunks = mmmm_node_rpppmmmmmmStage1.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmmmmmStage1CutBox2 = mmmm_node_rpppmmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage1Input updates = some mmmm_node_rpppmmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmmmmmStage1Cut1_checked (mmmm_node_rpppmmmmmmStage1Cut2_checked)))

theorem mmmm_node_rpppmmmmmmStage1Coordinate_checked :
    mmmm_node_rpppmmmmmmStage1.coordinate.check .mmmm mmmm_node_rpppmmmmmmStage1Input mmmm_node_rpppmmmmmmStage1Facts4 mmmm_node_rpppmmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmmmmmStage1Factors_checked mmmm_node_rpppmmmmmmStage1Cuts_checked

theorem mmmm_node_rpppmmmmmmStage1_checked : mmmm_node_rpppmmmmmmStage1.check .mmmm mmmm_node_rpppmmmmmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmmmmmStage1Signs_checked mmmm_node_rpppmmmmmmStage1Area_checked (mmmm_node_rpppmmmmmmStage1Records_eq ▸ mmmm_node_rpppmmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
