module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmmmmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmmmpEnd : AreaLeaf :=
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
    .capacity ⟨(2, 3, 7), [6], 8, ((2, 7, 8), true)⟩ true ((mkRat (54027458951) 100000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 8), true),
    .plucker ⟨2, 0, 6, 7, 9⟩ ((2, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (639777) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (562800950691) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (73109237121) 250000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408897) 1000000))),
    (.floor (0, 2, 8) true, ((mkRat (46877178771) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (82799610537) 200000000000))),
    (.floor (0, 4, 7) false, ((mkRat (657679) 1000000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (3198406281) 25000000000))),
    (.cost (1, 2, 7) true [8, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (31062932601) 200000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.floor (4, 7, 9) false, ((mkRat (113199067509) 1000000000000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (204803155611) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24488799911) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197804272609) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (35059753111) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (126719347569) 200000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (30879835231) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (158300016797) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66097514961) 100000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (54027458951) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (525620520161) 1000000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (9763763997) 12500000000))),
    (.cap (6, 7, 9) true .box, ((mkRat (8603507851) 20000000000)))], #[⟨.relation (.fan (0, 2, 7) 8), [34, 6, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (84077) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [55, 36, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (401511) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [56, 42, 12], ⟨areaIndex (0, 3, 8), false, ((mkRat (359513) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [59, 27, 17], ⟨areaIndex (1, 2, 6), false, ((mkRat (447597) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 9) 8), [69, 50, 47], ⟨areaIndex (6, 8, 9), false, ((mkRat (15261) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [56, 71, 8, 11, 7], ⟨areaIndex (0, 6, 7), false, ((mkRat (350493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 7, 8, 9⟩), [18, 25, 20, 24, 62], ⟨areaIndex (1, 7, 9), true, ((mkRat (115589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 6, 7⟩), [26, 32, 27, 31, 64], ⟨areaIndex (2, 4, 6), true, ((mkRat (167487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [16, 8, 17, 7, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (112347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [29, 7, 38, 4, 72], ⟨areaIndex (2, 3, 4), true, ((mkRat (202259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [37, 1, 21, 7, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [77, 11, 43, 5, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (219259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [77, 21, 43, 14, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (116177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 9⟩), [39, 43, 78, 45, 66], ⟨areaIndex (4, 6, 9), true, ((mkRat (48207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [37, 46, 39, 44, 67], ⟨areaIndex (4, 7, 9), true, ((mkRat (69623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [27, 23, 32, 17, 73], ⟨areaIndex (3, 6, 7), true, ((mkRat (163519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 7, 9⟩), [83, 23, 82, 48, 68], ⟨areaIndex (1, 6, 9), true, ((mkRat (127159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [32, 11, 43, 70, 65], ⟨areaIndex (0, 6, 7), true, ((mkRat (19643) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [65, 75, 32, 11, 43], ⟨areaIndex (0, 2, 7), false, ((mkRat (819223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [43, 12, 11, 47, 75], ⟨areaIndex (4, 7, 8), true, ((mkRat (179327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 6, 8, 9⟩), [76, 47, 23, 50, 69], ⟨areaIndex (1, 7, 8), true, ((mkRat (7001) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [28, 89, 34, 37, 65], ⟨areaIndex (3, 7, 8), true, ((mkRat (127543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 6, 8, 9⟩), [84, 47, 43, 50, 69], ⟨areaIndex (4, 7, 8), true, ((mkRat (9007) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 6, 7, 8⟩), [25, 48, 86, 50, 74], ⟨areaIndex (1, 7, 9), true, ((mkRat (77347) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 7), [32, 0, 23, 4, 15, 8, 56], ⟨areaIndex (1, 2, 6), true, ((mkRat (208373) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 7), [43, 4, 32, 7, 31, 8, 56], ⟨areaIndex (2, 4, 6), true, ((mkRat (240201) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 6 7 9), [32, 10, 48, 4, 35, 8, 56], ⟨areaIndex (2, 6, 9), true, ((mkRat (49941) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [80, 13, 39, 2, 22, 9, 58], ⟨areaIndex (1, 3, 9), true, ((mkRat (5821) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [19, 13, 25, 9, 97, 12, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (113741) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 4 9), [79, 93, 39, 15, 30, 21, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (171591) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 7 8), [9, 25, 91, 3, 12, 97, 72], ⟨areaIndex (1, 7, 9), true, ((mkRat (80229) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 95, 17, 5, 8, 14, 63], ⟨areaIndex (0, 1, 6), true, ((mkRat (30803) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [70, 38, 34, 7, 12, 79, 66], ⟨areaIndex (0, 2, 8), true, ((mkRat (303511) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [87, 38, 47, 7, 12, 78, 66], ⟨areaIndex (0, 6, 8), true, ((mkRat (260019) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [12, 39, 50, 7, 13, 38, 66], ⟨areaIndex (0, 8, 9), true, ((mkRat (15337) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [23, 39, 48, 80, 100, 78, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (16149) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [90, 39, 50, 80, 25, 37, 67], ⟨areaIndex (1, 7, 9), true, ((mkRat (91731) 500000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 9), [80, 48, 39, 23, 22, 85, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (81031) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [7, 47, 78, 12, 8, 92, 71], ⟨areaIndex (3, 7, 8), true, ((mkRat (71919) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 46, 79, 104, 5, 98, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (118499) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [80, 50, 37, 25, 21, 98, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (50857) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [106, 3, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (284449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [25, 3, 104], ⟨areaIndex (0, 1, 8), true, ((mkRat (269403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [79, 54, 55], ⟨areaIndex (0, 2, 4), false, ((mkRat (390207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 7, 8)), [34, 102, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (489511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 7, 56], ⟨areaIndex (0, 4, 7), true, ((mkRat (369241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 7, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 7, 57], ⟨areaIndex (0, 4, 9), true, ((mkRat (5333) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [40, 8, 103], ⟨areaIndex (0, 3, 8), true, ((mkRat (446019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [108, 56, 12], ⟨areaIndex (0, 3, 8), false, ((mkRat (167047) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [12, 103, 47], ⟨areaIndex (0, 6, 7), true, ((mkRat (446019) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [27, 94, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (394373) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [98, 107, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (368803) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [25, 105, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (34749) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [27, 32, 85], ⟨areaIndex (2, 3, 7), true, ((mkRat (349519) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [27, 96, 41], ⟨areaIndex (2, 3, 9), true, ((mkRat (142941) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [99, 109, 110], ⟨areaIndex (2, 4, 8), true, ((mkRat (97951) 250000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [34, 109, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (304499) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [108, 98, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (350579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [51, 17, 8, 101, 7, 80], ⟨areaIndex (3, 4, 6), true, ((mkRat (909) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [51, 17, 8, 101, 117, 22, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (473) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [53, 25, 104, 3, 118, 122], ⟨areaIndex (3, 8, 9), true, ((mkRat (119679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 6, 8, false⟩, [53, 25, 104, 3, 103, 123], ⟨areaIndex (6, 8, 9), true, ((mkRat (47287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 0, 4, false⟩, [88, 34, 12, 102, 113, 58], ⟨areaIndex (0, 4, 8), false, ((mkRat (396171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, false⟩, [55, 129, 81, 8, 56, 115], ⟨areaIndex (0, 6, 7), false, ((mkRat (161627) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 1, true⟩, [56, 85, 120, 8, 0, 111], ⟨areaIndex (0, 1, 6), true, ((mkRat (373757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, false⟩, [56, 85, 120, 8, 4, 114], ⟨areaIndex (0, 2, 6), true, ((mkRat (48067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [56, 85, 120, 8, 1, 80, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (129901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 7, false⟩, [56, 85, 120, 8, 52, 61], ⟨areaIndex (1, 6, 7), false, ((mkRat (404739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 6, false⟩, [133, 110, 104, 117, 136, 95, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (24379) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 8, 1, 3, true⟩, [134, 47, 12, 103, 0, 17, 61], ⟨areaIndex (1, 3, 8), false, ((mkRat (132497) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 8, 1, 6, true⟩, [134, 47, 12, 103, 135, 138], ⟨areaIndex (1, 6, 8), false, ((mkRat (522827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 8, 3, 4, false⟩, [134, 47, 12, 103, 7, 129, 66], ⟨areaIndex (3, 4, 8), false, ((mkRat (83571) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 8, 4, 7, true⟩, [134, 47, 12, 103, 115, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (103031) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 8, false⟩, [59, 27, 17, 94, 122, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (19017) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 3, true⟩, [140, 131, 25, 107, 140], ⟨areaIndex (1, 3, 9), false, ((mkRat (317309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 4, 7, true⟩, [141, 132, 25, 105, 21, 43, 143], ⟨areaIndex (4, 7, 9), true, ((mkRat (234827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 7, false⟩, [63, 129, 95, 27, 60, 61, 21], ⟨areaIndex (1, 6, 7), false, ((mkRat (160221) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 7, false⟩, [64, 85, 32, 27, 65, 66], ⟨areaIndex (4, 6, 7), false, ((mkRat (181747) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 7, false⟩, [65, 143, 34, 126, 124, 37], ⟨areaIndex (3, 7, 8), true, ((mkRat (152023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 6, 7, false⟩, [65, 143, 34, 126, 32, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (93181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [66, 146, 128, 39, 121, 14, 15], ⟨areaIndex (1, 2, 9), true, ((mkRat (27171) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [66, 146, 128, 39, 17, 137, 23], ⟨areaIndex (1, 6, 9), true, ((mkRat (89447) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [66, 146, 128, 39, 66], ⟨areaIndex (3, 7, 9), false, ((mkRat (947) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [142, 110, 131, 39, 0, 1, 112], ⟨areaIndex (0, 1, 9), true, ((mkRat (325317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [142, 110, 131, 39, 55, 119], ⟨areaIndex (0, 3, 9), false, ((mkRat (676869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [153, 50, 131, 149, 56, 155], ⟨areaIndex (0, 3, 8), false, ((mkRat (327009) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [153, 50, 131, 149, 80, 21, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (53853) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 9, true⟩, [153, 50, 131, 149, 125, 127], ⟨areaIndex (2, 8, 9), true, ((mkRat (133113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 3, false⟩, [148, 48, 146, 130, 7, 8, 116], ⟨areaIndex (0, 3, 9), true, ((mkRat (262907) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 1, 7, false⟩, [148, 48, 146, 130, 21, 147], ⟨areaIndex (1, 7, 9), false, ((mkRat (20479) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 6, 7, true⟩, [148, 48, 146, 130, 148], ⟨areaIndex (6, 7, 9), false, ((mkRat (373911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 9), 8, 1, 3, true⟩, [161, 50, 132, 150, 17, 61, 145], ⟨areaIndex (1, 3, 8), false, ((mkRat (50381) 100000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 9), 8, 4, 7, true⟩, [161, 50, 132, 150, 43, 146], ⟨areaIndex (4, 7, 8), true, ((mkRat (231133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [25, 154, 104], ⟨areaIndex (0, 1, 8), true, ((mkRat (571687) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [158, 151, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (497823) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [27, 33, 144], ⟨areaIndex (2, 3, 8), true, ((mkRat (56217) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [27, 139, 41], ⟨areaIndex (2, 3, 9), true, ((mkRat (61579) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 8), [65, 34, 163], ⟨areaIndex (2, 4, 8), false, ((mkRat (28709) 50000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 8), [34, 158, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (319113) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 131, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (314393) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 8), [148, 163, 150], ⟨areaIndex (4, 6, 8), false, ((mkRat (201337) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 9) 8), [50, 150, 132], ⟨areaIndex (6, 7, 9), true, ((mkRat (56151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [166, 7, 170, 4, 156], ⟨areaIndex (2, 3, 4), true, ((mkRat (226393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 6, 7, 8, 9⟩), [163, 130, 110, 43, 171], ⟨areaIndex (4, 7, 9), true, ((mkRat (30397) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 8⟩), [34, 43, 32, 163, 65], ⟨areaIndex (6, 7, 8), true, ((mkRat (2993) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 4, 6, 8, 9⟩), [174, 175, 43, 50, 161], ⟨areaIndex (4, 7, 8), true, ((mkRat (234901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [166, 176, 34, 170, 168], ⟨areaIndex (3, 7, 8), true, ((mkRat (41479) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 7, 8⟩), [169, 25, 151, 50, 160], ⟨areaIndex (2, 8, 9), true, ((mkRat (167691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 6, 7, 8⟩), [25, 172, 152, 50, 160], ⟨areaIndex (6, 8, 9), true, ((mkRat (6523) 50000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 25, 39, 164, 159, 157, 162], ⟨areaIndex (0, 4, 9), true, ((mkRat (98303) 250000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 9), [173, 25, 39, 165, 167, 157, 162], ⟨areaIndex (2, 4, 9), true, ((mkRat (120649) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 50, 39, 12, 180, 177, 155], ⟨areaIndex (4, 7, 8), true, ((mkRat (119811) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 4 6 7), [137, 50, 43, 25, 21, 179, 147], ⟨areaIndex (4, 8, 9), true, ((mkRat (110791) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 8)), [65, 34, 182], ⟨areaIndex (2, 4, 8), false, ((mkRat (565691) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [181, 178, 183], ⟨areaIndex (2, 4, 8), true, ((mkRat (25989) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 4, 7, false⟩, [65, 182, 34, 185, 65], ⟨areaIndex (4, 7, 8), false, ((mkRat (285533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 7, 8, false⟩, [184, 183, 178, 181, 34, 186], ⟨areaIndex (7, 8, 9), false, ((mkRat (44801) 500000))⟩⟩]⟩, .interval 50 187⟩

def mmmm_node_rpppmmmmmpEndInput : Box := [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416029) 500000)), ((mkRat (1631) 12500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (796607) 1000000)), ((mkRat (114273) 250000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (150109) 200000))]

def mmmm_node_rpppmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))

def mmmm_node_rpppmmmmmpEndSignData1 : List SignStep := (mmmm_node_rpppmmmmmpEnd.signs.drop 0).take 8
def mmmm_node_rpppmmmmmpEndFacts1 : List SFact := mmmm_node_rpppmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmpEndFacts0
theorem mmmm_node_rpppmmmmmpEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts0 mmmm_node_rpppmmmmmpEndSignData1 = some mmmm_node_rpppmmmmmpEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmpEndSignData2 : List SignStep := (mmmm_node_rpppmmmmmpEnd.signs.drop 8).take 8
def mmmm_node_rpppmmmmmpEndFacts2 : List SFact := mmmm_node_rpppmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmpEndFacts1
theorem mmmm_node_rpppmmmmmpEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts1 mmmm_node_rpppmmmmmpEndSignData2 = some mmmm_node_rpppmmmmmpEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmpEndSignData3 : List SignStep := (mmmm_node_rpppmmmmmpEnd.signs.drop 16).take 8
def mmmm_node_rpppmmmmmpEndFacts3 : List SFact := mmmm_node_rpppmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmpEndFacts2
theorem mmmm_node_rpppmmmmmpEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts2 mmmm_node_rpppmmmmmpEndSignData3 = some mmmm_node_rpppmmmmmpEndFacts3 := by
  decide +kernel

def mmmm_node_rpppmmmmmpEndSignData4 : List SignStep := (mmmm_node_rpppmmmmmpEnd.signs.drop 24).take 6
def mmmm_node_rpppmmmmmpEndFacts4 : List SFact := mmmm_node_rpppmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmpEndFacts3
theorem mmmm_node_rpppmmmmmpEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts3 mmmm_node_rpppmmmmmpEndSignData4 = some mmmm_node_rpppmmmmmpEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts0 mmmm_node_rpppmmmmmpEnd.signs = some mmmm_node_rpppmmmmmpEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts0 (mmmm_node_rpppmmmmmpEndSignData1 ++ (mmmm_node_rpppmmmmmpEndSignData2 ++ (mmmm_node_rpppmmmmmpEndSignData3 ++ (mmmm_node_rpppmmmmmpEndSignData4)))) = some mmmm_node_rpppmmmmmpEndFacts4
  simp only [replaySigns_append, mmmm_node_rpppmmmmmpEndSigns1_checked, mmmm_node_rpppmmmmmpEndSigns2_checked, mmmm_node_rpppmmmmmpEndSigns3_checked, mmmm_node_rpppmmmmmpEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmmmpEndSeeds0_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds1_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds2_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds3_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds4_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds5_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds6_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds7_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds8_checked :
    (listSlice mmmm_node_rpppmmmmmpEnd.area.seeds (64,6)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndSeeds_checked : mmmm_node_rpppmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmpEndSeeds0_checked, mmmm_node_rpppmmmmmpEndSeeds1_checked, mmmm_node_rpppmmmmmpEndSeeds2_checked, mmmm_node_rpppmmmmmpEndSeeds3_checked, mmmm_node_rpppmmmmmpEndSeeds4_checked, mmmm_node_rpppmmmmmpEndSeeds5_checked, mmmm_node_rpppmmmmmpEndSeeds6_checked, mmmm_node_rpppmmmmmpEndSeeds7_checked, mmmm_node_rpppmmmmmpEndSeeds8_checked]

def mmmm_node_rpppmmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (639777) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (562800950691) 1000000000000))⟩,
    ⟨19, true, ((mkRat (73109237121) 250000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408897) 1000000))⟩,
    ⟨28, true, ((mkRat (46877178771) 200000000000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (82799610537) 200000000000))⟩,
    ⟨47, true, ((mkRat (657679) 1000000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (3198406281) 25000000000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (31062932601) 200000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (347) 500))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (347) 500))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (113199067509) 1000000000000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨17, false, ((mkRat (228639) 250000))⟩,
    ⟨18, false, ((mkRat (204803155611) 250000000000))⟩,
    ⟨23, false, ((mkRat (24488799911) 125000000000))⟩,
    ⟨34, false, ((mkRat (197804272609) 200000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨39, false, ((mkRat (35059753111) 50000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨123, false, ((mkRat (126719347569) 200000000000))⟩,
    ⟨127, false, ((mkRat (30879835231) 31250000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨138, false, ((mkRat (158300016797) 250000000000))⟩,
    ⟨234, false, ((mkRat (66097514961) 100000000000))⟩,
    ⟨237, false, ((mkRat (54027458951) 100000000000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨348, false, ((mkRat (525620520161) 1000000000000))⟩,
    ⟨467, false, ((mkRat (9763763997) 12500000000))⟩,
    ⟨679, false, ((mkRat (8603507851) 20000000000))⟩,
    ⟨27, true, ((mkRat (84077) 200000))⟩,
    ⟨46, false, ((mkRat (401511) 500000))⟩,
    ⟨38, false, ((mkRat (359513) 500000))⟩,
    ⟨126, false, ((mkRat (447597) 1000000))⟩,
    ⟨689, false, ((mkRat (15261) 62500))⟩,
    ⟨67, false, ((mkRat (350493) 500000))⟩,
    ⟨179, true, ((mkRat (115589) 1000000))⟩,
    ⟨246, true, ((mkRat (167487) 1000000))⟩,
    ⟨346, true, ((mkRat (112347) 1000000))⟩,
    ⟨234, true, ((mkRat (202259) 500000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨46, true, ((mkRat (219259) 500000))⟩,
    ⟨146, true, ((mkRat (116177) 1000000))⟩,
    ⟨469, true, ((mkRat (48207) 500000))⟩,
    ⟨479, true, ((mkRat (69623) 500000))⟩,
    ⟨367, true, ((mkRat (163519) 1000000))⟩,
    ⟨169, true, ((mkRat (127159) 1000000))⟩,
    ⟨67, true, ((mkRat (19643) 50000))⟩,
    ⟨27, false, ((mkRat (819223) 1000000))⟩,
    ⟨478, true, ((mkRat (179327) 1000000))⟩,
    ⟨178, true, ((mkRat (7001) 40000))⟩,
    ⟨378, true, ((mkRat (127543) 1000000))⟩,
    ⟨478, true, ((mkRat (9007) 50000))⟩,
    ⟨179, true, ((mkRat (77347) 500000))⟩,
    ⟨126, true, ((mkRat (208373) 1000000))⟩,
    ⟨246, true, ((mkRat (240201) 1000000))⟩,
    ⟨269, true, ((mkRat (49941) 500000))⟩,
    ⟨139, true, ((mkRat (5821) 40000))⟩,
    ⟨389, true, ((mkRat (113741) 1000000))⟩,
    ⟨249, true, ((mkRat (171591) 1000000))⟩,
    ⟨179, true, ((mkRat (80229) 500000))⟩,
    ⟨16, true, ((mkRat (30803) 100000))⟩,
    ⟨28, true, ((mkRat (303511) 1000000))⟩,
    ⟨68, true, ((mkRat (260019) 1000000))⟩,
    ⟨89, true, ((mkRat (15337) 100000))⟩,
    ⟨169, true, ((mkRat (16149) 100000))⟩,
    ⟨179, true, ((mkRat (91731) 500000))⟩,
    ⟨139, true, ((mkRat (81031) 500000))⟩,
    ⟨378, true, ((mkRat (71919) 500000))⟩,
    ⟨289, true, ((mkRat (118499) 1000000))⟩,
    ⟨489, true, ((mkRat (50857) 500000))⟩,
    ⟨17, true, ((mkRat (284449) 500000))⟩,
    ⟨18, true, ((mkRat (269403) 500000))⟩,
    ⟨24, false, ((mkRat (390207) 500000))⟩,
    ⟨27, true, ((mkRat (489511) 1000000))⟩,
    ⟨47, true, ((mkRat (369241) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨49, true, ((mkRat (5333) 15625))⟩,
    ⟨38, true, ((mkRat (446019) 1000000))⟩,
    ⟨38, false, ((mkRat (167047) 250000))⟩,
    ⟨67, true, ((mkRat (446019) 1000000))⟩,
    ⟨123, true, ((mkRat (394373) 1000000))⟩,
    ⟨138, true, ((mkRat (368803) 1000000))⟩,
    ⟨168, true, ((mkRat (34749) 100000))⟩,
    ⟨237, true, ((mkRat (349519) 1000000))⟩,
    ⟨239, true, ((mkRat (142941) 500000))⟩,
    ⟨248, true, ((mkRat (97951) 250000))⟩,
    ⟨279, true, ((mkRat (304499) 1000000))⟩,
    ⟨379, true, ((mkRat (350579) 1000000))⟩,
    ⟨346, true, ((mkRat (909) 8000))⟩,
    ⟨469, true, ((mkRat (473) 4000))⟩,
    ⟨389, true, ((mkRat (119679) 1000000))⟩,
    ⟨689, true, ((mkRat (47287) 500000))⟩,
    ⟨48, false, ((mkRat (396171) 500000))⟩,
    ⟨67, false, ((mkRat (161627) 250000))⟩,
    ⟨16, true, ((mkRat (373757) 1000000))⟩,
    ⟨26, true, ((mkRat (48067) 500000))⟩,
    ⟨146, true, ((mkRat (129901) 1000000))⟩,
    ⟨167, false, ((mkRat (404739) 500000))⟩,
    ⟨269, true, ((mkRat (24379) 200000))⟩,
    ⟨138, false, ((mkRat (132497) 250000))⟩,
    ⟨168, false, ((mkRat (522827) 1000000))⟩,
    ⟨348, false, ((mkRat (83571) 200000))⟩,
    ⟨478, true, ((mkRat (103031) 500000))⟩,
    ⟨368, true, ((mkRat (19017) 200000))⟩,
    ⟨139, false, ((mkRat (317309) 1000000))⟩,
    ⟨479, true, ((mkRat (234827) 1000000))⟩,
    ⟨167, false, ((mkRat (160221) 200000))⟩,
    ⟨467, false, ((mkRat (181747) 250000))⟩,
    ⟨378, true, ((mkRat (152023) 1000000))⟩,
    ⟨678, true, ((mkRat (93181) 1000000))⟩,
    ⟨129, true, ((mkRat (27171) 100000))⟩,
    ⟨169, true, ((mkRat (89447) 500000))⟩,
    ⟨379, false, ((mkRat (947) 2000))⟩,
    ⟨19, true, ((mkRat (325317) 1000000))⟩,
    ⟨39, false, ((mkRat (676869) 1000000))⟩,
    ⟨38, false, ((mkRat (327009) 500000))⟩,
    ⟨148, true, ((mkRat (53853) 500000))⟩,
    ⟨289, true, ((mkRat (133113) 1000000))⟩,
    ⟨39, true, ((mkRat (262907) 500000))⟩,
    ⟨179, false, ((mkRat (20479) 62500))⟩,
    ⟨679, false, ((mkRat (373911) 1000000))⟩,
    ⟨138, false, ((mkRat (50381) 100000))⟩,
    ⟨478, true, ((mkRat (231133) 1000000))⟩,
    ⟨18, true, ((mkRat (571687) 1000000))⟩,
    ⟨128, true, ((mkRat (497823) 1000000))⟩,
    ⟨238, true, ((mkRat (56217) 200000))⟩,
    ⟨239, true, ((mkRat (61579) 200000))⟩,
    ⟨248, false, ((mkRat (28709) 50000))⟩,
    ⟨279, true, ((mkRat (319113) 1000000))⟩,
    ⟨348, true, ((mkRat (314393) 1000000))⟩,
    ⟨468, false, ((mkRat (201337) 500000))⟩,
    ⟨679, true, ((mkRat (56151) 200000))⟩,
    ⟨234, true, ((mkRat (226393) 500000))⟩,
    ⟨479, true, ((mkRat (30397) 125000))⟩,
    ⟨678, true, ((mkRat (2993) 31250))⟩,
    ⟨478, true, ((mkRat (234901) 1000000))⟩,
    ⟨378, true, ((mkRat (41479) 250000))⟩,
    ⟨289, true, ((mkRat (167691) 1000000))⟩,
    ⟨689, true, ((mkRat (6523) 50000))⟩,
    ⟨49, true, ((mkRat (98303) 250000))⟩,
    ⟨249, true, ((mkRat (120649) 500000))⟩,
    ⟨478, true, ((mkRat (119811) 500000))⟩,
    ⟨489, true, ((mkRat (110791) 1000000))⟩,
    ⟨248, false, ((mkRat (565691) 1000000))⟩,
    ⟨248, true, ((mkRat (25989) 50000))⟩,
    ⟨478, false, ((mkRat (285533) 1000000))⟩,
    ⟨789, false, ((mkRat (44801) 500000))⟩]
theorem mmmm_node_rpppmmmmmpEndRecords_eq : mmmm_node_rpppmmmmmpEndRecords = mmmm_node_rpppmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmmmpEndArea0_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea1_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea2_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea3_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea4_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea5_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea6_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea7_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea8_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea9_checked :
    mmmm_node_rpppmmmmmpEnd.area.checkSlice .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 mmmm_node_rpppmmmmmpEndRecords (108,10) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmpEndArea_checked :
    mmmm_node_rpppmmmmmpEnd.area.check .mmmm mmmm_node_rpppmmmmmpEndInput mmmm_node_rpppmmmmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 10)] mmmm_node_rpppmmmmmpEndRecords_eq (by decide +kernel) mmmm_node_rpppmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmpEndArea0_checked, mmmm_node_rpppmmmmmpEndArea1_checked, mmmm_node_rpppmmmmmpEndArea2_checked, mmmm_node_rpppmmmmmpEndArea3_checked, mmmm_node_rpppmmmmmpEndArea4_checked, mmmm_node_rpppmmmmmpEndArea5_checked, mmmm_node_rpppmmmmmpEndArea6_checked, mmmm_node_rpppmmmmmpEndArea7_checked, mmmm_node_rpppmmmmmpEndArea8_checked, mmmm_node_rpppmmmmmpEndArea9_checked]

theorem mmmm_node_rpppmmmmmpEnd_checked : mmmm_node_rpppmmmmmpEnd.check .mmmm mmmm_node_rpppmmmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rpppmmmmmpEndSigns_checked mmmm_node_rpppmmmmmpEndArea_checked
  rw [← mmmm_node_rpppmmmmmpEndRecords_eq]
  decide +kernel

def mmmm_node_rpppmmmmmp : Branch :=
  .area mmmm_node_rpppmmmmmpEnd

theorem mmmm_node_rpppmmmmmp_checked : mmmm_node_rpppmmmmmp.check .mmmm [((mkRat (639777) 1000000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (173577) 500000), (mkRat (416029) 500000)), ((mkRat (1631) 12500), (mkRat (503673) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (134143) 200000), (mkRat (895749) 1000000)), ((mkRat (114643) 200000), (mkRat (796607) 1000000)), ((mkRat (114273) 250000), (mkRat (129543) 200000)), ((mkRat (112263) 200000), (mkRat (150109) 200000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true := by
  change mmmm_node_rpppmmmmmpEnd.check .mmmm mmmm_node_rpppmmmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))) = true
  rw [mmmm_node_rpppmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
