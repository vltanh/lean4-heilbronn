module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmpmmm in the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmpmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1156963843) 10000000000)),
    .box (0, 3, 8) true ((mkRat (-2097099371) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-1213045977) 3125000000)),
    .box (0, 4, 6) false ((mkRat (38069857351) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-70147892989) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3092154289) 15625000000)),
    .box (1, 2, 8) true ((mkRat (-170327876583) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1714281091) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-216903011) 1562500000)),
    .box (1, 7, 8) false ((mkRat (1046345293) 15625000000)),
    .box (2, 4, 8) false ((mkRat (-101910457197) 500000000000)),
    .box (2, 6, 7) false ((mkRat (535074751) 125000000000)),
    .box (2, 6, 8) false ((mkRat (13628030649) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (178608719) 31250000000)),
    .box (2, 8, 9) true ((mkRat (698833569) 25000000000)),
    .box (3, 6, 8) false ((mkRat (3283398053) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (14277588353) 40000000000))),
    (.floor (0, 2, 8) true, ((mkRat (110221053951) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.floor (0, 3, 9) true, ((mkRat (1213045977) 3125000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (22365207091) 40000000000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 8) false .box, ((mkRat (64212099) 78125000))),
    (.cap (0, 1, 9) false .box, ((mkRat (23825913) 39062500))),
    (.cap (0, 2, 3) true .box, ((mkRat (10435923017) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (156254347459) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (152639775403) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (31764212129) 50000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (195984698577) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (2, 3, 7) true .box, ((mkRat (13607553367) 25000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898567) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (556127816127) 1000000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [46, 37, 17], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 58, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (601869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [3, 16, 2, 18, 43], ⟨areaIndex (0, 6, 7), true, ((mkRat (29999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 16, 11, 12, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (203551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [20, 59, 23, 0, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (112537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [35, 1, 27, 9, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (167573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [37, 3, 24, 17, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (141637) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [19, 60, 23, 7, 20, 10, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (69133) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [63, 18, 36, 3, 28, 10, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (3077) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [25, 18, 30, 10, 66, 17, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (109449) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [17, 66, 38, 59, 18, 25, 53], ⟨areaIndex (0, 8, 9), true, ((mkRat (107091) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [35, 62, 13, 23, 10, 26, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (102419) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 68, 63, 57], ⟨areaIndex (0, 1, 9), true, ((mkRat (61377) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 68, 63, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (4372) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 36, 38, 9, 18, 71, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (19019) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 15, 37, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (39287) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [63, 38, 35, 30, 27, 67, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (100499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [30, 42, 72], ⟨areaIndex (0, 1, 9), false, ((mkRat (576763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 9, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 9, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [71, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (96553) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [65, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (162133) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [67, 66, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (356299) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 67, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (75737) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 67, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (295449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 23, 61, 62, 15, 28, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (111867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [42, 30, 72, 70, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (286739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 3, false⟩, [42, 30, 72, 70, 5, 79, 32], ⟨areaIndex (2, 3, 9), true, ((mkRat (135811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [42, 30, 72, 70, 8, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (30683) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [42, 30, 72, 70, 78, 80], ⟨areaIndex (3, 8, 9), true, ((mkRat (109657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [75, 29, 16, 62, 5, 79, 85], ⟨areaIndex (2, 3, 6), true, ((mkRat (138643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 3, true⟩, [46, 37, 17, 78, 59, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (653761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [46, 37, 17, 78, 9, 56], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 8, false⟩, [84, 83, 16, 12, 78, 81, 87], ⟨areaIndex (3, 6, 8), true, ((mkRat (194949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [84, 83, 16, 12, 17, 73, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (51701) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 8, true⟩, [51, 88, 23, 20, 21, 80], ⟨areaIndex (1, 6, 8), true, ((mkRat (76877) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [51, 88, 23, 20, 53, 54], ⟨areaIndex (3, 6, 7), false, ((mkRat (715163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [51, 88, 23, 20, 27, 33, 35], ⟨areaIndex (4, 6, 7), true, ((mkRat (124609) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 86, 30, 22, 39, 5, 58], ⟨areaIndex (0, 3, 9), false, ((mkRat (728877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [53, 37, 64, 80, 39, 41], ⟨areaIndex (0, 1, 8), false, ((mkRat (821913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [89, 87, 30, 66, 27, 35, 73], ⟨areaIndex (4, 7, 9), true, ((mkRat (19359) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [56, 73, 37, 81, 5, 6, 7], ⟨areaIndex (0, 2, 8), true, ((mkRat (228371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [56, 98, 82, 36, 5, 6, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (3732) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [56, 98, 82, 36, 9, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (215563) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 98, 82, 36, 9, 76], ⟨areaIndex (0, 4, 9), true, ((mkRat (311511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [56, 98, 82, 36, 23, 26, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (105881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [56, 98, 82, 36, 56], ⟨areaIndex (3, 7, 9), false, ((mkRat (520831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [94, 92, 37, 91, 23, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (639703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [104, 38, 87, 37, 46, 96], ⟨areaIndex (0, 3, 8), false, ((mkRat (716049) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [97, 30, 72], ⟨areaIndex (0, 1, 9), false, ((mkRat (576761) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [88, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (324643) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 20, 103], ⟨areaIndex (1, 2, 9), true, ((mkRat (291881) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [87, 66, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (356507) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [37, 87, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (295657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 59, 44, 40, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (40881) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 106, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (30209) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 76, 6, 77, 45], ⟨areaIndex (0, 2, 7), true, ((mkRat (92577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 16, 101, 12, 84], ⟨areaIndex (0, 3, 6), true, ((mkRat (111839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 4, 93, 112, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (6121) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [36, 77, 111, 9, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (43137) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 28, 9, 84], ⟨areaIndex (1, 3, 4), true, ((mkRat (33769) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [118, 18, 36, 3, 28, 77, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (81311) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [110, 18, 30, 77, 119, 17, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (15849) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [108, 16, 23, 100, 20, 117, 107], ⟨areaIndex (2, 3, 6), true, ((mkRat (5013) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [35, 116, 76, 23, 77, 26, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (13949) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 72, 118, 90], ⟨areaIndex (0, 1, 9), true, ((mkRat (326833) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 72, 118, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (154667) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 36, 38, 9, 18, 124, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (155553) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 102, 37, 96], ⟨areaIndex (4, 7, 8), true, ((mkRat (172593) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [118, 38, 35, 30, 27, 120, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (4097) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [30, 97, 125], ⟨areaIndex (0, 1, 9), false, ((mkRat (7167) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [124, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (207869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (156147) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 84], ⟨areaIndex (0, 3, 9), true, ((mkRat (467693) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [121, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (21651) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [120, 119, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (191207) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [56, 37, 126], ⟨areaIndex (3, 4, 8), false, ((mkRat (135457) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 120, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (322217) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 120, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (39099) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 23, 115, 116, 130, 28, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (23049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [97, 30, 125, 123, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (56961) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [97, 30, 125, 123, 99, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (2456) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [128, 103, 16, 116, 129, 133, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (221613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [138, 137, 16, 12, 9, 131], ⟨areaIndex (0, 3, 6), true, ((mkRat (231167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [138, 137, 16, 12, 17, 126, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (21199) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 8, true⟩, [51, 121, 23, 20, 21, 133], ⟨areaIndex (1, 6, 8), true, ((mkRat (157577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 139, 30, 109, 39, 5, 106], ⟨areaIndex (0, 3, 9), false, ((mkRat (722261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [105, 120, 30, 119, 27, 35, 126], ⟨areaIndex (4, 7, 9), true, ((mkRat (200607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [56, 126, 37, 135, 5, 6, 114], ⟨areaIndex (0, 2, 8), true, ((mkRat (48001) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [56, 145, 136, 36, 5, 6, 114], ⟨areaIndex (0, 2, 9), true, ((mkRat (49433) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 145, 136, 36, 9, 76], ⟨areaIndex (0, 4, 9), true, ((mkRat (319751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [56, 145, 136, 36, 23, 26, 122], ⟨areaIndex (1, 6, 9), true, ((mkRat (53997) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [56, 145, 136, 36, 56], ⟨areaIndex (3, 7, 9), false, ((mkRat (256907) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [94, 142, 37, 140, 23, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (127289) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [150, 38, 120, 37, 46, 144], ⟨areaIndex (0, 3, 8), false, ((mkRat (89023) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 20, 149], ⟨areaIndex (1, 2, 9), true, ((mkRat (146997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 113, 44, 40, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (205359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 152, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (302569) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 4, 143, 154, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (15451) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 28, 9, 138], ⟨areaIndex (1, 3, 4), true, ((mkRat (169991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [153, 16, 149, 147, 128], ⟨areaIndex (2, 6, 9), true, ((mkRat (589) 6250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [157, 18, 36, 3, 28, 77, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (162739) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [133, 18, 30, 77, 159, 17, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (16179) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [132, 16, 23, 147, 20, 131, 128], ⟨areaIndex (2, 3, 6), true, ((mkRat (8607) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [35, 156, 76, 23, 77, 26, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (224017) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 125, 157, 134], ⟨areaIndex (0, 1, 9), true, ((mkRat (165333) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 36, 38, 9, 18, 135, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (157037) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 148, 37, 144], ⟨areaIndex (4, 7, 8), true, ((mkRat (35047) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [157, 38, 35, 30, 27, 160, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (102817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [30, 97, 164], ⟨areaIndex (0, 1, 9), false, ((mkRat (142969) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [135, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (428621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 138], ⟨areaIndex (0, 3, 9), true, ((mkRat (471561) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [161, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (17907) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [158, 20, 149], ⟨areaIndex (1, 2, 9), true, ((mkRat (147617) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [160, 159, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (385171) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [56, 37, 165], ⟨areaIndex (3, 4, 8), false, ((mkRat (269593) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 160, 166], ⟨areaIndex (3, 4, 8), true, ((mkRat (325249) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 160, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (39429) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 23, 141, 156, 148, 28, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (116001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [97, 30, 164, 163, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (283961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [97, 30, 164, 163, 154, 52], ⟨areaIndex (1, 2, 9), false, ((mkRat (261109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [97, 30, 164, 163, 146, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (79877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [167, 149, 16, 156, 147, 171], ⟨areaIndex (2, 6, 9), true, ((mkRat (47343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [167, 149, 16, 156, 168, 172, 160], ⟨areaIndex (3, 6, 8), true, ((mkRat (711) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [177, 176, 16, 12, 9, 169], ⟨areaIndex (0, 3, 6), true, ((mkRat (29061) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [177, 176, 16, 12, 17, 165, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (53233) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 179, 30, 171, 39, 5, 152], ⟨areaIndex (0, 3, 9), false, ((mkRat (719947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, true⟩, [178, 180, 149, 20, 21, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (2001) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [151, 160, 30, 159, 27, 35, 165], ⟨areaIndex (4, 7, 9), true, ((mkRat (25231) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [56, 186, 175, 36, 5, 6, 114], ⟨areaIndex (0, 2, 9), true, ((mkRat (248197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 186, 175, 36, 9, 76], ⟨areaIndex (0, 4, 9), true, ((mkRat (321209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [56, 186, 175, 36, 23, 26, 162], ⟨areaIndex (1, 6, 9), true, ((mkRat (10809) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [56, 186, 175, 36, 56], ⟨areaIndex (3, 7, 9), false, ((mkRat (512573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [94, 183, 37, 181, 23, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (635853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [190, 38, 160, 37, 46, 184], ⟨areaIndex (0, 3, 8), false, ((mkRat (355641) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [180, 20, 189], ⟨areaIndex (1, 2, 9), true, ((mkRat (9243) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 155, 44, 40, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (102877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 192, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (302681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 14, 6, 168, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (121063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 4, 185, 194, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (24869) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 28, 9, 177], ⟨areaIndex (1, 3, 4), true, ((mkRat (2664) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [193, 16, 189, 187, 167], ⟨areaIndex (2, 6, 9), true, ((mkRat (95011) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [198, 18, 36, 3, 28, 77, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (16279) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [172, 18, 30, 77, 200, 17, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [170, 16, 23, 187, 20, 169, 167], ⟨areaIndex (2, 3, 6), true, ((mkRat (17529) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [35, 197, 76, 23, 77, 26, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (112267) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 164, 198, 173], ⟨areaIndex (0, 1, 9), true, ((mkRat (166451) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 36, 38, 9, 18, 174, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (78693) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 188, 37, 184], ⟨areaIndex (4, 7, 8), true, ((mkRat (175987) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [198, 38, 35, 30, 27, 201, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (102899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [30, 97, 205], ⟨areaIndex (0, 1, 9), false, ((mkRat (571527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [174, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (431653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 184], ⟨areaIndex (0, 4, 9), true, ((mkRat (40153) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 177], ⟨areaIndex (0, 3, 9), true, ((mkRat (473249) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [202, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (36129) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [199, 20, 189], ⟨areaIndex (1, 2, 9), true, ((mkRat (296101) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [201, 200, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (385507) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [56, 37, 206], ⟨areaIndex (3, 4, 8), false, ((mkRat (269217) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 201, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (20351) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 201, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (315717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 23, 182, 197, 210, 28, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (2323) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [97, 30, 205, 204, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (22701) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [97, 30, 205, 204, 194, 52], ⟨areaIndex (1, 2, 9), false, ((mkRat (6523) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [97, 30, 205, 204, 196, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (5009) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [208, 189, 16, 197, 187, 213], ⟨areaIndex (2, 6, 9), true, ((mkRat (47561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [208, 189, 16, 197, 209, 214, 201], ⟨areaIndex (3, 6, 8), true, ((mkRat (228443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [219, 218, 16, 12, 9, 211], ⟨areaIndex (0, 3, 6), true, ((mkRat (232927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [219, 218, 16, 12, 17, 206, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (106599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 221, 30, 213, 39, 5, 192], ⟨areaIndex (0, 3, 9), false, ((mkRat (35969) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, true⟩, [220, 222, 189, 20, 21, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (160323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [191, 201, 30, 200, 27, 35, 206], ⟨areaIndex (4, 7, 9), true, ((mkRat (50537) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [56, 228, 217, 36, 5, 6, 114], ⟨areaIndex (0, 2, 9), true, ((mkRat (62077) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [56, 228, 217, 36, 9, 76], ⟨areaIndex (0, 4, 9), true, ((mkRat (321561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [56, 228, 217, 36, 23, 26, 203], ⟨areaIndex (1, 6, 9), true, ((mkRat (2163) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [56, 228, 217, 36, 56], ⟨areaIndex (3, 7, 9), false, ((mkRat (512273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [94, 225, 37, 223, 23, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (317843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [232, 38, 201, 37, 46, 226], ⟨areaIndex (0, 3, 8), false, ((mkRat (711061) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [222, 20, 231], ⟨areaIndex (1, 2, 9), true, ((mkRat (18517) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 195, 44, 40, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (205847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 234, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (605417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 14, 6, 209, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (243377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 4, 227, 236, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (31107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 28, 9, 219], ⟨areaIndex (1, 3, 4), true, ((mkRat (21327) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [235, 16, 231, 229, 208], ⟨areaIndex (2, 6, 9), true, ((mkRat (95197) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [240, 18, 36, 3, 28, 77, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (81401) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [214, 18, 30, 77, 242, 17, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (16219) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [212, 16, 23, 229, 20, 211, 208], ⟨areaIndex (2, 3, 6), true, ((mkRat (88101) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [35, 239, 76, 23, 77, 26, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (14037) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 205, 240, 215], ⟨areaIndex (0, 1, 9), true, ((mkRat (41689) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 36, 38, 9, 18, 216, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (39357) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 230, 37, 226], ⟨areaIndex (4, 7, 8), true, ((mkRat (176171) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [240, 38, 35, 30, 27, 243, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (20583) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [30, 97, 247], ⟨areaIndex (0, 1, 9), false, ((mkRat (114297) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [216, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (21601) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 226], ⟨areaIndex (0, 4, 9), true, ((mkRat (321791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 219], ⟨areaIndex (0, 3, 9), true, ((mkRat (236823) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [244, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (181101) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [241, 20, 231], ⟨areaIndex (1, 2, 9), true, ((mkRat (296347) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [243, 242, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (192777) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [56, 37, 248], ⟨areaIndex (3, 4, 8), false, ((mkRat (2153) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 243, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (325667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 243, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (39469) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 23, 224, 239, 252, 28, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (7263) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [97, 30, 247, 246, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (567477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [97, 30, 247, 246, 236, 52], ⟨areaIndex (1, 2, 9), false, ((mkRat (52179) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [97, 30, 247, 246, 238, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (80233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [250, 231, 16, 239, 229, 255], ⟨areaIndex (2, 6, 9), true, ((mkRat (5951) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [250, 231, 16, 239, 251, 256, 243], ⟨areaIndex (3, 6, 8), true, ((mkRat (114291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [261, 260, 16, 12, 9, 253], ⟨areaIndex (0, 3, 6), true, ((mkRat (58253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [261, 260, 16, 12, 17, 248, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (10663) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 263, 30, 255, 39, 5, 234], ⟨areaIndex (0, 3, 9), false, ((mkRat (11238) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, true⟩, [262, 264, 231, 20, 21, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (160419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [233, 243, 30, 242, 27, 35, 248], ⟨areaIndex (4, 7, 9), true, ((mkRat (8089) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [56, 270, 259, 36, 5, 6, 114], ⟨areaIndex (0, 2, 9), true, ((mkRat (124161) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [56, 270, 259, 36, 23, 26, 245], ⟨areaIndex (1, 6, 9), true, ((mkRat (27039) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [56, 270, 259, 36, 56], ⟨areaIndex (3, 7, 9), false, ((mkRat (128049) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [94, 267, 37, 265, 23, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (635647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [273, 38, 243, 37, 46, 268], ⟨areaIndex (0, 3, 8), false, ((mkRat (177751) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [264, 20, 272], ⟨areaIndex (1, 2, 9), true, ((mkRat (74093) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 237, 44, 40, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (205869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 275, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (605431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 14, 6, 251, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (243529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 4, 269, 277, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (124457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 28, 9, 261], ⟨areaIndex (1, 3, 4), true, ((mkRat (17063) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [276, 16, 272, 271, 250], ⟨areaIndex (2, 6, 9), true, ((mkRat (3809) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [281, 18, 36, 3, 28, 77, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (40701) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [256, 18, 30, 77, 283, 17, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (129757) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [254, 16, 23, 271, 20, 253, 250], ⟨areaIndex (2, 3, 6), true, ((mkRat (176431) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [35, 280, 76, 23, 77, 26, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (224613) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 247, 281, 257], ⟨areaIndex (0, 1, 9), true, ((mkRat (333643) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 36, 38, 9, 18, 258, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (78717) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 252, 37, 268], ⟨areaIndex (4, 7, 8), true, ((mkRat (176237) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [281, 38, 35, 30, 27, 284, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (102917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [30, 97, 288], ⟨areaIndex (0, 1, 9), false, ((mkRat (571479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [258, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (432071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 268], ⟨areaIndex (0, 4, 9), true, ((mkRat (321939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 261], ⟨areaIndex (0, 3, 9), true, ((mkRat (236847) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [285, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (362431) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [282, 20, 272], ⟨areaIndex (1, 2, 9), true, ((mkRat (296381) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [284, 283, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (385561) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [56, 37, 289], ⟨areaIndex (3, 4, 8), false, ((mkRat (67273) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 284, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (162837) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 284, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (315757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 23, 266, 280, 293, 28, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (116223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [97, 30, 288, 287, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (567471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [97, 30, 288, 287, 277, 52], ⟨areaIndex (1, 2, 9), false, ((mkRat (260891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [97, 30, 288, 287, 279, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (20061) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [291, 272, 16, 280, 271, 296], ⟨areaIndex (2, 6, 9), true, ((mkRat (23807) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [291, 272, 16, 280, 292, 297, 284], ⟨areaIndex (3, 6, 8), true, ((mkRat (1143) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [302, 301, 16, 12, 9, 294], ⟨areaIndex (0, 3, 6), true, ((mkRat (116511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [302, 301, 16, 12, 17, 289, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (106641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 304, 30, 296, 39, 5, 275], ⟨areaIndex (0, 3, 9), false, ((mkRat (359601) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, true⟩, [303, 305, 272, 20, 21, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (160429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [274, 284, 30, 283, 27, 35, 289], ⟨areaIndex (4, 7, 9), true, ((mkRat (202249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [56, 311, 300, 36, 5, 6, 114], ⟨areaIndex (0, 2, 9), true, ((mkRat (62081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [56, 311, 300, 36, 23, 26, 286], ⟨areaIndex (1, 6, 9), true, ((mkRat (108159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [56, 311, 300, 36, 56], ⟨areaIndex (3, 7, 9), false, ((mkRat (128043) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [94, 308, 37, 306, 23, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (635633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [314, 38, 284, 37, 46, 309], ⟨areaIndex (0, 3, 8), false, ((mkRat (71099) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [305, 20, 313], ⟨areaIndex (1, 2, 9), true, ((mkRat (296387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 278, 44, 40, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (1647) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 316, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (302717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 14, 6, 292, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (4871) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 4, 310, 318, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (124461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [31, 281, 35, 295, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (14879) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 28, 9, 302], ⟨areaIndex (1, 3, 4), true, ((mkRat (21329) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [317, 16, 313, 312, 291], ⟨areaIndex (2, 6, 9), true, ((mkRat (9523) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [297, 18, 30, 77, 283, 17, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (64879) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [295, 16, 23, 312, 20, 294, 291], ⟨areaIndex (2, 3, 6), true, ((mkRat (88239) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 36, 30, 9, 288, 323, 298], ⟨areaIndex (0, 1, 9), true, ((mkRat (333687) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 36, 38, 9, 18, 299, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (31487) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 293, 37, 309], ⟨areaIndex (4, 7, 8), true, ((mkRat (176263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [30, 97, 328], ⟨areaIndex (0, 1, 9), false, ((mkRat (285739) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [299, 9, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (216039) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 309], ⟨areaIndex (0, 4, 9), true, ((mkRat (321969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 302], ⟨areaIndex (0, 3, 9), true, ((mkRat (4737) 10000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [326, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (181239) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [324, 20, 313], ⟨areaIndex (1, 2, 9), true, ((mkRat (296389) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [325, 283, 30], ⟨areaIndex (1, 3, 8), true, ((mkRat (192781) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [322, 55, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (93013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 325, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (13027) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [37, 325, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (157879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 23, 307, 321, 332, 28, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (58113) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [97, 30, 328, 327, 1, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (567469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [97, 30, 328, 327, 318, 52], ⟨areaIndex (1, 2, 9), false, ((mkRat (26089) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [97, 30, 328, 327, 320, 21], ⟨areaIndex (2, 8, 9), true, ((mkRat (160491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [330, 313, 16, 321, 312, 335], ⟨areaIndex (2, 6, 9), true, ((mkRat (95231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [330, 313, 16, 321, 331, 336, 325], ⟨areaIndex (3, 6, 8), true, ((mkRat (57151) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [341, 340, 16, 12, 76, 18], ⟨areaIndex (0, 6, 7), true, ((mkRat (135009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [341, 340, 16, 12, 77, 35, 339], ⟨areaIndex (3, 6, 7), true, ((mkRat (462753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, true⟩, [341, 340, 16, 12, 17, 329, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (21329) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 343, 30, 335, 39, 5, 316], ⟨areaIndex (0, 3, 9), false, ((mkRat (359597) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, true⟩, [342, 344, 313, 20, 21, 30], ⟨areaIndex (1, 6, 8), true, ((mkRat (80217) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [315, 325, 30, 283, 27, 35, 329], ⟨areaIndex (4, 7, 9), true, ((mkRat (101129) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [56, 351, 339, 36, 56], ⟨areaIndex (3, 7, 9), false, ((mkRat (512163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 1, 3, true⟩, [94, 348, 37, 345, 23, 53], ⟨areaIndex (1, 3, 8), false, ((mkRat (158907) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [352, 38, 325, 37, 46, 349], ⟨areaIndex (0, 3, 8), false, ((mkRat (142197) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [344, 20, 313], ⟨areaIndex (1, 2, 9), true, ((mkRat (29639) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [6, 319, 44, 40, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (51469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 4, 354, 40, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (151359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 6, 8⟩), [20, 4, 350, 356, 52], ⟨areaIndex (0, 1, 6), true, ((mkRat (124463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [337, 323, 35, 334, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (297619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 28, 9, 341], ⟨areaIndex (1, 3, 4), true, ((mkRat (170633) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [334, 16, 23, 312, 20, 333, 330], ⟨areaIndex (2, 3, 6), true, ((mkRat (176487) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 332, 37, 349], ⟨areaIndex (4, 7, 8), true, ((mkRat (176269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 349], ⟨areaIndex (0, 4, 9), true, ((mkRat (321977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 9, 341], ⟨areaIndex (0, 3, 9), true, ((mkRat (236851) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [361, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (362487) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [359, 55, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (23263) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 0, 3, true⟩, [52, 343, 30, 355, 39, 5, 354], ⟨areaIndex (0, 3, 9), false, ((mkRat (89899) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [353, 325, 30, 283, 27, 35, 362], ⟨areaIndex (4, 7, 9), true, ((mkRat (202261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [366, 360, 35, 365, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (148817) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [365, 16, 23, 312, 20, 364, 330], ⟨areaIndex (2, 3, 6), true, ((mkRat (176489) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 38, 36, 17, 363, 37, 367], ⟨areaIndex (4, 7, 8), true, ((mkRat (176271) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [370, 20, 23], ⟨areaIndex (1, 2, 3), true, ((mkRat (362489) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [369, 55, 35], ⟨areaIndex (2, 3, 7), true, ((mkRat (93067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [373, 360, 35, 372, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (148819) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [374, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (112599) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 375 (0, 2, 4) true, [((mkRat (112599) 125000), []), (-1, [1])]⟩,
    ⟨.endpoint 357 (0, 1, 3) false, [((mkRat (-151359) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 3 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 374 (2, 3, 4) true, [((mkRat (351181) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 372 (1, 2, 3) true, [((mkRat (-362489) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 347 (3, 6, 7) false, [((mkRat (-462753) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 95 (4, 6, 7) true, [((mkRat (-124609) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 358 (0, 1, 6) false, [((mkRat (-124463) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 371 (4, 7, 8) false, [((mkRat (-176271) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 338 (3, 4, 8) false, [((mkRat (-53027) 40000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 339 (3, 7, 9) true, [((mkRat (-157879) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 368 (4, 7, 9) false, [((mkRat (-202261) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 346 (0, 6, 7) false, [((mkRat (-135009) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 16 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 30 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 21 (1, 2, 8) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 350 (1, 6, 8) true, [((mkRat (-80217) 500000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 313 (1, 6, 9) true, [((mkRat (-108159) 1000000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.relation (.quad (1, 2, 9, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 35 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 27 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 20 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 38 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 23 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 1, false, ((mkRat (112599) 125000))⟩,
    ⟨1, 0, true, ((mkRat (151359) 250000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 1, false, ((mkRat (109937) 125000))⟩,
    ⟨4, 1, false, ((mkRat (12568) 15625))⟩,
    ⟨5, 6, false, ((mkRat (485009) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (14453) 20000))⟩,
    ⟨7, 6, true, ((mkRat (67879) 500000))⟩,
    ⟨8, 11, false, ((mkRat (803831) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (70921) 125000))⟩,
    ⟨10, 0, true, ((mkRat (387059) 500000))⟩,
    ⟨10, 10, true, ((mkRat (37849) 50000))⟩,
    ⟨11, 12, false, ((mkRat (324299) 500000))⟩,
    ⟨12, 13, false, ((mkRat (193727) 250000))⟩,
    ⟨13, 12, true, ((mkRat (430023) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (278167) 500000))⟩,
    ⟨14, 7, true, ((mkRat (25363) 100000))⟩,
    ⟨15, 7, true, ((mkRat (32479) 125000))⟩,
    ⟨16, 13, false, ((mkRat (758877) 1000000))⟩,
    ⟨17, 10, true, ((mkRat (201829) 250000))⟩,
    ⟨17, 11, true, ((mkRat (603669) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (360369) 500000))⟩,
    ⟨19, 7, false, ((mkRat (179247) 250000))⟩,
    ⟨20, 12, true, ((mkRat (112939) 250000))⟩,
    ⟨21, 2, true, ((mkRat (115621) 1000000))⟩,
    ⟨22, 3, false, ((mkRat (215269) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (221541) 250000))⟩,
    ⟨22, 9, true, ((mkRat (887961) 1000000))⟩,
    ⟨23, 0, false, ((mkRat (912223) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (37571) 250000))⟩,
    ⟨5, 6, false, ((mkRat (476749) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (447421) 500000))⟩,
    ⟨10, 0, true, ((mkRat (155111) 200000))⟩,
    ⟨11, 12, false, ((mkRat (642961) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (14263) 25000))⟩,
    ⟨26, 11, false, ((mkRat (12414) 15625))⟩,
    ⟨14, 7, true, ((mkRat (53691) 200000))⟩,
    ⟨15, 7, true, ((mkRat (55599) 200000))⟩,
    ⟨27, 7, false, ((mkRat (143269) 200000))⟩,
    ⟨16, 13, false, ((mkRat (748861) 1000000))⟩,
    ⟨17, 10, true, ((mkRat (406749) 500000))⟩,
    ⟨17, 11, true, ((mkRat (38303) 62500))⟩,
    ⟨18, 7, false, ((mkRat (178291) 250000))⟩,
    ⟨19, 7, false, ((mkRat (35291) 50000))⟩,
    ⟨20, 12, true, ((mkRat (227079) 500000))⟩,
    ⟨28, 3, true, ((mkRat (25487) 250000))⟩,
    ⟨4, 1, false, ((mkRat (200761) 250000))⟩,
    ⟨22, 2, false, ((mkRat (227217) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (886679) 1000000))⟩,
    ⟨22, 9, true, ((mkRat (222101) 250000))⟩,
    ⟨23, 0, false, ((mkRat (456051) 500000))⟩,
    ⟨24, 6, true, ((mkRat (31329) 200000))⟩,
    ⟨13, 12, true, ((mkRat (28883) 62500))⟩,
    ⟨13, 13, true, ((mkRat (570781) 1000000))⟩,
    ⟨26, 11, false, ((mkRat (394599) 500000))⟩,
    ⟨15, 7, true, ((mkRat (283703) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (372351) 500000))⟩,
    ⟨17, 10, true, ((mkRat (203981) 250000))⟩,
    ⟨17, 11, true, ((mkRat (9578) 15625))⟩,
    ⟨19, 7, false, ((mkRat (703099) 1000000))⟩],
    [((mkRat (155111) 200000), (mkRat (456051) 500000)), ((mkRat (408503) 1000000), (mkRat (200761) 250000)), ((mkRat (115621) 1000000), (mkRat (227217) 1000000)), ((mkRat (25487) 250000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31329) 200000), (mkRat (476749) 1000000)), ((mkRat (283703) 1000000), (mkRat (703099) 1000000)), ((mkRat (886679) 1000000), 1), ((mkRat (222101) 250000), 1), ((mkRat (203981) 250000), (mkRat (447421) 500000)), ((mkRat (9578) 15625), (mkRat (394599) 500000)), ((mkRat (28883) 62500), (mkRat (642961) 1000000)), ((mkRat (570781) 1000000), (mkRat (372351) 500000))]⟩⟩

def mmmm_node_rmmmmpmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-175377522467) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-204834342643) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-424689330463) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-5289581369) 1000000000000)),
    .box (0, 4, 8) false ((mkRat (-323017067869) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-150908372581) 500000000000)),
    .box (0, 8, 9) true ((mkRat (20854809317) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-31390543503) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-36853022983) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-12985205437) 50000000000)),
    .box (1, 3, 9) true ((mkRat (310205809) 12500000000)),
    .box (1, 6, 7) true ((mkRat (-81922445229) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (18383158343) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (13227661409) 200000000000)),
    .box (1, 7, 8) false ((mkRat (-19608301869) 250000000000)),
    .box (2, 4, 8) false ((mkRat (-116619179) 312500000)),
    .box (2, 4, 9) false ((mkRat (217007909) 40000000000)),
    .box (2, 6, 7) false ((mkRat (-2106686429) 31250000000)),
    .box (2, 6, 8) false ((mkRat (-12345390651) 200000000000)),
    .box (2, 6, 9) false ((mkRat (53454712289) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-1202367983) 31250000000)),
    .box (2, 8, 9) true ((mkRat (-47514381117) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-114258699493) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (9728130207) 125000000000)),
    .box (4, 6, 8) true ((mkRat (-8366150371) 125000000000)),
    .box (4, 6, 9) true ((mkRat (53933908239) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (5940130257) 100000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (63363308833) 200000000000))),
    (.floor (0, 1, 3) false, ((mkRat (155111) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (4480071013) 12500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (90728924803) 250000000000))),
    (.floor (0, 2, 9) true, ((mkRat (233165750843) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (951087223627) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (661187) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (204834342643) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (424689330463) 1000000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (7886032799) 50000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 6) true, ((mkRat (93603562263) 1000000000000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (456051) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (456051) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (204046794471) 250000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (293223007011) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247053167573) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (897481287341) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (43204393657) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (56839311813) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (6502724153) 7812500000))),
    (.cap (0, 4, 9) false .box, ((mkRat (146192754653) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (126464884569) 200000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (191495131293) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (884379) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (151044915107) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (198554582427) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (29730168843) 62500000000)))], #[⟨.relation (.fan (1, 2, 3) 6), [28, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (279603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [10, 16, 13, 14, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (109399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [19, 1, 22, 0, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (80331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [31, 1, 21, 12, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (35543) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [30, 2, 24, 10, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (168229) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [55, 18, 32, 3, 26, 11, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (155787) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [54, 18, 27, 11, 56, 17, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (28073) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [51, 16, 22, 9, 19, 13, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (18583) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [17, 56, 34, 1, 18, 54, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (127839) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 53, 15, 22, 11, 23, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (48073) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [10, 27, 32, 4, 13, 25, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (63719) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 32, 27, 10, 59, 55, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (297553) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 32, 34, 10, 18, 62, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (157101) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 9), [1, 34, 56, 17, 5, 33, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (43379) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [10, 34, 32, 17, 61, 33, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (5729) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 10, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (149521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [30, 10, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (367829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [62, 10, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (416291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (22051) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (114829) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [58, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (41833) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [57, 56, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (361079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 57, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (74573) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [35, 22, 52, 53, 69, 26, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (119491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [37, 27, 63, 5, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (111879) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [37, 27, 63, 5, 1, 48], ⟨areaIndex (1, 3, 9), false, ((mkRat (165337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [37, 27, 63, 5, 68, 72], ⟨areaIndex (3, 8, 9), true, ((mkRat (23387) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [47, 33, 64, 72, 35, 36], ⟨areaIndex (0, 1, 8), false, ((mkRat (816187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [48, 77, 27, 56, 24, 30, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (208801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [49, 79, 73, 32, 6, 7, 8], ⟨areaIndex (0, 2, 9), true, ((mkRat (121551) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [49, 79, 73, 32, 22, 23, 60], ⟨areaIndex (1, 6, 9), true, ((mkRat (22051) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [50, 34, 77, 33, 47, 76], ⟨areaIndex (1, 3, 8), false, ((mkRat (301611) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [78, 27, 63], ⟨areaIndex (0, 1, 9), false, ((mkRat (283043) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [81, 53, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (363917) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [29, 19, 81], ⟨areaIndex (1, 2, 9), true, ((mkRat (59251) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [77, 56, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (182861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 66, 7, 67, 39], ⟨areaIndex (0, 2, 7), true, ((mkRat (374459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 2, 26, 10, 75], ⟨areaIndex (1, 3, 4), true, ((mkRat (8679) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [85, 16, 81, 80, 83], ⟨areaIndex (2, 6, 9), true, ((mkRat (48009) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [88, 18, 32, 3, 26, 67, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (3279) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [86, 18, 27, 67, 90, 17, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (25803) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [71, 16, 22, 80, 19, 70, 83], ⟨areaIndex (2, 3, 6), true, ((mkRat (85189) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [30, 53, 66, 22, 67, 23, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (126209) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 32, 27, 10, 63, 88, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (79609) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 32, 34, 10, 18, 94, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (79773) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [10, 34, 32, 17, 69, 33, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (46983) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [88, 34, 30, 27, 24, 91, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (131) 1250))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 78, 95], ⟨areaIndex (0, 1, 9), false, ((mkRat (563641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (121173) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [92, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (178189) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [89, 19, 81], ⟨areaIndex (1, 2, 9), true, ((mkRat (299273) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [91, 90, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (77193) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 91, 97], ⟨areaIndex (3, 4, 8), true, ((mkRat (65363) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 91, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (63003) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [78, 27, 95, 84, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (556623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [78, 27, 95, 84, 1, 82], ⟨areaIndex (1, 3, 9), false, ((mkRat (164101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [98, 81, 16, 53, 80, 101], ⟨areaIndex (2, 6, 9), true, ((mkRat (96933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [82, 91, 27, 90, 24, 30, 96], ⟨areaIndex (4, 7, 9), true, ((mkRat (211459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [49, 108, 104, 32, 6, 7, 87], ⟨areaIndex (0, 2, 9), true, ((mkRat (251097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [49, 108, 104, 32, 22, 23, 93], ⟨areaIndex (1, 6, 9), true, ((mkRat (111667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [50, 34, 91, 33, 47, 106], ⟨areaIndex (1, 3, 8), false, ((mkRat (602739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [110, 53, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (365329) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [107, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (377) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 2, 26, 10, 105], ⟨areaIndex (1, 3, 4), true, ((mkRat (34889) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [113, 16, 110, 109, 98], ⟨areaIndex (2, 6, 9), true, ((mkRat (9951) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [114, 18, 32, 3, 26, 67, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (82019) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [102, 18, 27, 67, 116, 17, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (8193) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [100, 16, 22, 109, 19, 99, 98], ⟨areaIndex (2, 3, 6), true, ((mkRat (90103) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 32, 34, 10, 18, 103, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (160527) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [114, 34, 30, 27, 24, 117, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (105109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 78, 119], ⟨areaIndex (0, 1, 9), false, ((mkRat (28133) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 105], ⟨areaIndex (0, 3, 9), true, ((mkRat (60933) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [118, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (183103) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [115, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (304177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [117, 116, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (194063) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 117, 120], ⟨areaIndex (3, 4, 8), true, ((mkRat (329197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 117, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (9909) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [78, 27, 119, 112, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (555511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [78, 27, 119, 112, 1, 111], ⟨areaIndex (1, 3, 9), false, ((mkRat (40893) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [121, 110, 16, 53, 109, 124], ⟨areaIndex (2, 6, 9), true, ((mkRat (100109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [111, 117, 27, 116, 24, 30, 96], ⟨areaIndex (4, 7, 9), true, ((mkRat (211567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [49, 131, 127, 32, 6, 7, 87], ⟨areaIndex (0, 2, 9), true, ((mkRat (3149) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [50, 34, 117, 33, 47, 129], ⟨areaIndex (1, 3, 8), false, ((mkRat (150633) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [130, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (38097) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 2, 26, 10, 128], ⟨areaIndex (1, 3, 4), true, ((mkRat (87397) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [134, 16, 110, 132, 121], ⟨areaIndex (2, 6, 9), true, ((mkRat (25093) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [135, 18, 32, 3, 26, 67, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (82037) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [125, 18, 27, 67, 137, 17, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (8207) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [123, 16, 22, 132, 19, 122, 121], ⟨areaIndex (2, 3, 6), true, ((mkRat (91369) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 32, 34, 10, 18, 126, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (80403) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [135, 34, 30, 27, 24, 138, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (105169) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 78, 140], ⟨areaIndex (0, 1, 9), false, ((mkRat (562381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 128], ⟨areaIndex (0, 3, 9), true, ((mkRat (7634) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [139, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (184369) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [136, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (305039) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [138, 137, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (194193) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 138, 141], ⟨areaIndex (3, 4, 8), true, ((mkRat (329481) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 138, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (4958) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [78, 27, 140, 112, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (111039) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [78, 27, 140, 112, 1, 133], ⟨areaIndex (1, 3, 9), false, ((mkRat (81699) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [142, 110, 16, 53, 132, 145], ⟨areaIndex (2, 6, 9), true, ((mkRat (20093) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [133, 138, 27, 137, 24, 30, 96], ⟨areaIndex (4, 7, 9), true, ((mkRat (105807) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [49, 152, 148, 32, 6, 7, 87], ⟨areaIndex (0, 2, 9), true, ((mkRat (252009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [50, 34, 138, 33, 47, 150], ⟨areaIndex (1, 3, 8), false, ((mkRat (18827) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [151, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (76283) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 2, 26, 10, 149], ⟨areaIndex (1, 3, 4), true, ((mkRat (174893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [155, 16, 110, 153, 142], ⟨areaIndex (2, 6, 9), true, ((mkRat (50249) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [156, 18, 32, 3, 26, 67, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (41021) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [146, 18, 27, 67, 158, 17, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (6567) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [144, 16, 22, 153, 19, 143, 142], ⟨areaIndex (2, 3, 6), true, ((mkRat (91723) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 32, 34, 10, 18, 147, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (160839) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [156, 34, 30, 27, 24, 159, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (105183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 78, 161], ⟨areaIndex (0, 1, 9), false, ((mkRat (140587) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 149], ⟨areaIndex (0, 3, 9), true, ((mkRat (122223) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [160, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (184723) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [157, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (61033) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [159, 158, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (48553) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 159, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (329523) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 159, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (15867) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [78, 27, 161, 112, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (555157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [78, 27, 161, 112, 1, 154], ⟨areaIndex (1, 3, 9), false, ((mkRat (81681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [163, 110, 16, 53, 153, 166], ⟨areaIndex (2, 6, 9), true, ((mkRat (100509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [154, 159, 27, 158, 24, 30, 96], ⟨areaIndex (4, 7, 9), true, ((mkRat (211629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [49, 173, 169, 32, 6, 7, 87], ⟨areaIndex (0, 2, 9), true, ((mkRat (252021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [50, 34, 159, 33, 47, 171], ⟨areaIndex (1, 3, 8), false, ((mkRat (12049) 20000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [172, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (38147) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 2, 26, 10, 170], ⟨areaIndex (1, 3, 4), true, ((mkRat (34981) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 2, 6⟩), [176, 16, 110, 174, 163], ⟨areaIndex (2, 6, 9), true, ((mkRat (100513) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [177, 18, 32, 3, 26, 67, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (32817) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [167, 18, 27, 67, 179, 17, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (8209) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [165, 16, 22, 174, 19, 164, 163], ⟨areaIndex (2, 3, 6), true, ((mkRat (45907) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 32, 34, 10, 18, 168, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (40211) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [177, 34, 30, 27, 24, 180, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (3287) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 78, 182], ⟨areaIndex (0, 1, 9), false, ((mkRat (562343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 170], ⟨areaIndex (0, 3, 9), true, ((mkRat (48893) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [181, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (92407) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [178, 19, 110], ⟨areaIndex (1, 2, 9), true, ((mkRat (15259) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 180, 183], ⟨areaIndex (3, 4, 8), true, ((mkRat (41191) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [33, 180, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (9917) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [78, 27, 182, 112, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (555151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 2, true⟩, [78, 27, 182, 112, 0, 46], ⟨areaIndex (1, 2, 9), false, ((mkRat (122913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 7, false⟩, [184, 110, 16, 53, 3, 18], ⟨areaIndex (0, 6, 7), true, ((mkRat (141343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 9, false⟩, [184, 110, 16, 53, 174, 187], ⟨areaIndex (2, 6, 9), true, ((mkRat (20103) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [190, 74, 16, 14, 67, 30, 189], ⟨areaIndex (3, 6, 7), true, ((mkRat (5881) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 1, 8, true⟩, [191, 193, 110, 19, 20, 27], ⟨areaIndex (1, 6, 8), true, ((mkRat (175217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [175, 180, 27, 179, 24, 30, 96], ⟨areaIndex (4, 7, 9), true, ((mkRat (13227) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [49, 196, 189, 32, 6, 7, 87], ⟨areaIndex (0, 2, 9), true, ((mkRat (126011) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [186, 16, 22, 197, 19, 185, 184], ⟨areaIndex (2, 3, 6), true, ((mkRat (183667) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [17, 32, 34, 10, 18, 188, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (32169) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [27, 78, 199], ⟨areaIndex (0, 1, 9), false, ((mkRat (281171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 190], ⟨areaIndex (0, 3, 9), true, ((mkRat (61117) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [198, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (369667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [78, 27, 199, 112, 2, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (11103) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 1, false⟩, [200, 110, 16, 53, 200], ⟨areaIndex (0, 1, 6), false, ((mkRat (14307) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 8, false⟩, [200, 110, 16, 53, 4, 199], ⟨areaIndex (0, 6, 8), true, ((mkRat (160727) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [202, 16, 22, 197, 19, 201, 200], ⟨areaIndex (2, 3, 6), true, ((mkRat (91837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 10, 203], ⟨areaIndex (0, 3, 9), true, ((mkRat (488937) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [206, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (184837) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [208, 16, 22, 197, 19, 207, 200], ⟨areaIndex (2, 3, 6), true, ((mkRat (45919) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [209, 19, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (92419) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 210 (1, 2, 3) true, [((mkRat (-92419) 250000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 30 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 24 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 19 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 194 (3, 6, 7) false, [((mkRat (-5881) 12500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 53 (0, 1, 6) false, [((mkRat (-80331) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 204 (0, 1, 6) false, [((mkRat (14307) 40000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 189 (3, 7, 9) true, [((mkRat (-9917) 31250), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 32 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 34 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 192 (0, 6, 7) false, [((mkRat (-141343) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 205 (0, 6, 8) false, [((mkRat (-160727) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 16 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 22 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 27 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 20 (1, 2, 8) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 195 (1, 6, 8) true, [((mkRat (-175217) 1000000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 110 (1, 6, 9) true, [((mkRat (-111667) 1000000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (4093) 10000))⟩,
    ⟨0, 2, true, ((mkRat (115809) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (50981) 500000))⟩,
    ⟨2, 1, false, ((mkRat (197999) 250000))⟩,
    ⟨3, 2, false, ((mkRat (45441) 200000))⟩,
    ⟨3, 3, false, ((mkRat (107551) 500000))⟩,
    ⟨3, 8, true, ((mkRat (44343) 50000))⟩,
    ⟨3, 9, true, ((mkRat (222151) 250000))⟩,
    ⟨4, 0, false, ((mkRat (456021) 500000))⟩,
    ⟨5, 6, true, ((mkRat (19769) 125000))⟩,
    ⟨6, 6, false, ((mkRat (233949) 500000))⟩,
    ⟨7, 6, true, ((mkRat (44039) 250000))⟩,
    ⟨8, 6, false, ((mkRat (230593) 500000))⟩,
    ⟨9, 10, false, ((mkRat (44741) 50000))⟩,
    ⟨10, 0, true, ((mkRat (387787) 500000))⟩,
    ⟨11, 12, false, ((mkRat (160273) 250000))⟩,
    ⟨12, 12, true, ((mkRat (466439) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (286371) 500000))⟩,
    ⟨13, 11, false, ((mkRat (786883) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (2383) 8000))⟩,
    ⟨15, 7, true, ((mkRat (150147) 500000))⟩,
    ⟨16, 7, true, ((mkRat (7561) 25000))⟩,
    ⟨17, 7, false, ((mkRat (174601) 250000))⟩,
    ⟨18, 13, false, ((mkRat (74287) 100000))⟩,
    ⟨19, 10, true, ((mkRat (817097) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (122739) 200000))⟩,
    ⟨20, 7, false, ((mkRat (691591) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (43211) 62500))⟩,
    ⟨0, 1, true, ((mkRat (409321) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (7339) 62500))⟩,
    ⟨2, 1, false, ((mkRat (197991) 250000))⟩,
    ⟨3, 3, false, ((mkRat (106833) 500000))⟩,
    ⟨3, 8, true, ((mkRat (111037) 125000))⟩,
    ⟨3, 9, true, ((mkRat (890219) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (22789) 25000))⟩,
    ⟨7, 6, true, ((mkRat (176249) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (18447) 40000))⟩,
    ⟨9, 10, false, ((mkRat (894627) 1000000))⟩,
    ⟨10, 0, true, ((mkRat (387871) 500000))⟩,
    ⟨11, 12, false, ((mkRat (128087) 200000))⟩,
    ⟨12, 12, true, ((mkRat (46897) 100000))⟩,
    ⟨12, 13, true, ((mkRat (574357) 1000000))⟩,
    ⟨13, 11, false, ((mkRat (392321) 500000))⟩,
    ⟨16, 7, true, ((mkRat (151639) 500000))⟩,
    ⟨18, 13, false, ((mkRat (29643) 40000))⟩,
    ⟨19, 10, true, ((mkRat (409161) 500000))⟩,
    ⟨19, 11, true, ((mkRat (614711) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (345351) 500000))⟩,
    ⟨21, 7, false, ((mkRat (345141) 500000))⟩,
    ⟨1, 3, true, ((mkRat (51011) 500000))⟩,
    ⟨2, 1, false, ((mkRat (395909) 500000))⟩,
    ⟨3, 2, false, ((mkRat (227153) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (222089) 250000))⟩,
    ⟨3, 9, true, ((mkRat (890271) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (455773) 500000))⟩,
    ⟨8, 6, false, ((mkRat (18443) 40000))⟩,
    ⟨12, 12, true, ((mkRat (235419) 500000))⟩,
    ⟨12, 13, true, ((mkRat (574387) 1000000))⟩,
    ⟨13, 11, false, ((mkRat (24489) 31250))⟩,
    ⟨18, 13, false, ((mkRat (18507) 25000))⟩,
    ⟨19, 10, true, ((mkRat (32751) 40000))⟩,
    ⟨19, 11, true, ((mkRat (76841) 125000))⟩,
    ⟨21, 7, false, ((mkRat (690053) 1000000))⟩],
    [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]⟩⟩

def mmmm_node_rmmmmpmmmStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]

def mmmm_node_rmmmmpmmmStage0Facts0 : List SFact := (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))

def mmmm_node_rmmmmpmmmStage0SignData1 : List SignStep := (mmmm_node_rmmmmpmmmStage0.signs.drop 0).take 8
def mmmm_node_rmmmmpmmmStage0Facts1 : List SFact := mmmm_node_rmmmmpmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage0Facts0
theorem mmmm_node_rmmmmpmmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts0 mmmm_node_rmmmmpmmmStage0SignData1 = some mmmm_node_rmmmmpmmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0SignData2 : List SignStep := (mmmm_node_rmmmmpmmmStage0.signs.drop 8).take 8
def mmmm_node_rmmmmpmmmStage0Facts2 : List SFact := mmmm_node_rmmmmpmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage0Facts1
theorem mmmm_node_rmmmmpmmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts1 mmmm_node_rmmmmpmmmStage0SignData2 = some mmmm_node_rmmmmpmmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0SignData3 : List SignStep := (mmmm_node_rmmmmpmmmStage0.signs.drop 16).take 8
def mmmm_node_rmmmmpmmmStage0Facts3 : List SFact := mmmm_node_rmmmmpmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage0Facts2
theorem mmmm_node_rmmmmpmmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts2 mmmm_node_rmmmmpmmmStage0SignData3 = some mmmm_node_rmmmmpmmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0SignData4 : List SignStep := (mmmm_node_rmmmmpmmmStage0.signs.drop 24).take 3
def mmmm_node_rmmmmpmmmStage0Facts4 : List SFact := mmmm_node_rmmmmpmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage0Facts3
theorem mmmm_node_rmmmmpmmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts3 mmmm_node_rmmmmpmmmStage0SignData4 = some mmmm_node_rmmmmpmmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts0 mmmm_node_rmmmmpmmmStage0.signs = some mmmm_node_rmmmmpmmmStage0Facts4 := by
  let chunks := mmmm_node_rmmmmpmmmStage0SignData1 ++ (mmmm_node_rmmmmpmmmStage0SignData2 ++ (mmmm_node_rmmmmpmmmStage0SignData3 ++ (mmmm_node_rmmmmpmmmStage0SignData4)))
  have hSteps : chunks = mmmm_node_rmmmmpmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts0 steps = some mmmm_node_rmmmmpmmmStage0Facts4)
    hSteps (replaySigns_compose mmmm_node_rmmmmpmmmStage0Signs1_checked (replaySigns_compose mmmm_node_rmmmmpmmmStage0Signs2_checked (replaySigns_compose mmmm_node_rmmmmpmmmStage0Signs3_checked (mmmm_node_rmmmmpmmmStage0Signs4_checked))))

theorem mmmm_node_rmmmmpmmmStage0Seeds0_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds1_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds2_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds3_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds4_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds5_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds6_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds7_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.area.seeds (56,2)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Seeds_checked : mmmm_node_rmmmmpmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmStage0Seeds0_checked, mmmm_node_rmmmmpmmmStage0Seeds1_checked, mmmm_node_rmmmmpmmmStage0Seeds2_checked, mmmm_node_rmmmmpmmmStage0Seeds3_checked, mmmm_node_rmmmmpmmmStage0Seeds4_checked, mmmm_node_rmmmmpmmmStage0Seeds5_checked, mmmm_node_rmmmmpmmmStage0Seeds6_checked, mmmm_node_rmmmmpmmmStage0Seeds7_checked]

def mmmm_node_rmmmmpmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨27, true, ((mkRat (14277588353) 40000000000))⟩,
    ⟨28, true, ((mkRat (110221053951) 500000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨39, true, ((mkRat (1213045977) 3125000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (22365207091) 40000000000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (573) 625))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨17, false, ((mkRat (573) 625))⟩,
    ⟨18, false, ((mkRat (64212099) 78125000))⟩,
    ⟨19, false, ((mkRat (23825913) 39062500))⟩,
    ⟨23, false, ((mkRat (10435923017) 50000000000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (156254347459) 200000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨49, false, ((mkRat (152639775403) 250000000000))⟩,
    ⟨123, false, ((mkRat (31764212129) 50000000000))⟩,
    ⟨128, false, ((mkRat (195984698577) 250000000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨237, false, ((mkRat (13607553367) 25000000000))⟩,
    ⟨247, false, ((mkRat (898567) 1000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (556127816127) 1000000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨13, true, ((mkRat (601869) 1000000))⟩,
    ⟨67, true, ((mkRat (29999) 250000))⟩,
    ⟨36, true, ((mkRat (203551) 1000000))⟩,
    ⟨16, true, ((mkRat (112537) 1000000))⟩,
    ⟨134, true, ((mkRat (167573) 1000000))⟩,
    ⟨178, true, ((mkRat (141637) 1000000))⟩,
    ⟨236, true, ((mkRat (69133) 500000))⟩,
    ⟨139, true, ((mkRat (3077) 20000))⟩,
    ⟨389, true, ((mkRat (109449) 1000000))⟩,
    ⟨89, true, ((mkRat (107091) 1000000))⟩,
    ⟨167, true, ((mkRat (102419) 500000))⟩,
    ⟨19, true, ((mkRat (61377) 200000))⟩,
    ⟨348, true, ((mkRat (4372) 15625))⟩,
    ⟨89, true, ((mkRat (19019) 125000))⟩,
    ⟨478, true, ((mkRat (39287) 250000))⟩,
    ⟨489, true, ((mkRat (100499) 1000000))⟩,
    ⟨19, false, ((mkRat (576763) 1000000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (96553) 250000))⟩,
    ⟨123, true, ((mkRat (162133) 500000))⟩,
    ⟨138, true, ((mkRat (356299) 1000000))⟩,
    ⟨348, true, ((mkRat (75737) 250000))⟩,
    ⟨379, true, ((mkRat (295449) 1000000))⟩,
    ⟨469, true, ((mkRat (111867) 1000000))⟩,
    ⟨49, false, ((mkRat (286739) 500000))⟩,
    ⟨239, true, ((mkRat (135811) 1000000))⟩,
    ⟨289, true, ((mkRat (30683) 200000))⟩,
    ⟨389, true, ((mkRat (109657) 1000000))⟩,
    ⟨236, true, ((mkRat (138643) 1000000))⟩,
    ⟨138, false, ((mkRat (653761) 1000000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨368, true, ((mkRat (194949) 1000000))⟩,
    ⟨678, true, ((mkRat (51701) 500000))⟩,
    ⟨168, true, ((mkRat (76877) 500000))⟩,
    ⟨367, false, ((mkRat (715163) 1000000))⟩,
    ⟨467, true, ((mkRat (124609) 500000))⟩,
    ⟨39, false, ((mkRat (728877) 1000000))⟩,
    ⟨18, false, ((mkRat (821913) 1000000))⟩,
    ⟨479, true, ((mkRat (19359) 100000))⟩,
    ⟨28, true, ((mkRat (228371) 1000000))⟩,
    ⟨29, true, ((mkRat (3732) 15625))⟩,
    ⟨39, true, ((mkRat (215563) 500000))⟩,
    ⟨49, true, ((mkRat (311511) 1000000))⟩,
    ⟨169, true, ((mkRat (105881) 1000000))⟩,
    ⟨379, false, ((mkRat (520831) 1000000))⟩,
    ⟨138, false, ((mkRat (639703) 1000000))⟩,
    ⟨38, false, ((mkRat (716049) 1000000))⟩,
    ⟨19, false, ((mkRat (576761) 1000000))⟩,
    ⟨123, true, ((mkRat (324643) 1000000))⟩,
    ⟨129, true, ((mkRat (291881) 1000000))⟩,
    ⟨138, true, ((mkRat (356507) 1000000))⟩,
    ⟨379, true, ((mkRat (295657) 1000000))⟩,
    ⟨12, true, ((mkRat (40881) 200000))⟩,
    ⟨13, true, ((mkRat (30209) 50000))⟩,
    ⟨27, true, ((mkRat (92577) 250000))⟩,
    ⟨36, true, ((mkRat (111839) 500000))⟩,
    ⟨16, true, ((mkRat (6121) 50000))⟩,
    ⟨39, true, ((mkRat (43137) 100000))⟩,
    ⟨134, true, ((mkRat (33769) 200000))⟩,
    ⟨139, true, ((mkRat (81311) 500000))⟩,
    ⟨389, true, ((mkRat (15849) 125000))⟩,
    ⟨236, true, ((mkRat (5013) 31250))⟩,
    ⟨167, true, ((mkRat (13949) 62500))⟩,
    ⟨19, true, ((mkRat (326833) 1000000))⟩,
    ⟨348, true, ((mkRat (154667) 500000))⟩,
    ⟨89, true, ((mkRat (155553) 1000000))⟩,
    ⟨478, true, ((mkRat (172593) 1000000))⟩,
    ⟨489, true, ((mkRat (4097) 40000))⟩,
    ⟨19, false, ((mkRat (7167) 12500))⟩,
    ⟨38, true, ((mkRat (207869) 500000))⟩,
    ⟨49, true, ((mkRat (156147) 500000))⟩,
    ⟨39, true, ((mkRat (467693) 1000000))⟩,
    ⟨123, true, ((mkRat (21651) 62500))⟩,
    ⟨138, true, ((mkRat (191207) 500000))⟩,
    ⟨348, false, ((mkRat (135457) 250000))⟩,
    ⟨348, true, ((mkRat (322217) 1000000))⟩,
    ⟨379, true, ((mkRat (39099) 125000))⟩,
    ⟨469, true, ((mkRat (23049) 200000))⟩,
    ⟨49, false, ((mkRat (56961) 100000))⟩,
    ⟨289, true, ((mkRat (2456) 15625))⟩,
    ⟨368, true, ((mkRat (221613) 1000000))⟩,
    ⟨36, true, ((mkRat (231167) 1000000))⟩,
    ⟨678, true, ((mkRat (21199) 200000))⟩,
    ⟨168, true, ((mkRat (157577) 1000000))⟩,
    ⟨39, false, ((mkRat (722261) 1000000))⟩,
    ⟨479, true, ((mkRat (200607) 1000000))⟩,
    ⟨28, true, ((mkRat (48001) 200000))⟩,
    ⟨29, true, ((mkRat (49433) 200000))⟩,
    ⟨49, true, ((mkRat (319751) 1000000))⟩,
    ⟨169, true, ((mkRat (53997) 500000))⟩,
    ⟨379, false, ((mkRat (256907) 500000))⟩,
    ⟨138, false, ((mkRat (127289) 200000))⟩,
    ⟨38, false, ((mkRat (89023) 125000))⟩,
    ⟨129, true, ((mkRat (146997) 500000))⟩,
    ⟨12, true, ((mkRat (205359) 1000000))⟩,
    ⟨13, true, ((mkRat (302569) 500000))⟩,
    ⟨16, true, ((mkRat (15451) 125000))⟩,
    ⟨134, true, ((mkRat (169991) 1000000))⟩,
    ⟨269, true, ((mkRat (589) 6250))⟩,
    ⟨139, true, ((mkRat (162739) 1000000))⟩,
    ⟨389, true, ((mkRat (16179) 125000))⟩,
    ⟨236, true, ((mkRat (8607) 50000))⟩,
    ⟨167, true, ((mkRat (224017) 1000000))⟩,
    ⟨19, true, ((mkRat (165333) 500000))⟩,
    ⟨89, true, ((mkRat (157037) 1000000))⟩,
    ⟨478, true, ((mkRat (35047) 200000))⟩,
    ⟨489, true, ((mkRat (102817) 1000000))⟩,
    ⟨19, false, ((mkRat (142969) 250000))⟩,
    ⟨38, true, ((mkRat (428621) 1000000))⟩,
    ⟨39, true, ((mkRat (471561) 1000000))⟩,
    ⟨123, true, ((mkRat (17907) 50000))⟩,
    ⟨129, true, ((mkRat (147617) 500000))⟩,
    ⟨138, true, ((mkRat (385171) 1000000))⟩,
    ⟨348, false, ((mkRat (269593) 500000))⟩,
    ⟨348, true, ((mkRat (325249) 1000000))⟩,
    ⟨379, true, ((mkRat (39429) 125000))⟩,
    ⟨469, true, ((mkRat (116001) 1000000))⟩,
    ⟨49, false, ((mkRat (283961) 500000))⟩,
    ⟨129, false, ((mkRat (261109) 500000))⟩,
    ⟨289, true, ((mkRat (79877) 500000))⟩,
    ⟨269, true, ((mkRat (47343) 500000))⟩,
    ⟨368, true, ((mkRat (711) 3125))⟩,
    ⟨36, true, ((mkRat (29061) 125000))⟩,
    ⟨678, true, ((mkRat (53233) 500000))⟩,
    ⟨39, false, ((mkRat (719947) 1000000))⟩,
    ⟨168, true, ((mkRat (2001) 12500))⟩,
    ⟨479, true, ((mkRat (25231) 125000))⟩,
    ⟨29, true, ((mkRat (248197) 1000000))⟩,
    ⟨49, true, ((mkRat (321209) 1000000))⟩,
    ⟨169, true, ((mkRat (10809) 100000))⟩,
    ⟨379, false, ((mkRat (512573) 1000000))⟩,
    ⟨138, false, ((mkRat (635853) 1000000))⟩,
    ⟨38, false, ((mkRat (355641) 500000))⟩,
    ⟨129, true, ((mkRat (9243) 31250))⟩,
    ⟨12, true, ((mkRat (102877) 500000))⟩,
    ⟨13, true, ((mkRat (302681) 500000))⟩,
    ⟨28, true, ((mkRat (121063) 500000))⟩,
    ⟨16, true, ((mkRat (24869) 200000))⟩,
    ⟨134, true, ((mkRat (2664) 15625))⟩,
    ⟨269, true, ((mkRat (95011) 1000000))⟩,
    ⟨139, true, ((mkRat (16279) 100000))⟩,
    ⟨389, true, ((mkRat (129717) 1000000))⟩,
    ⟨236, true, ((mkRat (17529) 100000))⟩,
    ⟨167, true, ((mkRat (112267) 500000))⟩,
    ⟨19, true, ((mkRat (166451) 500000))⟩,
    ⟨89, true, ((mkRat (78693) 500000))⟩,
    ⟨478, true, ((mkRat (175987) 1000000))⟩,
    ⟨489, true, ((mkRat (102899) 1000000))⟩,
    ⟨19, false, ((mkRat (571527) 1000000))⟩,
    ⟨38, true, ((mkRat (431653) 1000000))⟩,
    ⟨49, true, ((mkRat (40153) 125000))⟩,
    ⟨39, true, ((mkRat (473249) 1000000))⟩,
    ⟨123, true, ((mkRat (36129) 100000))⟩,
    ⟨129, true, ((mkRat (296101) 1000000))⟩,
    ⟨138, true, ((mkRat (385507) 1000000))⟩,
    ⟨348, false, ((mkRat (269217) 500000))⟩,
    ⟨348, true, ((mkRat (20351) 62500))⟩,
    ⟨379, true, ((mkRat (315717) 1000000))⟩,
    ⟨469, true, ((mkRat (2323) 20000))⟩,
    ⟨49, false, ((mkRat (22701) 40000))⟩,
    ⟨129, false, ((mkRat (6523) 12500))⟩,
    ⟨289, true, ((mkRat (5009) 31250))⟩,
    ⟨269, true, ((mkRat (47561) 500000))⟩,
    ⟨368, true, ((mkRat (228443) 1000000))⟩,
    ⟨36, true, ((mkRat (232927) 1000000))⟩,
    ⟨678, true, ((mkRat (106599) 1000000))⟩,
    ⟨39, false, ((mkRat (35969) 50000))⟩,
    ⟨168, true, ((mkRat (160323) 1000000))⟩,
    ⟨479, true, ((mkRat (50537) 250000))⟩,
    ⟨29, true, ((mkRat (62077) 250000))⟩,
    ⟨49, true, ((mkRat (321561) 1000000))⟩,
    ⟨169, true, ((mkRat (2163) 20000))⟩,
    ⟨379, false, ((mkRat (512273) 1000000))⟩,
    ⟨138, false, ((mkRat (317843) 500000))⟩,
    ⟨38, false, ((mkRat (711061) 1000000))⟩,
    ⟨129, true, ((mkRat (18517) 62500))⟩,
    ⟨12, true, ((mkRat (205847) 1000000))⟩,
    ⟨13, true, ((mkRat (605417) 1000000))⟩,
    ⟨28, true, ((mkRat (243377) 1000000))⟩,
    ⟨16, true, ((mkRat (31107) 250000))⟩,
    ⟨134, true, ((mkRat (21327) 125000))⟩,
    ⟨269, true, ((mkRat (95197) 1000000))⟩,
    ⟨139, true, ((mkRat (81401) 500000))⟩,
    ⟨389, true, ((mkRat (16219) 125000))⟩,
    ⟨236, true, ((mkRat (88101) 500000))⟩,
    ⟨167, true, ((mkRat (14037) 62500))⟩,
    ⟨19, true, ((mkRat (41689) 125000))⟩,
    ⟨89, true, ((mkRat (39357) 250000))⟩,
    ⟨478, true, ((mkRat (176171) 1000000))⟩,
    ⟨489, true, ((mkRat (20583) 200000))⟩,
    ⟨19, false, ((mkRat (114297) 200000))⟩,
    ⟨38, true, ((mkRat (21601) 50000))⟩,
    ⟨49, true, ((mkRat (321791) 1000000))⟩,
    ⟨39, true, ((mkRat (236823) 500000))⟩,
    ⟨123, true, ((mkRat (181101) 500000))⟩,
    ⟨129, true, ((mkRat (296347) 1000000))⟩,
    ⟨138, true, ((mkRat (192777) 500000))⟩,
    ⟨348, false, ((mkRat (2153) 4000))⟩,
    ⟨348, true, ((mkRat (325667) 1000000))⟩,
    ⟨379, true, ((mkRat (39469) 125000))⟩,
    ⟨469, true, ((mkRat (7263) 62500))⟩,
    ⟨49, false, ((mkRat (567477) 1000000))⟩,
    ⟨129, false, ((mkRat (52179) 100000))⟩,
    ⟨289, true, ((mkRat (80233) 500000))⟩,
    ⟨269, true, ((mkRat (5951) 62500))⟩,
    ⟨368, true, ((mkRat (114291) 500000))⟩,
    ⟨36, true, ((mkRat (58253) 250000))⟩,
    ⟨678, true, ((mkRat (10663) 100000))⟩,
    ⟨39, false, ((mkRat (11238) 15625))⟩,
    ⟨168, true, ((mkRat (160419) 1000000))⟩,
    ⟨479, true, ((mkRat (8089) 40000))⟩,
    ⟨29, true, ((mkRat (124161) 500000))⟩,
    ⟨169, true, ((mkRat (27039) 250000))⟩,
    ⟨379, false, ((mkRat (128049) 250000))⟩,
    ⟨138, false, ((mkRat (635647) 1000000))⟩,
    ⟨38, false, ((mkRat (177751) 250000))⟩,
    ⟨129, true, ((mkRat (74093) 250000))⟩,
    ⟨12, true, ((mkRat (205869) 1000000))⟩,
    ⟨13, true, ((mkRat (605431) 1000000))⟩,
    ⟨28, true, ((mkRat (243529) 1000000))⟩,
    ⟨16, true, ((mkRat (124457) 1000000))⟩,
    ⟨134, true, ((mkRat (17063) 100000))⟩,
    ⟨269, true, ((mkRat (3809) 40000))⟩,
    ⟨139, true, ((mkRat (40701) 250000))⟩,
    ⟨389, true, ((mkRat (129757) 1000000))⟩,
    ⟨236, true, ((mkRat (176431) 1000000))⟩,
    ⟨167, true, ((mkRat (224613) 1000000))⟩,
    ⟨19, true, ((mkRat (333643) 1000000))⟩,
    ⟨89, true, ((mkRat (78717) 500000))⟩,
    ⟨478, true, ((mkRat (176237) 1000000))⟩,
    ⟨489, true, ((mkRat (102917) 1000000))⟩,
    ⟨19, false, ((mkRat (571479) 1000000))⟩,
    ⟨38, true, ((mkRat (432071) 1000000))⟩,
    ⟨49, true, ((mkRat (321939) 1000000))⟩,
    ⟨39, true, ((mkRat (236847) 500000))⟩,
    ⟨123, true, ((mkRat (362431) 1000000))⟩,
    ⟨129, true, ((mkRat (296381) 1000000))⟩,
    ⟨138, true, ((mkRat (385561) 1000000))⟩,
    ⟨348, false, ((mkRat (67273) 125000))⟩,
    ⟨348, true, ((mkRat (162837) 500000))⟩,
    ⟨379, true, ((mkRat (315757) 1000000))⟩,
    ⟨469, true, ((mkRat (116223) 1000000))⟩,
    ⟨49, false, ((mkRat (567471) 1000000))⟩,
    ⟨129, false, ((mkRat (260891) 500000))⟩,
    ⟨289, true, ((mkRat (20061) 125000))⟩,
    ⟨269, true, ((mkRat (23807) 250000))⟩,
    ⟨368, true, ((mkRat (1143) 5000))⟩,
    ⟨36, true, ((mkRat (116511) 500000))⟩,
    ⟨678, true, ((mkRat (106641) 1000000))⟩,
    ⟨39, false, ((mkRat (359601) 500000))⟩,
    ⟨168, true, ((mkRat (160429) 1000000))⟩,
    ⟨479, true, ((mkRat (202249) 1000000))⟩,
    ⟨29, true, ((mkRat (62081) 250000))⟩,
    ⟨169, true, ((mkRat (108159) 1000000))⟩,
    ⟨379, false, ((mkRat (128043) 250000))⟩,
    ⟨138, false, ((mkRat (635633) 1000000))⟩,
    ⟨38, false, ((mkRat (71099) 100000))⟩,
    ⟨129, true, ((mkRat (296387) 1000000))⟩,
    ⟨12, true, ((mkRat (1647) 8000))⟩,
    ⟨13, true, ((mkRat (302717) 500000))⟩,
    ⟨28, true, ((mkRat (4871) 20000))⟩,
    ⟨16, true, ((mkRat (124461) 1000000))⟩,
    ⟨234, true, ((mkRat (14879) 50000))⟩,
    ⟨134, true, ((mkRat (21329) 125000))⟩,
    ⟨269, true, ((mkRat (9523) 100000))⟩,
    ⟨389, true, ((mkRat (64879) 500000))⟩,
    ⟨236, true, ((mkRat (88239) 500000))⟩,
    ⟨19, true, ((mkRat (333687) 1000000))⟩,
    ⟨89, true, ((mkRat (31487) 200000))⟩,
    ⟨478, true, ((mkRat (176263) 1000000))⟩,
    ⟨19, false, ((mkRat (285739) 500000))⟩,
    ⟨38, true, ((mkRat (216039) 500000))⟩,
    ⟨49, true, ((mkRat (321969) 1000000))⟩,
    ⟨39, true, ((mkRat (4737) 10000))⟩,
    ⟨123, true, ((mkRat (181239) 500000))⟩,
    ⟨129, true, ((mkRat (296389) 1000000))⟩,
    ⟨138, true, ((mkRat (192781) 500000))⟩,
    ⟨237, true, ((mkRat (93013) 1000000))⟩,
    ⟨348, true, ((mkRat (13027) 40000))⟩,
    ⟨379, true, ((mkRat (157879) 500000))⟩,
    ⟨469, true, ((mkRat (58113) 500000))⟩,
    ⟨49, false, ((mkRat (567469) 1000000))⟩,
    ⟨129, false, ((mkRat (26089) 50000))⟩,
    ⟨289, true, ((mkRat (160491) 1000000))⟩,
    ⟨269, true, ((mkRat (95231) 1000000))⟩,
    ⟨368, true, ((mkRat (57151) 250000))⟩,
    ⟨67, true, ((mkRat (135009) 1000000))⟩,
    ⟨367, true, ((mkRat (462753) 1000000))⟩,
    ⟨678, true, ((mkRat (21329) 200000))⟩,
    ⟨39, false, ((mkRat (359597) 500000))⟩,
    ⟨168, true, ((mkRat (80217) 500000))⟩,
    ⟨479, true, ((mkRat (101129) 500000))⟩,
    ⟨379, false, ((mkRat (512163) 1000000))⟩,
    ⟨138, false, ((mkRat (158907) 250000))⟩,
    ⟨38, false, ((mkRat (142197) 200000))⟩,
    ⟨129, true, ((mkRat (29639) 100000))⟩,
    ⟨12, true, ((mkRat (51469) 250000))⟩,
    ⟨13, true, ((mkRat (151359) 250000))⟩,
    ⟨16, true, ((mkRat (124463) 1000000))⟩,
    ⟨234, true, ((mkRat (297619) 1000000))⟩,
    ⟨134, true, ((mkRat (170633) 1000000))⟩,
    ⟨236, true, ((mkRat (176487) 1000000))⟩,
    ⟨478, true, ((mkRat (176269) 1000000))⟩,
    ⟨49, true, ((mkRat (321977) 1000000))⟩,
    ⟨39, true, ((mkRat (236851) 500000))⟩,
    ⟨123, true, ((mkRat (362487) 1000000))⟩,
    ⟨237, true, ((mkRat (23263) 250000))⟩,
    ⟨39, false, ((mkRat (89899) 125000))⟩,
    ⟨479, true, ((mkRat (202261) 1000000))⟩,
    ⟨234, true, ((mkRat (148817) 500000))⟩,
    ⟨236, true, ((mkRat (176489) 1000000))⟩,
    ⟨478, true, ((mkRat (176271) 1000000))⟩,
    ⟨123, true, ((mkRat (362489) 1000000))⟩,
    ⟨237, true, ((mkRat (93067) 1000000))⟩,
    ⟨234, true, ((mkRat (148819) 500000))⟩,
    ⟨24, false, ((mkRat (112599) 125000))⟩]
theorem mmmm_node_rmmmmpmmmStage0Records_eq : mmmm_node_rmmmmpmmmStage0Records = mmmm_node_rmmmmpmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmpmmmStage0Area0_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area1_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area2_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area3_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area4_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area5_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area6_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area7_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area8_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area9_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area10_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area11_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area12_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area13_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area14_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area15_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area16_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area17_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area18_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area19_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area20_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area21_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area22_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area23_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area24_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area25_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (300,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area26_checked :
    mmmm_node_rmmmmpmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records (312,6) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Area_checked :
    mmmm_node_rmmmmpmmmStage0.area.check .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 6)] mmmm_node_rmmmmpmmmStage0Records_eq (by decide +kernel) mmmm_node_rmmmmpmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmStage0Area0_checked, mmmm_node_rmmmmpmmmStage0Area1_checked, mmmm_node_rmmmmpmmmStage0Area2_checked, mmmm_node_rmmmmpmmmStage0Area3_checked, mmmm_node_rmmmmpmmmStage0Area4_checked, mmmm_node_rmmmmpmmmStage0Area5_checked, mmmm_node_rmmmmpmmmStage0Area6_checked, mmmm_node_rmmmmpmmmStage0Area7_checked, mmmm_node_rmmmmpmmmStage0Area8_checked, mmmm_node_rmmmmpmmmStage0Area9_checked, mmmm_node_rmmmmpmmmStage0Area10_checked, mmmm_node_rmmmmpmmmStage0Area11_checked, mmmm_node_rmmmmpmmmStage0Area12_checked, mmmm_node_rmmmmpmmmStage0Area13_checked, mmmm_node_rmmmmpmmmStage0Area14_checked, mmmm_node_rmmmmpmmmStage0Area15_checked, mmmm_node_rmmmmpmmmStage0Area16_checked, mmmm_node_rmmmmpmmmStage0Area17_checked, mmmm_node_rmmmmpmmmStage0Area18_checked, mmmm_node_rmmmmpmmmStage0Area19_checked, mmmm_node_rmmmmpmmmStage0Area20_checked, mmmm_node_rmmmmpmmmStage0Area21_checked, mmmm_node_rmmmmpmmmStage0Area22_checked, mmmm_node_rmmmmpmmmStage0Area23_checked, mmmm_node_rmmmmpmmmStage0Area24_checked, mmmm_node_rmmmmpmmmStage0Area25_checked, mmmm_node_rmmmmpmmmStage0Area26_checked]

theorem mmmm_node_rmmmmpmmmStage0Factors0_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Factors1_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Factors2_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Factors3_checked :
    (listSlice mmmm_node_rmmmmpmmmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Factors_checked : mmmm_node_rmmmmpmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmStage0Factors0_checked, mmmm_node_rmmmmpmmmStage0Factors1_checked, mmmm_node_rmmmmpmmmStage0Factors2_checked, mmmm_node_rmmmmpmmmStage0Factors3_checked]

def mmmm_node_rmmmmpmmmStage0CutData1 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmpmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]
theorem mmmm_node_rmmmmpmmmStage0Cut1_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0CutData1 = some mmmm_node_rmmmmpmmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData2 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmpmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (67879) 500000), (mkRat (485009) 1000000)), ((mkRat (234511) 1000000), (mkRat (14453) 20000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (70921) 125000), (mkRat (803831) 1000000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]
theorem mmmm_node_rmmmmpmmmStage0Cut2_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox1 mmmm_node_rmmmmpmmmStage0CutData2 = some mmmm_node_rmmmmpmmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData3 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmpmmmStage0CutBox3 : Box := [((mkRat (387059) 500000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (67879) 500000), (mkRat (485009) 1000000)), ((mkRat (234511) 1000000), (mkRat (14453) 20000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (37849) 50000), (mkRat (112063) 125000)), ((mkRat (70921) 125000), (mkRat (803831) 1000000)), ((mkRat (430023) 1000000), (mkRat (324299) 500000)), ((mkRat (134909) 250000), (mkRat (193727) 250000))]
theorem mmmm_node_rmmmmpmmmStage0Cut3_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox2 mmmm_node_rmmmmpmmmStage0CutData3 = some mmmm_node_rmmmmpmmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData4 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmpmmmStage0CutBox4 : Box := [((mkRat (387059) 500000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (67879) 500000), (mkRat (485009) 1000000)), ((mkRat (32479) 125000), (mkRat (14453) 20000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (201829) 250000), (mkRat (112063) 125000)), ((mkRat (70921) 125000), (mkRat (803831) 1000000)), ((mkRat (430023) 1000000), (mkRat (324299) 500000)), ((mkRat (278167) 500000), (mkRat (758877) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut4_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox3 mmmm_node_rmmmmpmmmStage0CutData4 = some mmmm_node_rmmmmpmmmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData5 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmmmpmmmStage0CutBox5 : Box := [((mkRat (387059) 500000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (115621) 1000000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (67879) 500000), (mkRat (485009) 1000000)), ((mkRat (32479) 125000), (mkRat (179247) 250000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (201829) 250000), (mkRat (112063) 125000)), ((mkRat (603669) 1000000), (mkRat (803831) 1000000)), ((mkRat (112939) 250000), (mkRat (324299) 500000)), ((mkRat (278167) 500000), (mkRat (758877) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut5_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox4 mmmm_node_rmmmmpmmmStage0CutData5 = some mmmm_node_rmmmmpmmmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData6 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmmmpmmmStage0CutBox6 : Box := [((mkRat (387059) 500000), (mkRat (912223) 1000000)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (115621) 1000000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37571) 250000), (mkRat (485009) 1000000)), ((mkRat (32479) 125000), (mkRat (179247) 250000)), ((mkRat (221541) 250000), 1), ((mkRat (887961) 1000000), 1), ((mkRat (201829) 250000), (mkRat (112063) 125000)), ((mkRat (603669) 1000000), (mkRat (803831) 1000000)), ((mkRat (112939) 250000), (mkRat (324299) 500000)), ((mkRat (278167) 500000), (mkRat (758877) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut6_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox5 mmmm_node_rmmmmpmmmStage0CutData6 = some mmmm_node_rmmmmpmmmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData7 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmmmpmmmStage0CutBox7 : Box := [((mkRat (155111) 200000), (mkRat (912223) 1000000)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (115621) 1000000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37571) 250000), (mkRat (476749) 1000000)), ((mkRat (32479) 125000), (mkRat (179247) 250000)), ((mkRat (221541) 250000), 1), ((mkRat (887961) 1000000), 1), ((mkRat (201829) 250000), (mkRat (447421) 500000)), ((mkRat (603669) 1000000), (mkRat (803831) 1000000)), ((mkRat (112939) 250000), (mkRat (642961) 1000000)), ((mkRat (14263) 25000), (mkRat (758877) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut7_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox6 mmmm_node_rmmmmpmmmStage0CutData7 = some mmmm_node_rmmmmpmmmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData8 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rmmmmpmmmStage0CutBox8 : Box := [((mkRat (155111) 200000), (mkRat (912223) 1000000)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (115621) 1000000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37571) 250000), (mkRat (476749) 1000000)), ((mkRat (55599) 200000), (mkRat (143269) 200000)), ((mkRat (221541) 250000), 1), ((mkRat (887961) 1000000), 1), ((mkRat (201829) 250000), (mkRat (447421) 500000)), ((mkRat (603669) 1000000), (mkRat (12414) 15625)), ((mkRat (112939) 250000), (mkRat (642961) 1000000)), ((mkRat (14263) 25000), (mkRat (748861) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut8_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox7 mmmm_node_rmmmmpmmmStage0CutData8 = some mmmm_node_rmmmmpmmmStage0CutBox8 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData9 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rmmmmpmmmStage0CutBox9 : Box := [((mkRat (155111) 200000), (mkRat (912223) 1000000)), ((mkRat (408503) 1000000), (mkRat (12568) 15625)), ((mkRat (115621) 1000000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37571) 250000), (mkRat (476749) 1000000)), ((mkRat (55599) 200000), (mkRat (35291) 50000)), ((mkRat (221541) 250000), 1), ((mkRat (887961) 1000000), 1), ((mkRat (406749) 500000), (mkRat (447421) 500000)), ((mkRat (38303) 62500), (mkRat (12414) 15625)), ((mkRat (227079) 500000), (mkRat (642961) 1000000)), ((mkRat (14263) 25000), (mkRat (748861) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut9_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox8 mmmm_node_rmmmmpmmmStage0CutData9 = some mmmm_node_rmmmmpmmmStage0CutBox9 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData10 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rmmmmpmmmStage0CutBox10 : Box := [((mkRat (155111) 200000), (mkRat (912223) 1000000)), ((mkRat (408503) 1000000), (mkRat (200761) 250000)), ((mkRat (115621) 1000000), (mkRat (227217) 1000000)), ((mkRat (25487) 250000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37571) 250000), (mkRat (476749) 1000000)), ((mkRat (55599) 200000), (mkRat (35291) 50000)), ((mkRat (886679) 1000000), 1), ((mkRat (222101) 250000), 1), ((mkRat (406749) 500000), (mkRat (447421) 500000)), ((mkRat (38303) 62500), (mkRat (12414) 15625)), ((mkRat (227079) 500000), (mkRat (642961) 1000000)), ((mkRat (14263) 25000), (mkRat (748861) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut10_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox9 mmmm_node_rmmmmpmmmStage0CutData10 = some mmmm_node_rmmmmpmmmStage0CutBox10 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData11 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rmmmmpmmmStage0CutBox11 : Box := [((mkRat (155111) 200000), (mkRat (456051) 500000)), ((mkRat (408503) 1000000), (mkRat (200761) 250000)), ((mkRat (115621) 1000000), (mkRat (227217) 1000000)), ((mkRat (25487) 250000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31329) 200000), (mkRat (476749) 1000000)), ((mkRat (55599) 200000), (mkRat (35291) 50000)), ((mkRat (886679) 1000000), 1), ((mkRat (222101) 250000), 1), ((mkRat (406749) 500000), (mkRat (447421) 500000)), ((mkRat (38303) 62500), (mkRat (394599) 500000)), ((mkRat (28883) 62500), (mkRat (642961) 1000000)), ((mkRat (570781) 1000000), (mkRat (748861) 1000000))]
theorem mmmm_node_rmmmmpmmmStage0Cut11_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox10 mmmm_node_rmmmmpmmmStage0CutData11 = some mmmm_node_rmmmmpmmmStage0CutBox11 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage0CutData12 : List Cut := (mmmm_node_rmmmmpmmmStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rmmmmpmmmStage0CutBox12 : Box := [((mkRat (155111) 200000), (mkRat (456051) 500000)), ((mkRat (408503) 1000000), (mkRat (200761) 250000)), ((mkRat (115621) 1000000), (mkRat (227217) 1000000)), ((mkRat (25487) 250000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31329) 200000), (mkRat (476749) 1000000)), ((mkRat (283703) 1000000), (mkRat (703099) 1000000)), ((mkRat (886679) 1000000), 1), ((mkRat (222101) 250000), 1), ((mkRat (203981) 250000), (mkRat (447421) 500000)), ((mkRat (9578) 15625), (mkRat (394599) 500000)), ((mkRat (28883) 62500), (mkRat (642961) 1000000)), ((mkRat (570781) 1000000), (mkRat (372351) 500000))]
theorem mmmm_node_rmmmmpmmmStage0Cut12_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0CutBox11 mmmm_node_rmmmmpmmmStage0CutData12 = some mmmm_node_rmmmmpmmmStage0CutBox12 := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0.coordinate.updates = some mmmm_node_rmmmmpmmmStage0.coordinate.final := by
  let chunks := mmmm_node_rmmmmpmmmStage0CutData1 ++ (mmmm_node_rmmmmpmmmStage0CutData2 ++ (mmmm_node_rmmmmpmmmStage0CutData3 ++ (mmmm_node_rmmmmpmmmStage0CutData4 ++ (mmmm_node_rmmmmpmmmStage0CutData5 ++ (mmmm_node_rmmmmpmmmStage0CutData6 ++ (mmmm_node_rmmmmpmmmStage0CutData7 ++ (mmmm_node_rmmmmpmmmStage0CutData8 ++ (mmmm_node_rmmmmpmmmStage0CutData9 ++ (mmmm_node_rmmmmpmmmStage0CutData10 ++ (mmmm_node_rmmmmpmmmStage0CutData11 ++ (mmmm_node_rmmmmpmmmStage0CutData12)))))))))))
  have hUpdates : chunks = mmmm_node_rmmmmpmmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmpmmmStage0CutBox12 = mmmm_node_rmmmmpmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0Input updates = some mmmm_node_rmmmmpmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut7_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut8_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut9_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut10_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage0Cut11_checked (mmmm_node_rmmmmpmmmStage0Cut12_checked)))))))))))))

theorem mmmm_node_rmmmmpmmmStage0Coordinate_checked :
    mmmm_node_rmmmmpmmmStage0.coordinate.check .mmmm mmmm_node_rmmmmpmmmStage0Input mmmm_node_rmmmmpmmmStage0Facts4 mmmm_node_rmmmmpmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmpmmmStage0Factors_checked mmmm_node_rmmmmpmmmStage0Cuts_checked

theorem mmmm_node_rmmmmpmmmStage0_checked : mmmm_node_rmmmmpmmmStage0.check .mmmm mmmm_node_rmmmmpmmmStage0Input (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmpmmmStage0Signs_checked mmmm_node_rmmmmpmmmStage0Area_checked (mmmm_node_rmmmmpmmmStage0Records_eq ▸ mmmm_node_rmmmmpmmmStage0Coordinate_checked)

def mmmm_node_rmmmmpmmmStage1Input : Box := [((mkRat (155111) 200000), (mkRat (456051) 500000)), ((mkRat (408503) 1000000), (mkRat (200761) 250000)), ((mkRat (115621) 1000000), (mkRat (227217) 1000000)), ((mkRat (25487) 250000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31329) 200000), (mkRat (476749) 1000000)), ((mkRat (283703) 1000000), (mkRat (703099) 1000000)), ((mkRat (886679) 1000000), 1), ((mkRat (222101) 250000), 1), ((mkRat (203981) 250000), (mkRat (447421) 500000)), ((mkRat (9578) 15625), (mkRat (394599) 500000)), ((mkRat (28883) 62500), (mkRat (642961) 1000000)), ((mkRat (570781) 1000000), (mkRat (372351) 500000))]

def mmmm_node_rmmmmpmmmStage1Facts0 : List SFact := (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))

def mmmm_node_rmmmmpmmmStage1SignData1 : List SignStep := (mmmm_node_rmmmmpmmmStage1.signs.drop 0).take 8
def mmmm_node_rmmmmpmmmStage1Facts1 : List SFact := mmmm_node_rmmmmpmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage1Facts0
theorem mmmm_node_rmmmmpmmmStage1Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts0 mmmm_node_rmmmmpmmmStage1SignData1 = some mmmm_node_rmmmmpmmmStage1Facts1 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1SignData2 : List SignStep := (mmmm_node_rmmmmpmmmStage1.signs.drop 8).take 8
def mmmm_node_rmmmmpmmmStage1Facts2 : List SFact := mmmm_node_rmmmmpmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage1Facts1
theorem mmmm_node_rmmmmpmmmStage1Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts1 mmmm_node_rmmmmpmmmStage1SignData2 = some mmmm_node_rmmmmpmmmStage1Facts2 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1SignData3 : List SignStep := (mmmm_node_rmmmmpmmmStage1.signs.drop 16).take 8
def mmmm_node_rmmmmpmmmStage1Facts3 : List SFact := mmmm_node_rmmmmpmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage1Facts2
theorem mmmm_node_rmmmmpmmmStage1Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts2 mmmm_node_rmmmmpmmmStage1SignData3 = some mmmm_node_rmmmmpmmmStage1Facts3 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1SignData4 : List SignStep := (mmmm_node_rmmmmpmmmStage1.signs.drop 24).take 3
def mmmm_node_rmmmmpmmmStage1Facts4 : List SFact := mmmm_node_rmmmmpmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmpmmmStage1Facts3
theorem mmmm_node_rmmmmpmmmStage1Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts3 mmmm_node_rmmmmpmmmStage1SignData4 = some mmmm_node_rmmmmpmmmStage1Facts4 := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Signs_checked :
    replaySigns .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts0 mmmm_node_rmmmmpmmmStage1.signs = some mmmm_node_rmmmmpmmmStage1Facts4 := by
  let chunks := mmmm_node_rmmmmpmmmStage1SignData1 ++ (mmmm_node_rmmmmpmmmStage1SignData2 ++ (mmmm_node_rmmmmpmmmStage1SignData3 ++ (mmmm_node_rmmmmpmmmStage1SignData4)))
  have hSteps : chunks = mmmm_node_rmmmmpmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts0 steps = some mmmm_node_rmmmmpmmmStage1Facts4)
    hSteps (replaySigns_compose mmmm_node_rmmmmpmmmStage1Signs1_checked (replaySigns_compose mmmm_node_rmmmmpmmmStage1Signs2_checked (replaySigns_compose mmmm_node_rmmmmpmmmStage1Signs3_checked (mmmm_node_rmmmmpmmmStage1Signs4_checked))))

theorem mmmm_node_rmmmmpmmmStage1Seeds0_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Seeds1_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Seeds2_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Seeds3_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Seeds4_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Seeds5_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Seeds6_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.area.seeds (48,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Seeds_checked : mmmm_node_rmmmmpmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmStage1Seeds0_checked, mmmm_node_rmmmmpmmmStage1Seeds1_checked, mmmm_node_rmmmmpmmmStage1Seeds2_checked, mmmm_node_rmmmmpmmmStage1Seeds3_checked, mmmm_node_rmmmmpmmmStage1Seeds4_checked, mmmm_node_rmmmmpmmmStage1Seeds5_checked, mmmm_node_rmmmmpmmmStage1Seeds6_checked]

def mmmm_node_rmmmmpmmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (63363308833) 200000000000))⟩,
    ⟨13, true, ((mkRat (155111) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (4480071013) 12500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨27, true, ((mkRat (90728924803) 250000000000))⟩,
    ⟨29, true, ((mkRat (233165750843) 1000000000000))⟩,
    ⟨34, true, ((mkRat (951087223627) 1000000000000))⟩,
    ⟨37, true, ((mkRat (661187) 1000000))⟩,
    ⟨38, true, ((mkRat (204834342643) 500000000000))⟩,
    ⟨39, true, ((mkRat (424689330463) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (7886032799) 50000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93603562263) 1000000000000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (456051) 500000))⟩,
    ⟨17, false, ((mkRat (456051) 500000))⟩,
    ⟨18, false, ((mkRat (204046794471) 250000000000))⟩,
    ⟨19, false, ((mkRat (293223007011) 500000000000))⟩,
    ⟨34, false, ((mkRat (247053167573) 250000000000))⟩,
    ⟨37, false, ((mkRat (897481287341) 1000000000000))⟩,
    ⟨39, false, ((mkRat (43204393657) 62500000000))⟩,
    ⟨47, false, ((mkRat (56839311813) 62500000000))⟩,
    ⟨48, false, ((mkRat (6502724153) 7812500000))⟩,
    ⟨49, false, ((mkRat (146192754653) 250000000000))⟩,
    ⟨123, false, ((mkRat (126464884569) 200000000000))⟩,
    ⟨128, false, ((mkRat (191495131293) 250000000000))⟩,
    ⟨137, false, ((mkRat (884379) 1000000))⟩,
    ⟨138, false, ((mkRat (151044915107) 250000000000))⟩,
    ⟨347, false, ((mkRat (198554582427) 250000000000))⟩,
    ⟨379, false, ((mkRat (29730168843) 62500000000))⟩,
    ⟨123, true, ((mkRat (279603) 1000000))⟩,
    ⟨36, true, ((mkRat (109399) 500000))⟩,
    ⟨16, true, ((mkRat (80331) 500000))⟩,
    ⟨138, true, ((mkRat (35543) 125000))⟩,
    ⟨134, true, ((mkRat (168229) 1000000))⟩,
    ⟨139, true, ((mkRat (155787) 1000000))⟩,
    ⟨389, true, ((mkRat (28073) 250000))⟩,
    ⟨236, true, ((mkRat (18583) 125000))⟩,
    ⟨89, true, ((mkRat (127839) 1000000))⟩,
    ⟨167, true, ((mkRat (48073) 200000))⟩,
    ⟨49, true, ((mkRat (63719) 200000))⟩,
    ⟨348, true, ((mkRat (297553) 1000000))⟩,
    ⟨89, true, ((mkRat (157101) 1000000))⟩,
    ⟨178, true, ((mkRat (43379) 250000))⟩,
    ⟨478, true, ((mkRat (5729) 31250))⟩,
    ⟨47, true, ((mkRat (149521) 200000))⟩,
    ⟨37, true, ((mkRat (367829) 500000))⟩,
    ⟨38, true, ((mkRat (416291) 1000000))⟩,
    ⟨49, true, ((mkRat (22051) 62500))⟩,
    ⟨39, true, ((mkRat (114829) 250000))⟩,
    ⟨123, true, ((mkRat (41833) 125000))⟩,
    ⟨138, true, ((mkRat (361079) 1000000))⟩,
    ⟨379, true, ((mkRat (74573) 250000))⟩,
    ⟨469, true, ((mkRat (119491) 1000000))⟩,
    ⟨49, false, ((mkRat (111879) 200000))⟩,
    ⟨139, false, ((mkRat (165337) 500000))⟩,
    ⟨389, true, ((mkRat (23387) 200000))⟩,
    ⟨18, false, ((mkRat (816187) 1000000))⟩,
    ⟨479, true, ((mkRat (208801) 1000000))⟩,
    ⟨29, true, ((mkRat (121551) 500000))⟩,
    ⟨169, true, ((mkRat (22051) 200000))⟩,
    ⟨138, false, ((mkRat (301611) 500000))⟩,
    ⟨19, false, ((mkRat (283043) 500000))⟩,
    ⟨19, true, ((mkRat (363917) 1000000))⟩,
    ⟨129, true, ((mkRat (59251) 200000))⟩,
    ⟨138, true, ((mkRat (182861) 500000))⟩,
    ⟨27, true, ((mkRat (374459) 1000000))⟩,
    ⟨134, true, ((mkRat (8679) 50000))⟩,
    ⟨269, true, ((mkRat (48009) 500000))⟩,
    ⟨139, true, ((mkRat (3279) 20000))⟩,
    ⟨389, true, ((mkRat (25803) 200000))⟩,
    ⟨236, true, ((mkRat (85189) 500000))⟩,
    ⟨167, true, ((mkRat (126209) 500000))⟩,
    ⟨348, true, ((mkRat (79609) 250000))⟩,
    ⟨89, true, ((mkRat (79773) 500000))⟩,
    ⟨478, true, ((mkRat (46983) 250000))⟩,
    ⟨489, true, ((mkRat (131) 1250))⟩,
    ⟨19, false, ((mkRat (563641) 1000000))⟩,
    ⟨39, true, ((mkRat (121173) 250000))⟩,
    ⟨123, true, ((mkRat (178189) 500000))⟩,
    ⟨129, true, ((mkRat (299273) 1000000))⟩,
    ⟨138, true, ((mkRat (77193) 200000))⟩,
    ⟨348, true, ((mkRat (65363) 200000))⟩,
    ⟨379, true, ((mkRat (63003) 200000))⟩,
    ⟨49, false, ((mkRat (556623) 1000000))⟩,
    ⟨139, false, ((mkRat (164101) 500000))⟩,
    ⟨269, true, ((mkRat (96933) 1000000))⟩,
    ⟨479, true, ((mkRat (211459) 1000000))⟩,
    ⟨29, true, ((mkRat (251097) 1000000))⟩,
    ⟨169, true, ((mkRat (111667) 1000000))⟩,
    ⟨138, false, ((mkRat (602739) 1000000))⟩,
    ⟨19, true, ((mkRat (365329) 1000000))⟩,
    ⟨129, true, ((mkRat (377) 1250))⟩,
    ⟨134, true, ((mkRat (34889) 200000))⟩,
    ⟨269, true, ((mkRat (9951) 100000))⟩,
    ⟨139, true, ((mkRat (82019) 500000))⟩,
    ⟨389, true, ((mkRat (8193) 62500))⟩,
    ⟨236, true, ((mkRat (90103) 500000))⟩,
    ⟨89, true, ((mkRat (160527) 1000000))⟩,
    ⟨489, true, ((mkRat (105109) 1000000))⟩,
    ⟨19, false, ((mkRat (28133) 50000))⟩,
    ⟨39, true, ((mkRat (60933) 125000))⟩,
    ⟨123, true, ((mkRat (183103) 500000))⟩,
    ⟨129, true, ((mkRat (304177) 1000000))⟩,
    ⟨138, true, ((mkRat (194063) 500000))⟩,
    ⟨348, true, ((mkRat (329197) 1000000))⟩,
    ⟨379, true, ((mkRat (9909) 31250))⟩,
    ⟨49, false, ((mkRat (555511) 1000000))⟩,
    ⟨139, false, ((mkRat (40893) 125000))⟩,
    ⟨269, true, ((mkRat (100109) 1000000))⟩,
    ⟨479, true, ((mkRat (211567) 1000000))⟩,
    ⟨29, true, ((mkRat (3149) 12500))⟩,
    ⟨138, false, ((mkRat (150633) 250000))⟩,
    ⟨129, true, ((mkRat (38097) 125000))⟩,
    ⟨134, true, ((mkRat (87397) 500000))⟩,
    ⟨269, true, ((mkRat (25093) 250000))⟩,
    ⟨139, true, ((mkRat (82037) 500000))⟩,
    ⟨389, true, ((mkRat (8207) 62500))⟩,
    ⟨236, true, ((mkRat (91369) 500000))⟩,
    ⟨89, true, ((mkRat (80403) 500000))⟩,
    ⟨489, true, ((mkRat (105169) 1000000))⟩,
    ⟨19, false, ((mkRat (562381) 1000000))⟩,
    ⟨39, true, ((mkRat (7634) 15625))⟩,
    ⟨123, true, ((mkRat (184369) 500000))⟩,
    ⟨129, true, ((mkRat (305039) 1000000))⟩,
    ⟨138, true, ((mkRat (194193) 500000))⟩,
    ⟨348, true, ((mkRat (329481) 1000000))⟩,
    ⟨379, true, ((mkRat (4958) 15625))⟩,
    ⟨49, false, ((mkRat (111039) 200000))⟩,
    ⟨139, false, ((mkRat (81699) 250000))⟩,
    ⟨269, true, ((mkRat (20093) 200000))⟩,
    ⟨479, true, ((mkRat (105807) 500000))⟩,
    ⟨29, true, ((mkRat (252009) 1000000))⟩,
    ⟨138, false, ((mkRat (18827) 31250))⟩,
    ⟨129, true, ((mkRat (76283) 250000))⟩,
    ⟨134, true, ((mkRat (174893) 1000000))⟩,
    ⟨269, true, ((mkRat (50249) 500000))⟩,
    ⟨139, true, ((mkRat (41021) 250000))⟩,
    ⟨389, true, ((mkRat (6567) 50000))⟩,
    ⟨236, true, ((mkRat (91723) 500000))⟩,
    ⟨89, true, ((mkRat (160839) 1000000))⟩,
    ⟨489, true, ((mkRat (105183) 1000000))⟩,
    ⟨19, false, ((mkRat (140587) 250000))⟩,
    ⟨39, true, ((mkRat (122223) 250000))⟩,
    ⟨123, true, ((mkRat (184723) 500000))⟩,
    ⟨129, true, ((mkRat (61033) 200000))⟩,
    ⟨138, true, ((mkRat (48553) 125000))⟩,
    ⟨348, true, ((mkRat (329523) 1000000))⟩,
    ⟨379, true, ((mkRat (15867) 50000))⟩,
    ⟨49, false, ((mkRat (555157) 1000000))⟩,
    ⟨139, false, ((mkRat (81681) 250000))⟩,
    ⟨269, true, ((mkRat (100509) 1000000))⟩,
    ⟨479, true, ((mkRat (211629) 1000000))⟩,
    ⟨29, true, ((mkRat (252021) 1000000))⟩,
    ⟨138, false, ((mkRat (12049) 20000))⟩,
    ⟨129, true, ((mkRat (38147) 125000))⟩,
    ⟨134, true, ((mkRat (34981) 200000))⟩,
    ⟨269, true, ((mkRat (100513) 1000000))⟩,
    ⟨139, true, ((mkRat (32817) 200000))⟩,
    ⟨389, true, ((mkRat (8209) 62500))⟩,
    ⟨236, true, ((mkRat (45907) 250000))⟩,
    ⟨89, true, ((mkRat (40211) 250000))⟩,
    ⟨489, true, ((mkRat (3287) 31250))⟩,
    ⟨19, false, ((mkRat (562343) 1000000))⟩,
    ⟨39, true, ((mkRat (48893) 100000))⟩,
    ⟨123, true, ((mkRat (92407) 250000))⟩,
    ⟨129, true, ((mkRat (15259) 50000))⟩,
    ⟨348, true, ((mkRat (41191) 125000))⟩,
    ⟨379, true, ((mkRat (9917) 31250))⟩,
    ⟨49, false, ((mkRat (555151) 1000000))⟩,
    ⟨129, false, ((mkRat (122913) 250000))⟩,
    ⟨67, true, ((mkRat (141343) 1000000))⟩,
    ⟨269, true, ((mkRat (20103) 200000))⟩,
    ⟨367, true, ((mkRat (5881) 12500))⟩,
    ⟨168, true, ((mkRat (175217) 1000000))⟩,
    ⟨479, true, ((mkRat (13227) 62500))⟩,
    ⟨29, true, ((mkRat (126011) 500000))⟩,
    ⟨236, true, ((mkRat (183667) 1000000))⟩,
    ⟨89, true, ((mkRat (32169) 200000))⟩,
    ⟨19, false, ((mkRat (281171) 500000))⟩,
    ⟨39, true, ((mkRat (61117) 125000))⟩,
    ⟨123, true, ((mkRat (369667) 1000000))⟩,
    ⟨49, false, ((mkRat (11103) 20000))⟩,
    ⟨16, false, ((mkRat (14307) 40000))⟩,
    ⟨68, true, ((mkRat (160727) 1000000))⟩,
    ⟨236, true, ((mkRat (91837) 500000))⟩,
    ⟨39, true, ((mkRat (488937) 1000000))⟩,
    ⟨123, true, ((mkRat (184837) 500000))⟩,
    ⟨236, true, ((mkRat (45919) 250000))⟩,
    ⟨123, true, ((mkRat (92419) 250000))⟩]
theorem mmmm_node_rmmmmpmmmStage1Records_eq : mmmm_node_rmmmmpmmmStage1Records = mmmm_node_rmmmmpmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmpmmmStage1Area0_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area1_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area2_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area3_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area4_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area5_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area6_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area7_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area8_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area9_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area10_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area11_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area12_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area13_checked :
    mmmm_node_rmmmmpmmmStage1.area.checkSlice .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records (156,4) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Area_checked :
    mmmm_node_rmmmmpmmmStage1.area.check .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 4)] mmmm_node_rmmmmpmmmStage1Records_eq (by decide +kernel) mmmm_node_rmmmmpmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmStage1Area0_checked, mmmm_node_rmmmmpmmmStage1Area1_checked, mmmm_node_rmmmmpmmmStage1Area2_checked, mmmm_node_rmmmmpmmmStage1Area3_checked, mmmm_node_rmmmmpmmmStage1Area4_checked, mmmm_node_rmmmmpmmmStage1Area5_checked, mmmm_node_rmmmmpmmmStage1Area6_checked, mmmm_node_rmmmmpmmmStage1Area7_checked, mmmm_node_rmmmmpmmmStage1Area8_checked, mmmm_node_rmmmmpmmmStage1Area9_checked, mmmm_node_rmmmmpmmmStage1Area10_checked, mmmm_node_rmmmmpmmmStage1Area11_checked, mmmm_node_rmmmmpmmmStage1Area12_checked, mmmm_node_rmmmmpmmmStage1Area13_checked]

theorem mmmm_node_rmmmmpmmmStage1Factors0_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Factors1_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Factors2_checked :
    (listSlice mmmm_node_rmmmmpmmmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Factors_checked : mmmm_node_rmmmmpmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmStage1Factors0_checked, mmmm_node_rmmmmpmmmStage1Factors1_checked, mmmm_node_rmmmmpmmmStage1Factors2_checked]

def mmmm_node_rmmmmpmmmStage1CutData1 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmpmmmStage1CutBox1 : Box := [((mkRat (155111) 200000), (mkRat (456051) 500000)), ((mkRat (4093) 10000), (mkRat (197999) 250000)), ((mkRat (115809) 1000000), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (215269) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31329) 200000), (mkRat (476749) 1000000)), ((mkRat (283703) 1000000), (mkRat (703099) 1000000)), ((mkRat (886679) 1000000), 1), ((mkRat (222101) 250000), 1), ((mkRat (203981) 250000), (mkRat (447421) 500000)), ((mkRat (9578) 15625), (mkRat (394599) 500000)), ((mkRat (28883) 62500), (mkRat (642961) 1000000)), ((mkRat (570781) 1000000), (mkRat (372351) 500000))]
theorem mmmm_node_rmmmmpmmmStage1Cut1_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1CutData1 = some mmmm_node_rmmmmpmmmStage1CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData2 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmpmmmStage1CutBox2 : Box := [((mkRat (155111) 200000), (mkRat (456021) 500000)), ((mkRat (4093) 10000), (mkRat (197999) 250000)), ((mkRat (115809) 1000000), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (107551) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (19769) 125000), (mkRat (476749) 1000000)), ((mkRat (283703) 1000000), (mkRat (703099) 1000000)), ((mkRat (44343) 50000), 1), ((mkRat (222151) 250000), 1), ((mkRat (203981) 250000), (mkRat (447421) 500000)), ((mkRat (9578) 15625), (mkRat (394599) 500000)), ((mkRat (28883) 62500), (mkRat (642961) 1000000)), ((mkRat (570781) 1000000), (mkRat (372351) 500000))]
theorem mmmm_node_rmmmmpmmmStage1Cut2_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox1 mmmm_node_rmmmmpmmmStage1CutData2 = some mmmm_node_rmmmmpmmmStage1CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData3 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmpmmmStage1CutBox3 : Box := [((mkRat (387787) 500000), (mkRat (456021) 500000)), ((mkRat (4093) 10000), (mkRat (197999) 250000)), ((mkRat (115809) 1000000), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (107551) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (44039) 250000), (mkRat (230593) 500000)), ((mkRat (283703) 1000000), (mkRat (703099) 1000000)), ((mkRat (44343) 50000), 1), ((mkRat (222151) 250000), 1), ((mkRat (203981) 250000), (mkRat (44741) 50000)), ((mkRat (9578) 15625), (mkRat (394599) 500000)), ((mkRat (28883) 62500), (mkRat (642961) 1000000)), ((mkRat (570781) 1000000), (mkRat (372351) 500000))]
theorem mmmm_node_rmmmmpmmmStage1Cut3_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox2 mmmm_node_rmmmmpmmmStage1CutData3 = some mmmm_node_rmmmmpmmmStage1CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData4 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmpmmmStage1CutBox4 : Box := [((mkRat (387787) 500000), (mkRat (456021) 500000)), ((mkRat (4093) 10000), (mkRat (197999) 250000)), ((mkRat (115809) 1000000), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (107551) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (44039) 250000), (mkRat (230593) 500000)), ((mkRat (2383) 8000), (mkRat (703099) 1000000)), ((mkRat (44343) 50000), 1), ((mkRat (222151) 250000), 1), ((mkRat (203981) 250000), (mkRat (44741) 50000)), ((mkRat (9578) 15625), (mkRat (786883) 1000000)), ((mkRat (466439) 1000000), (mkRat (160273) 250000)), ((mkRat (286371) 500000), (mkRat (372351) 500000))]
theorem mmmm_node_rmmmmpmmmStage1Cut4_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox3 mmmm_node_rmmmmpmmmStage1CutData4 = some mmmm_node_rmmmmpmmmStage1CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData5 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 20).take 5
def mmmm_node_rmmmmpmmmStage1CutBox5 : Box := [((mkRat (387787) 500000), (mkRat (456021) 500000)), ((mkRat (4093) 10000), (mkRat (197999) 250000)), ((mkRat (115809) 1000000), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (107551) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (44039) 250000), (mkRat (230593) 500000)), ((mkRat (7561) 25000), (mkRat (174601) 250000)), ((mkRat (44343) 50000), 1), ((mkRat (222151) 250000), 1), ((mkRat (817097) 1000000), (mkRat (44741) 50000)), ((mkRat (9578) 15625), (mkRat (786883) 1000000)), ((mkRat (466439) 1000000), (mkRat (160273) 250000)), ((mkRat (286371) 500000), (mkRat (74287) 100000))]
theorem mmmm_node_rmmmmpmmmStage1Cut5_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox4 mmmm_node_rmmmmpmmmStage1CutData5 = some mmmm_node_rmmmmpmmmStage1CutBox5 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData6 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 25).take 5
def mmmm_node_rmmmmpmmmStage1CutBox6 : Box := [((mkRat (387787) 500000), (mkRat (456021) 500000)), ((mkRat (409321) 1000000), (mkRat (197999) 250000)), ((mkRat (7339) 62500), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (107551) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (44039) 250000), (mkRat (230593) 500000)), ((mkRat (7561) 25000), (mkRat (43211) 62500)), ((mkRat (44343) 50000), 1), ((mkRat (222151) 250000), 1), ((mkRat (817097) 1000000), (mkRat (44741) 50000)), ((mkRat (122739) 200000), (mkRat (786883) 1000000)), ((mkRat (466439) 1000000), (mkRat (160273) 250000)), ((mkRat (286371) 500000), (mkRat (74287) 100000))]
theorem mmmm_node_rmmmmpmmmStage1Cut6_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox5 mmmm_node_rmmmmpmmmStage1CutData6 = some mmmm_node_rmmmmpmmmStage1CutBox6 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData7 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 30).take 5
def mmmm_node_rmmmmpmmmStage1CutBox7 : Box := [((mkRat (387787) 500000), (mkRat (22789) 25000)), ((mkRat (409321) 1000000), (mkRat (197991) 250000)), ((mkRat (7339) 62500), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (44039) 250000), (mkRat (230593) 500000)), ((mkRat (7561) 25000), (mkRat (43211) 62500)), ((mkRat (111037) 125000), 1), ((mkRat (890219) 1000000), 1), ((mkRat (817097) 1000000), (mkRat (44741) 50000)), ((mkRat (122739) 200000), (mkRat (786883) 1000000)), ((mkRat (466439) 1000000), (mkRat (160273) 250000)), ((mkRat (286371) 500000), (mkRat (74287) 100000))]
theorem mmmm_node_rmmmmpmmmStage1Cut7_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox6 mmmm_node_rmmmmpmmmStage1CutData7 = some mmmm_node_rmmmmpmmmStage1CutBox7 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData8 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 35).take 5
def mmmm_node_rmmmmpmmmStage1CutBox8 : Box := [((mkRat (387871) 500000), (mkRat (22789) 25000)), ((mkRat (409321) 1000000), (mkRat (197991) 250000)), ((mkRat (7339) 62500), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18447) 40000)), ((mkRat (7561) 25000), (mkRat (43211) 62500)), ((mkRat (111037) 125000), 1), ((mkRat (890219) 1000000), 1), ((mkRat (817097) 1000000), (mkRat (894627) 1000000)), ((mkRat (122739) 200000), (mkRat (786883) 1000000)), ((mkRat (466439) 1000000), (mkRat (128087) 200000)), ((mkRat (286371) 500000), (mkRat (74287) 100000))]
theorem mmmm_node_rmmmmpmmmStage1Cut8_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox7 mmmm_node_rmmmmpmmmStage1CutData8 = some mmmm_node_rmmmmpmmmStage1CutBox8 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData9 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 40).take 5
def mmmm_node_rmmmmpmmmStage1CutBox9 : Box := [((mkRat (387871) 500000), (mkRat (22789) 25000)), ((mkRat (409321) 1000000), (mkRat (197991) 250000)), ((mkRat (7339) 62500), (mkRat (45441) 200000)), ((mkRat (50981) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18447) 40000)), ((mkRat (151639) 500000), (mkRat (43211) 62500)), ((mkRat (111037) 125000), 1), ((mkRat (890219) 1000000), 1), ((mkRat (817097) 1000000), (mkRat (894627) 1000000)), ((mkRat (122739) 200000), (mkRat (392321) 500000)), ((mkRat (46897) 100000), (mkRat (128087) 200000)), ((mkRat (574357) 1000000), (mkRat (29643) 40000))]
theorem mmmm_node_rmmmmpmmmStage1Cut9_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox8 mmmm_node_rmmmmpmmmStage1CutData9 = some mmmm_node_rmmmmpmmmStage1CutBox9 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData10 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 45).take 5
def mmmm_node_rmmmmpmmmStage1CutBox10 : Box := [((mkRat (387871) 500000), (mkRat (22789) 25000)), ((mkRat (409321) 1000000), (mkRat (197991) 250000)), ((mkRat (7339) 62500), (mkRat (45441) 200000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18447) 40000)), ((mkRat (151639) 500000), (mkRat (345141) 500000)), ((mkRat (111037) 125000), 1), ((mkRat (890219) 1000000), 1), ((mkRat (409161) 500000), (mkRat (894627) 1000000)), ((mkRat (614711) 1000000), (mkRat (392321) 500000)), ((mkRat (46897) 100000), (mkRat (128087) 200000)), ((mkRat (574357) 1000000), (mkRat (29643) 40000))]
theorem mmmm_node_rmmmmpmmmStage1Cut10_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox9 mmmm_node_rmmmmpmmmStage1CutData10 = some mmmm_node_rmmmmpmmmStage1CutBox10 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData11 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 50).take 5
def mmmm_node_rmmmmpmmmStage1CutBox11 : Box := [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18447) 40000)), ((mkRat (151639) 500000), (mkRat (345141) 500000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (409161) 500000), (mkRat (894627) 1000000)), ((mkRat (614711) 1000000), (mkRat (392321) 500000)), ((mkRat (46897) 100000), (mkRat (128087) 200000)), ((mkRat (574357) 1000000), (mkRat (29643) 40000))]
theorem mmmm_node_rmmmmpmmmStage1Cut11_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox10 mmmm_node_rmmmmpmmmStage1CutData11 = some mmmm_node_rmmmmpmmmStage1CutBox11 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData12 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 55).take 5
def mmmm_node_rmmmmpmmmStage1CutBox12 : Box := [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (345141) 500000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (409161) 500000), (mkRat (894627) 1000000)), ((mkRat (614711) 1000000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmStage1Cut12_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox11 mmmm_node_rmmmmpmmmStage1CutData12 = some mmmm_node_rmmmmpmmmStage1CutBox12 := by
  decide +kernel

def mmmm_node_rmmmmpmmmStage1CutData13 : List Cut := (mmmm_node_rmmmmpmmmStage1.coordinate.updates.drop 60).take 3
def mmmm_node_rmmmmpmmmStage1CutBox13 : Box := [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmStage1Cut13_checked : fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1CutBox12 mmmm_node_rmmmmpmmmStage1CutData13 = some mmmm_node_rmmmmpmmmStage1CutBox13 := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmStage1Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1.coordinate.updates = some mmmm_node_rmmmmpmmmStage1.coordinate.final := by
  let chunks := mmmm_node_rmmmmpmmmStage1CutData1 ++ (mmmm_node_rmmmmpmmmStage1CutData2 ++ (mmmm_node_rmmmmpmmmStage1CutData3 ++ (mmmm_node_rmmmmpmmmStage1CutData4 ++ (mmmm_node_rmmmmpmmmStage1CutData5 ++ (mmmm_node_rmmmmpmmmStage1CutData6 ++ (mmmm_node_rmmmmpmmmStage1CutData7 ++ (mmmm_node_rmmmmpmmmStage1CutData8 ++ (mmmm_node_rmmmmpmmmStage1CutData9 ++ (mmmm_node_rmmmmpmmmStage1CutData10 ++ (mmmm_node_rmmmmpmmmStage1CutData11 ++ (mmmm_node_rmmmmpmmmStage1CutData12 ++ (mmmm_node_rmmmmpmmmStage1CutData13))))))))))))
  have hUpdates : chunks = mmmm_node_rmmmmpmmmStage1.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmpmmmStage1CutBox13 = mmmm_node_rmmmmpmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1Input updates = some mmmm_node_rmmmmpmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmpmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut4_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut5_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut6_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut7_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut8_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut9_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut10_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut11_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmStage1Cut12_checked (mmmm_node_rmmmmpmmmStage1Cut13_checked))))))))))))))

theorem mmmm_node_rmmmmpmmmStage1Coordinate_checked :
    mmmm_node_rmmmmpmmmStage1.coordinate.check .mmmm mmmm_node_rmmmmpmmmStage1Input mmmm_node_rmmmmpmmmStage1Facts4 mmmm_node_rmmmmpmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmpmmmStage1Factors_checked mmmm_node_rmmmmpmmmStage1Cuts_checked

theorem mmmm_node_rmmmmpmmmStage1_checked : mmmm_node_rmmmmpmmmStage1.check .mmmm mmmm_node_rmmmmpmmmStage1Input (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmpmmmStage1Signs_checked mmmm_node_rmmmmpmmmStage1Area_checked (mmmm_node_rmmmmpmmmStage1Records_eq ▸ mmmm_node_rmmmmpmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
