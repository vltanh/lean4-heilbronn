module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3153864091) 31250000000)),
    .box (0, 3, 9) true ((mkRat (-13590937397) 500000000000)),
    .box (0, 4, 5) false ((mkRat (-35828798087) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-18438282979) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-6653513747) 20000000000)),
    .box (0, 5, 8) true ((mkRat (2461225453) 125000000000)),
    .box (1, 2, 9) true ((mkRat (13079184313) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-18389820801) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-4800653917) 15625000000)),
    .box (1, 5, 8) true ((mkRat (-32893447169) 125000000000)),
    .box (1, 5, 9) true ((mkRat (-51139587423) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (822480201) 100000000000)),
    .box (2, 5, 7) false ((mkRat (59950961071) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (23983868803) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-36358919787) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-43538302041) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-180474913) 40000000000)),
    .box (3, 6, 8) false ((mkRat (6935759019) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-354994247283) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-1761050391) 125000000000)),
    .box (4, 6, 7) true ((mkRat (8152745329) 125000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (79895231523) 125000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (4125031887) 15625000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (172632481861) 250000000000)),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (5304589) 31250000))),
    (.floor (0, 1, 7) false, ((mkRat (7817563) 12500000))),
    (.floor (0, 1, 8) false, ((mkRat (90571511) 250000000))),
    (.floor (0, 3, 4) true, ((mkRat (183016832007) 200000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 5) false, ((mkRat (35828798087) 200000000000))),
    (.floor (0, 4, 7) false, ((mkRat (142691836833) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (308971) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (6653513747) 20000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (470491) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (20048092001) 100000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (470491) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30928567451) 31250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (9840120927) 12500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236417666519) 250000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (17312228609) 31250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (29794532021) 31250000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (188498289849) 250000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (35345714903) 100000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (346621541153) 500000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (185674497001) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (781337700253) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (289812408251) 500000000000)))], #[⟨.relation (.fan (0, 1, 9) 6), [25, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (177873) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [46, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (717571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [50, 37, 12], ⟨areaIndex (0, 7, 9), false, ((mkRat (2111) 4000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [52, 37, 27], ⟨areaIndex (1, 4, 9), false, ((mkRat (83729) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [53, 31, 39], ⟨areaIndex (3, 5, 9), false, ((mkRat (126811) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [55, 32, 35], ⟨areaIndex (5, 6, 7), false, ((mkRat (204669) 500000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [56, 42, 39], ⟨areaIndex (5, 7, 9), false, ((mkRat (3149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 3, 0, 14, 47], ⟨areaIndex (0, 1, 5), true, ((mkRat (4871) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 14, 6, 10, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (96197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [20, 1, 22, 0, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (214961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [66, 6, 18, 5, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (146283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [66, 7, 19, 5, 43], ⟨areaIndex (3, 4, 6), true, ((mkRat (2409) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [29, 1, 22, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (147497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 7⟩), [33, 1, 22, 65, 50], ⟨areaIndex (1, 4, 5), true, ((mkRat (61997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [60, 50, 37, 1, 22], ⟨areaIndex (0, 4, 9), false, ((mkRat (270627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [68, 65, 32, 5, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (31987) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [30, 22, 37, 69, 60], ⟨areaIndex (3, 4, 7), true, ((mkRat (12751) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [67, 14, 33, 6, 49], ⟨areaIndex (3, 5, 7), true, ((mkRat (165617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [73, 3, 22, 8, 50], ⟨areaIndex (1, 3, 7), true, ((mkRat (58149) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 6⟩), [50, 62, 35, 14, 33], ⟨areaIndex (0, 6, 7), false, ((mkRat (262483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [73, 27, 37, 75, 52], ⟨areaIndex (3, 7, 9), true, ((mkRat (80187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 5, 9⟩), [52, 63, 33, 27, 37], ⟨areaIndex (1, 5, 7), false, ((mkRat (802017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 8, 9⟩), [36, 27, 37, 26, 52], ⟨areaIndex (7, 8, 9), true, ((mkRat (48939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [37, 57, 27, 12, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (95581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 5, 7, 8⟩), [80, 39, 15, 79, 63], ⟨areaIndex (0, 8, 9), true, ((mkRat (22691) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 5, 7⟩), [37, 24, 34, 27, 63], ⟨areaIndex (1, 4, 9), true, ((mkRat (32959) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 5, 7⟩), [37, 24, 34, 27, 60], ⟨areaIndex (5, 7, 9), true, ((mkRat (77473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [37, 28, 38, 27, 60], ⟨areaIndex (7, 8, 9), true, ((mkRat (103297) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 7 9), [37, 0, 27, 5, 82, 8, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (263719) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [37, 64, 27, 65, 82, 14, 52], ⟨areaIndex (0, 5, 9), true, ((mkRat (63161) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [22, 17, 37, 2, 27, 72, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (338039) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 5 7 8 9), [84, 13, 39, 87, 83, 16, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (120533) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [69, 87, 21, 8, 19, 10, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (204061) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 5 6), [70, 87, 32, 3, 21, 14, 50], ⟨areaIndex (1, 5, 6), true, ((mkRat (114037) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [60, 51, 37, 4, 27, 11, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (228801) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [22, 81, 37, 4, 27, 11, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (561817) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [67, 88, 32, 85, 89, 86, 71], ⟨areaIndex (3, 5, 6), true, ((mkRat (203403) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 4 5 6 7), [32, 80, 35, 86, 33, 88, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (57071) 200000))⟩⟩,
    ⟨.relation (.six 0 9 4 5 6 7), [32, 80, 35, 86, 33, 88, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (94329) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [5, 90, 65, 19, 6, 21, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (91207) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [30, 96, 95, 19, 85, 21, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (102157) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 5 7), [33, 19, 74, 21, 73, 90, 58], ⟨areaIndex (1, 6, 7), true, ((mkRat (162069) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 6 9), [72, 27, 88, 22, 95, 98, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (116531) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 4 5 7), [65, 26, 33, 4, 14, 23, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (8227) 25000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [40, 65, 92, 32, 16, 33, 76], ⟨areaIndex (4, 5, 8), true, ((mkRat (324723) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [6, 99, 86, 89, 85, 32, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (84443) 500000))⟩⟩,
    ⟨.relation (.six 5 7 1 3 4 6), [69, 94, 21, 74, 19, 33, 78], ⟨areaIndex (3, 4, 6), true, ((mkRat (204637) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 1 4 7 9), [60, 56, 22, 39, 27, 101, 37], ⟨areaIndex (1, 5, 8), false, ((mkRat (109991) 250000))⟩⟩,
    ⟨.relation (.six 5 8 1 4 7 9), [22, 39, 37, 100, 27, 101, 56], ⟨areaIndex (1, 4, 9), true, ((mkRat (74833) 500000))⟩⟩,
    ⟨.relation (.six 5 9 0 6 7 8), [87, 39, 40, 86, 16, 83, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (6333) 50000))⟩⟩,
    ⟨.relation (.six 6 9 1 4 5 8), [70, 41, 101, 97, 23, 106, 104], ⟨areaIndex (4, 6, 9), true, ((mkRat (64191) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 37, 5, 27, 1, 77, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (311813) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 5 7), [6, 84, 14, 31, 8, 39, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (24149) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [108, 46, 44], ⟨areaIndex (0, 1, 3), false, ((mkRat (878383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [93, 6, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (389403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [109, 6, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (47399) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [54, 48, 92], ⟨areaIndex (0, 3, 7), false, ((mkRat (755203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [107, 102, 88], ⟨areaIndex (0, 4, 9), true, ((mkRat (417801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [37, 114, 80], ⟨areaIndex (0, 4, 7), true, ((mkRat (1429) 1600))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [37, 105, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (167833) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [103, 93, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (6263) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 77, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (173187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [110, 19, 111, 96, 115, 116, 118], ⟨areaIndex (4, 6, 7), true, ((mkRat (396911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [46, 117, 65, 6, 112, 118], ⟨areaIndex (3, 5, 7), true, ((mkRat (3508) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [113, 120, 14, 6, 5, 115], ⟨areaIndex (0, 4, 5), true, ((mkRat (222673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 4, 5, true⟩, [50, 119, 87, 102, 121, 55], ⟨areaIndex (4, 5, 6), false, ((mkRat (86343) 1000000))⟩⟩]⟩, .interval 32 122⟩

def bittt_node_rpmpmmpppmmmpmpEndInput : Box := [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261013) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (433081) 500000)), ((mkRat (186201) 500000), (mkRat (84223) 100000))]

def bittt_node_rpmpmmpppmmmpmpEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))

def bittt_node_rpmpmmpppmmmpmpEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpmpEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpmpEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmpEndFacts0
theorem bittt_node_rpmpmmpppmmmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts0 bittt_node_rpmpmmpppmmmpmpEndSignData1 = some bittt_node_rpmpmmpppmmmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmpEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpmpEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpmpEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmpEndFacts1
theorem bittt_node_rpmpmmpppmmmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts1 bittt_node_rpmpmmpppmmmpmpEndSignData2 = some bittt_node_rpmpmmpppmmmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmpEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpmpEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpmpEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmpEndFacts2
theorem bittt_node_rpmpmmpppmmmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts2 bittt_node_rpmpmmpppmmmpmpEndSignData3 = some bittt_node_rpmpmmpppmmmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmpEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpmpEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpmpEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmpEndFacts3
theorem bittt_node_rpmpmmpppmmmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts3 bittt_node_rpmpmmpppmmmpmpEndSignData4 = some bittt_node_rpmpmmpppmmmpmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmpEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpmpEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmpmpEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmpmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmpEndFacts4
theorem bittt_node_rpmpmmpppmmmpmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts4 bittt_node_rpmpmmpppmmmpmpEndSignData5 = some bittt_node_rpmpmmpppmmmpmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpmpEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmmmpmpEnd.signs.drop 40).take 2
def bittt_node_rpmpmmpppmmmpmpEndFacts6 : List SFact := bittt_node_rpmpmmpppmmmpmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpmpEndFacts5
theorem bittt_node_rpmpmmpppmmmpmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts5 bittt_node_rpmpmmpppmmmpmpEndSignData6 = some bittt_node_rpmpmmpppmmmpmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts0 bittt_node_rpmpmmpppmmmpmpEnd.signs = some bittt_node_rpmpmmpppmmmpmpEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmmmpmpEndSignData1 ++ (bittt_node_rpmpmmpppmmmpmpEndSignData2 ++ (bittt_node_rpmpmmpppmmmpmpEndSignData3 ++ (bittt_node_rpmpmmpppmmmpmpEndSignData4 ++ (bittt_node_rpmpmmpppmmmpmpEndSignData5 ++ (bittt_node_rpmpmmpppmmmpmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts0 steps = some bittt_node_rpmpmmpppmmmpmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmpEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpmpEndSigns5_checked (bittt_node_rpmpmmpppmmmpmpEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmpmpEnd.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndSeeds_checked : bittt_node_rpmpmmpppmmmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmpEndSeeds0_checked, bittt_node_rpmpmmpppmmmpmpEndSeeds1_checked, bittt_node_rpmpmmpppmmmpmpEndSeeds2_checked, bittt_node_rpmpmmpppmmmpmpEndSeeds3_checked, bittt_node_rpmpmmpppmmmpmpEndSeeds4_checked, bittt_node_rpmpmmpppmmmpmpEndSeeds5_checked, bittt_node_rpmpmmpppmmmpmpEndSeeds6_checked, bittt_node_rpmpmmpppmmmpmpEndSeeds7_checked]

def bittt_node_rpmpmmpppmmmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (5304589) 31250000))⟩,
    ⟨17, true, ((mkRat (7817563) 12500000))⟩,
    ⟨18, true, ((mkRat (90571511) 250000000))⟩,
    ⟨34, true, ((mkRat (183016832007) 200000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (35828798087) 200000000000))⟩,
    ⟨47, true, ((mkRat (142691836833) 200000000000))⟩,
    ⟨48, true, ((mkRat (308971) 1000000))⟩,
    ⟨49, true, ((mkRat (6653513747) 20000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (470491) 500000))⟩,
    ⟨14, false, ((mkRat (20048092001) 100000000000))⟩,
    ⟨17, false, ((mkRat (470491) 500000))⟩,
    ⟨34, false, ((mkRat (30928567451) 31250000000))⟩,
    ⟨37, false, ((mkRat (9840120927) 12500000000))⟩,
    ⟨38, false, ((mkRat (236417666519) 250000000000))⟩,
    ⟨45, false, ((mkRat (17312228609) 31250000000))⟩,
    ⟨47, false, ((mkRat (29794532021) 31250000000))⟩,
    ⟨78, false, ((mkRat (188498289849) 250000000000))⟩,
    ⟨147, false, ((mkRat (35345714903) 100000000000))⟩,
    ⟨358, false, ((mkRat (346621541153) 500000000000))⟩,
    ⟨378, false, ((mkRat (185674497001) 500000000000))⟩,
    ⟨457, false, ((mkRat (781337700253) 1000000000000))⟩,
    ⟨578, false, ((mkRat (289812408251) 500000000000))⟩,
    ⟨19, true, ((mkRat (177873) 500000))⟩,
    ⟨345, false, ((mkRat (717571) 1000000))⟩,
    ⟨79, false, ((mkRat (2111) 4000))⟩,
    ⟨149, false, ((mkRat (83729) 500000))⟩,
    ⟨359, false, ((mkRat (126811) 250000))⟩,
    ⟨567, false, ((mkRat (204669) 500000))⟩,
    ⟨579, false, ((mkRat (3149) 8000))⟩,
    ⟨15, true, ((mkRat (4871) 31250))⟩,
    ⟨45, true, ((mkRat (96197) 500000))⟩,
    ⟨134, true, ((mkRat (214961) 1000000))⟩,
    ⟨345, true, ((mkRat (146283) 500000))⟩,
    ⟨346, true, ((mkRat (2409) 15625))⟩,
    ⟨134, true, ((mkRat (147497) 500000))⟩,
    ⟨145, true, ((mkRat (61997) 500000))⟩,
    ⟨49, false, ((mkRat (270627) 500000))⟩,
    ⟨46, true, ((mkRat (31987) 200000))⟩,
    ⟨347, true, ((mkRat (12751) 40000))⟩,
    ⟨357, true, ((mkRat (165617) 1000000))⟩,
    ⟨137, true, ((mkRat (58149) 200000))⟩,
    ⟨67, false, ((mkRat (262483) 500000))⟩,
    ⟨379, true, ((mkRat (80187) 500000))⟩,
    ⟨157, false, ((mkRat (802017) 1000000))⟩,
    ⟨789, true, ((mkRat (48939) 500000))⟩,
    ⟨79, true, ((mkRat (95581) 250000))⟩,
    ⟨89, true, ((mkRat (22691) 200000))⟩,
    ⟨149, true, ((mkRat (32959) 250000))⟩,
    ⟨579, true, ((mkRat (77473) 250000))⟩,
    ⟨789, true, ((mkRat (103297) 1000000))⟩,
    ⟨39, true, ((mkRat (263719) 500000))⟩,
    ⟨59, true, ((mkRat (63161) 500000))⟩,
    ⟨67, true, ((mkRat (338039) 1000000))⟩,
    ⟨69, true, ((mkRat (120533) 1000000))⟩,
    ⟨346, true, ((mkRat (204061) 1000000))⟩,
    ⟨156, true, ((mkRat (114037) 1000000))⟩,
    ⟨89, false, ((mkRat (228801) 1000000))⟩,
    ⟨78, true, ((mkRat (561817) 1000000))⟩,
    ⟨356, true, ((mkRat (203403) 1000000))⟩,
    ⟨567, true, ((mkRat (57071) 200000))⟩,
    ⟨49, true, ((mkRat (94329) 250000))⟩,
    ⟨16, true, ((mkRat (91207) 500000))⟩,
    ⟨169, true, ((mkRat (102157) 1000000))⟩,
    ⟨167, true, ((mkRat (162069) 1000000))⟩,
    ⟨469, true, ((mkRat (116531) 1000000))⟩,
    ⟨158, true, ((mkRat (8227) 25000))⟩,
    ⟨458, true, ((mkRat (324723) 1000000))⟩,
    ⟨46, true, ((mkRat (84443) 500000))⟩,
    ⟨346, true, ((mkRat (204637) 1000000))⟩,
    ⟨158, false, ((mkRat (109991) 250000))⟩,
    ⟨149, true, ((mkRat (74833) 500000))⟩,
    ⟨569, true, ((mkRat (6333) 50000))⟩,
    ⟨469, true, ((mkRat (64191) 500000))⟩,
    ⟨134, true, ((mkRat (311813) 1000000))⟩,
    ⟨357, true, ((mkRat (24149) 125000))⟩,
    ⟨13, false, ((mkRat (878383) 1000000))⟩,
    ⟨36, true, ((mkRat (389403) 1000000))⟩,
    ⟨37, true, ((mkRat (47399) 125000))⟩,
    ⟨37, false, ((mkRat (755203) 1000000))⟩,
    ⟨49, true, ((mkRat (417801) 1000000))⟩,
    ⟨47, true, ((mkRat (1429) 1600))⟩,
    ⟨147, true, ((mkRat (167833) 500000))⟩,
    ⟨345, true, ((mkRat (6263) 12500))⟩,
    ⟨347, true, ((mkRat (173187) 500000))⟩,
    ⟨467, true, ((mkRat (396911) 1000000))⟩,
    ⟨357, true, ((mkRat (3508) 15625))⟩,
    ⟨45, true, ((mkRat (222673) 1000000))⟩,
    ⟨456, false, ((mkRat (86343) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmpmpEndRecords_eq : bittt_node_rpmpmmpppmmmpmpEndRecords = bittt_node_rpmpmmpppmmmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpmpEndArea0_checked :
    bittt_node_rpmpmmpppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 bittt_node_rpmpmmpppmmmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndArea1_checked :
    bittt_node_rpmpmmpppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 bittt_node_rpmpmmpppmmmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndArea2_checked :
    bittt_node_rpmpmmpppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 bittt_node_rpmpmmpppmmmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndArea3_checked :
    bittt_node_rpmpmmpppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 bittt_node_rpmpmmpppmmmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndArea4_checked :
    bittt_node_rpmpmmpppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 bittt_node_rpmpmmpppmmmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndArea5_checked :
    bittt_node_rpmpmmpppmmmpmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 bittt_node_rpmpmmpppmmmpmpEndRecords (60,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpmpEndArea_checked :
    bittt_node_rpmpmmpppmmmpmpEnd.area.check .bittt bittt_node_rpmpmmpppmmmpmpEndInput bittt_node_rpmpmmpppmmmpmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 6)] bittt_node_rpmpmmpppmmmpmpEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpmpEndArea0_checked, bittt_node_rpmpmmpppmmmpmpEndArea1_checked, bittt_node_rpmpmmpppmmmpmpEndArea2_checked, bittt_node_rpmpmmpppmmmpmpEndArea3_checked, bittt_node_rpmpmmpppmmmpmpEndArea4_checked, bittt_node_rpmpmmpppmmmpmpEndArea5_checked]

theorem bittt_node_rpmpmmpppmmmpmpEnd_checked : bittt_node_rpmpmmpppmmmpmpEnd.check .bittt bittt_node_rpmpmmpppmmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpppmmmpmpEndSigns_checked bittt_node_rpmpmmpppmmmpmpEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmpmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmpmp : Branch :=
  .area bittt_node_rpmpmmpppmmmpmpEnd

theorem bittt_node_rpmpmmpppmmmpmp_checked : bittt_node_rpmpmmpppmmmpmp.check .bittt [((mkRat (347) 500), (mkRat (470491) 500000)), ((mkRat (436003) 1000000), (mkRat (111693) 125000)), ((mkRat (52037) 500000), (mkRat (398563) 1000000)), ((mkRat (6177) 62500), (mkRat (42611) 200000)), ((mkRat (44917) 200000), (mkRat (141373) 250000)), ((mkRat (58183) 500000), (mkRat (213283) 1000000)), ((mkRat (15287) 62500), (mkRat (20443) 31250)), ((mkRat (180827) 500000), (mkRat (715311) 1000000)), ((mkRat (22529) 25000), 1), ((mkRat (235627) 500000), (mkRat (880997) 1000000)), ((mkRat (261013) 500000), (mkRat (440149) 500000)), ((mkRat (374163) 500000), 1), ((mkRat (512117) 1000000), (mkRat (433081) 500000)), ((mkRat (186201) 500000), (mkRat (84223) 100000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmpmpEnd.check .bittt bittt_node_rpmpmmpppmmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
