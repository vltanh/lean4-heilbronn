module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmppmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmppmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-13223675489) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-44530838903) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-22597137509) 250000000000)),
    .box (1, 5, 7) true ((mkRat (2121380297) 50000000000)),
    .box (1, 5, 8) true ((mkRat (14725885713) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-2621839241) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-1564770547) 125000000000)),
    .box (1, 7, 9) false ((mkRat (78505316787) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (2630145939) 50000000000)),
    .box (2, 5, 7) false ((mkRat (21657891009) 250000000000)),
    .box (3, 5, 8) false ((mkRat (645022647) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-10641410977) 500000000000)),
    .box (4, 6, 7) true ((mkRat (45865528913) 1000000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (6639912213) 62500000000))),
    (.floor (0, 3, 4) true, ((mkRat (876606532663) 1000000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (26125581819) 250000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (931169030841) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (964971) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (850692379383) 1000000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (297501524271) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (964971) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (3870021639) 3906250000))),
    (.cap (0, 3, 5) true .box, ((mkRat (4573457457) 6250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (6429316029) 7812500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5965776801) 6250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (50224144357) 62500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (185451999811) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (280820689481) 500000000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [15, 2, 17, 0, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (97177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [18, 1, 21, 0, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (106371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [49, 6, 48, 5, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (119033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [50, 7, 30, 5, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (126537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 9, 33, 8, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (237) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [28, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (133739) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [15, 10, 24, 1, 17, 5, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (138261) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [54, 11, 6, 21, 2, 28, 37], ⟨areaIndex (4, 5, 8), true, ((mkRat (11719) 125000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [52, 11, 14, 28, 9, 34, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (95197) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [53, 12, 5, 22, 1, 30, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (21267) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [57, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (58467) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [55, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (34969) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [25, 26, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (312537) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 33, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (281197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 17, 4, 2, 5, 53, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (225789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [36, 17, 4, 2, 58, 20, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (28227) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 54, 6, 2, 59, 21, 61], ⟨areaIndex (4, 5, 8), true, ((mkRat (27579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 62, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (671937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [65, 30, 12, 7, 0, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (115189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [65, 30, 12, 7, 5, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (152577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 59, 61, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (6789) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 67, 26, 25, 17, 54, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (49337) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 30, 27, 25, 16, 53, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (2033) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 66, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (378391) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 67, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (745149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [63, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (74727) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [64, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (64779) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (16089) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [75, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (13869) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 1, 69, 5, 66, 10, 72], ⟨areaIndex (1, 3, 5), true, ((mkRat (28413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [36, 17, 4, 2, 73, 70, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (114551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 77, 6, 2, 74, 21, 75], ⟨areaIndex (4, 5, 8), true, ((mkRat (149041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [71, 69, 12, 2, 5, 76, 67], ⟨areaIndex (3, 4, 5), true, ((mkRat (23661) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 80, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (165279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [81, 30, 12, 7, 0, 77], ⟨areaIndex (1, 3, 6), true, ((mkRat (11761) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [81, 30, 12, 7, 5, 80], ⟨areaIndex (3, 4, 6), true, ((mkRat (156597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 74, 75, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (145451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 83, 26, 25, 17, 77, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (99151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 30, 27, 25, 16, 76, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (10247) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 82, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (754361) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 83, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (741129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [78, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (300551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [79, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (335041) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (331451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [91, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (139809) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 1, 85, 5, 82, 10, 88], ⟨areaIndex (1, 3, 5), true, ((mkRat (143703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [36, 17, 4, 2, 89, 86, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (114809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 93, 6, 2, 90, 21, 91], ⟨areaIndex (4, 5, 8), true, ((mkRat (6081) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [87, 85, 12, 2, 5, 92, 83], ⟨areaIndex (3, 4, 5), true, ((mkRat (238721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 96, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (131801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [97, 30, 12, 7, 0, 93], ⟨areaIndex (1, 3, 6), true, ((mkRat (59109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [97, 30, 12, 7, 5, 96], ⟨areaIndex (3, 4, 6), true, ((mkRat (157397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 90, 91, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (36957) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 99, 26, 25, 17, 93, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (24839) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 30, 27, 25, 16, 92, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (20531) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 98, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (753753) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 99, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (740329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [94, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (300809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [95, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (13521) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (83457) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [107, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (28017) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 1, 101, 5, 98, 10, 104], ⟨areaIndex (1, 3, 5), true, ((mkRat (72089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [36, 17, 4, 2, 105, 102, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (14357) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 109, 6, 2, 106, 21, 107], ⟨areaIndex (4, 5, 8), true, ((mkRat (152819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [103, 101, 12, 2, 5, 108, 99], ⟨areaIndex (3, 4, 5), true, ((mkRat (47861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 112, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (658421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [113, 30, 12, 7, 0, 109], ⟨areaIndex (1, 3, 6), true, ((mkRat (11839) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [113, 30, 12, 7, 5, 112], ⟨areaIndex (3, 4, 6), true, ((mkRat (157619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 106, 107, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (148441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 115, 26, 25, 17, 109, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (12427) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 30, 27, 25, 16, 108, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (102701) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 114, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (753581) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 115, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (740107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [110, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (37607) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [111, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (338819) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 116], ⟨areaIndex (3, 4, 8), true, ((mkRat (334441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [123, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (28031) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 1, 117, 5, 114, 10, 120], ⟨areaIndex (1, 3, 5), true, ((mkRat (72157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [36, 17, 4, 2, 121, 118, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (57433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 125, 6, 2, 122, 21, 123], ⟨areaIndex (4, 5, 8), true, ((mkRat (153031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [119, 117, 12, 2, 5, 124, 115], ⟨areaIndex (3, 4, 5), true, ((mkRat (119733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 128, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (32913) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [129, 30, 12, 7, 0, 125], ⟨areaIndex (1, 3, 6), true, ((mkRat (59219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [129, 30, 12, 7, 5, 128], ⟨areaIndex (3, 4, 6), true, ((mkRat (1971) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 122, 123, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (148601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 131, 26, 25, 17, 125, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (99433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 30, 27, 25, 16, 124, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (12839) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 130, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (753533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 131, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (370023) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [126, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (150433) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [127, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (339031) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (334601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [139, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (70087) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 1, 133, 5, 130, 10, 136], ⟨areaIndex (1, 3, 5), true, ((mkRat (4511) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [36, 17, 4, 2, 137, 134, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (28717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 141, 6, 2, 138, 21, 139], ⟨areaIndex (4, 5, 8), true, ((mkRat (2392) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 133, 12, 2, 5, 140, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (239511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 144, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (131643) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [145, 30, 12, 7, 0, 141], ⟨areaIndex (1, 3, 6), true, ((mkRat (118451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [145, 30, 12, 7, 5, 144], ⟨areaIndex (3, 4, 6), true, ((mkRat (157697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 138, 139, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (37161) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 147, 26, 25, 17, 141, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (99437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 30, 27, 25, 16, 140, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (20543) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 146, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (9419) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 147, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (740029) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [142, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (75217) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [143, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (21193) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 148], ⟨areaIndex (3, 4, 8), true, ((mkRat (83661) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [155, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (140179) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 1, 149, 5, 146, 10, 152], ⟨areaIndex (1, 3, 5), true, ((mkRat (72181) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 155, 14, 154, 52, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (15169) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [36, 17, 4, 2, 153, 150, 26], ⟨areaIndex (4, 5, 6), true, ((mkRat (114869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 157, 6, 2, 154, 21, 155], ⟨areaIndex (4, 5, 8), true, ((mkRat (9569) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [151, 149, 12, 2, 5, 156, 147], ⟨areaIndex (3, 4, 5), true, ((mkRat (119761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 161, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (164551) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [162, 30, 12, 7, 0, 157], ⟨areaIndex (1, 3, 6), true, ((mkRat (23691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [162, 30, 12, 7, 5, 161], ⟨areaIndex (3, 4, 6), true, ((mkRat (157701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 154, 155, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (29731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [152, 159, 12, 10, 9, 29, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (121871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [45, 160, 13, 10, 14, 158, 35], ⟨areaIndex (5, 7, 9), true, ((mkRat (6237) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 164, 26, 25, 17, 157, 19], ⟨areaIndex (1, 5, 6), true, ((mkRat (99439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 163, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (188379) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [41, 164, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (29601) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [159, 10, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (300869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [160, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (10597) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 165], ⟨areaIndex (3, 4, 8), true, ((mkRat (66931) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [52, 166, 167], ⟨areaIndex (3, 5, 7), true, ((mkRat (316463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [173, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (7009) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 1, 168, 5, 163, 10, 170], ⟨areaIndex (1, 3, 5), true, ((mkRat (28873) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 176, 6, 2, 172, 21, 173], ⟨areaIndex (4, 5, 8), true, ((mkRat (38277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [169, 168, 12, 2, 5, 175, 164], ⟨areaIndex (3, 4, 5), true, ((mkRat (119763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 178, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (3291) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [179, 30, 12, 7, 0, 176], ⟨areaIndex (1, 3, 6), true, ((mkRat (14807) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [179, 30, 12, 7, 5, 178], ⟨areaIndex (3, 4, 6), true, ((mkRat (157703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 14, 9, 172, 173, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (74329) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 180, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (150703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [177, 10, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (84777) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [25, 26, 181], ⟨areaIndex (2, 3, 4), true, ((mkRat (343703) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 182], ⟨areaIndex (3, 4, 8), true, ((mkRat (167329) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [186, 1, 21, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (140181) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 186, 14, 184, 52, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (151693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [185, 39, 41], ⟨areaIndex (0, 2, 4), false, ((mkRat (37781) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [183, 168, 12, 2, 5, 187, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (239527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 190, 10, 6, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (658199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [191, 30, 12, 7, 8, 174], ⟨areaIndex (3, 6, 7), true, ((mkRat (142773) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 189 (0, 2, 4) true, [((mkRat (37781) 40000), []), (-1, [1])]⟩,
    ⟨.endpoint 8 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 185 (2, 3, 4) true, [((mkRat (656297) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 24 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 192 (3, 6, 7) false, [((mkRat (-142773) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 188 (4, 7, 9) false, [((mkRat (-151693) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 33 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 171 (0, 4, 6) false, [((mkRat (-300869) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 180 (1, 3, 6) false, [((mkRat (-14807) 125000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (771) 8000))⟩,
    ⟨1, 1, false, ((mkRat (37781) 40000))⟩,
    ⟨2, 2, false, ((mkRat (308163) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (37633) 50000))⟩,
    ⟨3, 3, true, ((mkRat (771) 8000))⟩,
    ⟨4, 1, false, ((mkRat (452851) 500000))⟩,
    ⟨5, 10, false, ((mkRat (881559) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (881557) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (3779) 8000))⟩,
    ⟨7, 11, true, ((mkRat (162053) 200000))⟩,
    ⟨8, 0, false, ((mkRat (482277) 500000))⟩,
    ⟨9, 1, true, ((mkRat (330621) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (507311) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (364923) 500000))⟩,
    ⟨10, 5, true, ((mkRat (80417) 250000))⟩,
    ⟨11, 6, false, ((mkRat (27433) 31250))⟩,
    ⟨12, 12, true, ((mkRat (407521) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (166619) 500000))⟩,
    ⟨13, 13, false, ((mkRat (158269) 200000))⟩,
    ⟨14, 12, false, ((mkRat (173207) 200000))⟩,
    ⟨15, 7, true, ((mkRat (30579) 250000))⟩,
    ⟨16, 4, true, ((mkRat (31) 250))⟩,
    ⟨17, 6, true, ((mkRat (312657) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (640873) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (40019) 100000))⟩,
    ⟨20, 8, true, ((mkRat (608787) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (51341) 500000))⟩,
    ⟨2, 2, false, ((mkRat (77021) 250000))⟩,
    ⟨2, 9, true, ((mkRat (756511) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (96417) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (905591) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (440299) 500000))⟩,
    ⟨6, 9, false, ((mkRat (176281) 200000))⟩,
    ⟨6, 10, true, ((mkRat (119591) 250000))⟩,
    ⟨7, 11, true, ((mkRat (408193) 500000))⟩,
    ⟨8, 0, false, ((mkRat (959369) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (10387) 31250))⟩,
    ⟨9, 4, false, ((mkRat (63127) 125000))⟩,
    ⟨9, 5, false, ((mkRat (72531) 100000))⟩,
    ⟨10, 5, true, ((mkRat (160871) 500000))⟩,
    ⟨11, 6, false, ((mkRat (438867) 500000))⟩,
    ⟨12, 12, true, ((mkRat (41017) 100000))⟩,
    ⟨12, 13, true, ((mkRat (338641) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (790941) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (2703) 3125))⟩,
    ⟨15, 7, true, ((mkRat (7819) 62500))⟩,
    ⟨16, 4, true, ((mkRat (124021) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (312931) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (318553) 500000))⟩,
    ⟨19, 3, false, ((mkRat (197987) 500000))⟩,
    ⟨20, 8, true, ((mkRat (612577) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (20539) 200000))⟩,
    ⟨2, 2, false, ((mkRat (305929) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (189227) 250000))⟩,
    ⟨3, 3, true, ((mkRat (48469) 500000))⟩,
    ⟨4, 1, false, ((mkRat (902849) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (220143) 250000))⟩,
    ⟨6, 9, false, ((mkRat (881323) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (479509) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (204291) 250000))⟩,
    ⟨8, 0, false, ((mkRat (59843) 62500))⟩,
    ⟨9, 1, true, ((mkRat (333071) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (502339) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (144591) 200000))⟩,
    ⟨10, 5, true, ((mkRat (322441) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (436811) 500000))⟩,
    ⟨12, 12, true, ((mkRat (410981) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (339857) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (395377) 500000))⟩,
    ⟨14, 12, false, ((mkRat (864791) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (7821) 62500))⟩,
    ⟨16, 4, true, ((mkRat (3883) 31250))⟩,
    ⟨17, 6, true, ((mkRat (312999) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (127019) 200000))⟩,
    ⟨20, 8, true, ((mkRat (1916) 3125))⟩],
    [((mkRat (347) 500), (mkRat (59843) 62500)), ((mkRat (333071) 1000000), (mkRat (902849) 1000000)), ((mkRat (20539) 200000), (mkRat (305929) 1000000)), ((mkRat (48469) 500000), (mkRat (197987) 500000)), ((mkRat (3883) 31250), (mkRat (502339) 1000000)), ((mkRat (322441) 1000000), (mkRat (144591) 200000)), ((mkRat (312999) 1000000), (mkRat (436811) 500000)), ((mkRat (7821) 62500), (mkRat (127019) 200000)), ((mkRat (1916) 3125), 1), ((mkRat (189227) 250000), (mkRat (881323) 1000000)), ((mkRat (479509) 1000000), (mkRat (220143) 250000)), ((mkRat (204291) 250000), 1), ((mkRat (410981) 1000000), (mkRat (864791) 1000000)), ((mkRat (339857) 1000000), (mkRat (395377) 500000))]⟩⟩

def bittt_node_rmpppmmmmppmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-75292354161) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-6151789247) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-24465743901) 250000000000)),
    .box (1, 5, 7) true ((mkRat (330285993) 15625000000)),
    .box (1, 5, 8) true ((mkRat (2548274069) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-112172477) 5000000000)),
    .box (1, 6, 8) true ((mkRat (-32000211509) 1000000000000)),
    .box (1, 7, 9) false ((mkRat (712318287) 10000000000)),
    .box (1, 8, 9) false ((mkRat (20700239339) 500000000000)),
    .box (2, 5, 7) false ((mkRat (11776100391) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-32723609349) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-3430273299) 100000000000)),
    .box (4, 6, 7) true ((mkRat (18437373243) 500000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (333071) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (107395746311) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (439430035077) 500000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (6686030381) 62500000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (54029192707) 62500000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (59843) 62500))),
    (.cap (0, 1, 8) false .box, ((mkRat (13174017549) 15625000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (902849) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (99004495209) 100000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (4438715813) 6250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (511474151) 625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (190151364649) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (100169719521) 125000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (739168932557) 1000000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (54604221933) 100000000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [16, 2, 18, 0, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (26169) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [20, 1, 23, 0, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (26831) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [49, 7, 48, 6, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (15919) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [50, 8, 32, 6, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (131763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [33, 10, 34, 9, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (3807) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [30, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (134373) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 11, 26, 1, 18, 6, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (148007) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [53, 5, 6, 18, 1, 26, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (127533) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [54, 12, 7, 23, 2, 30, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (3893) 40000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [52, 12, 15, 30, 10, 35, 43], ⟨areaIndex (4, 8, 9), true, ((mkRat (95859) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [53, 13, 6, 24, 1, 32, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (107447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [58, 11, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (293447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [56, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (11333) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [27, 28, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (317763) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 34, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (281859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [37, 18, 5, 2, 6, 53, 61], ⟨areaIndex (3, 4, 5), true, ((mkRat (117097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 59, 22, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (28641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 54, 7, 2, 60, 23, 62], ⟨areaIndex (4, 5, 8), true, ((mkRat (140763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 63, 11, 7, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (662851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [66, 32, 13, 8, 0, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (14767) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [66, 32, 13, 8, 6, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (39041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 15, 10, 60, 62, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (136597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 32, 29, 27, 17, 53, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (51213) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [65, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (326763) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 19, 67], ⟨areaIndex (1, 2, 3), true, ((mkRat (38017) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [27, 28, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (85541) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 34, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (322597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [74, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (17429) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [72, 11, 26, 1, 18, 6, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (37649) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [7, 28, 32, 4, 8, 55, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (46527) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [75, 5, 6, 18, 1, 26, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (128101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 8, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (139527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [64, 11, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (150309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [37, 18, 5, 2, 6, 75, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (24079) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 80, 70, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (58253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 76, 79, 2, 71, 23, 74], ⟨areaIndex (4, 5, 8), true, ((mkRat (152067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 81, 11, 79, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (131251) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [84, 32, 77, 8, 0, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (11969) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [84, 32, 77, 8, 6, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (158669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 15, 10, 71, 74, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (73139) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 86, 28, 27, 18, 76, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (50123) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 32, 29, 27, 17, 75, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (12911) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [38, 85, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (372399) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [83, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (338067) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 19, 85], ⟨areaIndex (1, 2, 3), true, ((mkRat (30569) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 34, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (166139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [93, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (35139) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [92, 11, 26, 1, 18, 6, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (37689) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [79, 28, 32, 4, 8, 78, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (23283) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [94, 5, 6, 18, 1, 26, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (128227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 8, 96], ⟨areaIndex (0, 3, 5), true, ((mkRat (69783) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [82, 11, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (151319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 99, 89, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (116831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 95, 98, 2, 91, 23, 93], ⟨areaIndex (4, 5, 8), true, ((mkRat (77413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [90, 88, 96, 2, 6, 94, 86], ⟨areaIndex (3, 4, 5), true, ((mkRat (242189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 102, 11, 98, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (81857) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [103, 32, 96, 8, 0, 95], ⟨areaIndex (1, 3, 6), true, ((mkRat (3749) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [103, 32, 96, 8, 6, 102], ⟨areaIndex (3, 4, 6), true, ((mkRat (79603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 15, 10, 91, 93, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (148693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 105, 28, 27, 18, 95, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (50133) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 32, 29, 27, 17, 94, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (103479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [38, 104, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (18613) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [101, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (170413) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 19, 104], ⟨areaIndex (1, 2, 3), true, ((mkRat (19123) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 34, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (334693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [112, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (35209) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [111, 11, 26, 1, 18, 6, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (2356) 15625))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [98, 28, 32, 4, 8, 97, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (46579) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [113, 5, 6, 18, 1, 26, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (64129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 8, 115], ⟨areaIndex (0, 3, 5), true, ((mkRat (139579) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [100, 11, 115], ⟨areaIndex (0, 4, 6), true, ((mkRat (302989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 118, 108, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (29223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 114, 117, 2, 110, 23, 112], ⟨areaIndex (4, 5, 8), true, ((mkRat (77751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [109, 107, 115, 2, 6, 113, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (242521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 121, 11, 117, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (163631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [122, 32, 115, 8, 0, 114], ⟨areaIndex (1, 3, 6), true, ((mkRat (120033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [122, 32, 115, 8, 6, 121], ⟨areaIndex (3, 4, 6), true, ((mkRat (79667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 15, 10, 110, 112, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (18661) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 124, 28, 27, 18, 114, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (10027) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 32, 29, 27, 17, 113, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (103527) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [38, 123, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (148891) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [120, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (170751) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 19, 123], ⟨areaIndex (1, 2, 3), true, ((mkRat (306033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 34, 125], ⟨areaIndex (3, 4, 8), true, ((mkRat (41911) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [131, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (28181) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [130, 11, 26, 1, 18, 6, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (150791) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [117, 28, 32, 4, 8, 116, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (18633) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [132, 5, 6, 18, 1, 26, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (64133) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 8, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (55833) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [119, 11, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (303057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 137, 127, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (23381) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 133, 136, 2, 129, 23, 131], ⟨areaIndex (4, 5, 8), true, ((mkRat (38917) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [128, 126, 134, 2, 6, 132, 124], ⟨areaIndex (3, 4, 5), true, ((mkRat (242601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 140, 11, 136, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (163611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [141, 32, 134, 8, 0, 133], ⟨areaIndex (1, 3, 6), true, ((mkRat (120049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [141, 32, 134, 8, 6, 140], ⟨areaIndex (3, 4, 6), true, ((mkRat (31873) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 15, 10, 129, 131, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (74717) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [46, 143, 28, 27, 18, 133, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (100271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 32, 29, 27, 17, 132, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (103539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [38, 142, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (744439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [139, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (85417) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 19, 142], ⟨areaIndex (1, 2, 3), true, ((mkRat (306049) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 34, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (167717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [150, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (70461) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [149, 11, 26, 1, 18, 6, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (150793) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [136, 28, 32, 4, 8, 135, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (93167) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [151, 5, 6, 18, 1, 26, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (32067) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 8, 153], ⟨areaIndex (0, 3, 5), true, ((mkRat (279167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [138, 11, 153], ⟨areaIndex (0, 4, 6), true, ((mkRat (9471) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 156, 146, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (29227) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 152, 155, 2, 148, 23, 150], ⟨areaIndex (4, 5, 8), true, ((mkRat (155709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [147, 145, 153, 2, 6, 151, 143], ⟨areaIndex (3, 4, 5), true, ((mkRat (242621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 159, 11, 155, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (81803) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [160, 32, 153, 8, 0, 152], ⟨areaIndex (1, 3, 6), true, ((mkRat (120053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [160, 32, 153, 8, 6, 159], ⟨areaIndex (3, 4, 6), true, ((mkRat (159373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 15, 10, 148, 150, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (14947) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 32, 29, 27, 17, 151, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (51771) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [38, 161, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (148887) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [158, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (341709) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 34, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (33547) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [167, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (70463) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [155, 28, 32, 4, 8, 154, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (5823) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [32, 8, 169], ⟨areaIndex (0, 3, 5), true, ((mkRat (4362) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [157, 11, 169], ⟨areaIndex (0, 4, 6), true, ((mkRat (75769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 171, 164, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (116909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [38, 152, 170, 2, 166, 23, 167], ⟨areaIndex (4, 5, 8), true, ((mkRat (155719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [165, 145, 169, 2, 6, 168, 162], ⟨areaIndex (3, 4, 5), true, ((mkRat (1941) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 174, 11, 170, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (32721) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [175, 32, 169, 8, 0, 152], ⟨areaIndex (1, 3, 6), true, ((mkRat (60027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [175, 32, 169, 8, 6, 174], ⟨areaIndex (3, 4, 6), true, ((mkRat (79687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [43, 52, 15, 10, 166, 167, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (149479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 32, 29, 27, 17, 168, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (103543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [38, 176, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (372217) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [172, 11, 169], ⟨areaIndex (0, 4, 6), true, ((mkRat (303077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [173, 11, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (341719) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [31, 34, 178], ⟨areaIndex (3, 4, 8), true, ((mkRat (335479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [183, 1, 23, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (140927) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 36, 183, 15, 182, 52, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (15299) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 52, 185], ⟨areaIndex (3, 4, 7), true, ((mkRat (68233) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [37, 18, 5, 2, 181, 179, 28], ⟨areaIndex (4, 5, 6), true, ((mkRat (11691) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [180, 145, 169, 2, 6, 184, 177], ⟨areaIndex (3, 4, 5), true, ((mkRat (121313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [41, 188, 11, 170, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (654419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [41, 177, 181, 8, 9, 186], ⟨areaIndex (3, 6, 7), true, ((mkRat (28753) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [189, 32, 169, 8, 6, 188], ⟨areaIndex (3, 4, 6), true, ((mkRat (51) 320))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [187, 11, 169], ⟨areaIndex (0, 4, 6), true, ((mkRat (151539) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [27, 28, 191], ⟨areaIndex (2, 3, 4), true, ((mkRat (2763) 8000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 193 (2, 3, 4) true, [((mkRat (5237) 8000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 26 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 190 (3, 6, 7) false, [((mkRat (-28753) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 31 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 185 (4, 7, 9) false, [((mkRat (-15299) 100000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 192 (0, 4, 6) false, [((mkRat (-151539) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 176 (1, 3, 6) false, [((mkRat (-60027) 500000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (103007) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (12221) 40000))⟩,
    ⟨1, 9, true, ((mkRat (151431) 200000))⟩,
    ⟨2, 3, true, ((mkRat (97129) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (56243) 62500))⟩,
    ⟨4, 10, false, ((mkRat (13758) 15625))⟩,
    ⟨5, 9, false, ((mkRat (176257) 200000))⟩,
    ⟨5, 10, true, ((mkRat (480089) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (20433) 25000))⟩,
    ⟨7, 0, false, ((mkRat (191471) 200000))⟩,
    ⟨8, 1, true, ((mkRat (66767) 200000))⟩,
    ⟨8, 4, false, ((mkRat (24983) 50000))⟩,
    ⟨8, 5, false, ((mkRat (360909) 500000))⟩,
    ⟨9, 5, true, ((mkRat (64539) 200000))⟩,
    ⟨10, 6, false, ((mkRat (217879) 250000))⟩,
    ⟨11, 12, true, ((mkRat (16457) 40000))⟩,
    ⟨11, 13, true, ((mkRat (17017) 50000))⟩,
    ⟨12, 13, false, ((mkRat (789227) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (432353) 500000))⟩,
    ⟨14, 7, true, ((mkRat (125241) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (124343) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (157621) 500000))⟩,
    ⟨17, 7, false, ((mkRat (631817) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (79151) 200000))⟩,
    ⟨19, 8, true, ((mkRat (9586) 15625))⟩,
    ⟨0, 2, true, ((mkRat (51673) 500000))⟩,
    ⟨1, 2, false, ((mkRat (38159) 125000))⟩,
    ⟨1, 9, true, ((mkRat (757403) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (48571) 500000))⟩,
    ⟨3, 1, false, ((mkRat (89959) 100000))⟩,
    ⟨4, 10, false, ((mkRat (440227) 500000))⟩,
    ⟨5, 9, false, ((mkRat (440637) 500000))⟩,
    ⟨5, 10, true, ((mkRat (480493) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (102183) 125000))⟩,
    ⟨7, 0, false, ((mkRat (957169) 1000000))⟩,
    ⟨8, 1, true, ((mkRat (167081) 500000))⟩,
    ⟨8, 4, false, ((mkRat (249573) 500000))⟩,
    ⟨8, 5, false, ((mkRat (721487) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (322823) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (87121) 100000))⟩,
    ⟨11, 12, true, ((mkRat (103273) 250000))⟩,
    ⟨11, 13, true, ((mkRat (85179) 250000))⟩,
    ⟨12, 13, false, ((mkRat (394501) 500000))⟩,
    ⟨13, 12, false, ((mkRat (432317) 500000))⟩,
    ⟨14, 7, true, ((mkRat (62789) 500000))⟩,
    ⟨15, 4, true, ((mkRat (124359) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (78819) 250000))⟩,
    ⟨17, 7, false, ((mkRat (157897) 250000))⟩,
    ⟨18, 3, false, ((mkRat (395527) 1000000))⟩,
    ⟨19, 8, true, ((mkRat (613721) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (5169) 50000))⟩,
    ⟨1, 2, false, ((mkRat (152573) 500000))⟩,
    ⟨1, 9, true, ((mkRat (378723) 500000))⟩,
    ⟨2, 3, true, ((mkRat (97161) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (899437) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (24029) 50000))⟩,
    ⟨6, 11, true, ((mkRat (81749) 100000))⟩,
    ⟨7, 0, false, ((mkRat (478541) 500000))⟩,
    ⟨8, 1, true, ((mkRat (167141) 500000))⟩,
    ⟨8, 4, false, ((mkRat (62361) 125000))⟩,
    ⟨8, 5, false, ((mkRat (144271) 200000))⟩,
    ⟨9, 5, true, ((mkRat (322873) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (43543) 50000))⟩,
    ⟨11, 12, true, ((mkRat (82669) 200000))⟩,
    ⟨11, 13, true, ((mkRat (340821) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (788967) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (43231) 50000))⟩,
    ⟨14, 7, true, ((mkRat (125593) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (12437) 100000))⟩,
    ⟨17, 7, false, ((mkRat (631489) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (24719) 62500))⟩,
    ⟨19, 8, true, ((mkRat (1918) 3125))⟩],
    [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))]⟩⟩

def bittt_node_rmpppmmmmppmmStage0Input : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]

def bittt_node_rmpppmmmmppmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmppmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmppmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage0Facts0
theorem bittt_node_rmpppmmmmppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts0 bittt_node_rmpppmmmmppmmStage0SignData1 = some bittt_node_rmpppmmmmppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmppmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage0Facts1
theorem bittt_node_rmpppmmmmppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts1 bittt_node_rmpppmmmmppmmStage0SignData2 = some bittt_node_rmpppmmmmppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmppmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage0Facts2
theorem bittt_node_rmpppmmmmppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts2 bittt_node_rmpppmmmmppmmStage0SignData3 = some bittt_node_rmpppmmmmppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmppmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage0Facts3
theorem bittt_node_rmpppmmmmppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts3 bittt_node_rmpppmmmmppmmStage0SignData4 = some bittt_node_rmpppmmmmppmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmppmmStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmppmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmppmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage0Facts4
theorem bittt_node_rmpppmmmmppmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts4 bittt_node_rmpppmmmmppmmStage0SignData5 = some bittt_node_rmpppmmmmppmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts0 bittt_node_rmpppmmmmppmmStage0.signs = some bittt_node_rmpppmmmmppmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmppmmStage0SignData1 ++ (bittt_node_rmpppmmmmppmmStage0SignData2 ++ (bittt_node_rmpppmmmmppmmStage0SignData3 ++ (bittt_node_rmpppmmmmppmmStage0SignData4 ++ (bittt_node_rmpppmmmmppmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts0 steps = some bittt_node_rmpppmmmmppmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppmmStage0Signs4_checked (bittt_node_rmpppmmmmppmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmppmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Seeds_checked : bittt_node_rmpppmmmmppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmStage0Seeds0_checked, bittt_node_rmpppmmmmppmmStage0Seeds1_checked, bittt_node_rmpppmmmmppmmStage0Seeds2_checked, bittt_node_rmpppmmmmppmmStage0Seeds3_checked, bittt_node_rmpppmmmmppmmStage0Seeds4_checked, bittt_node_rmpppmmmmppmmStage0Seeds5_checked]

def bittt_node_rmpppmmmmppmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (6639912213) 62500000000))⟩,
    ⟨34, true, ((mkRat (876606532663) 1000000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (26125581819) 250000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (931169030841) 1000000000000))⟩,
    ⟨13, false, ((mkRat (964971) 1000000))⟩,
    ⟨18, false, ((mkRat (850692379383) 1000000000000))⟩,
    ⟨23, false, ((mkRat (297501524271) 1000000000000))⟩,
    ⟨24, false, ((mkRat (964971) 1000000))⟩,
    ⟨34, false, ((mkRat (3870021639) 3906250000))⟩,
    ⟨35, false, ((mkRat (4573457457) 6250000000))⟩,
    ⟨37, false, ((mkRat (6429316029) 7812500000))⟩,
    ⟨38, false, ((mkRat (5965776801) 6250000000))⟩,
    ⟨48, false, ((mkRat (50224144357) 62500000000))⟩,
    ⟨234, false, ((mkRat (185451999811) 250000000000))⟩,
    ⟨235, false, ((mkRat (280820689481) 500000000000))⟩,
    ⟨135, true, ((mkRat (97177) 1000000))⟩,
    ⟨134, true, ((mkRat (106371) 1000000))⟩,
    ⟨345, true, ((mkRat (119033) 1000000))⟩,
    ⟨346, true, ((mkRat (126537) 1000000))⟩,
    ⟨379, true, ((mkRat (237) 2500))⟩,
    ⟨134, true, ((mkRat (133739) 1000000))⟩,
    ⟨135, true, ((mkRat (138261) 1000000))⟩,
    ⟨458, true, ((mkRat (11719) 125000))⟩,
    ⟨489, true, ((mkRat (95197) 1000000))⟩,
    ⟨456, true, ((mkRat (21267) 200000))⟩,
    ⟨46, true, ((mkRat (58467) 200000))⟩,
    ⟨48, true, ((mkRat (34969) 125000))⟩,
    ⟨234, true, ((mkRat (312537) 1000000))⟩,
    ⟨348, true, ((mkRat (281197) 1000000))⟩,
    ⟨345, true, ((mkRat (225789) 1000000))⟩,
    ⟨456, true, ((mkRat (28227) 250000))⟩,
    ⟨458, true, ((mkRat (27579) 200000))⟩,
    ⟨35, false, ((mkRat (671937) 1000000))⟩,
    ⟨136, true, ((mkRat (115189) 1000000))⟩,
    ⟨346, true, ((mkRat (152577) 1000000))⟩,
    ⟨489, true, ((mkRat (6789) 50000))⟩,
    ⟨156, true, ((mkRat (49337) 500000))⟩,
    ⟨146, true, ((mkRat (2033) 20000))⟩,
    ⟨16, false, ((mkRat (378391) 500000))⟩,
    ⟨46, false, ((mkRat (745149) 1000000))⟩,
    ⟨46, true, ((mkRat (74727) 250000))⟩,
    ⟨48, true, ((mkRat (64779) 200000))⟩,
    ⟨348, true, ((mkRat (16089) 50000))⟩,
    ⟨134, true, ((mkRat (13869) 100000))⟩,
    ⟨135, true, ((mkRat (28413) 200000))⟩,
    ⟨456, true, ((mkRat (114551) 1000000))⟩,
    ⟨458, true, ((mkRat (149041) 1000000))⟩,
    ⟨345, true, ((mkRat (23661) 100000))⟩,
    ⟨35, false, ((mkRat (165279) 250000))⟩,
    ⟨136, true, ((mkRat (11761) 100000))⟩,
    ⟨346, true, ((mkRat (156597) 1000000))⟩,
    ⟨489, true, ((mkRat (145451) 1000000))⟩,
    ⟨156, true, ((mkRat (99151) 1000000))⟩,
    ⟨146, true, ((mkRat (10247) 100000))⟩,
    ⟨16, false, ((mkRat (754361) 1000000))⟩,
    ⟨46, false, ((mkRat (741129) 1000000))⟩,
    ⟨46, true, ((mkRat (300551) 1000000))⟩,
    ⟨48, true, ((mkRat (335041) 1000000))⟩,
    ⟨348, true, ((mkRat (331451) 1000000))⟩,
    ⟨134, true, ((mkRat (139809) 1000000))⟩,
    ⟨135, true, ((mkRat (143703) 1000000))⟩,
    ⟨456, true, ((mkRat (114809) 1000000))⟩,
    ⟨458, true, ((mkRat (6081) 40000))⟩,
    ⟨345, true, ((mkRat (238721) 1000000))⟩,
    ⟨35, false, ((mkRat (131801) 200000))⟩,
    ⟨136, true, ((mkRat (59109) 500000))⟩,
    ⟨346, true, ((mkRat (157397) 1000000))⟩,
    ⟨489, true, ((mkRat (36957) 250000))⟩,
    ⟨156, true, ((mkRat (24839) 250000))⟩,
    ⟨146, true, ((mkRat (20531) 200000))⟩,
    ⟨16, false, ((mkRat (753753) 1000000))⟩,
    ⟨46, false, ((mkRat (740329) 1000000))⟩,
    ⟨46, true, ((mkRat (300809) 1000000))⟩,
    ⟨48, true, ((mkRat (13521) 40000))⟩,
    ⟨348, true, ((mkRat (83457) 250000))⟩,
    ⟨134, true, ((mkRat (28017) 200000))⟩,
    ⟨135, true, ((mkRat (72089) 500000))⟩,
    ⟨456, true, ((mkRat (14357) 125000))⟩,
    ⟨458, true, ((mkRat (152819) 1000000))⟩,
    ⟨345, true, ((mkRat (47861) 200000))⟩,
    ⟨35, false, ((mkRat (658421) 1000000))⟩,
    ⟨136, true, ((mkRat (11839) 100000))⟩,
    ⟨346, true, ((mkRat (157619) 1000000))⟩,
    ⟨489, true, ((mkRat (148441) 1000000))⟩,
    ⟨156, true, ((mkRat (12427) 125000))⟩,
    ⟨146, true, ((mkRat (102701) 1000000))⟩,
    ⟨16, false, ((mkRat (753581) 1000000))⟩,
    ⟨46, false, ((mkRat (740107) 1000000))⟩,
    ⟨46, true, ((mkRat (37607) 125000))⟩,
    ⟨48, true, ((mkRat (338819) 1000000))⟩,
    ⟨348, true, ((mkRat (334441) 1000000))⟩,
    ⟨134, true, ((mkRat (28031) 200000))⟩,
    ⟨135, true, ((mkRat (72157) 500000))⟩,
    ⟨456, true, ((mkRat (57433) 500000))⟩,
    ⟨458, true, ((mkRat (153031) 1000000))⟩,
    ⟨345, true, ((mkRat (119733) 500000))⟩,
    ⟨35, false, ((mkRat (32913) 50000))⟩,
    ⟨136, true, ((mkRat (59219) 500000))⟩,
    ⟨346, true, ((mkRat (1971) 12500))⟩,
    ⟨489, true, ((mkRat (148601) 1000000))⟩,
    ⟨156, true, ((mkRat (99433) 1000000))⟩,
    ⟨146, true, ((mkRat (12839) 125000))⟩,
    ⟨16, false, ((mkRat (753533) 1000000))⟩,
    ⟨46, false, ((mkRat (370023) 500000))⟩,
    ⟨46, true, ((mkRat (150433) 500000))⟩,
    ⟨48, true, ((mkRat (339031) 1000000))⟩,
    ⟨348, true, ((mkRat (334601) 1000000))⟩,
    ⟨134, true, ((mkRat (70087) 500000))⟩,
    ⟨135, true, ((mkRat (4511) 31250))⟩,
    ⟨456, true, ((mkRat (28717) 250000))⟩,
    ⟨458, true, ((mkRat (2392) 15625))⟩,
    ⟨345, true, ((mkRat (239511) 1000000))⟩,
    ⟨35, false, ((mkRat (131643) 200000))⟩,
    ⟨136, true, ((mkRat (118451) 1000000))⟩,
    ⟨346, true, ((mkRat (157697) 1000000))⟩,
    ⟨489, true, ((mkRat (37161) 250000))⟩,
    ⟨156, true, ((mkRat (99437) 1000000))⟩,
    ⟨146, true, ((mkRat (20543) 200000))⟩,
    ⟨16, false, ((mkRat (9419) 12500))⟩,
    ⟨46, false, ((mkRat (740029) 1000000))⟩,
    ⟨46, true, ((mkRat (75217) 250000))⟩,
    ⟨48, true, ((mkRat (21193) 62500))⟩,
    ⟨348, true, ((mkRat (83661) 250000))⟩,
    ⟨134, true, ((mkRat (140179) 1000000))⟩,
    ⟨135, true, ((mkRat (72181) 500000))⟩,
    ⟨479, true, ((mkRat (15169) 100000))⟩,
    ⟨456, true, ((mkRat (114869) 1000000))⟩,
    ⟨458, true, ((mkRat (9569) 62500))⟩,
    ⟨345, true, ((mkRat (119761) 500000))⟩,
    ⟨35, false, ((mkRat (164551) 250000))⟩,
    ⟨136, true, ((mkRat (23691) 200000))⟩,
    ⟨346, true, ((mkRat (157701) 1000000))⟩,
    ⟨489, true, ((mkRat (29731) 200000))⟩,
    ⟨359, true, ((mkRat (121871) 1000000))⟩,
    ⟨579, true, ((mkRat (6237) 62500))⟩,
    ⟨156, true, ((mkRat (99439) 1000000))⟩,
    ⟨16, false, ((mkRat (188379) 250000))⟩,
    ⟨46, false, ((mkRat (29601) 40000))⟩,
    ⟨46, true, ((mkRat (300869) 1000000))⟩,
    ⟨48, true, ((mkRat (10597) 31250))⟩,
    ⟨348, true, ((mkRat (66931) 200000))⟩,
    ⟨357, true, ((mkRat (316463) 1000000))⟩,
    ⟨134, true, ((mkRat (7009) 50000))⟩,
    ⟨135, true, ((mkRat (28873) 200000))⟩,
    ⟨458, true, ((mkRat (38277) 250000))⟩,
    ⟨345, true, ((mkRat (119763) 500000))⟩,
    ⟨35, false, ((mkRat (3291) 5000))⟩,
    ⟨136, true, ((mkRat (14807) 125000))⟩,
    ⟨346, true, ((mkRat (157703) 1000000))⟩,
    ⟨489, true, ((mkRat (74329) 500000))⟩,
    ⟨16, false, ((mkRat (150703) 200000))⟩,
    ⟨48, true, ((mkRat (84777) 250000))⟩,
    ⟨234, true, ((mkRat (343703) 1000000))⟩,
    ⟨348, true, ((mkRat (167329) 500000))⟩,
    ⟨134, true, ((mkRat (140181) 1000000))⟩,
    ⟨479, true, ((mkRat (151693) 1000000))⟩,
    ⟨24, false, ((mkRat (37781) 40000))⟩,
    ⟨345, true, ((mkRat (239527) 1000000))⟩,
    ⟨35, false, ((mkRat (658199) 1000000))⟩,
    ⟨367, true, ((mkRat (142773) 1000000))⟩]
theorem bittt_node_rmpppmmmmppmmStage0Records_eq : bittt_node_rmpppmmmmppmmStage0Records = bittt_node_rmpppmmmmppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmmStage0Area0_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area1_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area2_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area3_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area4_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area5_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area6_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area7_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area8_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area9_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area10_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area11_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area12_checked :
    bittt_node_rmpppmmmmppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records (144,1) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Area_checked :
    bittt_node_rmpppmmmmppmmStage0.area.check .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 1)] bittt_node_rmpppmmmmppmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmStage0Area0_checked, bittt_node_rmpppmmmmppmmStage0Area1_checked, bittt_node_rmpppmmmmppmmStage0Area2_checked, bittt_node_rmpppmmmmppmmStage0Area3_checked, bittt_node_rmpppmmmmppmmStage0Area4_checked, bittt_node_rmpppmmmmppmmStage0Area5_checked, bittt_node_rmpppmmmmppmmStage0Area6_checked, bittt_node_rmpppmmmmppmmStage0Area7_checked, bittt_node_rmpppmmmmppmmStage0Area8_checked, bittt_node_rmpppmmmmppmmStage0Area9_checked, bittt_node_rmpppmmmmppmmStage0Area10_checked, bittt_node_rmpppmmmmppmmStage0Area11_checked, bittt_node_rmpppmmmmppmmStage0Area12_checked]

theorem bittt_node_rmpppmmmmppmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage0.coordinate.factors (16,5)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Factors_checked : bittt_node_rmpppmmmmppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmStage0Factors0_checked, bittt_node_rmpppmmmmppmmStage0Factors1_checked, bittt_node_rmpppmmmmppmmStage0Factors2_checked]

def bittt_node_rmpppmmmmppmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (37781) 40000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0CutData1 = some bittt_node_rmpppmmmmppmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (82587) 250000), (mkRat (452851) 500000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (10603) 20000)), ((mkRat (80399) 250000), (mkRat (185923) 250000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881557) 1000000)), ((mkRat (3779) 8000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox1 bittt_node_rmpppmmmmppmmStage0CutData2 = some bittt_node_rmpppmmmmppmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (330621) 1000000), (mkRat (452851) 500000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (507311) 1000000)), ((mkRat (80417) 250000), (mkRat (364923) 500000)), ((mkRat (304197) 1000000), (mkRat (440763) 500000)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881557) 1000000)), ((mkRat (3779) 8000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (81457) 200000), (mkRat (173211) 200000)), ((mkRat (83281) 250000), (mkRat (197943) 250000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox2 bittt_node_rmpppmmmmppmmStage0CutData3 = some bittt_node_rmpppmmmmppmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (330621) 1000000), (mkRat (452851) 500000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (12397) 100000), (mkRat (507311) 1000000)), ((mkRat (80417) 250000), (mkRat (364923) 500000)), ((mkRat (304197) 1000000), (mkRat (27433) 31250)), ((mkRat (122293) 1000000), (mkRat (648781) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881557) 1000000)), ((mkRat (3779) 8000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (407521) 1000000), (mkRat (173207) 200000)), ((mkRat (166619) 500000), (mkRat (158269) 200000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox3 bittt_node_rmpppmmmmppmmStage0CutData4 = some bittt_node_rmpppmmmmppmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (330621) 1000000), (mkRat (452851) 500000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (40019) 100000)), ((mkRat (31) 250), (mkRat (507311) 1000000)), ((mkRat (80417) 250000), (mkRat (364923) 500000)), ((mkRat (312657) 1000000), (mkRat (27433) 31250)), ((mkRat (30579) 250000), (mkRat (640873) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (881557) 1000000)), ((mkRat (3779) 8000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (407521) 1000000), (mkRat (173207) 200000)), ((mkRat (166619) 500000), (mkRat (158269) 200000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox4 bittt_node_rmpppmmmmppmmStage0CutData5 = some bittt_node_rmpppmmmmppmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (330621) 1000000), (mkRat (452851) 500000)), ((mkRat (51341) 500000), (mkRat (77021) 250000)), ((mkRat (96417) 1000000), (mkRat (40019) 100000)), ((mkRat (31) 250), (mkRat (507311) 1000000)), ((mkRat (80417) 250000), (mkRat (364923) 500000)), ((mkRat (312657) 1000000), (mkRat (27433) 31250)), ((mkRat (30579) 250000), (mkRat (640873) 1000000)), ((mkRat (608787) 1000000), 1), ((mkRat (756511) 1000000), (mkRat (881557) 1000000)), ((mkRat (3779) 8000), (mkRat (881559) 1000000)), ((mkRat (162053) 200000), 1), ((mkRat (407521) 1000000), (mkRat (173207) 200000)), ((mkRat (166619) 500000), (mkRat (158269) 200000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox5 bittt_node_rmpppmmmmppmmStage0CutData6 = some bittt_node_rmpppmmmmppmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (482277) 500000)), ((mkRat (330621) 1000000), (mkRat (905591) 1000000)), ((mkRat (51341) 500000), (mkRat (77021) 250000)), ((mkRat (96417) 1000000), (mkRat (40019) 100000)), ((mkRat (31) 250), (mkRat (507311) 1000000)), ((mkRat (80417) 250000), (mkRat (364923) 500000)), ((mkRat (312657) 1000000), (mkRat (27433) 31250)), ((mkRat (30579) 250000), (mkRat (640873) 1000000)), ((mkRat (608787) 1000000), 1), ((mkRat (756511) 1000000), (mkRat (176281) 200000)), ((mkRat (119591) 250000), (mkRat (440299) 500000)), ((mkRat (408193) 500000), 1), ((mkRat (407521) 1000000), (mkRat (173207) 200000)), ((mkRat (166619) 500000), (mkRat (158269) 200000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox6 bittt_node_rmpppmmmmppmmStage0CutData7 = some bittt_node_rmpppmmmmppmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (959369) 1000000)), ((mkRat (10387) 31250), (mkRat (905591) 1000000)), ((mkRat (51341) 500000), (mkRat (77021) 250000)), ((mkRat (96417) 1000000), (mkRat (40019) 100000)), ((mkRat (31) 250), (mkRat (63127) 125000)), ((mkRat (160871) 500000), (mkRat (72531) 100000)), ((mkRat (312657) 1000000), (mkRat (27433) 31250)), ((mkRat (30579) 250000), (mkRat (640873) 1000000)), ((mkRat (608787) 1000000), 1), ((mkRat (756511) 1000000), (mkRat (176281) 200000)), ((mkRat (119591) 250000), (mkRat (440299) 500000)), ((mkRat (408193) 500000), 1), ((mkRat (407521) 1000000), (mkRat (173207) 200000)), ((mkRat (166619) 500000), (mkRat (158269) 200000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox7 bittt_node_rmpppmmmmppmmStage0CutData8 = some bittt_node_rmpppmmmmppmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (959369) 1000000)), ((mkRat (10387) 31250), (mkRat (905591) 1000000)), ((mkRat (51341) 500000), (mkRat (77021) 250000)), ((mkRat (96417) 1000000), (mkRat (40019) 100000)), ((mkRat (31) 250), (mkRat (63127) 125000)), ((mkRat (160871) 500000), (mkRat (72531) 100000)), ((mkRat (312657) 1000000), (mkRat (438867) 500000)), ((mkRat (30579) 250000), (mkRat (640873) 1000000)), ((mkRat (608787) 1000000), 1), ((mkRat (756511) 1000000), (mkRat (176281) 200000)), ((mkRat (119591) 250000), (mkRat (440299) 500000)), ((mkRat (408193) 500000), 1), ((mkRat (41017) 100000), (mkRat (2703) 3125)), ((mkRat (338641) 1000000), (mkRat (790941) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox8 bittt_node_rmpppmmmmppmmStage0CutData9 = some bittt_node_rmpppmmmmppmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (959369) 1000000)), ((mkRat (10387) 31250), (mkRat (905591) 1000000)), ((mkRat (51341) 500000), (mkRat (77021) 250000)), ((mkRat (96417) 1000000), (mkRat (197987) 500000)), ((mkRat (124021) 1000000), (mkRat (63127) 125000)), ((mkRat (160871) 500000), (mkRat (72531) 100000)), ((mkRat (312931) 1000000), (mkRat (438867) 500000)), ((mkRat (7819) 62500), (mkRat (318553) 500000)), ((mkRat (608787) 1000000), 1), ((mkRat (756511) 1000000), (mkRat (176281) 200000)), ((mkRat (119591) 250000), (mkRat (440299) 500000)), ((mkRat (408193) 500000), 1), ((mkRat (41017) 100000), (mkRat (2703) 3125)), ((mkRat (338641) 1000000), (mkRat (790941) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox9 bittt_node_rmpppmmmmppmmStage0CutData10 = some bittt_node_rmpppmmmmppmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (959369) 1000000)), ((mkRat (10387) 31250), (mkRat (905591) 1000000)), ((mkRat (20539) 200000), (mkRat (305929) 1000000)), ((mkRat (48469) 500000), (mkRat (197987) 500000)), ((mkRat (124021) 1000000), (mkRat (63127) 125000)), ((mkRat (160871) 500000), (mkRat (72531) 100000)), ((mkRat (312931) 1000000), (mkRat (438867) 500000)), ((mkRat (7819) 62500), (mkRat (318553) 500000)), ((mkRat (612577) 1000000), 1), ((mkRat (189227) 250000), (mkRat (176281) 200000)), ((mkRat (119591) 250000), (mkRat (440299) 500000)), ((mkRat (408193) 500000), 1), ((mkRat (41017) 100000), (mkRat (2703) 3125)), ((mkRat (338641) 1000000), (mkRat (790941) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox10 bittt_node_rmpppmmmmppmmStage0CutData11 = some bittt_node_rmpppmmmmppmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (959369) 1000000)), ((mkRat (10387) 31250), (mkRat (902849) 1000000)), ((mkRat (20539) 200000), (mkRat (305929) 1000000)), ((mkRat (48469) 500000), (mkRat (197987) 500000)), ((mkRat (124021) 1000000), (mkRat (63127) 125000)), ((mkRat (160871) 500000), (mkRat (72531) 100000)), ((mkRat (312931) 1000000), (mkRat (438867) 500000)), ((mkRat (7819) 62500), (mkRat (318553) 500000)), ((mkRat (612577) 1000000), 1), ((mkRat (189227) 250000), (mkRat (881323) 1000000)), ((mkRat (479509) 1000000), (mkRat (220143) 250000)), ((mkRat (204291) 250000), 1), ((mkRat (41017) 100000), (mkRat (2703) 3125)), ((mkRat (338641) 1000000), (mkRat (790941) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox11 bittt_node_rmpppmmmmppmmStage0CutData12 = some bittt_node_rmpppmmmmppmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData13 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (59843) 62500)), ((mkRat (333071) 1000000), (mkRat (902849) 1000000)), ((mkRat (20539) 200000), (mkRat (305929) 1000000)), ((mkRat (48469) 500000), (mkRat (197987) 500000)), ((mkRat (124021) 1000000), (mkRat (502339) 1000000)), ((mkRat (322441) 1000000), (mkRat (144591) 200000)), ((mkRat (312931) 1000000), (mkRat (438867) 500000)), ((mkRat (7819) 62500), (mkRat (318553) 500000)), ((mkRat (612577) 1000000), 1), ((mkRat (189227) 250000), (mkRat (881323) 1000000)), ((mkRat (479509) 1000000), (mkRat (220143) 250000)), ((mkRat (204291) 250000), 1), ((mkRat (41017) 100000), (mkRat (2703) 3125)), ((mkRat (338641) 1000000), (mkRat (790941) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox12 bittt_node_rmpppmmmmppmmStage0CutData13 = some bittt_node_rmpppmmmmppmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData14 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (59843) 62500)), ((mkRat (333071) 1000000), (mkRat (902849) 1000000)), ((mkRat (20539) 200000), (mkRat (305929) 1000000)), ((mkRat (48469) 500000), (mkRat (197987) 500000)), ((mkRat (124021) 1000000), (mkRat (502339) 1000000)), ((mkRat (322441) 1000000), (mkRat (144591) 200000)), ((mkRat (312931) 1000000), (mkRat (436811) 500000)), ((mkRat (7819) 62500), (mkRat (318553) 500000)), ((mkRat (612577) 1000000), 1), ((mkRat (189227) 250000), (mkRat (881323) 1000000)), ((mkRat (479509) 1000000), (mkRat (220143) 250000)), ((mkRat (204291) 250000), 1), ((mkRat (410981) 1000000), (mkRat (864791) 1000000)), ((mkRat (339857) 1000000), (mkRat (395377) 500000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox13 bittt_node_rmpppmmmmppmmStage0CutData14 = some bittt_node_rmpppmmmmppmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage0CutData15 : List Cut := (bittt_node_rmpppmmmmppmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmppmmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (59843) 62500)), ((mkRat (333071) 1000000), (mkRat (902849) 1000000)), ((mkRat (20539) 200000), (mkRat (305929) 1000000)), ((mkRat (48469) 500000), (mkRat (197987) 500000)), ((mkRat (3883) 31250), (mkRat (502339) 1000000)), ((mkRat (322441) 1000000), (mkRat (144591) 200000)), ((mkRat (312999) 1000000), (mkRat (436811) 500000)), ((mkRat (7821) 62500), (mkRat (127019) 200000)), ((mkRat (1916) 3125), 1), ((mkRat (189227) 250000), (mkRat (881323) 1000000)), ((mkRat (479509) 1000000), (mkRat (220143) 250000)), ((mkRat (204291) 250000), 1), ((mkRat (410981) 1000000), (mkRat (864791) 1000000)), ((mkRat (339857) 1000000), (mkRat (395377) 500000))]
theorem bittt_node_rmpppmmmmppmmStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0CutBox14 bittt_node_rmpppmmmmppmmStage0CutData15 = some bittt_node_rmpppmmmmppmmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0.coordinate.updates = some bittt_node_rmpppmmmmppmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppmmStage0CutData1 ++ (bittt_node_rmpppmmmmppmmStage0CutData2 ++ (bittt_node_rmpppmmmmppmmStage0CutData3 ++ (bittt_node_rmpppmmmmppmmStage0CutData4 ++ (bittt_node_rmpppmmmmppmmStage0CutData5 ++ (bittt_node_rmpppmmmmppmmStage0CutData6 ++ (bittt_node_rmpppmmmmppmmStage0CutData7 ++ (bittt_node_rmpppmmmmppmmStage0CutData8 ++ (bittt_node_rmpppmmmmppmmStage0CutData9 ++ (bittt_node_rmpppmmmmppmmStage0CutData10 ++ (bittt_node_rmpppmmmmppmmStage0CutData11 ++ (bittt_node_rmpppmmmmppmmStage0CutData12 ++ (bittt_node_rmpppmmmmppmmStage0CutData13 ++ (bittt_node_rmpppmmmmppmmStage0CutData14 ++ (bittt_node_rmpppmmmmppmmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppmmStage0CutBox15 = bittt_node_rmpppmmmmppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0Input updates = some bittt_node_rmpppmmmmppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage0Cut14_checked (bittt_node_rmpppmmmmppmmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rmpppmmmmppmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmppmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmppmmStage0Input bittt_node_rmpppmmmmppmmStage0Facts5 bittt_node_rmpppmmmmppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppmmStage0Factors_checked bittt_node_rmpppmmmmppmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmppmmStage0_checked : bittt_node_rmpppmmmmppmmStage0.check .bittt bittt_node_rmpppmmmmppmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppmmStage0Signs_checked bittt_node_rmpppmmmmppmmStage0Area_checked (bittt_node_rmpppmmmmppmmStage0Records_eq ▸ bittt_node_rmpppmmmmppmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmppmmStage1Input : Box := [((mkRat (347) 500), (mkRat (59843) 62500)), ((mkRat (333071) 1000000), (mkRat (902849) 1000000)), ((mkRat (20539) 200000), (mkRat (305929) 1000000)), ((mkRat (48469) 500000), (mkRat (197987) 500000)), ((mkRat (3883) 31250), (mkRat (502339) 1000000)), ((mkRat (322441) 1000000), (mkRat (144591) 200000)), ((mkRat (312999) 1000000), (mkRat (436811) 500000)), ((mkRat (7821) 62500), (mkRat (127019) 200000)), ((mkRat (1916) 3125), 1), ((mkRat (189227) 250000), (mkRat (881323) 1000000)), ((mkRat (479509) 1000000), (mkRat (220143) 250000)), ((mkRat (204291) 250000), 1), ((mkRat (410981) 1000000), (mkRat (864791) 1000000)), ((mkRat (339857) 1000000), (mkRat (395377) 500000))]

def bittt_node_rmpppmmmmppmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmppmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmppmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage1Facts0
theorem bittt_node_rmpppmmmmppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts0 bittt_node_rmpppmmmmppmmStage1SignData1 = some bittt_node_rmpppmmmmppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmppmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage1Facts1
theorem bittt_node_rmpppmmmmppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts1 bittt_node_rmpppmmmmppmmStage1SignData2 = some bittt_node_rmpppmmmmppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmppmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage1Facts2
theorem bittt_node_rmpppmmmmppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts2 bittt_node_rmpppmmmmppmmStage1SignData3 = some bittt_node_rmpppmmmmppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmppmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage1Facts3
theorem bittt_node_rmpppmmmmppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts3 bittt_node_rmpppmmmmppmmStage1SignData4 = some bittt_node_rmpppmmmmppmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmppmmStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmppmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmppmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmStage1Facts4
theorem bittt_node_rmpppmmmmppmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts4 bittt_node_rmpppmmmmppmmStage1SignData5 = some bittt_node_rmpppmmmmppmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts0 bittt_node_rmpppmmmmppmmStage1.signs = some bittt_node_rmpppmmmmppmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmppmmStage1SignData1 ++ (bittt_node_rmpppmmmmppmmStage1SignData2 ++ (bittt_node_rmpppmmmmppmmStage1SignData3 ++ (bittt_node_rmpppmmmmppmmStage1SignData4 ++ (bittt_node_rmpppmmmmppmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts0 steps = some bittt_node_rmpppmmmmppmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppmmStage1Signs4_checked (bittt_node_rmpppmmmmppmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmppmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Seeds_checked : bittt_node_rmpppmmmmppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmStage1Seeds0_checked, bittt_node_rmpppmmmmppmmStage1Seeds1_checked, bittt_node_rmpppmmmmppmmStage1Seeds2_checked, bittt_node_rmpppmmmmppmmStage1Seeds3_checked, bittt_node_rmpppmmmmppmmStage1Seeds4_checked, bittt_node_rmpppmmmmppmmStage1Seeds5_checked]

def bittt_node_rmpppmmmmppmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (333071) 1000000))⟩,
    ⟨25, true, ((mkRat (107395746311) 1000000000000))⟩,
    ⟨34, true, ((mkRat (439430035077) 500000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (6686030381) 62500000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (54029192707) 62500000000))⟩,
    ⟨13, false, ((mkRat (59843) 62500))⟩,
    ⟨18, false, ((mkRat (13174017549) 15625000000))⟩,
    ⟨24, false, ((mkRat (902849) 1000000))⟩,
    ⟨34, false, ((mkRat (99004495209) 100000000000))⟩,
    ⟨35, false, ((mkRat (4438715813) 6250000000))⟩,
    ⟨37, false, ((mkRat (511474151) 625000000))⟩,
    ⟨38, false, ((mkRat (190151364649) 200000000000))⟩,
    ⟨48, false, ((mkRat (100169719521) 125000000000))⟩,
    ⟨234, false, ((mkRat (739168932557) 1000000000000))⟩,
    ⟨235, false, ((mkRat (54604221933) 100000000000))⟩,
    ⟨135, true, ((mkRat (26169) 250000))⟩,
    ⟨134, true, ((mkRat (26831) 250000))⟩,
    ⟨345, true, ((mkRat (15919) 125000))⟩,
    ⟨346, true, ((mkRat (131763) 1000000))⟩,
    ⟨379, true, ((mkRat (3807) 40000))⟩,
    ⟨134, true, ((mkRat (134373) 1000000))⟩,
    ⟨135, true, ((mkRat (148007) 1000000))⟩,
    ⟨245, true, ((mkRat (127533) 1000000))⟩,
    ⟨458, true, ((mkRat (3893) 40000))⟩,
    ⟨489, true, ((mkRat (95859) 1000000))⟩,
    ⟨456, true, ((mkRat (107447) 1000000))⟩,
    ⟨46, true, ((mkRat (293447) 1000000))⟩,
    ⟨48, true, ((mkRat (11333) 40000))⟩,
    ⟨234, true, ((mkRat (317763) 1000000))⟩,
    ⟨348, true, ((mkRat (281859) 1000000))⟩,
    ⟨345, true, ((mkRat (117097) 500000))⟩,
    ⟨456, true, ((mkRat (28641) 250000))⟩,
    ⟨458, true, ((mkRat (140763) 1000000))⟩,
    ⟨35, false, ((mkRat (662851) 1000000))⟩,
    ⟨136, true, ((mkRat (14767) 125000))⟩,
    ⟨346, true, ((mkRat (39041) 250000))⟩,
    ⟨489, true, ((mkRat (136597) 1000000))⟩,
    ⟨146, true, ((mkRat (51213) 500000))⟩,
    ⟨48, true, ((mkRat (326763) 1000000))⟩,
    ⟨123, true, ((mkRat (38017) 125000))⟩,
    ⟨234, true, ((mkRat (85541) 250000))⟩,
    ⟨348, true, ((mkRat (322597) 1000000))⟩,
    ⟨134, true, ((mkRat (17429) 125000))⟩,
    ⟨135, true, ((mkRat (37649) 250000))⟩,
    ⟨56, true, ((mkRat (46527) 500000))⟩,
    ⟨245, true, ((mkRat (128101) 1000000))⟩,
    ⟨35, true, ((mkRat (139527) 500000))⟩,
    ⟨46, true, ((mkRat (150309) 500000))⟩,
    ⟨345, true, ((mkRat (24079) 100000))⟩,
    ⟨456, true, ((mkRat (58253) 500000))⟩,
    ⟨458, true, ((mkRat (152067) 1000000))⟩,
    ⟨35, false, ((mkRat (131251) 200000))⟩,
    ⟨136, true, ((mkRat (11969) 100000))⟩,
    ⟨346, true, ((mkRat (158669) 1000000))⟩,
    ⟨489, true, ((mkRat (73139) 500000))⟩,
    ⟨156, true, ((mkRat (50123) 500000))⟩,
    ⟨146, true, ((mkRat (12911) 125000))⟩,
    ⟨16, false, ((mkRat (372399) 500000))⟩,
    ⟨48, true, ((mkRat (338067) 1000000))⟩,
    ⟨123, true, ((mkRat (30569) 100000))⟩,
    ⟨348, true, ((mkRat (166139) 500000))⟩,
    ⟨134, true, ((mkRat (35139) 250000))⟩,
    ⟨135, true, ((mkRat (37689) 250000))⟩,
    ⟨56, true, ((mkRat (23283) 250000))⟩,
    ⟨245, true, ((mkRat (128227) 1000000))⟩,
    ⟨35, true, ((mkRat (69783) 250000))⟩,
    ⟨46, true, ((mkRat (151319) 500000))⟩,
    ⟨456, true, ((mkRat (116831) 1000000))⟩,
    ⟨458, true, ((mkRat (77413) 500000))⟩,
    ⟨345, true, ((mkRat (242189) 1000000))⟩,
    ⟨35, false, ((mkRat (81857) 125000))⟩,
    ⟨136, true, ((mkRat (3749) 31250))⟩,
    ⟨346, true, ((mkRat (79603) 500000))⟩,
    ⟨489, true, ((mkRat (148693) 1000000))⟩,
    ⟨156, true, ((mkRat (50133) 500000))⟩,
    ⟨146, true, ((mkRat (103479) 1000000))⟩,
    ⟨16, false, ((mkRat (18613) 25000))⟩,
    ⟨48, true, ((mkRat (170413) 500000))⟩,
    ⟨123, true, ((mkRat (19123) 62500))⟩,
    ⟨348, true, ((mkRat (334693) 1000000))⟩,
    ⟨134, true, ((mkRat (35209) 250000))⟩,
    ⟨135, true, ((mkRat (2356) 15625))⟩,
    ⟨56, true, ((mkRat (46579) 500000))⟩,
    ⟨245, true, ((mkRat (64129) 500000))⟩,
    ⟨35, true, ((mkRat (139579) 500000))⟩,
    ⟨46, true, ((mkRat (302989) 1000000))⟩,
    ⟨456, true, ((mkRat (29223) 250000))⟩,
    ⟨458, true, ((mkRat (77751) 500000))⟩,
    ⟨345, true, ((mkRat (242521) 1000000))⟩,
    ⟨35, false, ((mkRat (163631) 250000))⟩,
    ⟨136, true, ((mkRat (120033) 1000000))⟩,
    ⟨346, true, ((mkRat (79667) 500000))⟩,
    ⟨489, true, ((mkRat (18661) 125000))⟩,
    ⟨156, true, ((mkRat (10027) 100000))⟩,
    ⟨146, true, ((mkRat (103527) 1000000))⟩,
    ⟨16, false, ((mkRat (148891) 200000))⟩,
    ⟨48, true, ((mkRat (170751) 500000))⟩,
    ⟨123, true, ((mkRat (306033) 1000000))⟩,
    ⟨348, true, ((mkRat (41911) 125000))⟩,
    ⟨134, true, ((mkRat (28181) 200000))⟩,
    ⟨135, true, ((mkRat (150791) 1000000))⟩,
    ⟨56, true, ((mkRat (18633) 200000))⟩,
    ⟨245, true, ((mkRat (64133) 500000))⟩,
    ⟨35, true, ((mkRat (55833) 200000))⟩,
    ⟨46, true, ((mkRat (303057) 1000000))⟩,
    ⟨456, true, ((mkRat (23381) 200000))⟩,
    ⟨458, true, ((mkRat (38917) 250000))⟩,
    ⟨345, true, ((mkRat (242601) 1000000))⟩,
    ⟨35, false, ((mkRat (163611) 250000))⟩,
    ⟨136, true, ((mkRat (120049) 1000000))⟩,
    ⟨346, true, ((mkRat (31873) 200000))⟩,
    ⟨489, true, ((mkRat (74717) 500000))⟩,
    ⟨156, true, ((mkRat (100271) 1000000))⟩,
    ⟨146, true, ((mkRat (103539) 1000000))⟩,
    ⟨16, false, ((mkRat (744439) 1000000))⟩,
    ⟨48, true, ((mkRat (85417) 250000))⟩,
    ⟨123, true, ((mkRat (306049) 1000000))⟩,
    ⟨348, true, ((mkRat (167717) 500000))⟩,
    ⟨134, true, ((mkRat (70461) 500000))⟩,
    ⟨135, true, ((mkRat (150793) 1000000))⟩,
    ⟨56, true, ((mkRat (93167) 1000000))⟩,
    ⟨245, true, ((mkRat (32067) 250000))⟩,
    ⟨35, true, ((mkRat (279167) 1000000))⟩,
    ⟨46, true, ((mkRat (9471) 31250))⟩,
    ⟨456, true, ((mkRat (29227) 250000))⟩,
    ⟨458, true, ((mkRat (155709) 1000000))⟩,
    ⟨345, true, ((mkRat (242621) 1000000))⟩,
    ⟨35, false, ((mkRat (81803) 125000))⟩,
    ⟨136, true, ((mkRat (120053) 1000000))⟩,
    ⟨346, true, ((mkRat (159373) 1000000))⟩,
    ⟨489, true, ((mkRat (14947) 100000))⟩,
    ⟨146, true, ((mkRat (51771) 500000))⟩,
    ⟨16, false, ((mkRat (148887) 200000))⟩,
    ⟨48, true, ((mkRat (341709) 1000000))⟩,
    ⟨348, true, ((mkRat (33547) 100000))⟩,
    ⟨134, true, ((mkRat (70463) 500000))⟩,
    ⟨56, true, ((mkRat (5823) 62500))⟩,
    ⟨35, true, ((mkRat (4362) 15625))⟩,
    ⟨46, true, ((mkRat (75769) 250000))⟩,
    ⟨456, true, ((mkRat (116909) 1000000))⟩,
    ⟨458, true, ((mkRat (155719) 1000000))⟩,
    ⟨345, true, ((mkRat (1941) 8000))⟩,
    ⟨35, false, ((mkRat (32721) 50000))⟩,
    ⟨136, true, ((mkRat (60027) 500000))⟩,
    ⟨346, true, ((mkRat (79687) 500000))⟩,
    ⟨489, true, ((mkRat (149479) 1000000))⟩,
    ⟨146, true, ((mkRat (103543) 1000000))⟩,
    ⟨16, false, ((mkRat (372217) 500000))⟩,
    ⟨46, true, ((mkRat (303077) 1000000))⟩,
    ⟨48, true, ((mkRat (341719) 1000000))⟩,
    ⟨348, true, ((mkRat (335479) 1000000))⟩,
    ⟨134, true, ((mkRat (140927) 1000000))⟩,
    ⟨479, true, ((mkRat (15299) 100000))⟩,
    ⟨347, true, ((mkRat (68233) 200000))⟩,
    ⟨456, true, ((mkRat (11691) 100000))⟩,
    ⟨345, true, ((mkRat (121313) 500000))⟩,
    ⟨35, false, ((mkRat (654419) 1000000))⟩,
    ⟨367, true, ((mkRat (28753) 200000))⟩,
    ⟨346, true, ((mkRat (51) 320))⟩,
    ⟨46, true, ((mkRat (151539) 500000))⟩,
    ⟨234, true, ((mkRat (2763) 8000))⟩]
theorem bittt_node_rmpppmmmmppmmStage1Records_eq : bittt_node_rmpppmmmmppmmStage1Records = bittt_node_rmpppmmmmppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmmStage1Area0_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area1_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area2_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area3_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area4_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area5_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area6_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area7_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area8_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area9_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area10_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area11_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area12_checked :
    bittt_node_rmpppmmmmppmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records (144,2) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Area_checked :
    bittt_node_rmpppmmmmppmmStage1.area.check .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 2)] bittt_node_rmpppmmmmppmmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmStage1Area0_checked, bittt_node_rmpppmmmmppmmStage1Area1_checked, bittt_node_rmpppmmmmppmmStage1Area2_checked, bittt_node_rmpppmmmmppmmStage1Area3_checked, bittt_node_rmpppmmmmppmmStage1Area4_checked, bittt_node_rmpppmmmmppmmStage1Area5_checked, bittt_node_rmpppmmmmppmmStage1Area6_checked, bittt_node_rmpppmmmmppmmStage1Area7_checked, bittt_node_rmpppmmmmppmmStage1Area8_checked, bittt_node_rmpppmmmmppmmStage1Area9_checked, bittt_node_rmpppmmmmppmmStage1Area10_checked, bittt_node_rmpppmmmmppmmStage1Area11_checked, bittt_node_rmpppmmmmppmmStage1Area12_checked]

theorem bittt_node_rmpppmmmmppmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppmmStage1.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Factors_checked : bittt_node_rmpppmmmmppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmStage1Factors0_checked, bittt_node_rmpppmmmmppmmStage1Factors1_checked, bittt_node_rmpppmmmmppmmStage1Factors2_checked]

def bittt_node_rmpppmmmmppmmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (59843) 62500)), ((mkRat (333071) 1000000), (mkRat (56243) 62500)), ((mkRat (103007) 1000000), (mkRat (12221) 40000)), ((mkRat (97129) 1000000), (mkRat (197987) 500000)), ((mkRat (3883) 31250), (mkRat (502339) 1000000)), ((mkRat (322441) 1000000), (mkRat (144591) 200000)), ((mkRat (312999) 1000000), (mkRat (436811) 500000)), ((mkRat (7821) 62500), (mkRat (127019) 200000)), ((mkRat (1916) 3125), 1), ((mkRat (151431) 200000), (mkRat (881323) 1000000)), ((mkRat (479509) 1000000), (mkRat (220143) 250000)), ((mkRat (204291) 250000), 1), ((mkRat (410981) 1000000), (mkRat (864791) 1000000)), ((mkRat (339857) 1000000), (mkRat (395377) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1CutData1 = some bittt_node_rmpppmmmmppmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (191471) 200000)), ((mkRat (333071) 1000000), (mkRat (56243) 62500)), ((mkRat (103007) 1000000), (mkRat (12221) 40000)), ((mkRat (97129) 1000000), (mkRat (197987) 500000)), ((mkRat (3883) 31250), (mkRat (502339) 1000000)), ((mkRat (322441) 1000000), (mkRat (144591) 200000)), ((mkRat (312999) 1000000), (mkRat (436811) 500000)), ((mkRat (7821) 62500), (mkRat (127019) 200000)), ((mkRat (1916) 3125), 1), ((mkRat (151431) 200000), (mkRat (176257) 200000)), ((mkRat (480089) 1000000), (mkRat (13758) 15625)), ((mkRat (20433) 25000), 1), ((mkRat (410981) 1000000), (mkRat (864791) 1000000)), ((mkRat (339857) 1000000), (mkRat (395377) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox1 bittt_node_rmpppmmmmppmmStage1CutData2 = some bittt_node_rmpppmmmmppmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (191471) 200000)), ((mkRat (66767) 200000), (mkRat (56243) 62500)), ((mkRat (103007) 1000000), (mkRat (12221) 40000)), ((mkRat (97129) 1000000), (mkRat (197987) 500000)), ((mkRat (3883) 31250), (mkRat (24983) 50000)), ((mkRat (64539) 200000), (mkRat (360909) 500000)), ((mkRat (312999) 1000000), (mkRat (217879) 250000)), ((mkRat (7821) 62500), (mkRat (127019) 200000)), ((mkRat (1916) 3125), 1), ((mkRat (151431) 200000), (mkRat (176257) 200000)), ((mkRat (480089) 1000000), (mkRat (13758) 15625)), ((mkRat (20433) 25000), 1), ((mkRat (410981) 1000000), (mkRat (864791) 1000000)), ((mkRat (339857) 1000000), (mkRat (395377) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox2 bittt_node_rmpppmmmmppmmStage1CutData3 = some bittt_node_rmpppmmmmppmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (191471) 200000)), ((mkRat (66767) 200000), (mkRat (56243) 62500)), ((mkRat (103007) 1000000), (mkRat (12221) 40000)), ((mkRat (97129) 1000000), (mkRat (197987) 500000)), ((mkRat (3883) 31250), (mkRat (24983) 50000)), ((mkRat (64539) 200000), (mkRat (360909) 500000)), ((mkRat (312999) 1000000), (mkRat (217879) 250000)), ((mkRat (125241) 1000000), (mkRat (127019) 200000)), ((mkRat (1916) 3125), 1), ((mkRat (151431) 200000), (mkRat (176257) 200000)), ((mkRat (480089) 1000000), (mkRat (13758) 15625)), ((mkRat (20433) 25000), 1), ((mkRat (16457) 40000), (mkRat (432353) 500000)), ((mkRat (17017) 50000), (mkRat (789227) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox3 bittt_node_rmpppmmmmppmmStage1CutData4 = some bittt_node_rmpppmmmmppmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (191471) 200000)), ((mkRat (66767) 200000), (mkRat (56243) 62500)), ((mkRat (103007) 1000000), (mkRat (12221) 40000)), ((mkRat (97129) 1000000), (mkRat (79151) 200000)), ((mkRat (124343) 1000000), (mkRat (24983) 50000)), ((mkRat (64539) 200000), (mkRat (360909) 500000)), ((mkRat (157621) 500000), (mkRat (217879) 250000)), ((mkRat (125241) 1000000), (mkRat (631817) 1000000)), ((mkRat (9586) 15625), 1), ((mkRat (151431) 200000), (mkRat (176257) 200000)), ((mkRat (480089) 1000000), (mkRat (13758) 15625)), ((mkRat (20433) 25000), 1), ((mkRat (16457) 40000), (mkRat (432353) 500000)), ((mkRat (17017) 50000), (mkRat (789227) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox4 bittt_node_rmpppmmmmppmmStage1CutData5 = some bittt_node_rmpppmmmmppmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (191471) 200000)), ((mkRat (66767) 200000), (mkRat (89959) 100000)), ((mkRat (51673) 500000), (mkRat (38159) 125000)), ((mkRat (48571) 500000), (mkRat (79151) 200000)), ((mkRat (124343) 1000000), (mkRat (24983) 50000)), ((mkRat (64539) 200000), (mkRat (360909) 500000)), ((mkRat (157621) 500000), (mkRat (217879) 250000)), ((mkRat (125241) 1000000), (mkRat (631817) 1000000)), ((mkRat (9586) 15625), 1), ((mkRat (757403) 1000000), (mkRat (176257) 200000)), ((mkRat (480089) 1000000), (mkRat (13758) 15625)), ((mkRat (20433) 25000), 1), ((mkRat (16457) 40000), (mkRat (432353) 500000)), ((mkRat (17017) 50000), (mkRat (789227) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox5 bittt_node_rmpppmmmmppmmStage1CutData6 = some bittt_node_rmpppmmmmppmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData7 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (957169) 1000000)), ((mkRat (66767) 200000), (mkRat (89959) 100000)), ((mkRat (51673) 500000), (mkRat (38159) 125000)), ((mkRat (48571) 500000), (mkRat (79151) 200000)), ((mkRat (124343) 1000000), (mkRat (24983) 50000)), ((mkRat (64539) 200000), (mkRat (360909) 500000)), ((mkRat (157621) 500000), (mkRat (217879) 250000)), ((mkRat (125241) 1000000), (mkRat (631817) 1000000)), ((mkRat (9586) 15625), 1), ((mkRat (757403) 1000000), (mkRat (440637) 500000)), ((mkRat (480493) 1000000), (mkRat (440227) 500000)), ((mkRat (102183) 125000), 1), ((mkRat (16457) 40000), (mkRat (432353) 500000)), ((mkRat (17017) 50000), (mkRat (789227) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox6 bittt_node_rmpppmmmmppmmStage1CutData7 = some bittt_node_rmpppmmmmppmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData8 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (957169) 1000000)), ((mkRat (167081) 500000), (mkRat (89959) 100000)), ((mkRat (51673) 500000), (mkRat (38159) 125000)), ((mkRat (48571) 500000), (mkRat (79151) 200000)), ((mkRat (124343) 1000000), (mkRat (249573) 500000)), ((mkRat (322823) 1000000), (mkRat (721487) 1000000)), ((mkRat (157621) 500000), (mkRat (87121) 100000)), ((mkRat (125241) 1000000), (mkRat (631817) 1000000)), ((mkRat (9586) 15625), 1), ((mkRat (757403) 1000000), (mkRat (440637) 500000)), ((mkRat (480493) 1000000), (mkRat (440227) 500000)), ((mkRat (102183) 125000), 1), ((mkRat (16457) 40000), (mkRat (432353) 500000)), ((mkRat (17017) 50000), (mkRat (789227) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox7 bittt_node_rmpppmmmmppmmStage1CutData8 = some bittt_node_rmpppmmmmppmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData9 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (957169) 1000000)), ((mkRat (167081) 500000), (mkRat (89959) 100000)), ((mkRat (51673) 500000), (mkRat (38159) 125000)), ((mkRat (48571) 500000), (mkRat (79151) 200000)), ((mkRat (124343) 1000000), (mkRat (249573) 500000)), ((mkRat (322823) 1000000), (mkRat (721487) 1000000)), ((mkRat (157621) 500000), (mkRat (87121) 100000)), ((mkRat (62789) 500000), (mkRat (631817) 1000000)), ((mkRat (9586) 15625), 1), ((mkRat (757403) 1000000), (mkRat (440637) 500000)), ((mkRat (480493) 1000000), (mkRat (440227) 500000)), ((mkRat (102183) 125000), 1), ((mkRat (103273) 250000), (mkRat (432317) 500000)), ((mkRat (85179) 250000), (mkRat (394501) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox8 bittt_node_rmpppmmmmppmmStage1CutData9 = some bittt_node_rmpppmmmmppmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData10 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (957169) 1000000)), ((mkRat (167081) 500000), (mkRat (89959) 100000)), ((mkRat (51673) 500000), (mkRat (38159) 125000)), ((mkRat (48571) 500000), (mkRat (395527) 1000000)), ((mkRat (124359) 1000000), (mkRat (249573) 500000)), ((mkRat (322823) 1000000), (mkRat (721487) 1000000)), ((mkRat (78819) 250000), (mkRat (87121) 100000)), ((mkRat (62789) 500000), (mkRat (157897) 250000)), ((mkRat (613721) 1000000), 1), ((mkRat (757403) 1000000), (mkRat (440637) 500000)), ((mkRat (480493) 1000000), (mkRat (440227) 500000)), ((mkRat (102183) 125000), 1), ((mkRat (103273) 250000), (mkRat (432317) 500000)), ((mkRat (85179) 250000), (mkRat (394501) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox9 bittt_node_rmpppmmmmppmmStage1CutData10 = some bittt_node_rmpppmmmmppmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData11 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (957169) 1000000)), ((mkRat (167081) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (395527) 1000000)), ((mkRat (124359) 1000000), (mkRat (249573) 500000)), ((mkRat (322823) 1000000), (mkRat (721487) 1000000)), ((mkRat (78819) 250000), (mkRat (87121) 100000)), ((mkRat (62789) 500000), (mkRat (157897) 250000)), ((mkRat (613721) 1000000), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (480493) 1000000), (mkRat (440227) 500000)), ((mkRat (102183) 125000), 1), ((mkRat (103273) 250000), (mkRat (432317) 500000)), ((mkRat (85179) 250000), (mkRat (394501) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox10 bittt_node_rmpppmmmmppmmStage1CutData11 = some bittt_node_rmpppmmmmppmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData12 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (395527) 1000000)), ((mkRat (124359) 1000000), (mkRat (62361) 125000)), ((mkRat (322823) 1000000), (mkRat (721487) 1000000)), ((mkRat (78819) 250000), (mkRat (87121) 100000)), ((mkRat (62789) 500000), (mkRat (157897) 250000)), ((mkRat (613721) 1000000), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (103273) 250000), (mkRat (432317) 500000)), ((mkRat (85179) 250000), (mkRat (394501) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox11 bittt_node_rmpppmmmmppmmStage1CutData12 = some bittt_node_rmpppmmmmppmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData13 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (395527) 1000000)), ((mkRat (124359) 1000000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (62789) 500000), (mkRat (157897) 250000)), ((mkRat (613721) 1000000), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (432317) 500000)), ((mkRat (340821) 1000000), (mkRat (394501) 500000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox12 bittt_node_rmpppmmmmppmmStage1CutData13 = some bittt_node_rmpppmmmmppmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData14 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppmmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (395527) 1000000)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (613721) 1000000), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox13 bittt_node_rmpppmmmmppmmStage1CutData14 = some bittt_node_rmpppmmmmppmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmStage1CutData15 : List Cut := (bittt_node_rmpppmmmmppmmStage1.coordinate.updates.drop 70).take 2
def bittt_node_rmpppmmmmppmmStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))]
theorem bittt_node_rmpppmmmmppmmStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1CutBox14 bittt_node_rmpppmmmmppmmStage1CutData15 = some bittt_node_rmpppmmmmppmmStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1.coordinate.updates = some bittt_node_rmpppmmmmppmmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppmmStage1CutData1 ++ (bittt_node_rmpppmmmmppmmStage1CutData2 ++ (bittt_node_rmpppmmmmppmmStage1CutData3 ++ (bittt_node_rmpppmmmmppmmStage1CutData4 ++ (bittt_node_rmpppmmmmppmmStage1CutData5 ++ (bittt_node_rmpppmmmmppmmStage1CutData6 ++ (bittt_node_rmpppmmmmppmmStage1CutData7 ++ (bittt_node_rmpppmmmmppmmStage1CutData8 ++ (bittt_node_rmpppmmmmppmmStage1CutData9 ++ (bittt_node_rmpppmmmmppmmStage1CutData10 ++ (bittt_node_rmpppmmmmppmmStage1CutData11 ++ (bittt_node_rmpppmmmmppmmStage1CutData12 ++ (bittt_node_rmpppmmmmppmmStage1CutData13 ++ (bittt_node_rmpppmmmmppmmStage1CutData14 ++ (bittt_node_rmpppmmmmppmmStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppmmStage1CutBox15 = bittt_node_rmpppmmmmppmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1Input updates = some bittt_node_rmpppmmmmppmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmStage1Cut14_checked (bittt_node_rmpppmmmmppmmStage1Cut15_checked))))))))))))))))

theorem bittt_node_rmpppmmmmppmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmppmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmppmmStage1Input bittt_node_rmpppmmmmppmmStage1Facts5 bittt_node_rmpppmmmmppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppmmStage1Factors_checked bittt_node_rmpppmmmmppmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmppmmStage1_checked : bittt_node_rmpppmmmmppmmStage1.check .bittt bittt_node_rmpppmmmmppmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppmmStage1Signs_checked bittt_node_rmpppmmmmppmmStage1Area_checked (bittt_node_rmpppmmmmppmmStage1Records_eq ▸ bittt_node_rmpppmmmmppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
