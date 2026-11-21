module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppppppmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppmmppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-104857322279) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-3391396059) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-228867588703) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-41330329203) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-3566947077) 40000000000)),
    .box (1, 2, 9) true ((mkRat (-6519756107) 250000000000)),
    .box (1, 5, 8) true ((mkRat (23233117659) 500000000000)),
    .box (1, 6, 7) true ((mkRat (1483543047) 40000000000)),
    .box (1, 6, 8) true ((mkRat (-6244323923) 62500000000)),
    .box (1, 8, 9) false ((mkRat (40529354443) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-25096283589) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-281585806509) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-10304912963) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-3238142439) 15625000000)),
    .box (3, 6, 8) false ((mkRat (-3315790453) 250000000000)),
    .box (4, 5, 6) true ((mkRat (-42681892123) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-72561745091) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-3982344467) 500000000000)),
    .box (5, 6, 7) true ((mkRat (15330749457) 200000000000)),
    .box (5, 6, 8) true ((mkRat (12476468741) 500000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (384456093933) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (103131) 200000))),
    (.floor (0, 2, 5) true, ((mkRat (48537470709) 200000000000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (3832623) 31250000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (222386493797) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (895777) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (755844987499) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (895777) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (23390390293) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (82841233) 125000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (122472405191) 200000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (54239510337) 100000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (183889597097) 200000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (440314265889) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (4752981719) 10000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (136806282497) 200000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (595319) 1000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (378535072181) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (590985696533) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (26675649071) 50000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (766733081261) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [19, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (428687) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [61, 42, 17], ⟨areaIndex (0, 2, 9), false, ((mkRat (709777) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 25], ⟨areaIndex (1, 2, 4), true, ((mkRat (308643) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [68, 36, 20], ⟨areaIndex (1, 4, 6), false, ((mkRat (89099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 8⟩), [22, 24, 19, 26, 68], ⟨areaIndex (1, 5, 8), true, ((mkRat (6747) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [83, 30, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (21177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [36, 81, 20, 6, 68], ⟨areaIndex (0, 2, 6), true, ((mkRat (80959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [37, 20, 36, 21, 68], ⟨areaIndex (2, 6, 7), true, ((mkRat (10427) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 41, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (4781) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 5⟩), [32, 9, 77, 58, 63], ⟨areaIndex (2, 3, 4), true, ((mkRat (79599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [44, 1, 26, 9, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (48803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [89, 15, 47, 8, 64], ⟨areaIndex (2, 7, 8), true, ((mkRat (837) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [92, 26, 50, 22, 75], ⟨areaIndex (1, 7, 8), true, ((mkRat (3119) 25000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [36, 0, 20, 9, 84, 58, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (64779) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [83, 13, 36, 3, 20, 12, 60], ⟨areaIndex (1, 4, 6), true, ((mkRat (36201) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [20, 16, 40, 3, 23, 13, 60], ⟨areaIndex (1, 6, 9), true, ((mkRat (131161) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [10, 20, 46, 81, 94, 19, 67], ⟨areaIndex (0, 5, 6), true, ((mkRat (148369) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 90, 2, 9, 19, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (119817) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [98, 88, 46, 21, 28, 34, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (3077) 25000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [83, 49, 26, 35, 22, 45, 75], ⟨areaIndex (1, 3, 9), true, ((mkRat (171159) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [18, 51, 34, 27, 21, 45, 72], ⟨areaIndex (2, 4, 9), true, ((mkRat (16747) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [19, 52, 39, 27, 85, 101, 70], ⟨areaIndex (4, 5, 9), true, ((mkRat (103641) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 52, 39, 45, 89, 102, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (5367) 40000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [83, 53, 36, 31, 20, 51, 84], ⟨areaIndex (2, 7, 9), true, ((mkRat (64537) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 52, 91, 17, 1, 49, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (117703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 97], ⟨areaIndex (0, 1, 6), true, ((mkRat (334369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [40, 87, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (173959) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 20, 99], ⟨areaIndex (1, 2, 3), true, ((mkRat (7727) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 20, 95], ⟨areaIndex (1, 2, 4), true, ((mkRat (73401) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [40, 20, 96], ⟨areaIndex (1, 2, 9), true, ((mkRat (317161) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [48, 100, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (357159) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 96, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (317161) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [103, 104, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (356249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [57, 24, 11, 2, 15, 93, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (144243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [61, 42, 17, 107, 5, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (731689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 107, 1, 109, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (140757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [82, 40, 14, 87, 1, 109, 116], ⟨areaIndex (1, 4, 6), true, ((mkRat (37703) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [63, 46, 97, 94, 4, 100, 29], ⟨areaIndex (1, 6, 9), true, ((mkRat (72129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [63, 46, 97, 94, 15, 47, 114], ⟨areaIndex (6, 7, 8), true, ((mkRat (124703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [68, 36, 117, 20, 55, 57], ⟨areaIndex (0, 1, 6), false, ((mkRat (656357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [68, 36, 117, 20, 1, 59], ⟨areaIndex (0, 4, 6), false, ((mkRat (540757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 36, 117, 20, 69, 86], ⟨areaIndex (1, 6, 7), false, ((mkRat (585993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 8, false⟩, [68, 36, 117, 20, 70, 26], ⟨areaIndex (1, 6, 8), false, ((mkRat (112539) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 117, 20, 21, 113], ⟨areaIndex (2, 6, 7), true, ((mkRat (180077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 36, 117, 20, 111, 34, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (34037) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 3, 7, false⟩, [70, 42, 105, 110, 111, 34, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (1889) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [72, 126, 31, 100, 26, 44, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [122, 53, 31, 118, 1, 121, 65], ⟨areaIndex (0, 4, 9), false, ((mkRat (630667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [122, 53, 31, 118, 108, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (31823) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [122, 53, 31, 118, 21, 124], ⟨areaIndex (2, 7, 9), true, ((mkRat (867) 6250))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 127, 42, 103, 34, 43, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (15257) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [78, 51, 131, 45, 108, 109, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (389429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [78, 51, 131, 45, 99, 117, 112], ⟨areaIndex (1, 6, 9), true, ((mkRat (171881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [78, 51, 131, 45, 33, 36, 124], ⟨areaIndex (2, 6, 9), true, ((mkRat (54089) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (83215321) 125000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (8393839079) 20000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [106, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (23197) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 7, 8, 4, 1), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (431535911) 500000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (379080456639) 1000000000000))⟩⟩) ⟨areaIndex (0, 1, 7), areaIndex (0, 1, 4), areaIndex (0, 4, 7), (mkRat (20164) 15625)⟩, [3, 57], ⟨areaIndex (0, 4, 7), true, ((mkRat (240733) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (108619441391) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (532010547773) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [108, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (179173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [134, 87, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (45387) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [125, 94, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (392743) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 117], ⟨areaIndex (1, 2, 4), true, ((mkRat (74903) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [31, 133, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (357881) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [103, 130, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (73179) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [103, 42, 127], ⟨areaIndex (2, 4, 8), true, ((mkRat (343551) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [45, 131, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (38507) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 49, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [140, 93, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (31587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [142, 20, 36, 21, 68], ⟨areaIndex (2, 6, 7), true, ((mkRat (181731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [143, 20, 36, 22, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (1779) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 92, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (123809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [145, 1, 26, 9, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (7933) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [145, 1, 26, 9, 71], ⟨areaIndex (0, 4, 8), true, ((mkRat (316231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 116, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (71847) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [149, 15, 47, 8, 64], ⟨areaIndex (2, 7, 8), true, ((mkRat (105903) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [153, 26, 50, 22, 75], ⟨areaIndex (1, 7, 8), true, ((mkRat (124959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [149, 114, 39, 47, 80], ⟨areaIndex (2, 7, 8), true, ((mkRat (107469) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 2 4 8), [143, 2, 26, 7, 22, 11, 68], ⟨areaIndex (0, 5, 8), true, ((mkRat (219511) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [140, 13, 36, 3, 20, 136, 60], ⟨areaIndex (1, 4, 6), true, ((mkRat (190711) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 137, 2, 9, 19, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (121891) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 8), [143, 2, 151, 19, 8, 24, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (2811) 20000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [158, 147, 46, 21, 28, 34, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (25187) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [140, 49, 26, 129, 22, 45, 75], ⟨areaIndex (1, 3, 9), true, ((mkRat (186807) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [108, 51, 34, 116, 21, 45, 72], ⟨areaIndex (2, 4, 9), true, ((mkRat (71879) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [19, 127, 39, 116, 159, 162, 70], ⟨areaIndex (4, 5, 9), true, ((mkRat (1827) 12500))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 127, 39, 45, 149, 163, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (75063) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [150, 97, 9, 28, 1, 46, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (73743) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 6 8), [20, 54, 148, 31, 22, 53, 123], ⟨areaIndex (2, 7, 9), true, ((mkRat (79737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [45, 9, 128], ⟨areaIndex (0, 3, 9), true, ((mkRat (182109) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 20, 160], ⟨areaIndex (1, 2, 3), true, ((mkRat (62387) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 20, 157], ⟨areaIndex (1, 2, 4), true, ((mkRat (376711) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [131, 161, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (401863) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [164, 166, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (2013) 5000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [164, 42, 127], ⟨areaIndex (2, 4, 8), true, ((mkRat (179751) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 152, 116, 164], ⟨areaIndex (4, 5, 9), true, ((mkRat (19619) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [57, 24, 11, 2, 139, 170, 144], ⟨areaIndex (3, 5, 7), true, ((mkRat (350059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [120, 28, 97, 2, 15, 154, 119], ⟨areaIndex (5, 7, 8), true, ((mkRat (146623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [59, 36, 135, 87, 167, 129, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (65019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 147, 13, 87, 1, 169, 146], ⟨areaIndex (1, 4, 6), true, ((mkRat (38771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 8, true⟩, [60, 147, 13, 87, 156, 39, 175], ⟨areaIndex (5, 6, 8), true, ((mkRat (231497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 138, 1, 169, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (28353) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [63, 46, 97, 94, 152, 45, 173], ⟨areaIndex (4, 6, 9), true, ((mkRat (127917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [115, 176, 14, 94, 15, 47, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (15757) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 36, 177, 20, 69, 146], ⟨areaIndex (1, 6, 7), false, ((mkRat (145621) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 177, 20, 21, 171], ⟨areaIndex (2, 6, 7), true, ((mkRat (23503) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 36, 177, 20, 170, 34, 144], ⟨areaIndex (3, 6, 7), true, ((mkRat (11427) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 166, 31, 132, 26, 172, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (29989) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [182, 53, 31, 133, 168, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (25591) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 185, 42, 164, 34, 144, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (25319) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [78, 51, 187, 45, 168, 169, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (78781) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [78, 51, 187, 45, 160, 177, 141], ⟨areaIndex (1, 6, 9), true, ((mkRat (182483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [78, 51, 187, 45, 33, 36, 183], ⟨areaIndex (2, 6, 9), true, ((mkRat (27391) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [190, 87, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (182241) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [184, 94, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (40539) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 177], ⟨areaIndex (1, 2, 4), true, ((mkRat (75971) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [31, 189, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (368483) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [164, 42, 185], ⟨areaIndex (2, 4, 8), true, ((mkRat (181541) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [51, 180, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (313917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [193, 154, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (127191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [195, 19, 39, 193, 70], ⟨areaIndex (2, 4, 5), true, ((mkRat (337697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [195, 20, 36, 22, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (181249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [34, 198, 32, 171, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (189851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 155, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (124857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 179, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (289097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [155, 26, 50, 22, 75], ⟨areaIndex (1, 7, 8), true, ((mkRat (31301) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [201, 175, 39, 47, 80], ⟨areaIndex (2, 7, 8), true, ((mkRat (54027) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 2 4 8), [195, 2, 26, 7, 22, 11, 68], ⟨areaIndex (0, 5, 8), true, ((mkRat (11143) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [196, 81, 13, 193, 136, 20, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (116741) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 200, 2, 9, 19, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (122999) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [207, 183, 46, 21, 28, 34, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (15903) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [193, 187, 197, 186, 21, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (5889) 31250))⟩⟩,
    ⟨.relation (.six 4 6 2 3 5 7), [32, 196, 174, 36, 34, 165, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (35361) 200000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 185, 39, 45, 201, 173, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (76693) 500000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 4 8), [193, 178, 195, 28, 26, 38, 70], ⟨areaIndex (4, 5, 6), true, ((mkRat (7401) 50000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [193, 54, 195, 31, 26, 166, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (953) 10000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 6 8), [20, 54, 199, 31, 22, 53, 123], ⟨areaIndex (2, 7, 9), true, ((mkRat (40007) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 20, 208], ⟨areaIndex (1, 2, 3), true, ((mkRat (39153) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [187, 209, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (408043) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [211, 214, 213], ⟨areaIndex (2, 4, 7), true, ((mkRat (204357) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [211, 42, 185], ⟨areaIndex (2, 4, 8), true, ((mkRat (183171) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 187, 213], ⟨areaIndex (3, 4, 7), true, ((mkRat (62979) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 202, 179, 211], ⟨areaIndex (4, 5, 9), true, ((mkRat (158267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [57, 24, 11, 2, 192, 216, 219], ⟨areaIndex (3, 5, 7), true, ((mkRat (358109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [120, 28, 97, 2, 15, 203, 181], ⟨areaIndex (5, 7, 8), true, ((mkRat (36779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 183, 13, 87, 1, 193, 197], ⟨areaIndex (1, 4, 6), true, ((mkRat (196043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 8, true⟩, [60, 183, 13, 87, 205, 39, 222], ⟨areaIndex (5, 6, 8), true, ((mkRat (233247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 191, 1, 193, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (35523) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [62, 210, 206, 94, 15, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (63433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [63, 46, 97, 94, 202, 45, 220], ⟨areaIndex (4, 6, 9), true, ((mkRat (128353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 36, 223, 20, 69, 197], ⟨areaIndex (1, 6, 7), false, ((mkRat (29117) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 223, 20, 21, 217], ⟨areaIndex (2, 6, 7), true, ((mkRat (189073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 36, 223, 20, 216, 34, 219], ⟨areaIndex (3, 6, 7), true, ((mkRat (23133) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 214, 31, 188, 26, 218, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (120647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [228, 53, 31, 189, 215, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (128169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 231, 42, 211, 34, 219, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (7979) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [78, 213, 233, 45, 215, 193, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (395543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [78, 213, 233, 45, 208, 223, 194], ⟨areaIndex (1, 6, 9), true, ((mkRat (92873) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [78, 213, 233, 45, 33, 36, 229], ⟨areaIndex (2, 6, 9), true, ((mkRat (54873) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [236, 87, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (45583) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [230, 94, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (203811) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 223], ⟨areaIndex (1, 2, 4), true, ((mkRat (382043) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [31, 235, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (185873) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [211, 42, 231], ⟨areaIndex (2, 4, 8), true, ((mkRat (367033) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [213, 227, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (316653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [239, 203, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (15951) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [241, 19, 39, 239, 70], ⟨areaIndex (2, 4, 5), true, ((mkRat (169919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [241, 20, 36, 22, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (90963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [34, 244, 32, 217, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (12023) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 204, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (125073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 225, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (289651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [204, 26, 50, 22, 75], ⟨areaIndex (1, 7, 8), true, ((mkRat (25059) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [247, 222, 39, 47, 80], ⟨areaIndex (2, 7, 8), true, ((mkRat (6761) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [242, 81, 13, 239, 136, 20, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (234979) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 246, 2, 9, 19, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (123261) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [252, 229, 46, 21, 28, 34, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (6373) 50000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [239, 233, 243, 232, 21, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (2962) 15625))⟩⟩,
    ⟨.relation (.six 4 6 2 3 5 7), [32, 242, 221, 36, 34, 212, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (44717) 250000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 231, 39, 45, 247, 220, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (19237) 125000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 4 8), [239, 224, 241, 28, 26, 38, 70], ⟨areaIndex (4, 5, 6), true, ((mkRat (149771) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [239, 54, 241, 31, 26, 214, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (96007) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 6 8), [20, 54, 245, 31, 22, 53, 123], ⟨areaIndex (2, 7, 9), true, ((mkRat (8007) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 20, 253], ⟨areaIndex (1, 2, 3), true, ((mkRat (15673) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [233, 254, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (51279) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [256, 259, 258], ⟨areaIndex (2, 4, 7), true, ((mkRat (410043) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [256, 42, 231], ⟨areaIndex (2, 4, 8), true, ((mkRat (367543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 233, 258], ⟨areaIndex (3, 4, 7), true, ((mkRat (316671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 248, 225, 256], ⟨areaIndex (4, 5, 9), true, ((mkRat (158637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [57, 24, 11, 2, 238, 261, 264], ⟨areaIndex (3, 5, 7), true, ((mkRat (36009) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [120, 28, 97, 2, 15, 249, 226], ⟨areaIndex (5, 7, 8), true, ((mkRat (4603) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 229, 13, 87, 1, 239, 243], ⟨areaIndex (1, 4, 6), true, ((mkRat (12299) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 237, 1, 239, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (142319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [62, 255, 251, 94, 15, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (127261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [63, 46, 97, 94, 248, 45, 265], ⟨areaIndex (4, 6, 9), true, ((mkRat (25697) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 36, 268, 20, 69, 243], ⟨areaIndex (1, 6, 7), false, ((mkRat (145567) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 268, 20, 21, 262], ⟨areaIndex (2, 6, 7), true, ((mkRat (189301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 259, 31, 234, 26, 263, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (120769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [272, 53, 31, 235, 260, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (128211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 274, 42, 256, 34, 264, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (127941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [78, 258, 276, 45, 260, 239, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (4953) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [78, 258, 276, 45, 253, 268, 240], ⟨areaIndex (1, 6, 9), true, ((mkRat (186667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [78, 258, 276, 45, 33, 36, 273], ⟨areaIndex (2, 6, 9), true, ((mkRat (54893) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [279, 87, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (11397) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 268], ⟨areaIndex (1, 2, 4), true, ((mkRat (5981) 15625))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [256, 42, 274], ⟨areaIndex (2, 4, 8), true, ((mkRat (73533) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 49, 274], ⟨areaIndex (3, 4, 8), true, ((mkRat (306769) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [258, 271, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (79373) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [281, 249, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (15969) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [282, 19, 39, 281, 70], ⟨areaIndex (2, 4, 5), true, ((mkRat (340489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [282, 20, 36, 22, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (91017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [34, 286, 32, 262, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (192937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 250, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (62559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [283, 1, 26, 9, 71], ⟨areaIndex (0, 4, 8), true, ((mkRat (159267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 269, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (72509) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [250, 26, 50, 22, 75], ⟨areaIndex (1, 7, 8), true, ((mkRat (62657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [289, 267, 39, 47, 80], ⟨areaIndex (2, 7, 8), true, ((mkRat (54107) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 2 4 8), [282, 2, 26, 7, 22, 11, 68], ⟨areaIndex (0, 5, 8), true, ((mkRat (111823) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [284, 81, 13, 281, 136, 20, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (47089) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 288, 2, 9, 19, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (3083) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 8), [282, 2, 290, 19, 8, 24, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (35823) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [296, 273, 46, 21, 28, 34, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (15939) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [281, 276, 285, 275, 21, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (23737) 125000))⟩⟩,
    ⟨.relation (.six 4 6 2 3 5 7), [32, 284, 266, 36, 34, 257, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (44909) 250000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 274, 39, 45, 289, 265, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (15401) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [281, 54, 282, 31, 26, 259, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 6 8), [20, 54, 287, 31, 22, 53, 123], ⟨areaIndex (2, 7, 9), true, ((mkRat (80079) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [1, 54, 285, 17, 3, 274, 65], ⟨areaIndex (1, 8, 9), true, ((mkRat (7047) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 20, 298], ⟨areaIndex (1, 2, 3), true, ((mkRat (39189) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [276, 299, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (410837) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 299, 304], ⟨areaIndex (1, 3, 8), true, ((mkRat (105959) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [301, 303, 302], ⟨areaIndex (2, 4, 7), true, ((mkRat (102583) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [301, 42, 274], ⟨areaIndex (2, 4, 8), true, ((mkRat (367779) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 276, 302], ⟨areaIndex (3, 4, 7), true, ((mkRat (63421) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 291, 269, 301], ⟨areaIndex (4, 5, 9), true, ((mkRat (39717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [120, 28, 97, 2, 15, 292, 270], ⟨areaIndex (5, 7, 8), true, ((mkRat (29473) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 273, 13, 87, 1, 281, 285], ⟨areaIndex (1, 4, 6), true, ((mkRat (197011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 8, true⟩, [60, 273, 13, 87, 294, 39, 312], ⟨areaIndex (5, 6, 8), true, ((mkRat (3652) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 280, 1, 281, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (35599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [62, 300, 295, 94, 15, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (7963) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [68, 36, 313, 20, 69, 285], ⟨areaIndex (1, 6, 7), false, ((mkRat (145561) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 313, 20, 21, 308], ⟨areaIndex (2, 6, 7), true, ((mkRat (3787) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [68, 36, 313, 20, 306, 34, 310], ⟨areaIndex (3, 6, 7), true, ((mkRat (92961) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 303, 31, 277, 26, 309, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (120793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [317, 53, 31, 278, 305, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (128221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 8, true⟩, [73, 46, 38, 33, 22, 307, 297], ⟨areaIndex (1, 6, 8), true, ((mkRat (15297) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 320, 42, 301, 34, 310, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (128009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [78, 302, 323, 45, 305, 281, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (396457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [78, 302, 323, 45, 33, 36, 318], ⟨areaIndex (2, 6, 9), true, ((mkRat (21959) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [325, 87, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (364713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [319, 94, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (2553) 6250))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 313], ⟨areaIndex (1, 2, 4), true, ((mkRat (383011) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [301, 42, 320], ⟨areaIndex (2, 4, 8), true, ((mkRat (367803) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 49, 320], ⟨areaIndex (3, 4, 8), true, ((mkRat (306793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [328, 292, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (127793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [329, 19, 39, 328, 70], ⟨areaIndex (2, 4, 5), true, ((mkRat (340683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [329, 20, 36, 22, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (91029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [34, 332, 32, 308, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (48267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 293, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (31283) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [330, 1, 26, 9, 71], ⟨areaIndex (0, 4, 8), true, ((mkRat (318547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 315, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (145083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [293, 26, 50, 22, 75], ⟨areaIndex (1, 7, 8), true, ((mkRat (3133) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [335, 312, 39, 47, 80], ⟨areaIndex (2, 7, 8), true, ((mkRat (27057) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 334, 2, 9, 19, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (123333) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 4 8), [329, 2, 336, 19, 8, 24, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (35827) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [340, 318, 46, 21, 28, 34, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (127523) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [328, 323, 331, 321, 21, 45, 74], ⟨areaIndex (1, 3, 9), true, ((mkRat (94993) 500000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 320, 39, 45, 335, 311, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (154059) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 4 8), [328, 314, 329, 28, 26, 38, 70], ⟨areaIndex (4, 5, 6), true, ((mkRat (75159) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [328, 54, 329, 31, 26, 303, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (24051) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 6 8), [20, 54, 333, 31, 22, 53, 123], ⟨areaIndex (2, 7, 9), true, ((mkRat (80081) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 4 7), [1, 54, 331, 17, 3, 320, 65], ⟨areaIndex (1, 8, 9), true, ((mkRat (35241) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 20, 342], ⟨areaIndex (1, 2, 3), true, ((mkRat (313523) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [323, 343, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (82199) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [49, 343, 348], ⟨areaIndex (1, 3, 8), true, ((mkRat (8479) 20000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [344, 347, 346], ⟨areaIndex (2, 4, 7), true, ((mkRat (16417) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [344, 42, 320], ⟨areaIndex (2, 4, 8), true, ((mkRat (91963) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 323, 346], ⟨areaIndex (3, 4, 7), true, ((mkRat (317213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 337, 315, 344], ⟨areaIndex (4, 5, 9), true, ((mkRat (39737) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [57, 24, 11, 2, 327, 350, 354], ⟨areaIndex (3, 5, 7), true, ((mkRat (180379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [120, 28, 97, 2, 15, 338, 316], ⟨areaIndex (5, 7, 8), true, ((mkRat (14739) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 318, 13, 87, 1, 328, 331], ⟨areaIndex (1, 4, 6), true, ((mkRat (98537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 326, 1, 328, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (142419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [63, 46, 97, 94, 337, 45, 355], ⟨areaIndex (4, 6, 9), true, ((mkRat (64301) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 358, 20, 21, 352], ⟨areaIndex (2, 6, 7), true, ((mkRat (94683) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [68, 36, 358, 20, 22, 353], ⟨areaIndex (2, 6, 8), true, ((mkRat (91033) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 347, 31, 324, 26, 353, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (151) 1250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 2, false⟩, [70, 362, 322, 20, 81, 8], ⟨areaIndex (0, 2, 6), true, ((mkRat (161919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 8, true⟩, [73, 46, 38, 33, 22, 351, 341], ⟨areaIndex (1, 6, 8), true, ((mkRat (76493) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 363, 42, 344, 34, 354, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (64013) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [78, 346, 366, 45, 349, 328, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (9913) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [78, 346, 366, 45, 33, 36, 361], ⟨areaIndex (2, 6, 9), true, ((mkRat (54899) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [368, 364, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (364717) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 358], ⟨areaIndex (1, 2, 4), true, ((mkRat (191537) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [344, 42, 363], ⟨areaIndex (2, 4, 8), true, ((mkRat (367859) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [346, 360, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (158903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [370, 338, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (25561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [371, 20, 36, 22, 68], ⟨areaIndex (2, 6, 8), true, ((mkRat (45517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 339, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (125137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 359, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (58041) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [339, 26, 50, 22, 75], ⟨areaIndex (1, 7, 8), true, ((mkRat (125323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [375, 357, 39, 47, 80], ⟨areaIndex (2, 7, 8), true, ((mkRat (108233) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [372, 81, 13, 370, 136, 20, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (235621) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 2 3 5 7), [32, 372, 356, 36, 34, 345, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (179901) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 363, 39, 45, 375, 355, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (38519) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [370, 54, 371, 31, 26, 347, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (96217) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 6 8), [20, 54, 374, 31, 22, 53, 123], ⟨areaIndex (2, 7, 9), true, ((mkRat (160163) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [381, 383, 382], ⟨areaIndex (2, 4, 7), true, ((mkRat (51307) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [381, 42, 363], ⟨areaIndex (2, 4, 8), true, ((mkRat (91969) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 366, 382], ⟨areaIndex (3, 4, 7), true, ((mkRat (317243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 376, 359, 381], ⟨areaIndex (4, 5, 9), true, ((mkRat (39743) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 361, 13, 364, 1, 370, 373], ⟨areaIndex (1, 4, 6), true, ((mkRat (197093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 369, 1, 370, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (71213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [62, 380, 379, 94, 15, 47, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (127459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 388, 20, 21, 384], ⟨areaIndex (2, 6, 7), true, ((mkRat (189371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [68, 36, 388, 20, 22, 385], ⟨areaIndex (2, 6, 8), true, ((mkRat (182071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 383, 31, 367, 26, 385, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (120803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 2, false⟩, [70, 392, 365, 20, 81, 8], ⟨areaIndex (0, 2, 6), true, ((mkRat (80961) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 393, 42, 381, 34, 386, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (12803) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [368, 394, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (4559) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 388], ⟨areaIndex (1, 2, 4), true, ((mkRat (383093) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [381, 42, 393], ⟨areaIndex (2, 4, 8), true, ((mkRat (367879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [397, 377, 21, 26, 70], ⟨areaIndex (1, 4, 7), true, ((mkRat (127809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [398, 19, 39, 397, 70], ⟨areaIndex (2, 4, 5), true, ((mkRat (68151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [34, 400, 32, 384, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (96561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [34, 39, 32, 378, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (125139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 389, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (290217) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 401, 2, 9, 19, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (123339) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [404, 391, 46, 21, 28, 34, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (15941) 125000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 393, 39, 45, 402, 387, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (154081) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [397, 54, 398, 31, 26, 383, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (96221) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 6 8), [20, 54, 392, 31, 22, 53, 123], ⟨areaIndex (2, 7, 9), true, ((mkRat (40041) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 20, 405], ⟨areaIndex (1, 2, 3), true, ((mkRat (39191) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [406, 408, 407], ⟨areaIndex (2, 4, 7), true, ((mkRat (205233) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [406, 42, 393], ⟨areaIndex (2, 4, 8), true, ((mkRat (91971) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 395, 407], ⟨areaIndex (3, 4, 7), true, ((mkRat (317251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 403, 389, 406], ⟨areaIndex (4, 5, 9), true, ((mkRat (158979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [120, 28, 97, 2, 15, 377, 390], ⟨areaIndex (5, 7, 8), true, ((mkRat (737) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 391, 13, 394, 1, 397, 399], ⟨areaIndex (1, 4, 6), true, ((mkRat (197099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [61, 42, 17, 396, 1, 397, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (35607) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [68, 36, 415, 20, 21, 410], ⟨areaIndex (2, 6, 7), true, ((mkRat (189373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [68, 36, 415, 20, 22, 411], ⟨areaIndex (2, 6, 8), true, ((mkRat (22759) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [75, 393, 42, 406, 34, 412, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (4001) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [417, 394, 13], ⟨areaIndex (0, 2, 7), true, ((mkRat (88859) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 415], ⟨areaIndex (1, 2, 4), true, ((mkRat (383099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [411, 19, 39, 421, 70], ⟨areaIndex (2, 4, 5), true, ((mkRat (340761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [45, 1, 416, 9, 71], ⟨areaIndex (0, 4, 9), true, ((mkRat (290221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [402, 414, 39, 47, 80], ⟨areaIndex (2, 7, 8), true, ((mkRat (21647) 200000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 393, 39, 45, 402, 413, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (77041) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [421, 54, 411, 31, 26, 408, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (48111) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [425, 42, 393], ⟨areaIndex (2, 4, 8), true, ((mkRat (73577) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 19, 7, 2, 423, 416, 425], ⟨areaIndex (4, 5, 9), true, ((mkRat (158981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [60, 417, 13, 394, 1, 421, 399], ⟨areaIndex (1, 4, 6), true, ((mkRat (1971) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [63, 46, 97, 94, 423, 45, 428], ⟨areaIndex (4, 6, 9), true, ((mkRat (64307) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [78, 426, 419, 45, 409, 421, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (79309) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [79, 393, 49, 45, 32, 422, 39], ⟨areaIndex (2, 5, 9), true, ((mkRat (362107) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 20, 429], ⟨areaIndex (1, 2, 4), true, ((mkRat (3831) 10000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [32, 393, 39, 45, 402, 428, 80], ⟨areaIndex (2, 4, 9), true, ((mkRat (154083) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [433, 54, 427, 31, 26, 408, 70], ⟨areaIndex (4, 7, 9), true, ((mkRat (96223) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [434, 42, 393], ⟨areaIndex (2, 4, 8), true, ((mkRat (183943) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [435, 430, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (317837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 408, 31, 431, 26, 436, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (30201) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 420 (0, 2, 7) true, [((mkRat (-88859) 200000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 8 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 21 (1, 2, 7) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 436 (2, 4, 8) false, [((mkRat (-183943) 500000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 32 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 24 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 394 (0, 2, 6) true, [((mkRat (-80961) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 106 (0, 1, 6) false, [((mkRat (-334369) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 419 (3, 7, 9) true, [((mkRat (-4001) 31250), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 438 (4, 8, 9) false, [((mkRat (-30201) 250000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 45 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 46 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 36 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 42 (2, 8, 9) true, [((mkRat (-93) 1000), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 39 (2, 5, 8) false, [((mkRat (-347) 500), []), (-1, [1, 5]), (1, [1, 11]), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 432 (2, 5, 9) false, [((mkRat (-362107) 1000000), []), (-1, [1, 5]), (1, [1, 13]), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 437 (4, 6, 7) true, [((mkRat (-317837) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 418 (2, 6, 8) false, [((mkRat (-22759) 125000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 50 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 31 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 424 (2, 7, 8) true, [((mkRat (-21647) 200000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 47 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (131637) 250000))⟩,
    ⟨0, 9, true, ((mkRat (123997) 250000))⟩,
    ⟨1, 1, true, ((mkRat (347) 500))⟩,
    ⟨1, 11, true, ((mkRat (387373) 500000))⟩,
    ⟨2, 8, true, ((mkRat (802411) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (559077) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (323443) 500000))⟩,
    ⟨4, 0, false, ((mkRat (495849) 500000))⟩,
    ⟨5, 4, true, ((mkRat (46889) 500000))⟩,
    ⟨6, 1, false, ((mkRat (179079) 200000))⟩,
    ⟨7, 5, false, ((mkRat (380387) 500000))⟩,
    ⟨8, 7, true, ((mkRat (90419) 500000))⟩,
    ⟨9, 6, true, ((mkRat (21073) 62500))⟩,
    ⟨10, 12, false, ((mkRat (826977) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (797077) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (54603) 100000))⟩,
    ⟨12, 13, true, ((mkRat (447869) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (7003) 12500))⟩,
    ⟨14, 4, false, ((mkRat (12979) 62500))⟩,
    ⟨14, 5, true, ((mkRat (14769) 31250))⟩,
    ⟨15, 6, false, ((mkRat (711943) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (198239) 250000))⟩,
    ⟨17, 4, false, ((mkRat (38287) 200000))⟩,
    ⟨17, 10, true, ((mkRat (333843) 500000))⟩,
    ⟨17, 11, true, ((mkRat (35127) 40000))⟩,
    ⟨18, 13, true, ((mkRat (238931) 500000))⟩,
    ⟨19, 7, false, ((mkRat (54657) 100000))⟩,
    ⟨20, 6, false, ((mkRat (88689) 125000))⟩,
    ⟨21, 2, true, ((mkRat (12983) 125000))⟩,
    ⟨22, 3, true, ((mkRat (56267) 200000))⟩,
    ⟨2, 8, true, ((mkRat (803319) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (281369) 500000))⟩,
    ⟨23, 9, false, ((mkRat (843167) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (453191) 500000))⟩,
    ⟨5, 4, true, ((mkRat (20521) 200000))⟩,
    ⟨24, 5, false, ((mkRat (349327) 500000))⟩,
    ⟨6, 1, false, ((mkRat (437597) 500000))⟩,
    ⟨6, 2, true, ((mkRat (110267) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (46253) 250000))⟩,
    ⟨9, 6, true, ((mkRat (73781) 200000))⟩,
    ⟨11, 13, false, ((mkRat (398139) 500000))⟩,
    ⟨12, 12, true, ((mkRat (550413) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (496001) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (24239) 50000))⟩,
    ⟨14, 4, false, ((mkRat (183113) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (494943) 1000000))⟩,
    ⟨25, 13, false, ((mkRat (194647) 250000))⟩,
    ⟨15, 6, false, ((mkRat (693391) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (2443) 3125))⟩,
    ⟨17, 4, false, ((mkRat (180761) 1000000))⟩,
    ⟨17, 10, true, ((mkRat (71641) 100000))⟩,
    ⟨17, 11, true, ((mkRat (449419) 500000))⟩,
    ⟨18, 13, true, ((mkRat (63577) 125000))⟩,
    ⟨20, 6, false, ((mkRat (692961) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (245819) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (48853) 125000))⟩,
    ⟨27, 8, true, ((mkRat (404067) 500000))⟩,
    ⟨22, 0, true, ((mkRat (178469) 250000))⟩,
    ⟨22, 3, true, ((mkRat (307817) 1000000))⟩,
    ⟨28, 8, true, ((mkRat (162969) 200000))⟩,
    ⟨2, 9, true, ((mkRat (150089) 250000))⟩,
    ⟨29, 8, true, ((mkRat (170873) 200000))⟩,
    ⟨29, 10, false, ((mkRat (873107) 1000000))⟩,
    ⟨23, 9, false, ((mkRat (835483) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (890569) 1000000))⟩,
    ⟨5, 4, true, ((mkRat (104427) 1000000))⟩,
    ⟨24, 5, false, ((mkRat (339023) 500000))⟩,
    ⟨6, 1, false, ((mkRat (863843) 1000000))⟩,
    ⟨6, 2, true, ((mkRat (15163) 125000))⟩,
    ⟨8, 7, true, ((mkRat (187443) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (75091) 200000))⟩,
    ⟨12, 12, true, ((mkRat (58807) 100000))⟩,
    ⟨12, 13, true, ((mkRat (532707) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (461807) 1000000))⟩,
    ⟨14, 4, false, ((mkRat (171997) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (101031) 200000))⟩,
    ⟨25, 13, false, ((mkRat (30607) 40000))⟩,
    ⟨15, 6, false, ((mkRat (682179) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (194483) 250000))⟩,
    ⟨17, 10, true, ((mkRat (367173) 500000))⟩,
    ⟨17, 11, true, ((mkRat (226397) 250000))⟩,
    ⟨26, 2, false, ((mkRat (43393) 200000))⟩,
    ⟨26, 3, false, ((mkRat (383173) 1000000))⟩,
    ⟨30, 0, true, ((mkRat (18117) 25000))⟩],
    [((mkRat (18117) 25000), (mkRat (890569) 1000000)), ((mkRat (347) 500), (mkRat (863843) 1000000)), ((mkRat (15163) 125000), (mkRat (43393) 200000)), ((mkRat (307817) 1000000), (mkRat (383173) 1000000)), ((mkRat (104427) 1000000), (mkRat (171997) 1000000)), ((mkRat (101031) 200000), (mkRat (339023) 500000)), ((mkRat (75091) 200000), (mkRat (682179) 1000000)), ((mkRat (187443) 1000000), (mkRat (461807) 1000000)), ((mkRat (170873) 200000), 1), ((mkRat (150089) 250000), (mkRat (835483) 1000000)), ((mkRat (367173) 500000), (mkRat (873107) 1000000)), ((mkRat (226397) 250000), 1), ((mkRat (58807) 100000), (mkRat (194483) 250000)), ((mkRat (532707) 1000000), (mkRat (30607) 40000))]⟩⟩

def bittt_node_rmpppppppmmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-18196149181) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-198503026389) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-11795023989) 40000000000)),
    .box (0, 5, 7) false ((mkRat (-35985772753) 125000000000)),
    .box (0, 5, 8) false ((mkRat (-19896155363) 100000000000)),
    .box (0, 5, 9) false ((mkRat (-1323669571) 8000000000)),
    .box (0, 6, 8) true ((mkRat (63199381809) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-53645082041) 250000000000)),
    .box (1, 3, 5) false ((mkRat (3571553867) 62500000000)),
    .box (1, 3, 9) true ((mkRat (-956607607) 25000000000)),
    .box (1, 5, 6) true ((mkRat (74894183819) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-9229551191) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-1328429277) 25000000000)),
    .box (1, 5, 9) true ((mkRat (5594723701) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-139778268649) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-130481274599) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-4008064021) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-14206019919) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-130076580791) 500000000000)),
    .box (2, 4, 9) false ((mkRat (1971672631) 100000000000)),
    .box (2, 5, 7) false ((mkRat (-394396814643) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-246550318197) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-45391106891) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-37156104971) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-9133765513) 500000000000)),
    .box (2, 6, 9) false ((mkRat (42622086063) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-15303798899) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-164601449641) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-89538779579) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-4468889181) 62500000000)),
    .box (3, 6, 8) false ((mkRat (-30763118763) 200000000000)),
    .box (3, 6, 9) false ((mkRat (9510887927) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-11859212239) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-4661104779) 25000000000)),
    .box (4, 5, 9) true ((mkRat (-57778406469) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-8381017637) 62500000000)),
    .box (4, 6, 9) true ((mkRat (29449279637) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-24474346561) 500000000000)),
    .box (5, 6, 8) true ((mkRat (-52924000883) 500000000000)),
    .box (5, 6, 9) true ((mkRat (-15821867749) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (15693262591) 1000000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 3, ((1, 3, 6), false)⟩ 2 3 true],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (18117) 25000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (6652073241) 12500000000))),
    (.floor (0, 1, 9) false, ((mkRat (1065406419) 2500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (35057757) 100000000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 2, 9) true, ((mkRat (184849329) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (183372974011) 200000000000))),
    (.floor (0, 3, 5) true, ((mkRat (93567534179) 200000000000))),
    (.floor (0, 3, 7) true, ((mkRat (383391) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (143230867949) 200000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (534230472441) 1000000000000))),
    (.floor (0, 4, 8) false, ((mkRat (351173) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (79194440617) 250000000000))),
    (.floor (1, 3, 8) true, ((mkRat (63709675373) 125000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (173066648659) 1000000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (6977377963) 25000000000))),
    (.floor (2, 4, 8) false, ((mkRat (7644799599) 25000000000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 9) true, ((mkRat (57778406469) 500000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (769311796667) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (890569) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (341241995437) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (890569) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (37484739299) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (863843) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (863843) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (120332570829) 125000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (83172323399) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (56932555801) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (203800054287) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (148587904651) 250000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (613955729381) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (26442989) 62500000))),
    (.cap (1, 2, 4) true .box, ((mkRat (1288777661) 2500000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (213084829) 250000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (54505826951) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (31657337003) 62500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (714179) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (50133238077) 62500000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (67079756389) 200000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (18819116801) 62500000000))),
    (.cap (2, 4, 5) true .box, ((mkRat (10332062923) 20000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (628649331389) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (56529) 100000))),
    (.cap (2, 5, 7) false .box, ((mkRat (14535997343) 20000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (550166752031) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (494342562757) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (147645681573) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [23, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (536577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [58, 23, 2], ⟨areaIndex (0, 2, 5), false, ((mkRat (36457) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [60, 30, 2], ⟨areaIndex (0, 4, 5), false, ((mkRat (77621) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [38, 24, 31], ⟨areaIndex (1, 2, 4), true, ((mkRat (179533) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [72, 38, 24], ⟨areaIndex (1, 4, 6), false, ((mkRat (41189) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [78, 41, 49], ⟨areaIndex (2, 3, 6), false, ((mkRat (149399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 8⟩), [17, 2, 15, 4, 60], ⟨areaIndex (0, 5, 8), true, ((mkRat (240739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 5, 7⟩), [25, 2, 23, 3, 58], ⟨areaIndex (1, 5, 7), true, ((mkRat (167791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [38, 87, 24, 7, 72], ⟨areaIndex (0, 2, 6), true, ((mkRat (111) 500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [39, 24, 38, 25, 72], ⟨areaIndex (2, 6, 7), true, ((mkRat (175549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [40, 24, 38, 26, 72], ⟨areaIndex (2, 6, 8), true, ((mkRat (36073) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 5, 6, 8⟩), [42, 24, 97, 23, 74], ⟨areaIndex (2, 5, 6), true, ((mkRat (46621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [37, 42, 35, 44, 83], ⟨areaIndex (2, 3, 8), true, ((mkRat (124503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 5⟩), [35, 11, 84, 62, 66], ⟨areaIndex (2, 3, 4), true, ((mkRat (229479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 5⟩), [28, 15, 30, 11, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (336209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 32, 16, 69], ⟨areaIndex (1, 4, 7), true, ((mkRat (7953) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 8⟩), [42, 2, 23, 93, 88], ⟨areaIndex (1, 5, 8), true, ((mkRat (149029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [99, 19, 50, 9, 67], ⟨areaIndex (2, 7, 8), true, ((mkRat (54493) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [104, 32, 53, 26, 82], ⟨areaIndex (1, 7, 8), true, ((mkRat (26421) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [38, 0, 24, 11, 91, 62, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (8817) 50000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 5 6), [49, 7, 98, 11, 92, 89, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (189087) 500000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 5 8), [42, 11, 78, 69, 79, 89, 63], ⟨areaIndex (3, 5, 8), true, ((mkRat (451719) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [12, 24, 49, 87, 106, 23, 71], ⟨areaIndex (0, 5, 6), true, ((mkRat (32443) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 9), [18, 27, 56, 87, 20, 24, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (1549) 15625))⟩⟩,
    ⟨.relation (.six 1 4 0 2 8 9), [45, 1, 21, 90, 10, 32, 64], ⟨areaIndex (1, 4, 9), true, ((mkRat (54247) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [6, 30, 100, 2, 11, 23, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (5337) 40000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [112, 96, 49, 25, 33, 37, 83], ⟨areaIndex (1, 3, 6), true, ((mkRat (13293) 100000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 9), [28, 45, 48, 26, 111, 99, 82], ⟨areaIndex (1, 3, 9), true, ((mkRat (38037) 200000))⟩⟩,
    ⟨.relation (.six 2 8 3 4 5 9), [101, 45, 52, 99, 48, 42, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (97469) 500000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [90, 49, 38, 112, 24, 101, 78], ⟨areaIndex (1, 4, 6), true, ((mkRat (229783) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 6 8), [24, 108, 97, 112, 26, 49, 78], ⟨areaIndex (1, 6, 8), true, ((mkRat (194719) 500000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 6 9), [24, 115, 43, 112, 27, 49, 78], ⟨areaIndex (1, 6, 9), true, ((mkRat (16841) 100000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 4 6), [38, 13, 107, 37, 95, 46, 63], ⟨areaIndex (3, 6, 7), true, ((mkRat (153689) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [22, 54, 37, 111, 25, 48, 76], ⟨areaIndex (2, 4, 9), true, ((mkRat (140831) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [23, 55, 42, 111, 103, 120, 74], ⟨areaIndex (4, 5, 9), true, ((mkRat (120321) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [35, 55, 42, 48, 99, 121, 86], ⟨areaIndex (2, 4, 9), true, ((mkRat (35717) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [90, 56, 38, 34, 24, 54, 91], ⟨areaIndex (2, 7, 9), true, ((mkRat (153837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [112, 59, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (41509) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [113, 106, 59], ⟨areaIndex (0, 1, 6), false, ((mkRat (581299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [33, 2, 109], ⟨areaIndex (0, 1, 6), true, ((mkRat (55693) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [35, 62, 124], ⟨areaIndex (0, 2, 5), false, ((mkRat (71571) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [43, 95, 110], ⟨areaIndex (0, 2, 9), true, ((mkRat (51767) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [48, 11, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (395909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [49, 106, 109], ⟨areaIndex (0, 3, 5), true, ((mkRat (132221) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [49, 124, 109], ⟨areaIndex (0, 3, 6), false, ((mkRat (779) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [119, 106, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (423029) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 24, 113], ⟨areaIndex (1, 2, 3), true, ((mkRat (31893) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 116], ⟨areaIndex (1, 2, 4), true, ((mkRat (415783) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [51, 114, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (75237) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 8)), [99, 78, 42], ⟨areaIndex (3, 5, 8), true, ((mkRat (15097) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [122, 123, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (77941) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [122, 45, 55], ⟨areaIndex (2, 4, 8), true, ((mkRat (82217) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 2, 8, true⟩, [58, 23, 8, 2, 64, 74], ⟨areaIndex (2, 5, 8), false, ((mkRat (765671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [59, 113, 106, 126, 11, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (199579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 113, 106, 126, 17, 32, 47], ⟨areaIndex (4, 6, 8), true, ((mkRat (22459) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [125, 33, 109, 2, 59, 131], ⟨areaIndex (0, 3, 5), false, ((mkRat (655463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 3, true⟩, [125, 33, 109, 2, 0, 113], ⟨areaIndex (1, 3, 5), true, ((mkRat (68603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [125, 33, 109, 2, 5, 118], ⟨areaIndex (1, 5, 9), true, ((mkRat (95123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [125, 33, 109, 2, 11, 28, 140], ⟨areaIndex (3, 4, 5), true, ((mkRat (366663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [125, 33, 109, 2, 17, 32, 141], ⟨areaIndex (4, 5, 8), true, ((mkRat (38839) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [61, 34, 20, 5, 6, 133, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (116593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 34, 20, 5, 17, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (2999) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 38, 107, 95, 129, 147, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (135939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [64, 45, 21, 128, 1, 134, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [64, 45, 21, 128, 132, 37, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (12853) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [142, 49, 109, 106, 0, 143], ⟨areaIndex (1, 3, 6), true, ((mkRat (139733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [142, 49, 109, 106, 5, 114, 144], ⟨areaIndex (1, 6, 9), true, ((mkRat (89867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [142, 49, 109, 106, 11, 145], ⟨areaIndex (3, 4, 6), true, ((mkRat (57183) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [72, 38, 116, 24, 58, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (5533) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [72, 38, 116, 24, 1, 63], ⟨areaIndex (0, 4, 6), false, ((mkRat (50183) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [72, 38, 116, 24, 73, 102], ⟨areaIndex (1, 6, 7), false, ((mkRat (260927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 8, false⟩, [72, 38, 116, 24, 74, 32], ⟨areaIndex (1, 6, 8), false, ((mkRat (540659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [72, 38, 116, 24, 133, 100], ⟨areaIndex (2, 3, 6), true, ((mkRat (49467) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [72, 38, 116, 24, 25, 137], ⟨areaIndex (2, 6, 7), true, ((mkRat (12219) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [72, 38, 116, 24, 26, 138], ⟨areaIndex (2, 6, 8), true, ((mkRat (11533) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 5, true⟩, [72, 38, 116, 24, 30, 80], ⟨areaIndex (4, 5, 6), false, ((mkRat (39179) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 5, 8, false⟩, [72, 38, 116, 24, 103, 139, 146], ⟨areaIndex (5, 6, 8), false, ((mkRat (869) 2000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 5, true⟩, [74, 161, 117, 24, 23, 42], ⟨areaIndex (2, 5, 6), true, ((mkRat (46843) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [157, 56, 34, 153, 1, 156, 68], ⟨areaIndex (0, 4, 9), false, ((mkRat (564357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 6, false⟩, [157, 56, 34, 153, 126, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (111431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [157, 56, 34, 153, 133, 159, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (1679) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [78, 49, 164, 159, 62, 127], ⟨areaIndex (0, 2, 6), false, ((mkRat (19139) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [78, 49, 164, 159, 6, 142], ⟨areaIndex (0, 3, 6), false, ((mkRat (6621) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 4, true⟩, [78, 49, 164, 159, 7, 11, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (189853) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [78, 49, 164, 159, 134, 28, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (245009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 7, true⟩, [78, 49, 164, 159, 25, 135, 94], ⟨areaIndex (1, 6, 7), true, ((mkRat (371909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 8, true⟩, [78, 49, 164, 159, 26, 29, 103], ⟨areaIndex (1, 6, 8), true, ((mkRat (200439) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [78, 49, 164, 159, 78], ⟨areaIndex (2, 3, 6), false, ((mkRat (148713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [78, 49, 164, 159, 138, 47, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (59501) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [85, 54, 151, 48, 152, 171, 172], ⟨areaIndex (1, 6, 9), true, ((mkRat (210783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [85, 54, 151, 48, 159, 38, 160], ⟨areaIndex (2, 6, 9), true, ((mkRat (567) 5000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [152, 106, 126], ⟨areaIndex (0, 1, 3), true, ((mkRat (761617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [155, 33, 2], ⟨areaIndex (0, 5, 6), false, ((mkRat (3673) 10000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [38, 95, 170], ⟨areaIndex (0, 2, 4), true, ((mkRat (347353) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [149, 106, 166], ⟨areaIndex (0, 3, 9), true, ((mkRat (42371) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [159, 24, 152], ⟨areaIndex (1, 2, 3), true, ((mkRat (331667) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [38, 24, 171], ⟨areaIndex (1, 2, 4), true, ((mkRat (431009) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [177, 24, 176], ⟨areaIndex (1, 2, 9), true, ((mkRat (417183) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [151, 114, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (82343) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [159, 164, 49], ⟨areaIndex (2, 3, 5), true, ((mkRat (14281) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [122, 45, 148], ⟨areaIndex (2, 4, 8), true, ((mkRat (88957) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [48, 151, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (31453) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 8⟩), [33, 4, 173, 2, 155], ⟨areaIndex (1, 5, 8), true, ((mkRat (39207) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [183, 105, 25, 32, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (139297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [187, 24, 38, 26, 72], ⟨areaIndex (2, 6, 8), true, ((mkRat (11837) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 5, 6, 8⟩), [42, 24, 191, 23, 74], ⟨areaIndex (2, 5, 6), true, ((mkRat (23551) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 5, 6, 8⟩), [187, 192, 38, 42, 80], ⟨areaIndex (2, 6, 8), true, ((mkRat (189821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [48, 130, 145, 181, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (106239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [48, 1, 150, 11, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (318717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [49, 2, 33, 130, 179], ⟨areaIndex (1, 3, 5), true, ((mkRat (7873) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [38, 126, 24, 170, 91], ⟨areaIndex (0, 2, 6), true, ((mkRat (116457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [49, 126, 33, 106, 179], ⟨areaIndex (1, 3, 6), true, ((mkRat (7873) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [176, 18, 126, 56, 157], ⟨areaIndex (0, 6, 9), true, ((mkRat (29241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [38, 198, 154, 24, 91], ⟨areaIndex (2, 3, 6), true, ((mkRat (108997) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [38, 178, 24, 11, 91, 62, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (183003) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 5 6), [49, 180, 192, 11, 174, 89, 78], ⟨areaIndex (0, 4, 6), true, ((mkRat (381317) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [130, 24, 49, 87, 201, 23, 71], ⟨areaIndex (0, 5, 6), true, ((mkRat (68607) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [14, 24, 9, 198, 62, 158, 155], ⟨areaIndex (2, 3, 8), true, ((mkRat (33683) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [178, 38, 11, 24, 60, 174, 168], ⟨areaIndex (1, 3, 4), true, ((mkRat (172017) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [11, 192, 130, 38, 89, 174, 168], ⟨areaIndex (3, 4, 5), true, ((mkRat (183643) 500000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [183, 49, 38, 196, 24, 206, 78], ⟨areaIndex (1, 4, 6), true, ((mkRat (265013) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 6 8), [24, 136, 193, 196, 26, 49, 78], ⟨areaIndex (1, 6, 8), true, ((mkRat (83101) 200000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 6 9), [24, 194, 177, 196, 184, 49, 78], ⟨areaIndex (1, 6, 9), true, ((mkRat (227831) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 4 6), [38, 185, 207, 37, 24, 188, 72], ⟨areaIndex (3, 6, 7), true, ((mkRat (89413) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [182, 148, 204, 150, 26, 48, 77], ⟨areaIndex (2, 4, 9), true, ((mkRat (30977) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 5 8), [23, 148, 42, 150, 189, 211, 74], ⟨areaIndex (4, 5, 9), true, ((mkRat (158241) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [186, 148, 42, 48, 204, 212, 86], ⟨areaIndex (2, 4, 9), true, ((mkRat (1017) 6250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [205, 203, 11, 33, 1, 49, 59], ⟨areaIndex (4, 5, 6), true, ((mkRat (46179) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [11, 192, 180, 49, 62, 162, 179], ⟨areaIndex (2, 3, 4), true, ((mkRat (251117) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 8), [14, 192, 9, 49, 62, 163, 179], ⟨areaIndex (2, 3, 8), true, ((mkRat (137683) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [183, 56, 38, 34, 24, 54, 91], ⟨areaIndex (2, 7, 9), true, ((mkRat (174141) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 4 6 8), [207, 57, 175, 34, 32, 56, 158], ⟨areaIndex (4, 7, 9), true, ((mkRat (51261) 500000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [215, 57, 188, 45, 37, 148, 81], ⟨areaIndex (3, 8, 9), true, ((mkRat (50713) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [182, 62, 59], ⟨areaIndex (0, 1, 2), false, ((mkRat (373163) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [196, 59, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (640109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [198, 201, 126], ⟨areaIndex (0, 1, 3), true, ((mkRat (786007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [198, 201, 59], ⟨areaIndex (0, 1, 6), false, ((mkRat (275053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [33, 2, 203], ⟨areaIndex (0, 1, 6), true, ((mkRat (115107) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 5)), [186, 62, 221], ⟨areaIndex (0, 2, 5), false, ((mkRat (541913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [177, 197, 199], ⟨areaIndex (0, 2, 9), true, ((mkRat (231639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [48, 11, 165], ⟨areaIndex (0, 3, 9), true, ((mkRat (445507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [210, 201, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (454829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [200, 24, 198], ⟨areaIndex (1, 2, 3), true, ((mkRat (359457) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [38, 24, 207], ⟨areaIndex (1, 2, 4), true, ((mkRat (451013) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [193, 24, 208], ⟨areaIndex (1, 2, 8), true, ((mkRat (349163) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [177, 24, 209], ⟨areaIndex (1, 2, 9), true, ((mkRat (434231) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [217, 232, 34], ⟨areaIndex (1, 2, 7), true, ((mkRat (175343) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 8)), [216, 78, 42], ⟨areaIndex (3, 5, 8), true, ((mkRat (124071) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [213, 217, 218], ⟨areaIndex (2, 4, 7), true, ((mkRat (439383) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [213, 45, 148], ⟨areaIndex (2, 4, 8), true, ((mkRat (1174) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [59, 198, 201, 224, 11, 205], ⟨areaIndex (3, 4, 6), true, ((mkRat (58201) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 198, 201, 224, 195, 150, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (36041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [223, 33, 203, 2, 59, 169], ⟨areaIndex (0, 3, 5), false, ((mkRat (634227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 3, true⟩, [223, 33, 203, 2, 222, 198], ⟨areaIndex (1, 3, 5), true, ((mkRat (319) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [223, 33, 203, 2, 11, 205, 237], ⟨areaIndex (3, 4, 5), true, ((mkRat (201969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [223, 33, 203, 2, 195, 150, 238], ⟨areaIndex (4, 5, 9), true, ((mkRat (87737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 38, 202, 197, 227, 167, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (149189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [64, 45, 21, 226, 228, 37, 50], ⟨areaIndex (3, 7, 9), true, ((mkRat (131953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [239, 49, 203, 201, 222, 240], ⟨areaIndex (1, 3, 6), true, ((mkRat (161279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [72, 38, 207, 24, 220, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (33663) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [72, 38, 207, 24, 222, 62, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (46851) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, false⟩, [72, 38, 207, 24, 71, 205], ⟨areaIndex (1, 3, 6), false, ((mkRat (20837) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [72, 38, 207, 24, 73, 190], ⟨areaIndex (1, 6, 7), false, ((mkRat (1624) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [72, 38, 207, 24, 229, 215], ⟨areaIndex (2, 3, 6), true, ((mkRat (110149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [72, 38, 207, 24, 233, 235], ⟨areaIndex (2, 6, 7), true, ((mkRat (51449) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [72, 38, 207, 24, 231, 236], ⟨areaIndex (2, 6, 8), true, ((mkRat (96877) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [73, 217, 34, 232, 32, 236, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (123843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 5, true⟩, [74, 252, 208, 24, 23, 42], ⟨areaIndex (2, 5, 6), true, ((mkRat (9467) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 6, false⟩, [249, 56, 34, 209, 224, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (3849) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [78, 49, 254, 250, 62, 225], ⟨areaIndex (0, 2, 6), false, ((mkRat (36449) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [78, 49, 254, 250, 78], ⟨areaIndex (2, 3, 6), false, ((mkRat (147729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 2, 8, false⟩, [80, 214, 254, 38, 236, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (9689) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [85, 218, 244, 48, 229, 230, 233], ⟨areaIndex (1, 2, 9), true, ((mkRat (448219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [85, 218, 244, 48, 250, 38, 251], ⟨areaIndex (2, 6, 9), true, ((mkRat (7361) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [245, 247, 224], ⟨areaIndex (0, 1, 3), true, ((mkRat (809111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [246, 33, 2], ⟨areaIndex (0, 5, 6), false, ((mkRat (11019) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [49, 247, 203], ⟨areaIndex (0, 3, 5), true, ((mkRat (34677) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [243, 247, 255], ⟨areaIndex (0, 3, 9), true, ((mkRat (459761) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [250, 24, 245], ⟨areaIndex (1, 2, 3), true, ((mkRat (91107) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [258, 24, 208], ⟨areaIndex (1, 2, 8), true, ((mkRat (140457) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [250, 254, 49], ⟨areaIndex (2, 3, 5), true, ((mkRat (297819) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [213, 45, 253], ⟨areaIndex (2, 4, 8), true, ((mkRat (379563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [268, 24, 38, 266, 72], ⟨areaIndex (2, 6, 8), true, ((mkRat (195169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [241, 247, 49, 11, 239], ⟨areaIndex (3, 4, 6), true, ((mkRat (253801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [48, 263, 241, 264, 65], ⟨areaIndex (3, 5, 9), true, ((mkRat (246519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [49, 2, 33, 263, 262], ⟨areaIndex (1, 3, 5), true, ((mkRat (34173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [49, 224, 33, 247, 262], ⟨areaIndex (1, 3, 6), true, ((mkRat (34173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [49, 224, 33, 247, 248], ⟨areaIndex (0, 5, 6), true, ((mkRat (289141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [38, 273, 270, 24, 91], ⟨areaIndex (2, 3, 6), true, ((mkRat (23971) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 5⟩), [275, 33, 49, 24, 248], ⟨areaIndex (2, 5, 6), true, ((mkRat (95001) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [38, 261, 24, 11, 91, 62, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (191571) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [14, 24, 9, 273, 62, 158, 246], ⟨areaIndex (2, 3, 8), true, ((mkRat (155679) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [261, 38, 11, 24, 60, 257, 256], ⟨areaIndex (1, 3, 4), true, ((mkRat (377597) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 5 6), [2, 270, 33, 11, 274, 279, 246], ⟨areaIndex (3, 4, 5), true, ((mkRat (404841) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 6), [230, 49, 38, 272, 24, 280, 78], ⟨areaIndex (1, 4, 6), true, ((mkRat (28469) 100000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 6 8), [24, 234, 269, 272, 266, 49, 78], ⟨areaIndex (1, 6, 8), true, ((mkRat (53971) 125000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 6 9), [24, 271, 260, 272, 259, 49, 78], ⟨areaIndex (1, 6, 9), true, ((mkRat (252637) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 5 8), [267, 253, 42, 48, 278, 242, 86], ⟨areaIndex (2, 4, 9), true, ((mkRat (174393) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [261, 253, 279, 21, 1, 219, 65], ⟨areaIndex (1, 8, 9), true, ((mkRat (169963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [265, 62, 59], ⟨areaIndex (0, 1, 2), false, ((mkRat (142713) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [272, 59, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (39169) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [273, 277, 224], ⟨areaIndex (0, 1, 3), true, ((mkRat (51429) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [273, 277, 59], ⟨areaIndex (0, 1, 6), false, ((mkRat (528133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [33, 2, 274], ⟨areaIndex (0, 1, 6), true, ((mkRat (475141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [49, 287, 274], ⟨areaIndex (0, 3, 6), false, ((mkRat (244563) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [260, 24, 283], ⟨areaIndex (1, 2, 9), true, ((mkRat (463413) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [45, 292, 285], ⟨areaIndex (1, 2, 8), true, ((mkRat (90797) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [78, 276, 49], ⟨areaIndex (2, 3, 6), false, ((mkRat (73699) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [284, 45, 253], ⟨areaIndex (2, 4, 8), true, ((mkRat (97809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 2, true⟩, [289, 33, 274, 2, 286, 256], ⟨areaIndex (0, 2, 5), false, ((mkRat (256803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [289, 33, 274, 2, 59, 291], ⟨areaIndex (0, 3, 5), false, ((mkRat (619991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 3, true⟩, [289, 33, 274, 2, 288, 273], ⟨areaIndex (1, 3, 5), true, ((mkRat (174987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 2, 3, true⟩, [289, 33, 274, 2, 62, 71, 294], ⟨areaIndex (2, 3, 5), false, ((mkRat (333043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [297, 49, 274, 277, 288, 298], ⟨areaIndex (1, 3, 6), true, ((mkRat (71) 400))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [72, 38, 281, 24, 286, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (129417) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [72, 38, 281, 24, 288, 62, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (194053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, false⟩, [72, 38, 281, 24, 71, 279], ⟨areaIndex (1, 3, 6), false, ((mkRat (40463) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [72, 38, 281, 24, 293, 295], ⟨areaIndex (2, 6, 8), true, ((mkRat (201621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 5, true⟩, [74, 304, 282, 24, 23, 42], ⟨areaIndex (2, 5, 6), true, ((mkRat (95509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 2, true⟩, [299, 49, 305, 275, 62, 296], ⟨areaIndex (0, 2, 6), false, ((mkRat (69161) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 2, 3, true⟩, [299, 49, 305, 275, 299], ⟨areaIndex (2, 3, 6), false, ((mkRat (72267) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [300, 302, 290], ⟨areaIndex (0, 1, 3), true, ((mkRat (423347) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [301, 33, 2], ⟨areaIndex (0, 5, 6), false, ((mkRat (82917) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [49, 302, 274], ⟨areaIndex (0, 3, 5), true, ((mkRat (288097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [49, 2, 33, 310, 309], ⟨areaIndex (1, 3, 5), true, ((mkRat (93821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [49, 290, 33, 302, 309], ⟨areaIndex (1, 3, 6), true, ((mkRat (93821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [49, 290, 33, 302, 303], ⟨areaIndex (0, 5, 6), true, ((mkRat (153807) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [38, 308, 24, 11, 91, 62, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (198351) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [308, 38, 11, 24, 60, 307, 306], ⟨areaIndex (1, 3, 4), true, ((mkRat (16583) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [315, 65, 60], ⟨areaIndex (0, 1, 3), false, ((mkRat (55583) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [312, 314, 316], ⟨areaIndex (0, 1, 6), false, ((mkRat (100667) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [49, 314, 313], ⟨areaIndex (0, 3, 5), true, ((mkRat (119793) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 6, false⟩, [316, 311, 318, 2, 317, 312], ⟨areaIndex (1, 5, 6), false, ((mkRat (1151) 12500))⟩⟩]⟩, .interval 33 319⟩

def bittt_node_rmpppppppmmppStage0Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (103131) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (66001) 200000), (mkRat (714773) 1000000)), ((mkRat (2747) 15625), (mkRat (17513) 31250)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (425861) 500000)), ((mkRat (105291) 250000), (mkRat (798871) 1000000))]

def bittt_node_rmpppppppmmppStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppppppmmppStage0SignData1 : List SignStep := (bittt_node_rmpppppppmmppStage0.signs.drop 0).take 8
def bittt_node_rmpppppppmmppStage0Facts1 : List SFact := bittt_node_rmpppppppmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppStage0Facts0
theorem bittt_node_rmpppppppmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts0 bittt_node_rmpppppppmmppStage0SignData1 = some bittt_node_rmpppppppmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0SignData2 : List SignStep := (bittt_node_rmpppppppmmppStage0.signs.drop 8).take 8
def bittt_node_rmpppppppmmppStage0Facts2 : List SFact := bittt_node_rmpppppppmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppStage0Facts1
theorem bittt_node_rmpppppppmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts1 bittt_node_rmpppppppmmppStage0SignData2 = some bittt_node_rmpppppppmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0SignData3 : List SignStep := (bittt_node_rmpppppppmmppStage0.signs.drop 16).take 8
def bittt_node_rmpppppppmmppStage0Facts3 : List SFact := bittt_node_rmpppppppmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppStage0Facts2
theorem bittt_node_rmpppppppmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts2 bittt_node_rmpppppppmmppStage0SignData3 = some bittt_node_rmpppppppmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0SignData4 : List SignStep := (bittt_node_rmpppppppmmppStage0.signs.drop 24).take 8
def bittt_node_rmpppppppmmppStage0Facts4 : List SFact := bittt_node_rmpppppppmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppStage0Facts3
theorem bittt_node_rmpppppppmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts3 bittt_node_rmpppppppmmppStage0SignData4 = some bittt_node_rmpppppppmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0SignData5 : List SignStep := (bittt_node_rmpppppppmmppStage0.signs.drop 32).take 8
def bittt_node_rmpppppppmmppStage0Facts5 : List SFact := bittt_node_rmpppppppmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppStage0Facts4
theorem bittt_node_rmpppppppmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts4 bittt_node_rmpppppppmmppStage0SignData5 = some bittt_node_rmpppppppmmppStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0SignData6 : List SignStep := (bittt_node_rmpppppppmmppStage0.signs.drop 40).take 4
def bittt_node_rmpppppppmmppStage0Facts6 : List SFact := bittt_node_rmpppppppmmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppStage0Facts5
theorem bittt_node_rmpppppppmmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts5 bittt_node_rmpppppppmmppStage0SignData6 = some bittt_node_rmpppppppmmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts0 bittt_node_rmpppppppmmppStage0.signs = some bittt_node_rmpppppppmmppStage0Facts6 := by
  let chunks := bittt_node_rmpppppppmmppStage0SignData1 ++ (bittt_node_rmpppppppmmppStage0SignData2 ++ (bittt_node_rmpppppppmmppStage0SignData3 ++ (bittt_node_rmpppppppmmppStage0SignData4 ++ (bittt_node_rmpppppppmmppStage0SignData5 ++ (bittt_node_rmpppppppmmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts0 steps = some bittt_node_rmpppppppmmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmppStage0Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmppStage0Signs5_checked (bittt_node_rmpppppppmmppStage0Signs6_checked))))))

theorem bittt_node_rmpppppppmmppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds6_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds7_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds8_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds9_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds10_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.area.seeds (80,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Seeds_checked : bittt_node_rmpppppppmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmppStage0Seeds0_checked, bittt_node_rmpppppppmmppStage0Seeds1_checked, bittt_node_rmpppppppmmppStage0Seeds2_checked, bittt_node_rmpppppppmmppStage0Seeds3_checked, bittt_node_rmpppppppmmppStage0Seeds4_checked, bittt_node_rmpppppppmmppStage0Seeds5_checked, bittt_node_rmpppppppmmppStage0Seeds6_checked, bittt_node_rmpppppppmmppStage0Seeds7_checked, bittt_node_rmpppppppmmppStage0Seeds8_checked, bittt_node_rmpppppppmmppStage0Seeds9_checked, bittt_node_rmpppppppmmppStage0Seeds10_checked]

def bittt_node_rmpppppppmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (384456093933) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (103131) 200000))⟩,
    ⟨25, true, ((mkRat (48537470709) 200000000000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (3832623) 31250000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨258, true, ((mkRat (347) 500))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨23, false, ((mkRat (222386493797) 1000000000000))⟩,
    ⟨24, false, ((mkRat (895777) 1000000))⟩,
    ⟨27, false, ((mkRat (755844987499) 1000000000000))⟩,
    ⟨28, false, ((mkRat (895777) 1000000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨38, false, ((mkRat (23390390293) 25000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (82841233) 125000000))⟩,
    ⟨123, false, ((mkRat (122472405191) 200000000000))⟩,
    ⟨124, false, ((mkRat (54239510337) 100000000000))⟩,
    ⟨127, false, ((mkRat (183889597097) 200000000000))⟩,
    ⟨128, false, ((mkRat (440314265889) 500000000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨235, false, ((mkRat (4752981719) 10000000000))⟩,
    ⟨247, false, ((mkRat (136806282497) 200000000000))⟩,
    ⟨248, false, ((mkRat (595319) 1000000))⟩,
    ⟨257, false, ((mkRat (378535072181) 500000000000))⟩,
    ⟨345, false, ((mkRat (590985696533) 1000000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨348, false, ((mkRat (26675649071) 50000000000))⟩,
    ⟨358, false, ((mkRat (766733081261) 1000000000000))⟩,
    ⟨12, true, ((mkRat (428687) 1000000))⟩,
    ⟨29, false, ((mkRat (709777) 1000000))⟩,
    ⟨124, true, ((mkRat (308643) 1000000))⟩,
    ⟨146, false, ((mkRat (89099) 250000))⟩,
    ⟨158, true, ((mkRat (6747) 50000))⟩,
    ⟨147, true, ((mkRat (21177) 200000))⟩,
    ⟨26, true, ((mkRat (80959) 500000))⟩,
    ⟨267, true, ((mkRat (10427) 62500))⟩,
    ⟨238, true, ((mkRat (4781) 40000))⟩,
    ⟨234, true, ((mkRat (79599) 500000))⟩,
    ⟨134, true, ((mkRat (48803) 200000))⟩,
    ⟨278, true, ((mkRat (837) 8000))⟩,
    ⟨178, true, ((mkRat (3119) 25000))⟩,
    ⟨36, true, ((mkRat (64779) 500000))⟩,
    ⟨146, true, ((mkRat (36201) 200000))⟩,
    ⟨169, true, ((mkRat (131161) 1000000))⟩,
    ⟨56, true, ((mkRat (148369) 1000000))⟩,
    ⟨135, true, ((mkRat (119817) 1000000))⟩,
    ⟨136, true, ((mkRat (3077) 25000))⟩,
    ⟨139, true, ((mkRat (171159) 1000000))⟩,
    ⟨249, true, ((mkRat (16747) 125000))⟩,
    ⟨459, true, ((mkRat (103641) 1000000))⟩,
    ⟨249, true, ((mkRat (5367) 40000))⟩,
    ⟨279, true, ((mkRat (64537) 500000))⟩,
    ⟨189, true, ((mkRat (117703) 1000000))⟩,
    ⟨16, true, ((mkRat (334369) 1000000))⟩,
    ⟨29, true, ((mkRat (173959) 500000))⟩,
    ⟨123, true, ((mkRat (7727) 25000))⟩,
    ⟨124, true, ((mkRat (73401) 200000))⟩,
    ⟨129, true, ((mkRat (317161) 1000000))⟩,
    ⟨137, true, ((mkRat (357159) 1000000))⟩,
    ⟨167, true, ((mkRat (317161) 1000000))⟩,
    ⟨247, true, ((mkRat (356249) 1000000))⟩,
    ⟨578, true, ((mkRat (144243) 1000000))⟩,
    ⟨39, false, ((mkRat (731689) 1000000))⟩,
    ⟨149, true, ((mkRat (140757) 1000000))⟩,
    ⟨146, true, ((mkRat (37703) 200000))⟩,
    ⟨169, true, ((mkRat (72129) 500000))⟩,
    ⟨678, true, ((mkRat (124703) 1000000))⟩,
    ⟨16, false, ((mkRat (656357) 1000000))⟩,
    ⟨46, false, ((mkRat (540757) 1000000))⟩,
    ⟨167, false, ((mkRat (585993) 1000000))⟩,
    ⟨168, false, ((mkRat (112539) 200000))⟩,
    ⟨267, true, ((mkRat (180077) 1000000))⟩,
    ⟨367, true, ((mkRat (34037) 200000))⟩,
    ⟨379, true, ((mkRat (1889) 15625))⟩,
    ⟨489, true, ((mkRat (14547) 125000))⟩,
    ⟨49, false, ((mkRat (630667) 1000000))⟩,
    ⟨239, true, ((mkRat (31823) 250000))⟩,
    ⟨279, true, ((mkRat (867) 6250))⟩,
    ⟨379, true, ((mkRat (15257) 125000))⟩,
    ⟨129, true, ((mkRat (389429) 1000000))⟩,
    ⟨169, true, ((mkRat (171881) 1000000))⟩,
    ⟨269, true, ((mkRat (54089) 500000))⟩,
    ⟨46, true, ((mkRat (23197) 100000))⟩,
    ⟨47, true, ((mkRat (240733) 500000))⟩,
    ⟨234, true, ((mkRat (179173) 1000000))⟩,
    ⟨29, true, ((mkRat (45387) 125000))⟩,
    ⟨37, true, ((mkRat (392743) 1000000))⟩,
    ⟨124, true, ((mkRat (74903) 200000))⟩,
    ⟨167, true, ((mkRat (357881) 1000000))⟩,
    ⟨247, true, ((mkRat (73179) 200000))⟩,
    ⟨248, true, ((mkRat (343551) 1000000))⟩,
    ⟨347, true, ((mkRat (38507) 125000))⟩,
    ⟨348, true, ((mkRat (37797) 125000))⟩,
    ⟨147, true, ((mkRat (31587) 250000))⟩,
    ⟨267, true, ((mkRat (181731) 1000000))⟩,
    ⟨268, true, ((mkRat (1779) 10000))⟩,
    ⟨238, true, ((mkRat (123809) 1000000))⟩,
    ⟨134, true, ((mkRat (7933) 31250))⟩,
    ⟨48, true, ((mkRat (316231) 1000000))⟩,
    ⟨49, true, ((mkRat (71847) 250000))⟩,
    ⟨278, true, ((mkRat (105903) 1000000))⟩,
    ⟨178, true, ((mkRat (124959) 1000000))⟩,
    ⟨278, true, ((mkRat (107469) 1000000))⟩,
    ⟨58, true, ((mkRat (219511) 1000000))⟩,
    ⟨146, true, ((mkRat (190711) 1000000))⟩,
    ⟨135, true, ((mkRat (121891) 1000000))⟩,
    ⟨158, true, ((mkRat (2811) 20000))⟩,
    ⟨136, true, ((mkRat (25187) 200000))⟩,
    ⟨139, true, ((mkRat (186807) 1000000))⟩,
    ⟨249, true, ((mkRat (71879) 500000))⟩,
    ⟨459, true, ((mkRat (1827) 12500))⟩,
    ⟨249, true, ((mkRat (75063) 500000))⟩,
    ⟨456, true, ((mkRat (73743) 500000))⟩,
    ⟨279, true, ((mkRat (79737) 500000))⟩,
    ⟨39, true, ((mkRat (182109) 500000))⟩,
    ⟨123, true, ((mkRat (62387) 200000))⟩,
    ⟨124, true, ((mkRat (376711) 1000000))⟩,
    ⟨137, true, ((mkRat (401863) 1000000))⟩,
    ⟨247, true, ((mkRat (2013) 5000))⟩,
    ⟨248, true, ((mkRat (179751) 500000))⟩,
    ⟨459, true, ((mkRat (19619) 125000))⟩,
    ⟨357, true, ((mkRat (350059) 1000000))⟩,
    ⟨578, true, ((mkRat (146623) 1000000))⟩,
    ⟨369, true, ((mkRat (65019) 500000))⟩,
    ⟨146, true, ((mkRat (38771) 200000))⟩,
    ⟨568, true, ((mkRat (231497) 1000000))⟩,
    ⟨149, true, ((mkRat (28353) 200000))⟩,
    ⟨469, true, ((mkRat (127917) 1000000))⟩,
    ⟨678, true, ((mkRat (15757) 125000))⟩,
    ⟨167, false, ((mkRat (145621) 250000))⟩,
    ⟨267, true, ((mkRat (23503) 125000))⟩,
    ⟨367, true, ((mkRat (11427) 62500))⟩,
    ⟨489, true, ((mkRat (29989) 250000))⟩,
    ⟨239, true, ((mkRat (25591) 200000))⟩,
    ⟨379, true, ((mkRat (25319) 200000))⟩,
    ⟨129, true, ((mkRat (78781) 200000))⟩,
    ⟨169, true, ((mkRat (182483) 1000000))⟩,
    ⟨269, true, ((mkRat (27391) 250000))⟩,
    ⟨29, true, ((mkRat (182241) 500000))⟩,
    ⟨37, true, ((mkRat (40539) 100000))⟩,
    ⟨124, true, ((mkRat (75971) 200000))⟩,
    ⟨167, true, ((mkRat (368483) 1000000))⟩,
    ⟨248, true, ((mkRat (181541) 500000))⟩,
    ⟨467, true, ((mkRat (313917) 1000000))⟩,
    ⟨147, true, ((mkRat (127191) 1000000))⟩,
    ⟨245, true, ((mkRat (337697) 1000000))⟩,
    ⟨268, true, ((mkRat (181249) 1000000))⟩,
    ⟨234, true, ((mkRat (189851) 1000000))⟩,
    ⟨238, true, ((mkRat (124857) 1000000))⟩,
    ⟨49, true, ((mkRat (289097) 1000000))⟩,
    ⟨178, true, ((mkRat (31301) 250000))⟩,
    ⟨278, true, ((mkRat (54027) 500000))⟩,
    ⟨58, true, ((mkRat (11143) 50000))⟩,
    ⟨46, true, ((mkRat (116741) 500000))⟩,
    ⟨135, true, ((mkRat (122999) 1000000))⟩,
    ⟨136, true, ((mkRat (15903) 125000))⟩,
    ⟨139, true, ((mkRat (5889) 31250))⟩,
    ⟨346, true, ((mkRat (35361) 200000))⟩,
    ⟨249, true, ((mkRat (76693) 500000))⟩,
    ⟨456, true, ((mkRat (7401) 50000))⟩,
    ⟨479, true, ((mkRat (953) 10000))⟩,
    ⟨279, true, ((mkRat (40007) 250000))⟩,
    ⟨123, true, ((mkRat (39153) 125000))⟩,
    ⟨137, true, ((mkRat (408043) 1000000))⟩,
    ⟨247, true, ((mkRat (204357) 500000))⟩,
    ⟨248, true, ((mkRat (183171) 500000))⟩,
    ⟨347, true, ((mkRat (62979) 200000))⟩,
    ⟨459, true, ((mkRat (158267) 1000000))⟩,
    ⟨357, true, ((mkRat (358109) 1000000))⟩,
    ⟨578, true, ((mkRat (36779) 250000))⟩,
    ⟨146, true, ((mkRat (196043) 1000000))⟩,
    ⟨568, true, ((mkRat (233247) 1000000))⟩,
    ⟨149, true, ((mkRat (35523) 250000))⟩,
    ⟨678, true, ((mkRat (63433) 500000))⟩,
    ⟨469, true, ((mkRat (128353) 1000000))⟩,
    ⟨167, false, ((mkRat (29117) 50000))⟩,
    ⟨267, true, ((mkRat (189073) 1000000))⟩,
    ⟨367, true, ((mkRat (23133) 125000))⟩,
    ⟨489, true, ((mkRat (120647) 1000000))⟩,
    ⟨239, true, ((mkRat (128169) 1000000))⟩,
    ⟨379, true, ((mkRat (7979) 62500))⟩,
    ⟨129, true, ((mkRat (395543) 1000000))⟩,
    ⟨169, true, ((mkRat (92873) 500000))⟩,
    ⟨269, true, ((mkRat (54873) 500000))⟩,
    ⟨29, true, ((mkRat (45583) 125000))⟩,
    ⟨37, true, ((mkRat (203811) 500000))⟩,
    ⟨124, true, ((mkRat (382043) 1000000))⟩,
    ⟨167, true, ((mkRat (185873) 500000))⟩,
    ⟨248, true, ((mkRat (367033) 1000000))⟩,
    ⟨467, true, ((mkRat (316653) 1000000))⟩,
    ⟨147, true, ((mkRat (15951) 125000))⟩,
    ⟨245, true, ((mkRat (169919) 500000))⟩,
    ⟨268, true, ((mkRat (90963) 500000))⟩,
    ⟨234, true, ((mkRat (12023) 62500))⟩,
    ⟨238, true, ((mkRat (125073) 1000000))⟩,
    ⟨49, true, ((mkRat (289651) 1000000))⟩,
    ⟨178, true, ((mkRat (25059) 200000))⟩,
    ⟨278, true, ((mkRat (6761) 62500))⟩,
    ⟨46, true, ((mkRat (234979) 1000000))⟩,
    ⟨135, true, ((mkRat (123261) 1000000))⟩,
    ⟨136, true, ((mkRat (6373) 50000))⟩,
    ⟨139, true, ((mkRat (2962) 15625))⟩,
    ⟨346, true, ((mkRat (44717) 250000))⟩,
    ⟨249, true, ((mkRat (19237) 125000))⟩,
    ⟨456, true, ((mkRat (149771) 1000000))⟩,
    ⟨479, true, ((mkRat (96007) 1000000))⟩,
    ⟨279, true, ((mkRat (8007) 50000))⟩,
    ⟨123, true, ((mkRat (15673) 50000))⟩,
    ⟨137, true, ((mkRat (51279) 125000))⟩,
    ⟨247, true, ((mkRat (410043) 1000000))⟩,
    ⟨248, true, ((mkRat (367543) 1000000))⟩,
    ⟨347, true, ((mkRat (316671) 1000000))⟩,
    ⟨459, true, ((mkRat (158637) 1000000))⟩,
    ⟨357, true, ((mkRat (36009) 100000))⟩,
    ⟨578, true, ((mkRat (4603) 31250))⟩,
    ⟨146, true, ((mkRat (12299) 62500))⟩,
    ⟨149, true, ((mkRat (142319) 1000000))⟩,
    ⟨678, true, ((mkRat (127261) 1000000))⟩,
    ⟨469, true, ((mkRat (25697) 200000))⟩,
    ⟨167, false, ((mkRat (145567) 250000))⟩,
    ⟨267, true, ((mkRat (189301) 1000000))⟩,
    ⟨489, true, ((mkRat (120769) 1000000))⟩,
    ⟨239, true, ((mkRat (128211) 1000000))⟩,
    ⟨379, true, ((mkRat (127941) 1000000))⟩,
    ⟨129, true, ((mkRat (4953) 12500))⟩,
    ⟨169, true, ((mkRat (186667) 1000000))⟩,
    ⟨269, true, ((mkRat (54893) 500000))⟩,
    ⟨29, true, ((mkRat (11397) 31250))⟩,
    ⟨124, true, ((mkRat (5981) 15625))⟩,
    ⟨248, true, ((mkRat (73533) 200000))⟩,
    ⟨348, true, ((mkRat (306769) 1000000))⟩,
    ⟨467, true, ((mkRat (79373) 250000))⟩,
    ⟨147, true, ((mkRat (15969) 125000))⟩,
    ⟨245, true, ((mkRat (340489) 1000000))⟩,
    ⟨268, true, ((mkRat (91017) 500000))⟩,
    ⟨234, true, ((mkRat (192937) 1000000))⟩,
    ⟨238, true, ((mkRat (62559) 500000))⟩,
    ⟨48, true, ((mkRat (159267) 500000))⟩,
    ⟨49, true, ((mkRat (72509) 250000))⟩,
    ⟨178, true, ((mkRat (62657) 500000))⟩,
    ⟨278, true, ((mkRat (54107) 500000))⟩,
    ⟨58, true, ((mkRat (111823) 500000))⟩,
    ⟨46, true, ((mkRat (47089) 200000))⟩,
    ⟨135, true, ((mkRat (3083) 25000))⟩,
    ⟨158, true, ((mkRat (35823) 250000))⟩,
    ⟨136, true, ((mkRat (15939) 125000))⟩,
    ⟨139, true, ((mkRat (23737) 125000))⟩,
    ⟨346, true, ((mkRat (44909) 250000))⟩,
    ⟨249, true, ((mkRat (15401) 100000))⟩,
    ⟨479, true, ((mkRat (24041) 250000))⟩,
    ⟨279, true, ((mkRat (80079) 500000))⟩,
    ⟨189, true, ((mkRat (7047) 50000))⟩,
    ⟨123, true, ((mkRat (39189) 125000))⟩,
    ⟨137, true, ((mkRat (410837) 1000000))⟩,
    ⟨138, true, ((mkRat (105959) 250000))⟩,
    ⟨247, true, ((mkRat (102583) 250000))⟩,
    ⟨248, true, ((mkRat (367779) 1000000))⟩,
    ⟨347, true, ((mkRat (63421) 200000))⟩,
    ⟨459, true, ((mkRat (39717) 250000))⟩,
    ⟨578, true, ((mkRat (29473) 200000))⟩,
    ⟨146, true, ((mkRat (197011) 1000000))⟩,
    ⟨568, true, ((mkRat (3652) 15625))⟩,
    ⟨149, true, ((mkRat (35599) 250000))⟩,
    ⟨678, true, ((mkRat (7963) 62500))⟩,
    ⟨167, false, ((mkRat (145561) 250000))⟩,
    ⟨267, true, ((mkRat (3787) 20000))⟩,
    ⟨367, true, ((mkRat (92961) 500000))⟩,
    ⟨489, true, ((mkRat (120793) 1000000))⟩,
    ⟨239, true, ((mkRat (128221) 1000000))⟩,
    ⟨168, true, ((mkRat (15297) 50000))⟩,
    ⟨379, true, ((mkRat (128009) 1000000))⟩,
    ⟨129, true, ((mkRat (396457) 1000000))⟩,
    ⟨269, true, ((mkRat (21959) 200000))⟩,
    ⟨29, true, ((mkRat (364713) 1000000))⟩,
    ⟨37, true, ((mkRat (2553) 6250))⟩,
    ⟨124, true, ((mkRat (383011) 1000000))⟩,
    ⟨248, true, ((mkRat (367803) 1000000))⟩,
    ⟨348, true, ((mkRat (306793) 1000000))⟩,
    ⟨147, true, ((mkRat (127793) 1000000))⟩,
    ⟨245, true, ((mkRat (340683) 1000000))⟩,
    ⟨268, true, ((mkRat (91029) 500000))⟩,
    ⟨234, true, ((mkRat (48267) 250000))⟩,
    ⟨238, true, ((mkRat (31283) 250000))⟩,
    ⟨48, true, ((mkRat (318547) 1000000))⟩,
    ⟨49, true, ((mkRat (145083) 500000))⟩,
    ⟨178, true, ((mkRat (3133) 25000))⟩,
    ⟨278, true, ((mkRat (27057) 250000))⟩,
    ⟨135, true, ((mkRat (123333) 1000000))⟩,
    ⟨158, true, ((mkRat (35827) 250000))⟩,
    ⟨136, true, ((mkRat (127523) 1000000))⟩,
    ⟨139, true, ((mkRat (94993) 500000))⟩,
    ⟨249, true, ((mkRat (154059) 1000000))⟩,
    ⟨456, true, ((mkRat (75159) 500000))⟩,
    ⟨479, true, ((mkRat (24051) 250000))⟩,
    ⟨279, true, ((mkRat (80081) 500000))⟩,
    ⟨189, true, ((mkRat (35241) 250000))⟩,
    ⟨123, true, ((mkRat (313523) 1000000))⟩,
    ⟨137, true, ((mkRat (82199) 200000))⟩,
    ⟨138, true, ((mkRat (8479) 20000))⟩,
    ⟨247, true, ((mkRat (16417) 40000))⟩,
    ⟨248, true, ((mkRat (91963) 250000))⟩,
    ⟨347, true, ((mkRat (317213) 1000000))⟩,
    ⟨459, true, ((mkRat (39737) 250000))⟩,
    ⟨357, true, ((mkRat (180379) 500000))⟩,
    ⟨578, true, ((mkRat (14739) 100000))⟩,
    ⟨146, true, ((mkRat (98537) 500000))⟩,
    ⟨149, true, ((mkRat (142419) 1000000))⟩,
    ⟨469, true, ((mkRat (64301) 500000))⟩,
    ⟨267, true, ((mkRat (94683) 500000))⟩,
    ⟨268, true, ((mkRat (91033) 500000))⟩,
    ⟨489, true, ((mkRat (151) 1250))⟩,
    ⟨26, true, ((mkRat (161919) 1000000))⟩,
    ⟨168, true, ((mkRat (76493) 250000))⟩,
    ⟨379, true, ((mkRat (64013) 500000))⟩,
    ⟨129, true, ((mkRat (9913) 25000))⟩,
    ⟨269, true, ((mkRat (54899) 500000))⟩,
    ⟨29, true, ((mkRat (364717) 1000000))⟩,
    ⟨124, true, ((mkRat (191537) 500000))⟩,
    ⟨248, true, ((mkRat (367859) 1000000))⟩,
    ⟨467, true, ((mkRat (158903) 500000))⟩,
    ⟨147, true, ((mkRat (25561) 200000))⟩,
    ⟨268, true, ((mkRat (45517) 250000))⟩,
    ⟨238, true, ((mkRat (125137) 1000000))⟩,
    ⟨49, true, ((mkRat (58041) 200000))⟩,
    ⟨178, true, ((mkRat (125323) 1000000))⟩,
    ⟨278, true, ((mkRat (108233) 1000000))⟩,
    ⟨46, true, ((mkRat (235621) 1000000))⟩,
    ⟨346, true, ((mkRat (179901) 1000000))⟩,
    ⟨249, true, ((mkRat (38519) 250000))⟩,
    ⟨479, true, ((mkRat (96217) 1000000))⟩,
    ⟨279, true, ((mkRat (160163) 1000000))⟩,
    ⟨247, true, ((mkRat (51307) 125000))⟩,
    ⟨248, true, ((mkRat (91969) 250000))⟩,
    ⟨347, true, ((mkRat (317243) 1000000))⟩,
    ⟨459, true, ((mkRat (39743) 250000))⟩,
    ⟨146, true, ((mkRat (197093) 1000000))⟩,
    ⟨149, true, ((mkRat (71213) 500000))⟩,
    ⟨678, true, ((mkRat (127459) 1000000))⟩,
    ⟨267, true, ((mkRat (189371) 1000000))⟩,
    ⟨268, true, ((mkRat (182071) 1000000))⟩,
    ⟨489, true, ((mkRat (120803) 1000000))⟩,
    ⟨26, true, ((mkRat (80961) 500000))⟩,
    ⟨379, true, ((mkRat (12803) 100000))⟩,
    ⟨29, true, ((mkRat (4559) 12500))⟩,
    ⟨124, true, ((mkRat (383093) 1000000))⟩,
    ⟨248, true, ((mkRat (367879) 1000000))⟩,
    ⟨147, true, ((mkRat (127809) 1000000))⟩,
    ⟨245, true, ((mkRat (68151) 200000))⟩,
    ⟨234, true, ((mkRat (96561) 500000))⟩,
    ⟨238, true, ((mkRat (125139) 1000000))⟩,
    ⟨49, true, ((mkRat (290217) 1000000))⟩,
    ⟨135, true, ((mkRat (123339) 1000000))⟩,
    ⟨136, true, ((mkRat (15941) 125000))⟩,
    ⟨249, true, ((mkRat (154081) 1000000))⟩,
    ⟨479, true, ((mkRat (96221) 1000000))⟩,
    ⟨279, true, ((mkRat (40041) 250000))⟩,
    ⟨123, true, ((mkRat (39191) 125000))⟩,
    ⟨247, true, ((mkRat (205233) 500000))⟩,
    ⟨248, true, ((mkRat (91971) 250000))⟩,
    ⟨347, true, ((mkRat (317251) 1000000))⟩,
    ⟨459, true, ((mkRat (158979) 1000000))⟩,
    ⟨578, true, ((mkRat (737) 5000))⟩,
    ⟨146, true, ((mkRat (197099) 1000000))⟩,
    ⟨149, true, ((mkRat (35607) 250000))⟩,
    ⟨267, true, ((mkRat (189373) 1000000))⟩,
    ⟨268, true, ((mkRat (22759) 125000))⟩,
    ⟨379, true, ((mkRat (4001) 31250))⟩,
    ⟨27, true, ((mkRat (88859) 200000))⟩,
    ⟨124, true, ((mkRat (383099) 1000000))⟩,
    ⟨245, true, ((mkRat (340761) 1000000))⟩,
    ⟨49, true, ((mkRat (290221) 1000000))⟩,
    ⟨278, true, ((mkRat (21647) 200000))⟩,
    ⟨249, true, ((mkRat (77041) 500000))⟩,
    ⟨479, true, ((mkRat (48111) 500000))⟩,
    ⟨248, true, ((mkRat (73577) 200000))⟩,
    ⟨459, true, ((mkRat (158981) 1000000))⟩,
    ⟨146, true, ((mkRat (1971) 10000))⟩,
    ⟨469, true, ((mkRat (64307) 500000))⟩,
    ⟨129, true, ((mkRat (79309) 200000))⟩,
    ⟨259, true, ((mkRat (362107) 1000000))⟩,
    ⟨124, true, ((mkRat (3831) 10000))⟩,
    ⟨249, true, ((mkRat (154083) 1000000))⟩,
    ⟨479, true, ((mkRat (96223) 1000000))⟩,
    ⟨248, true, ((mkRat (183943) 500000))⟩,
    ⟨467, true, ((mkRat (317837) 1000000))⟩,
    ⟨489, true, ((mkRat (30201) 250000))⟩]
theorem bittt_node_rmpppppppmmppStage0Records_eq : bittt_node_rmpppppppmmppStage0Records = bittt_node_rmpppppppmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmppStage0Area0_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area1_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area2_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area3_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area4_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area5_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area6_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area7_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area8_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area9_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area10_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area11_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area12_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area13_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area14_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area15_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area16_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area17_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area18_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area19_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area20_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area21_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area22_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area23_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area24_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area25_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area26_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area27_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area28_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area29_checked :
    bittt_node_rmpppppppmmppStage0.area.checkSlice .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records (348,10) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Area_checked :
    bittt_node_rmpppppppmmppStage0.area.check .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 10)] bittt_node_rmpppppppmmppStage0Records_eq (by decide +kernel) bittt_node_rmpppppppmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmppStage0Area0_checked, bittt_node_rmpppppppmmppStage0Area1_checked, bittt_node_rmpppppppmmppStage0Area2_checked, bittt_node_rmpppppppmmppStage0Area3_checked, bittt_node_rmpppppppmmppStage0Area4_checked, bittt_node_rmpppppppmmppStage0Area5_checked, bittt_node_rmpppppppmmppStage0Area6_checked, bittt_node_rmpppppppmmppStage0Area7_checked, bittt_node_rmpppppppmmppStage0Area8_checked, bittt_node_rmpppppppmmppStage0Area9_checked, bittt_node_rmpppppppmmppStage0Area10_checked, bittt_node_rmpppppppmmppStage0Area11_checked, bittt_node_rmpppppppmmppStage0Area12_checked, bittt_node_rmpppppppmmppStage0Area13_checked, bittt_node_rmpppppppmmppStage0Area14_checked, bittt_node_rmpppppppmmppStage0Area15_checked, bittt_node_rmpppppppmmppStage0Area16_checked, bittt_node_rmpppppppmmppStage0Area17_checked, bittt_node_rmpppppppmmppStage0Area18_checked, bittt_node_rmpppppppmmppStage0Area19_checked, bittt_node_rmpppppppmmppStage0Area20_checked, bittt_node_rmpppppppmmppStage0Area21_checked, bittt_node_rmpppppppmmppStage0Area22_checked, bittt_node_rmpppppppmmppStage0Area23_checked, bittt_node_rmpppppppmmppStage0Area24_checked, bittt_node_rmpppppppmmppStage0Area25_checked, bittt_node_rmpppppppmmppStage0Area26_checked, bittt_node_rmpppppppmmppStage0Area27_checked, bittt_node_rmpppppppmmppStage0Area28_checked, bittt_node_rmpppppppmmppStage0Area29_checked]

theorem bittt_node_rmpppppppmmppStage0Factors0_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Factors1_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Factors2_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Factors3_checked :
    (listSlice bittt_node_rmpppppppmmppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Factors_checked : bittt_node_rmpppppppmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmppStage0Factors0_checked, bittt_node_rmpppppppmmppStage0Factors1_checked, bittt_node_rmpppppppmmppStage0Factors2_checked, bittt_node_rmpppppppmmppStage0Factors3_checked]

def bittt_node_rmpppppppmmppStage0CutData1 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppmmppStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (347) 500), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (66001) 200000), (mkRat (714773) 1000000)), ((mkRat (2747) 15625), (mkRat (17513) 31250)), ((mkRat (802411) 1000000), 1), ((mkRat (123997) 250000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (387373) 500000), 1), ((mkRat (544587) 1000000), (mkRat (425861) 500000)), ((mkRat (105291) 250000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0CutData1 = some bittt_node_rmpppppppmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData2 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppppppmmppStage0CutBox2 : Box := [((mkRat (705959) 1000000), (mkRat (495849) 500000)), ((mkRat (347) 500), (mkRat (179079) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (46889) 500000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (66001) 200000), (mkRat (714773) 1000000)), ((mkRat (2747) 15625), (mkRat (17513) 31250)), ((mkRat (802411) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (843787) 1000000)), ((mkRat (323443) 500000), (mkRat (874319) 1000000)), ((mkRat (387373) 500000), 1), ((mkRat (544587) 1000000), (mkRat (425861) 500000)), ((mkRat (105291) 250000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox1 bittt_node_rmpppppppmmppStage0CutData2 = some bittt_node_rmpppppppmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData3 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppppppmmppStage0CutBox3 : Box := [((mkRat (705959) 1000000), (mkRat (495849) 500000)), ((mkRat (347) 500), (mkRat (179079) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (46889) 500000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (380387) 500000)), ((mkRat (21073) 62500), (mkRat (714773) 1000000)), ((mkRat (90419) 500000), (mkRat (17513) 31250)), ((mkRat (802411) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (843787) 1000000)), ((mkRat (323443) 500000), (mkRat (874319) 1000000)), ((mkRat (387373) 500000), 1), ((mkRat (544587) 1000000), (mkRat (826977) 1000000)), ((mkRat (105291) 250000), (mkRat (797077) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox2 bittt_node_rmpppppppmmppStage0CutData3 = some bittt_node_rmpppppppmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData4 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppppppmmppStage0CutBox4 : Box := [((mkRat (705959) 1000000), (mkRat (495849) 500000)), ((mkRat (347) 500), (mkRat (179079) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (46889) 500000), (mkRat (12979) 62500)), ((mkRat (14769) 31250), (mkRat (380387) 500000)), ((mkRat (21073) 62500), (mkRat (714773) 1000000)), ((mkRat (90419) 500000), (mkRat (7003) 12500)), ((mkRat (802411) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (843787) 1000000)), ((mkRat (323443) 500000), (mkRat (874319) 1000000)), ((mkRat (387373) 500000), 1), ((mkRat (54603) 100000), (mkRat (826977) 1000000)), ((mkRat (447869) 1000000), (mkRat (797077) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox3 bittt_node_rmpppppppmmppStage0CutData4 = some bittt_node_rmpppppppmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData5 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppppppmmppStage0CutBox5 : Box := [((mkRat (705959) 1000000), (mkRat (495849) 500000)), ((mkRat (347) 500), (mkRat (179079) 200000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (46889) 500000), (mkRat (38287) 200000)), ((mkRat (14769) 31250), (mkRat (380387) 500000)), ((mkRat (21073) 62500), (mkRat (711943) 1000000)), ((mkRat (90419) 500000), (mkRat (7003) 12500)), ((mkRat (802411) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (843787) 1000000)), ((mkRat (333843) 500000), (mkRat (874319) 1000000)), ((mkRat (35127) 40000), 1), ((mkRat (54603) 100000), (mkRat (198239) 250000)), ((mkRat (447869) 1000000), (mkRat (797077) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut5_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox4 bittt_node_rmpppppppmmppStage0CutData5 = some bittt_node_rmpppppppmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData6 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppppppmmppStage0CutBox6 : Box := [((mkRat (705959) 1000000), (mkRat (495849) 500000)), ((mkRat (347) 500), (mkRat (179079) 200000)), ((mkRat (12983) 125000), (mkRat (248261) 1000000)), ((mkRat (56267) 200000), (mkRat (395207) 1000000)), ((mkRat (46889) 500000), (mkRat (38287) 200000)), ((mkRat (14769) 31250), (mkRat (380387) 500000)), ((mkRat (21073) 62500), (mkRat (88689) 125000)), ((mkRat (90419) 500000), (mkRat (54657) 100000)), ((mkRat (802411) 1000000), 1), ((mkRat (559077) 1000000), (mkRat (843787) 1000000)), ((mkRat (333843) 500000), (mkRat (874319) 1000000)), ((mkRat (35127) 40000), 1), ((mkRat (54603) 100000), (mkRat (198239) 250000)), ((mkRat (238931) 500000), (mkRat (797077) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut6_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox5 bittt_node_rmpppppppmmppStage0CutData6 = some bittt_node_rmpppppppmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData7 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppppppmmppStage0CutBox7 : Box := [((mkRat (705959) 1000000), (mkRat (453191) 500000)), ((mkRat (347) 500), (mkRat (179079) 200000)), ((mkRat (12983) 125000), (mkRat (248261) 1000000)), ((mkRat (56267) 200000), (mkRat (395207) 1000000)), ((mkRat (20521) 200000), (mkRat (38287) 200000)), ((mkRat (14769) 31250), (mkRat (380387) 500000)), ((mkRat (21073) 62500), (mkRat (88689) 125000)), ((mkRat (90419) 500000), (mkRat (54657) 100000)), ((mkRat (803319) 1000000), 1), ((mkRat (281369) 500000), (mkRat (843167) 1000000)), ((mkRat (333843) 500000), (mkRat (874319) 1000000)), ((mkRat (35127) 40000), 1), ((mkRat (54603) 100000), (mkRat (198239) 250000)), ((mkRat (238931) 500000), (mkRat (797077) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut7_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox6 bittt_node_rmpppppppmmppStage0CutData7 = some bittt_node_rmpppppppmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData8 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppppppmmppStage0CutBox8 : Box := [((mkRat (705959) 1000000), (mkRat (453191) 500000)), ((mkRat (347) 500), (mkRat (437597) 500000)), ((mkRat (110267) 1000000), (mkRat (248261) 1000000)), ((mkRat (56267) 200000), (mkRat (395207) 1000000)), ((mkRat (20521) 200000), (mkRat (38287) 200000)), ((mkRat (14769) 31250), (mkRat (349327) 500000)), ((mkRat (73781) 200000), (mkRat (88689) 125000)), ((mkRat (46253) 250000), (mkRat (54657) 100000)), ((mkRat (803319) 1000000), 1), ((mkRat (281369) 500000), (mkRat (843167) 1000000)), ((mkRat (333843) 500000), (mkRat (874319) 1000000)), ((mkRat (35127) 40000), 1), ((mkRat (54603) 100000), (mkRat (198239) 250000)), ((mkRat (238931) 500000), (mkRat (797077) 1000000))]
theorem bittt_node_rmpppppppmmppStage0Cut8_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox7 bittt_node_rmpppppppmmppStage0CutData8 = some bittt_node_rmpppppppmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData9 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppppppmmppStage0CutBox9 : Box := [((mkRat (705959) 1000000), (mkRat (453191) 500000)), ((mkRat (347) 500), (mkRat (437597) 500000)), ((mkRat (110267) 1000000), (mkRat (248261) 1000000)), ((mkRat (56267) 200000), (mkRat (395207) 1000000)), ((mkRat (20521) 200000), (mkRat (183113) 1000000)), ((mkRat (14769) 31250), (mkRat (349327) 500000)), ((mkRat (73781) 200000), (mkRat (88689) 125000)), ((mkRat (46253) 250000), (mkRat (24239) 50000)), ((mkRat (803319) 1000000), 1), ((mkRat (281369) 500000), (mkRat (843167) 1000000)), ((mkRat (333843) 500000), (mkRat (874319) 1000000)), ((mkRat (35127) 40000), 1), ((mkRat (550413) 1000000), (mkRat (198239) 250000)), ((mkRat (496001) 1000000), (mkRat (398139) 500000))]
theorem bittt_node_rmpppppppmmppStage0Cut9_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox8 bittt_node_rmpppppppmmppStage0CutData9 = some bittt_node_rmpppppppmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData10 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppppppmmppStage0CutBox10 : Box := [((mkRat (705959) 1000000), (mkRat (453191) 500000)), ((mkRat (347) 500), (mkRat (437597) 500000)), ((mkRat (110267) 1000000), (mkRat (248261) 1000000)), ((mkRat (56267) 200000), (mkRat (395207) 1000000)), ((mkRat (20521) 200000), (mkRat (180761) 1000000)), ((mkRat (494943) 1000000), (mkRat (349327) 500000)), ((mkRat (73781) 200000), (mkRat (693391) 1000000)), ((mkRat (46253) 250000), (mkRat (24239) 50000)), ((mkRat (803319) 1000000), 1), ((mkRat (281369) 500000), (mkRat (843167) 1000000)), ((mkRat (333843) 500000), (mkRat (874319) 1000000)), ((mkRat (35127) 40000), 1), ((mkRat (550413) 1000000), (mkRat (2443) 3125)), ((mkRat (496001) 1000000), (mkRat (194647) 250000))]
theorem bittt_node_rmpppppppmmppStage0Cut10_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox9 bittt_node_rmpppppppmmppStage0CutData10 = some bittt_node_rmpppppppmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData11 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppppppmmppStage0CutBox11 : Box := [((mkRat (705959) 1000000), (mkRat (453191) 500000)), ((mkRat (347) 500), (mkRat (437597) 500000)), ((mkRat (110267) 1000000), (mkRat (245819) 1000000)), ((mkRat (56267) 200000), (mkRat (395207) 1000000)), ((mkRat (20521) 200000), (mkRat (180761) 1000000)), ((mkRat (494943) 1000000), (mkRat (349327) 500000)), ((mkRat (73781) 200000), (mkRat (692961) 1000000)), ((mkRat (46253) 250000), (mkRat (24239) 50000)), ((mkRat (803319) 1000000), 1), ((mkRat (281369) 500000), (mkRat (843167) 1000000)), ((mkRat (71641) 100000), (mkRat (874319) 1000000)), ((mkRat (449419) 500000), 1), ((mkRat (550413) 1000000), (mkRat (2443) 3125)), ((mkRat (63577) 125000), (mkRat (194647) 250000))]
theorem bittt_node_rmpppppppmmppStage0Cut11_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox10 bittt_node_rmpppppppmmppStage0CutData11 = some bittt_node_rmpppppppmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData12 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppppppmmppStage0CutBox12 : Box := [((mkRat (178469) 250000), (mkRat (453191) 500000)), ((mkRat (347) 500), (mkRat (437597) 500000)), ((mkRat (110267) 1000000), (mkRat (245819) 1000000)), ((mkRat (307817) 1000000), (mkRat (48853) 125000)), ((mkRat (20521) 200000), (mkRat (180761) 1000000)), ((mkRat (494943) 1000000), (mkRat (349327) 500000)), ((mkRat (73781) 200000), (mkRat (692961) 1000000)), ((mkRat (46253) 250000), (mkRat (24239) 50000)), ((mkRat (162969) 200000), 1), ((mkRat (281369) 500000), (mkRat (843167) 1000000)), ((mkRat (71641) 100000), (mkRat (874319) 1000000)), ((mkRat (449419) 500000), 1), ((mkRat (550413) 1000000), (mkRat (2443) 3125)), ((mkRat (63577) 125000), (mkRat (194647) 250000))]
theorem bittt_node_rmpppppppmmppStage0Cut12_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox11 bittt_node_rmpppppppmmppStage0CutData12 = some bittt_node_rmpppppppmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData13 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppppppmmppStage0CutBox13 : Box := [((mkRat (178469) 250000), (mkRat (890569) 1000000)), ((mkRat (347) 500), (mkRat (437597) 500000)), ((mkRat (110267) 1000000), (mkRat (245819) 1000000)), ((mkRat (307817) 1000000), (mkRat (48853) 125000)), ((mkRat (20521) 200000), (mkRat (180761) 1000000)), ((mkRat (494943) 1000000), (mkRat (349327) 500000)), ((mkRat (73781) 200000), (mkRat (692961) 1000000)), ((mkRat (46253) 250000), (mkRat (24239) 50000)), ((mkRat (170873) 200000), 1), ((mkRat (150089) 250000), (mkRat (835483) 1000000)), ((mkRat (71641) 100000), (mkRat (873107) 1000000)), ((mkRat (449419) 500000), 1), ((mkRat (550413) 1000000), (mkRat (2443) 3125)), ((mkRat (63577) 125000), (mkRat (194647) 250000))]
theorem bittt_node_rmpppppppmmppStage0Cut13_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox12 bittt_node_rmpppppppmmppStage0CutData13 = some bittt_node_rmpppppppmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData14 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppppppmmppStage0CutBox14 : Box := [((mkRat (178469) 250000), (mkRat (890569) 1000000)), ((mkRat (347) 500), (mkRat (863843) 1000000)), ((mkRat (15163) 125000), (mkRat (245819) 1000000)), ((mkRat (307817) 1000000), (mkRat (48853) 125000)), ((mkRat (104427) 1000000), (mkRat (180761) 1000000)), ((mkRat (494943) 1000000), (mkRat (339023) 500000)), ((mkRat (73781) 200000), (mkRat (692961) 1000000)), ((mkRat (187443) 1000000), (mkRat (24239) 50000)), ((mkRat (170873) 200000), 1), ((mkRat (150089) 250000), (mkRat (835483) 1000000)), ((mkRat (71641) 100000), (mkRat (873107) 1000000)), ((mkRat (449419) 500000), 1), ((mkRat (550413) 1000000), (mkRat (2443) 3125)), ((mkRat (63577) 125000), (mkRat (194647) 250000))]
theorem bittt_node_rmpppppppmmppStage0Cut14_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox13 bittt_node_rmpppppppmmppStage0CutData14 = some bittt_node_rmpppppppmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData15 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppppppmmppStage0CutBox15 : Box := [((mkRat (178469) 250000), (mkRat (890569) 1000000)), ((mkRat (347) 500), (mkRat (863843) 1000000)), ((mkRat (15163) 125000), (mkRat (245819) 1000000)), ((mkRat (307817) 1000000), (mkRat (48853) 125000)), ((mkRat (104427) 1000000), (mkRat (171997) 1000000)), ((mkRat (494943) 1000000), (mkRat (339023) 500000)), ((mkRat (75091) 200000), (mkRat (692961) 1000000)), ((mkRat (187443) 1000000), (mkRat (461807) 1000000)), ((mkRat (170873) 200000), 1), ((mkRat (150089) 250000), (mkRat (835483) 1000000)), ((mkRat (71641) 100000), (mkRat (873107) 1000000)), ((mkRat (449419) 500000), 1), ((mkRat (58807) 100000), (mkRat (2443) 3125)), ((mkRat (532707) 1000000), (mkRat (194647) 250000))]
theorem bittt_node_rmpppppppmmppStage0Cut15_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox14 bittt_node_rmpppppppmmppStage0CutData15 = some bittt_node_rmpppppppmmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData16 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppppppmmppStage0CutBox16 : Box := [((mkRat (178469) 250000), (mkRat (890569) 1000000)), ((mkRat (347) 500), (mkRat (863843) 1000000)), ((mkRat (15163) 125000), (mkRat (245819) 1000000)), ((mkRat (307817) 1000000), (mkRat (48853) 125000)), ((mkRat (104427) 1000000), (mkRat (171997) 1000000)), ((mkRat (101031) 200000), (mkRat (339023) 500000)), ((mkRat (75091) 200000), (mkRat (682179) 1000000)), ((mkRat (187443) 1000000), (mkRat (461807) 1000000)), ((mkRat (170873) 200000), 1), ((mkRat (150089) 250000), (mkRat (835483) 1000000)), ((mkRat (367173) 500000), (mkRat (873107) 1000000)), ((mkRat (449419) 500000), 1), ((mkRat (58807) 100000), (mkRat (194483) 250000)), ((mkRat (532707) 1000000), (mkRat (30607) 40000))]
theorem bittt_node_rmpppppppmmppStage0Cut16_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox15 bittt_node_rmpppppppmmppStage0CutData16 = some bittt_node_rmpppppppmmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppppppmmppStage0CutData17 : List Cut := (bittt_node_rmpppppppmmppStage0.coordinate.updates.drop 80).take 4
def bittt_node_rmpppppppmmppStage0CutBox17 : Box := [((mkRat (18117) 25000), (mkRat (890569) 1000000)), ((mkRat (347) 500), (mkRat (863843) 1000000)), ((mkRat (15163) 125000), (mkRat (43393) 200000)), ((mkRat (307817) 1000000), (mkRat (383173) 1000000)), ((mkRat (104427) 1000000), (mkRat (171997) 1000000)), ((mkRat (101031) 200000), (mkRat (339023) 500000)), ((mkRat (75091) 200000), (mkRat (682179) 1000000)), ((mkRat (187443) 1000000), (mkRat (461807) 1000000)), ((mkRat (170873) 200000), 1), ((mkRat (150089) 250000), (mkRat (835483) 1000000)), ((mkRat (367173) 500000), (mkRat (873107) 1000000)), ((mkRat (226397) 250000), 1), ((mkRat (58807) 100000), (mkRat (194483) 250000)), ((mkRat (532707) 1000000), (mkRat (30607) 40000))]
theorem bittt_node_rmpppppppmmppStage0Cut17_checked : fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0CutBox16 bittt_node_rmpppppppmmppStage0CutData17 = some bittt_node_rmpppppppmmppStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rmpppppppmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0.coordinate.updates = some bittt_node_rmpppppppmmppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppppppmmppStage0CutData1 ++ (bittt_node_rmpppppppmmppStage0CutData2 ++ (bittt_node_rmpppppppmmppStage0CutData3 ++ (bittt_node_rmpppppppmmppStage0CutData4 ++ (bittt_node_rmpppppppmmppStage0CutData5 ++ (bittt_node_rmpppppppmmppStage0CutData6 ++ (bittt_node_rmpppppppmmppStage0CutData7 ++ (bittt_node_rmpppppppmmppStage0CutData8 ++ (bittt_node_rmpppppppmmppStage0CutData9 ++ (bittt_node_rmpppppppmmppStage0CutData10 ++ (bittt_node_rmpppppppmmppStage0CutData11 ++ (bittt_node_rmpppppppmmppStage0CutData12 ++ (bittt_node_rmpppppppmmppStage0CutData13 ++ (bittt_node_rmpppppppmmppStage0CutData14 ++ (bittt_node_rmpppppppmmppStage0CutData15 ++ (bittt_node_rmpppppppmmppStage0CutData16 ++ (bittt_node_rmpppppppmmppStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppppppmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppmmppStage0CutBox17 = bittt_node_rmpppppppmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0Input updates = some bittt_node_rmpppppppmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppppppmmppStage0Cut16_checked (bittt_node_rmpppppppmmppStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rmpppppppmmppStage0Coordinate_checked :
    bittt_node_rmpppppppmmppStage0.coordinate.check .bittt bittt_node_rmpppppppmmppStage0Input bittt_node_rmpppppppmmppStage0Facts6 bittt_node_rmpppppppmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmppStage0Factors_checked bittt_node_rmpppppppmmppStage0Cuts_checked

theorem bittt_node_rmpppppppmmppStage0_checked : bittt_node_rmpppppppmmppStage0.check .bittt bittt_node_rmpppppppmmppStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmppStage0Signs_checked bittt_node_rmpppppppmmppStage0Area_checked (bittt_node_rmpppppppmmppStage0Records_eq ▸ bittt_node_rmpppppppmmppStage0Coordinate_checked)

def bittt_node_rmpppppppmmppEndInput : Box := [((mkRat (18117) 25000), (mkRat (890569) 1000000)), ((mkRat (347) 500), (mkRat (863843) 1000000)), ((mkRat (15163) 125000), (mkRat (43393) 200000)), ((mkRat (307817) 1000000), (mkRat (383173) 1000000)), ((mkRat (104427) 1000000), (mkRat (171997) 1000000)), ((mkRat (101031) 200000), (mkRat (339023) 500000)), ((mkRat (75091) 200000), (mkRat (682179) 1000000)), ((mkRat (187443) 1000000), (mkRat (461807) 1000000)), ((mkRat (170873) 200000), 1), ((mkRat (150089) 250000), (mkRat (835483) 1000000)), ((mkRat (367173) 500000), (mkRat (873107) 1000000)), ((mkRat (226397) 250000), 1), ((mkRat (58807) 100000), (mkRat (194483) 250000)), ((mkRat (532707) 1000000), (mkRat (30607) 40000))]

def bittt_node_rmpppppppmmppEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppppppmmppEndSignData1 : List SignStep := (bittt_node_rmpppppppmmppEnd.signs.drop 0).take 8
def bittt_node_rmpppppppmmppEndFacts1 : List SFact := bittt_node_rmpppppppmmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppEndFacts0
theorem bittt_node_rmpppppppmmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts0 bittt_node_rmpppppppmmppEndSignData1 = some bittt_node_rmpppppppmmppEndFacts1 := by
  decide +kernel

def bittt_node_rmpppppppmmppEndSignData2 : List SignStep := (bittt_node_rmpppppppmmppEnd.signs.drop 8).take 8
def bittt_node_rmpppppppmmppEndFacts2 : List SFact := bittt_node_rmpppppppmmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppEndFacts1
theorem bittt_node_rmpppppppmmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts1 bittt_node_rmpppppppmmppEndSignData2 = some bittt_node_rmpppppppmmppEndFacts2 := by
  decide +kernel

def bittt_node_rmpppppppmmppEndSignData3 : List SignStep := (bittt_node_rmpppppppmmppEnd.signs.drop 16).take 8
def bittt_node_rmpppppppmmppEndFacts3 : List SFact := bittt_node_rmpppppppmmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppEndFacts2
theorem bittt_node_rmpppppppmmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts2 bittt_node_rmpppppppmmppEndSignData3 = some bittt_node_rmpppppppmmppEndFacts3 := by
  decide +kernel

def bittt_node_rmpppppppmmppEndSignData4 : List SignStep := (bittt_node_rmpppppppmmppEnd.signs.drop 24).take 8
def bittt_node_rmpppppppmmppEndFacts4 : List SFact := bittt_node_rmpppppppmmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppEndFacts3
theorem bittt_node_rmpppppppmmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts3 bittt_node_rmpppppppmmppEndSignData4 = some bittt_node_rmpppppppmmppEndFacts4 := by
  decide +kernel

def bittt_node_rmpppppppmmppEndSignData5 : List SignStep := (bittt_node_rmpppppppmmppEnd.signs.drop 32).take 8
def bittt_node_rmpppppppmmppEndFacts5 : List SFact := bittt_node_rmpppppppmmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppEndFacts4
theorem bittt_node_rmpppppppmmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts4 bittt_node_rmpppppppmmppEndSignData5 = some bittt_node_rmpppppppmmppEndFacts5 := by
  decide +kernel

def bittt_node_rmpppppppmmppEndSignData6 : List SignStep := (bittt_node_rmpppppppmmppEnd.signs.drop 40).take 4
def bittt_node_rmpppppppmmppEndFacts6 : List SFact := bittt_node_rmpppppppmmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmppEndFacts5
theorem bittt_node_rmpppppppmmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts5 bittt_node_rmpppppppmmppEndSignData6 = some bittt_node_rmpppppppmmppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts0 bittt_node_rmpppppppmmppEnd.signs = some bittt_node_rmpppppppmmppEndFacts6 := by
  let chunks := bittt_node_rmpppppppmmppEndSignData1 ++ (bittt_node_rmpppppppmmppEndSignData2 ++ (bittt_node_rmpppppppmmppEndSignData3 ++ (bittt_node_rmpppppppmmppEndSignData4 ++ (bittt_node_rmpppppppmmppEndSignData5 ++ (bittt_node_rmpppppppmmppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts0 steps = some bittt_node_rmpppppppmmppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmppEndSigns1_checked (replaySigns_compose bittt_node_rmpppppppmmppEndSigns2_checked (replaySigns_compose bittt_node_rmpppppppmmppEndSigns3_checked (replaySigns_compose bittt_node_rmpppppppmmppEndSigns4_checked (replaySigns_compose bittt_node_rmpppppppmmppEndSigns5_checked (bittt_node_rmpppppppmmppEndSigns6_checked))))))

theorem bittt_node_rmpppppppmmppEndSeeds0_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds1_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds2_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds3_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds4_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds5_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds6_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds7_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds8_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds9_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds10_checked :
    (listSlice bittt_node_rmpppppppmmppEnd.area.seeds (80,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndSeeds_checked : bittt_node_rmpppppppmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmppEndSeeds0_checked, bittt_node_rmpppppppmmppEndSeeds1_checked, bittt_node_rmpppppppmmppEndSeeds2_checked, bittt_node_rmpppppppmmppEndSeeds3_checked, bittt_node_rmpppppppmmppEndSeeds4_checked, bittt_node_rmpppppppmmppEndSeeds5_checked, bittt_node_rmpppppppmmppEndSeeds6_checked, bittt_node_rmpppppppmmppEndSeeds7_checked, bittt_node_rmpppppppmmppEndSeeds8_checked, bittt_node_rmpppppppmmppEndSeeds9_checked, bittt_node_rmpppppppmmppEndSeeds10_checked]

def bittt_node_rmpppppppmmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (18117) 25000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (6652073241) 12500000000))⟩,
    ⟨19, true, ((mkRat (1065406419) 2500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (35057757) 100000000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨29, true, ((mkRat (184849329) 500000000))⟩,
    ⟨34, true, ((mkRat (183372974011) 200000000000))⟩,
    ⟨35, true, ((mkRat (93567534179) 200000000000))⟩,
    ⟨37, true, ((mkRat (383391) 1000000))⟩,
    ⟨38, true, ((mkRat (143230867949) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (534230472441) 1000000000000))⟩,
    ⟨48, true, ((mkRat (351173) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (79194440617) 250000000000))⟩,
    ⟨138, true, ((mkRat (63709675373) 125000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (173066648659) 1000000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (6977377963) 25000000000))⟩,
    ⟨248, true, ((mkRat (7644799599) 25000000000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨258, true, ((mkRat (347) 500))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (57778406469) 500000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (769311796667) 1000000000000))⟩,
    ⟨13, false, ((mkRat (890569) 1000000))⟩,
    ⟨14, false, ((mkRat (341241995437) 1000000000000))⟩,
    ⟨17, false, ((mkRat (890569) 1000000))⟩,
    ⟨23, false, ((mkRat (37484739299) 200000000000))⟩,
    ⟨24, false, ((mkRat (863843) 1000000))⟩,
    ⟨28, false, ((mkRat (863843) 1000000))⟩,
    ⟨34, false, ((mkRat (120332570829) 125000000000))⟩,
    ⟨35, false, ((mkRat (83172323399) 125000000000))⟩,
    ⟨38, false, ((mkRat (56932555801) 62500000000))⟩,
    ⟨47, false, ((mkRat (203800054287) 250000000000))⟩,
    ⟨48, false, ((mkRat (148587904651) 250000000000))⟩,
    ⟨49, false, ((mkRat (613955729381) 1000000000000))⟩,
    ⟨123, false, ((mkRat (26442989) 62500000))⟩,
    ⟨124, false, ((mkRat (1288777661) 2500000000))⟩,
    ⟨127, false, ((mkRat (213084829) 250000000))⟩,
    ⟨128, false, ((mkRat (54505826951) 62500000000))⟩,
    ⟨134, false, ((mkRat (31657337003) 62500000000))⟩,
    ⟨137, false, ((mkRat (714179) 1000000))⟩,
    ⟨138, false, ((mkRat (50133238077) 62500000000))⟩,
    ⟨235, false, ((mkRat (67079756389) 200000000000))⟩,
    ⟨238, false, ((mkRat (18819116801) 62500000000))⟩,
    ⟨245, false, ((mkRat (10332062923) 20000000000))⟩,
    ⟨247, false, ((mkRat (628649331389) 1000000000000))⟩,
    ⟨248, false, ((mkRat (56529) 100000))⟩,
    ⟨257, false, ((mkRat (14535997343) 20000000000))⟩,
    ⟨345, false, ((mkRat (550166752031) 1000000000000))⟩,
    ⟨347, false, ((mkRat (494342562757) 1000000000000))⟩,
    ⟨358, false, ((mkRat (147645681573) 200000000000))⟩,
    ⟨12, true, ((mkRat (536577) 1000000))⟩,
    ⟨25, false, ((mkRat (36457) 62500))⟩,
    ⟨45, false, ((mkRat (77621) 500000))⟩,
    ⟨124, true, ((mkRat (179533) 500000))⟩,
    ⟨146, false, ((mkRat (41189) 125000))⟩,
    ⟨236, false, ((mkRat (149399) 1000000))⟩,
    ⟨58, true, ((mkRat (240739) 1000000))⟩,
    ⟨157, true, ((mkRat (167791) 1000000))⟩,
    ⟨26, true, ((mkRat (111) 500))⟩,
    ⟨267, true, ((mkRat (175549) 1000000))⟩,
    ⟨268, true, ((mkRat (36073) 200000))⟩,
    ⟨256, true, ((mkRat (46621) 500000))⟩,
    ⟨238, true, ((mkRat (124503) 1000000))⟩,
    ⟨234, true, ((mkRat (229479) 1000000))⟩,
    ⟨345, true, ((mkRat (336209) 1000000))⟩,
    ⟨147, true, ((mkRat (7953) 62500))⟩,
    ⟨158, true, ((mkRat (149029) 1000000))⟩,
    ⟨278, true, ((mkRat (54493) 500000))⟩,
    ⟨178, true, ((mkRat (26421) 200000))⟩,
    ⟨36, true, ((mkRat (8817) 50000))⟩,
    ⟨46, true, ((mkRat (189087) 500000))⟩,
    ⟨358, true, ((mkRat (451719) 1000000))⟩,
    ⟨56, true, ((mkRat (32443) 125000))⟩,
    ⟨69, true, ((mkRat (1549) 15625))⟩,
    ⟨149, true, ((mkRat (54247) 500000))⟩,
    ⟨135, true, ((mkRat (5337) 40000))⟩,
    ⟨136, true, ((mkRat (13293) 100000))⟩,
    ⟨139, true, ((mkRat (38037) 200000))⟩,
    ⟨359, true, ((mkRat (97469) 500000))⟩,
    ⟨146, true, ((mkRat (229783) 1000000))⟩,
    ⟨168, true, ((mkRat (194719) 500000))⟩,
    ⟨169, true, ((mkRat (16841) 100000))⟩,
    ⟨367, true, ((mkRat (153689) 1000000))⟩,
    ⟨249, true, ((mkRat (140831) 1000000))⟩,
    ⟨459, true, ((mkRat (120321) 1000000))⟩,
    ⟨249, true, ((mkRat (35717) 250000))⟩,
    ⟨279, true, ((mkRat (153837) 1000000))⟩,
    ⟨35, false, ((mkRat (41509) 62500))⟩,
    ⟨16, false, ((mkRat (581299) 1000000))⟩,
    ⟨16, true, ((mkRat (55693) 125000))⟩,
    ⟨25, false, ((mkRat (71571) 125000))⟩,
    ⟨29, true, ((mkRat (51767) 125000))⟩,
    ⟨39, true, ((mkRat (395909) 1000000))⟩,
    ⟨35, true, ((mkRat (132221) 250000))⟩,
    ⟨36, false, ((mkRat (779) 2500))⟩,
    ⟨37, true, ((mkRat (423029) 1000000))⟩,
    ⟨123, true, ((mkRat (31893) 100000))⟩,
    ⟨124, true, ((mkRat (415783) 1000000))⟩,
    ⟨137, true, ((mkRat (75237) 200000))⟩,
    ⟨358, true, ((mkRat (15097) 31250))⟩,
    ⟨247, true, ((mkRat (77941) 200000))⟩,
    ⟨248, true, ((mkRat (82217) 250000))⟩,
    ⟨258, false, ((mkRat (765671) 1000000))⟩,
    ⟨346, true, ((mkRat (199579) 1000000))⟩,
    ⟨468, true, ((mkRat (22459) 100000))⟩,
    ⟨35, false, ((mkRat (655463) 1000000))⟩,
    ⟨135, true, ((mkRat (68603) 500000))⟩,
    ⟨159, true, ((mkRat (95123) 1000000))⟩,
    ⟨345, true, ((mkRat (366663) 1000000))⟩,
    ⟨458, true, ((mkRat (38839) 250000))⟩,
    ⟨239, true, ((mkRat (116593) 1000000))⟩,
    ⟨489, true, ((mkRat (2999) 25000))⟩,
    ⟨369, true, ((mkRat (135939) 1000000))⟩,
    ⟨149, true, ((mkRat (73887) 500000))⟩,
    ⟨379, true, ((mkRat (12853) 100000))⟩,
    ⟨136, true, ((mkRat (139733) 1000000))⟩,
    ⟨169, true, ((mkRat (89867) 500000))⟩,
    ⟨346, true, ((mkRat (57183) 250000))⟩,
    ⟨16, false, ((mkRat (5533) 10000))⟩,
    ⟨46, false, ((mkRat (50183) 100000))⟩,
    ⟨167, false, ((mkRat (260927) 500000))⟩,
    ⟨168, false, ((mkRat (540659) 1000000))⟩,
    ⟨236, true, ((mkRat (49467) 500000))⟩,
    ⟨267, true, ((mkRat (12219) 62500))⟩,
    ⟨268, true, ((mkRat (11533) 62500))⟩,
    ⟨456, false, ((mkRat (39179) 125000))⟩,
    ⟨568, false, ((mkRat (869) 2000))⟩,
    ⟨256, true, ((mkRat (46843) 500000))⟩,
    ⟨49, false, ((mkRat (564357) 1000000))⟩,
    ⟨69, true, ((mkRat (111431) 1000000))⟩,
    ⟨239, true, ((mkRat (1679) 12500))⟩,
    ⟨26, false, ((mkRat (19139) 62500))⟩,
    ⟨36, false, ((mkRat (6621) 25000))⟩,
    ⟨46, true, ((mkRat (189853) 500000))⟩,
    ⟨146, true, ((mkRat (245009) 1000000))⟩,
    ⟨167, true, ((mkRat (371909) 1000000))⟩,
    ⟨168, true, ((mkRat (200439) 500000))⟩,
    ⟨236, false, ((mkRat (148713) 1000000))⟩,
    ⟨468, true, ((mkRat (59501) 250000))⟩,
    ⟨169, true, ((mkRat (210783) 1000000))⟩,
    ⟨269, true, ((mkRat (567) 5000))⟩,
    ⟨13, true, ((mkRat (761617) 1000000))⟩,
    ⟨56, false, ((mkRat (3673) 10000))⟩,
    ⟨24, true, ((mkRat (347353) 500000))⟩,
    ⟨39, true, ((mkRat (42371) 100000))⟩,
    ⟨123, true, ((mkRat (331667) 1000000))⟩,
    ⟨124, true, ((mkRat (431009) 1000000))⟩,
    ⟨129, true, ((mkRat (417183) 1000000))⟩,
    ⟨137, true, ((mkRat (82343) 200000))⟩,
    ⟨235, true, ((mkRat (14281) 50000))⟩,
    ⟨248, true, ((mkRat (88957) 250000))⟩,
    ⟨347, true, ((mkRat (31453) 100000))⟩,
    ⟨158, true, ((mkRat (39207) 250000))⟩,
    ⟨147, true, ((mkRat (139297) 1000000))⟩,
    ⟨268, true, ((mkRat (11837) 62500))⟩,
    ⟨256, true, ((mkRat (23551) 250000))⟩,
    ⟨268, true, ((mkRat (189821) 1000000))⟩,
    ⟨359, true, ((mkRat (106239) 500000))⟩,
    ⟨49, true, ((mkRat (318717) 1000000))⟩,
    ⟨135, true, ((mkRat (7873) 50000))⟩,
    ⟨26, true, ((mkRat (116457) 500000))⟩,
    ⟨136, true, ((mkRat (7873) 50000))⟩,
    ⟨69, true, ((mkRat (29241) 250000))⟩,
    ⟨236, true, ((mkRat (108997) 1000000))⟩,
    ⟨36, true, ((mkRat (183003) 1000000))⟩,
    ⟨46, true, ((mkRat (381317) 1000000))⟩,
    ⟨56, true, ((mkRat (68607) 250000))⟩,
    ⟨238, true, ((mkRat (33683) 250000))⟩,
    ⟨134, true, ((mkRat (172017) 500000))⟩,
    ⟨345, true, ((mkRat (183643) 500000))⟩,
    ⟨146, true, ((mkRat (265013) 1000000))⟩,
    ⟨168, true, ((mkRat (83101) 200000))⟩,
    ⟨169, true, ((mkRat (227831) 1000000))⟩,
    ⟨367, true, ((mkRat (89413) 500000))⟩,
    ⟨249, true, ((mkRat (30977) 200000))⟩,
    ⟨459, true, ((mkRat (158241) 1000000))⟩,
    ⟨249, true, ((mkRat (1017) 6250))⟩,
    ⟨456, true, ((mkRat (46179) 200000))⟩,
    ⟨234, true, ((mkRat (251117) 1000000))⟩,
    ⟨238, true, ((mkRat (137683) 1000000))⟩,
    ⟨279, true, ((mkRat (174141) 1000000))⟩,
    ⟨479, true, ((mkRat (51261) 500000))⟩,
    ⟨389, true, ((mkRat (50713) 500000))⟩,
    ⟨12, false, ((mkRat (373163) 500000))⟩,
    ⟨35, false, ((mkRat (640109) 1000000))⟩,
    ⟨13, true, ((mkRat (786007) 1000000))⟩,
    ⟨16, false, ((mkRat (275053) 500000))⟩,
    ⟨16, true, ((mkRat (115107) 250000))⟩,
    ⟨25, false, ((mkRat (541913) 1000000))⟩,
    ⟨29, true, ((mkRat (231639) 500000))⟩,
    ⟨39, true, ((mkRat (445507) 1000000))⟩,
    ⟨37, true, ((mkRat (454829) 1000000))⟩,
    ⟨123, true, ((mkRat (359457) 1000000))⟩,
    ⟨124, true, ((mkRat (451013) 1000000))⟩,
    ⟨128, true, ((mkRat (349163) 500000))⟩,
    ⟨129, true, ((mkRat (434231) 1000000))⟩,
    ⟨127, true, ((mkRat (175343) 250000))⟩,
    ⟨358, true, ((mkRat (124071) 250000))⟩,
    ⟨247, true, ((mkRat (439383) 1000000))⟩,
    ⟨248, true, ((mkRat (1174) 3125))⟩,
    ⟨346, true, ((mkRat (58201) 250000))⟩,
    ⟨469, true, ((mkRat (36041) 250000))⟩,
    ⟨35, false, ((mkRat (634227) 1000000))⟩,
    ⟨135, true, ((mkRat (319) 2000))⟩,
    ⟨345, true, ((mkRat (201969) 500000))⟩,
    ⟨459, true, ((mkRat (87737) 500000))⟩,
    ⟨369, true, ((mkRat (149189) 1000000))⟩,
    ⟨379, true, ((mkRat (131953) 1000000))⟩,
    ⟨136, true, ((mkRat (161279) 1000000))⟩,
    ⟨16, false, ((mkRat (33663) 62500))⟩,
    ⟨36, true, ((mkRat (46851) 250000))⟩,
    ⟨136, false, ((mkRat (20837) 100000))⟩,
    ⟨167, false, ((mkRat (1624) 3125))⟩,
    ⟨236, true, ((mkRat (110149) 1000000))⟩,
    ⟨267, true, ((mkRat (51449) 250000))⟩,
    ⟨268, true, ((mkRat (96877) 500000))⟩,
    ⟨489, true, ((mkRat (123843) 1000000))⟩,
    ⟨256, true, ((mkRat (9467) 100000))⟩,
    ⟨69, true, ((mkRat (3849) 31250))⟩,
    ⟨26, false, ((mkRat (36449) 125000))⟩,
    ⟨236, false, ((mkRat (147729) 1000000))⟩,
    ⟨268, true, ((mkRat (9689) 50000))⟩,
    ⟨129, true, ((mkRat (448219) 1000000))⟩,
    ⟨269, true, ((mkRat (7361) 62500))⟩,
    ⟨13, true, ((mkRat (809111) 1000000))⟩,
    ⟨56, false, ((mkRat (11019) 31250))⟩,
    ⟨35, true, ((mkRat (34677) 62500))⟩,
    ⟨39, true, ((mkRat (459761) 1000000))⟩,
    ⟨123, true, ((mkRat (91107) 250000))⟩,
    ⟨128, true, ((mkRat (140457) 200000))⟩,
    ⟨235, true, ((mkRat (297819) 1000000))⟩,
    ⟨248, true, ((mkRat (379563) 1000000))⟩,
    ⟨268, true, ((mkRat (195169) 1000000))⟩,
    ⟨346, true, ((mkRat (253801) 1000000))⟩,
    ⟨359, true, ((mkRat (246519) 1000000))⟩,
    ⟨135, true, ((mkRat (34173) 200000))⟩,
    ⟨136, true, ((mkRat (34173) 200000))⟩,
    ⟨56, true, ((mkRat (289141) 1000000))⟩,
    ⟨236, true, ((mkRat (23971) 200000))⟩,
    ⟨256, true, ((mkRat (95001) 1000000))⟩,
    ⟨36, true, ((mkRat (191571) 1000000))⟩,
    ⟨238, true, ((mkRat (155679) 1000000))⟩,
    ⟨134, true, ((mkRat (377597) 1000000))⟩,
    ⟨345, true, ((mkRat (404841) 1000000))⟩,
    ⟨146, true, ((mkRat (28469) 100000))⟩,
    ⟨168, true, ((mkRat (53971) 125000))⟩,
    ⟨169, true, ((mkRat (252637) 1000000))⟩,
    ⟨249, true, ((mkRat (174393) 1000000))⟩,
    ⟨189, true, ((mkRat (169963) 1000000))⟩,
    ⟨12, false, ((mkRat (142713) 200000))⟩,
    ⟨35, false, ((mkRat (39169) 62500))⟩,
    ⟨13, true, ((mkRat (51429) 62500))⟩,
    ⟨16, false, ((mkRat (528133) 1000000))⟩,
    ⟨16, true, ((mkRat (475141) 1000000))⟩,
    ⟨36, false, ((mkRat (244563) 1000000))⟩,
    ⟨129, true, ((mkRat (463413) 1000000))⟩,
    ⟨128, true, ((mkRat (90797) 125000))⟩,
    ⟨236, false, ((mkRat (73699) 500000))⟩,
    ⟨248, true, ((mkRat (97809) 250000))⟩,
    ⟨25, false, ((mkRat (256803) 500000))⟩,
    ⟨35, false, ((mkRat (619991) 1000000))⟩,
    ⟨135, true, ((mkRat (174987) 1000000))⟩,
    ⟨235, false, ((mkRat (333043) 1000000))⟩,
    ⟨136, true, ((mkRat (71) 400))⟩,
    ⟨16, false, ((mkRat (129417) 250000))⟩,
    ⟨36, true, ((mkRat (194053) 1000000))⟩,
    ⟨136, false, ((mkRat (40463) 200000))⟩,
    ⟨268, true, ((mkRat (201621) 1000000))⟩,
    ⟨256, true, ((mkRat (95509) 1000000))⟩,
    ⟨26, false, ((mkRat (69161) 250000))⟩,
    ⟨236, false, ((mkRat (72267) 500000))⟩,
    ⟨13, true, ((mkRat (423347) 500000))⟩,
    ⟨56, false, ((mkRat (82917) 250000))⟩,
    ⟨35, true, ((mkRat (288097) 500000))⟩,
    ⟨135, true, ((mkRat (93821) 500000))⟩,
    ⟨136, true, ((mkRat (93821) 500000))⟩,
    ⟨56, true, ((mkRat (153807) 500000))⟩,
    ⟨36, true, ((mkRat (198351) 1000000))⟩,
    ⟨134, true, ((mkRat (16583) 40000))⟩,
    ⟨13, false, ((mkRat (55583) 62500))⟩,
    ⟨16, false, ((mkRat (100667) 200000))⟩,
    ⟨35, true, ((mkRat (119793) 200000))⟩,
    ⟨156, false, ((mkRat (1151) 12500))⟩]
theorem bittt_node_rmpppppppmmppEndRecords_eq : bittt_node_rmpppppppmmppEndRecords = bittt_node_rmpppppppmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmppEndArea0_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea1_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea2_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea3_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea4_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea5_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea6_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea7_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea8_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea9_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea10_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea11_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea12_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea13_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea14_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea15_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea16_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea17_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea18_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea19_checked :
    bittt_node_rmpppppppmmppEnd.area.checkSlice .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 bittt_node_rmpppppppmmppEndRecords (228,5) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmppEndArea_checked :
    bittt_node_rmpppppppmmppEnd.area.check .bittt bittt_node_rmpppppppmmppEndInput bittt_node_rmpppppppmmppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 5)] bittt_node_rmpppppppmmppEndRecords_eq (by decide +kernel) bittt_node_rmpppppppmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmppEndArea0_checked, bittt_node_rmpppppppmmppEndArea1_checked, bittt_node_rmpppppppmmppEndArea2_checked, bittt_node_rmpppppppmmppEndArea3_checked, bittt_node_rmpppppppmmppEndArea4_checked, bittt_node_rmpppppppmmppEndArea5_checked, bittt_node_rmpppppppmmppEndArea6_checked, bittt_node_rmpppppppmmppEndArea7_checked, bittt_node_rmpppppppmmppEndArea8_checked, bittt_node_rmpppppppmmppEndArea9_checked, bittt_node_rmpppppppmmppEndArea10_checked, bittt_node_rmpppppppmmppEndArea11_checked, bittt_node_rmpppppppmmppEndArea12_checked, bittt_node_rmpppppppmmppEndArea13_checked, bittt_node_rmpppppppmmppEndArea14_checked, bittt_node_rmpppppppmmppEndArea15_checked, bittt_node_rmpppppppmmppEndArea16_checked, bittt_node_rmpppppppmmppEndArea17_checked, bittt_node_rmpppppppmmppEndArea18_checked, bittt_node_rmpppppppmmppEndArea19_checked]

theorem bittt_node_rmpppppppmmppEnd_checked : bittt_node_rmpppppppmmppEnd.check .bittt bittt_node_rmpppppppmmppEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppppppmmppEndSigns_checked bittt_node_rmpppppppmmppEndArea_checked
  rw [← bittt_node_rmpppppppmmppEndRecords_eq]
  decide +kernel

def bittt_node_rmpppppppmmpp : Branch :=
  .refine bittt_node_rmpppppppmmppStage0 (.area bittt_node_rmpppppppmmppEnd)

theorem bittt_node_rmpppppppmmpp_checked : bittt_node_rmpppppppmmpp.check .bittt [((mkRat (705959) 1000000), 1), ((mkRat (103131) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (66001) 200000), (mkRat (714773) 1000000)), ((mkRat (2747) 15625), (mkRat (17513) 31250)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (425861) 500000)), ((mkRat (105291) 250000), (mkRat (798871) 1000000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmpppppppmmppStage0.check .bittt bittt_node_rmpppppppmmppStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) && (bittt_node_rmpppppppmmppEnd.check .bittt bittt_node_rmpppppppmmppEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rmpppppppmmppStage0_checked, bittt_node_rmpppppppmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
