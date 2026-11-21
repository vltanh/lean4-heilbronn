module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmmppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-5254011199) 28343750000)),
    .box (0, 3, 6) true ((mkRat (21046067651) 226750000000)),
    .box (0, 3, 9) true ((mkRat (-899426371) 7085937500)),
    .box (0, 4, 6) false ((mkRat (-5962543907) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-967658633) 200000000000)),
    .box (1, 5, 8) true ((mkRat (1188540001) 250000000000)),
    .box (1, 5, 9) true ((mkRat (45729101313) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-141772678497) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (1831945869) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-5439894187) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-3057395939343) 226750000000000)),
    .box (4, 5, 7) true ((mkRat (-19277815921) 250000000000)),
    .box (4, 5, 9) true ((mkRat (34875861813) 500000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (645828388163) 1000000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (16733337) 62500000)),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (38132112851) 45350000000))),
    (.floor (0, 3, 8) true, ((mkRat (80098281123) 226750000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (79101) 200000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (878873) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495285179) 500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (11988619361) 12500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (958478941) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (406564627) 500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (353095096519) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (672507152889) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (523076282927) 1000000000000)))], #[⟨.relation (.fan (0, 4, 7) 6), [46, 32, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (586479) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [46, 35, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (586479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [6, 1, 0, 10, 46], ⟨areaIndex (0, 1, 5), true, ((mkRat (11801) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 8⟩), [51, 43, 0, 13, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (91281) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [7, 11, 6, 16, 52], ⟨areaIndex (0, 5, 8), true, ((mkRat (124797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 8, 35, 7, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (11801) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [22, 13, 26, 7, 23, 55, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (2129) 20000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [24, 16, 35, 5, 25, 14, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (104221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [57, 6, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (5849) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (5849) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 58, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (290221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [54, 20, 9, 53, 8, 19, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (116687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [46, 31, 10, 6, 44, 61], ⟨areaIndex (3, 4, 5), false, ((mkRat (144489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [46, 32, 12, 59, 41, 42], ⟨areaIndex (0, 1, 6), false, ((mkRat (650261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [63, 57, 26, 23, 48, 50], ⟨areaIndex (4, 6, 8), false, ((mkRat (563091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [65, 39, 56, 33, 61, 28, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (31393) 250000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [6], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [62, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (302687) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 66, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (77893) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [35, 62, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (302687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 69, 35, 7, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (96707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 9⟩), [26, 38, 29, 36, 68], ⟨areaIndex (3, 6, 7), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [60, 13, 26, 7, 23, 55, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (53877) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (146877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 20, 9, 53, 69, 19, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (122989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [46, 71, 10, 6, 44, 70], ⟨areaIndex (3, 4, 5), false, ((mkRat (143971) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [77, 74, 26, 23, 48, 50], ⟨areaIndex (4, 6, 8), false, ((mkRat (35161) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [49, 36, 73, 26, 4, 6, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (148713) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [78, 39, 72, 33, 70, 73, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (133129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [76, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (308989) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 80, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (319129) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [35, 76, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (308989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 81, 35, 7, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (48659) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [75, 13, 26, 7, 23, 55, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (2697) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 85], ⟨areaIndex (3, 4, 5), true, ((mkRat (7347) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 20, 9, 53, 81, 19, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (12389) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [46, 83, 10, 6, 44, 82], ⟨areaIndex (3, 4, 5), false, ((mkRat (575151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [88, 85, 26, 23, 48, 50], ⟨areaIndex (4, 6, 8), false, ((mkRat (562393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [89, 39, 84, 33, 82, 73, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (134417) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [87, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (30989) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 90, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (320417) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [35, 87, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (30989) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 91, 35, 7, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (48703) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [86, 13, 26, 7, 23, 55, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (26973) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 95], ⟨areaIndex (3, 4, 5), true, ((mkRat (73473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 20, 9, 53, 91, 19, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (124019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [46, 93, 10, 6, 44, 92], ⟨areaIndex (3, 4, 5), false, ((mkRat (287513) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [98, 95, 26, 23, 48, 50], ⟨areaIndex (4, 6, 8), false, ((mkRat (281181) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [99, 39, 94, 33, 92, 73, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (26927) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [97, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (310019) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 100, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (64127) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [35, 97, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (310019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 101, 35, 7, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (48709) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [96, 13, 26, 7, 23, 55, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (53947) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 26, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (146947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 20, 9, 53, 101, 19, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (124037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [46, 103, 10, 6, 44, 102], ⟨areaIndex (3, 4, 5), false, ((mkRat (115001) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [108, 105, 26, 23, 48, 50], ⟨areaIndex (4, 6, 8), false, ((mkRat (562357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [109, 39, 104, 33, 102, 73, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (8417) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [107, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (310037) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 110, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (10021) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [35, 107, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (310037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 111, 35, 7, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (4871) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [112, 4, 46], ⟨areaIndex (0, 3, 7), true, ((mkRat (203033) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [114, 33, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (14171) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [64, 20, 9, 53, 111, 19, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (3101) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [46, 113, 10, 6, 4, 115], ⟨areaIndex (0, 3, 5), true, ((mkRat (264457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [46, 113, 10, 6, 44, 112], ⟨areaIndex (3, 4, 5), false, ((mkRat (575001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [119, 105, 26, 23, 48, 50], ⟨areaIndex (4, 6, 8), false, ((mkRat (140589) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [120, 39, 114, 33, 112, 73, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (134679) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [117, 6, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (7751) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 121, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (320679) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [35, 117, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (7751) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 40, 123, 16, 115, 114, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (133337) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 125, 114], ⟨areaIndex (3, 4, 8), true, ((mkRat (323757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [44, 106, 6, 118, 7, 126], ⟨areaIndex (4, 5, 8), true, ((mkRat (2363) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [120, 39, 114, 33, 123, 73, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (3367) 25000))⟩⟩]⟩,
   ⟨[⟨.endpoint 7 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 127 (4, 5, 8) true, [((mkRat (-2363) 10000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 116 (4, 6, 8) true, [((mkRat (-14171) 50000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 64 (0, 1, 6) false, [((mkRat (650261) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 128 (3, 7, 9) true, [((mkRat (-3367) 25000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 114 (4, 8, 9) false, [((mkRat (-4871) 50000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 35 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 125 (3, 8, 9) true, [((mkRat (-133337) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 26 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 79 (0, 4, 6) false, [((mkRat (-148713) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 51 (0, 4, 6) false, [((mkRat (586479) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 124 (4, 5, 7) true, [((mkRat (-7751) 25000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 27 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 3, 4) [6] false), [((mkRat (551) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [2, 3]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 6, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 9]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 6 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 122 (0, 4, 9) false, [((mkRat (-7751) 25000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 37 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩],
    [⟨0, 3, false, ((mkRat (261519) 1000000))⟩,
    ⟨0, 10, true, ((mkRat (759743) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (789647) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (488479) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (973509) 1000000))⟩,
    ⟨4, 1, true, ((mkRat (167273) 500000))⟩,
    ⟨5, 5, false, ((mkRat (174829) 250000))⟩,
    ⟨6, 7, false, ((mkRat (639357) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (205871) 250000))⟩,
    ⟨8, 12, false, ((mkRat (206147) 250000))⟩,
    ⟨9, 13, false, ((mkRat (219009) 250000))⟩,
    ⟨10, 13, false, ((mkRat (859887) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (32089) 40000))⟩,
    ⟨12, 7, true, ((mkRat (254527) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (339619) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (321097) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (188421) 250000))⟩,
    ⟨16, 5, false, ((mkRat (84419) 125000))⟩,
    ⟨17, 13, true, ((mkRat (473713) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (895133) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (670847) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (617653) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (603549) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (948) 3125))⟩,
    ⟨23, 3, true, ((mkRat (9553) 100000))⟩,
    ⟨24, 1, false, ((mkRat (446361) 500000))⟩,
    ⟨4, 1, true, ((mkRat (3373) 10000))⟩,
    ⟨10, 13, false, ((mkRat (859861) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (100179) 125000))⟩,
    ⟨12, 7, true, ((mkRat (137281) 500000))⟩,
    ⟨25, 4, true, ((mkRat (125443) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (85069) 250000))⟩,
    ⟨14, 6, true, ((mkRat (161827) 500000))⟩,
    ⟨15, 6, false, ((mkRat (744319) 1000000))⟩,
    ⟨26, 12, true, ((mkRat (355293) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (9493) 20000))⟩,
    ⟨27, 13, true, ((mkRat (242411) 500000))⟩,
    ⟨28, 2, false, ((mkRat (1603) 4000))⟩,
    ⟨29, 9, false, ((mkRat (866297) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (617001) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (60073) 100000))⟩,
    ⟨22, 4, false, ((mkRat (303189) 1000000))⟩,
    ⟨30, 10, false, ((mkRat (54901) 62500))⟩,
    ⟨31, 11, true, ((mkRat (70761) 100000))⟩,
    ⟨32, 2, true, ((mkRat (4167) 40000))⟩,
    ⟨0, 3, false, ((mkRat (260619) 1000000))⟩,
    ⟨0, 10, true, ((mkRat (761597) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (395029) 500000))⟩,
    ⟨24, 1, false, ((mkRat (892307) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (49427) 100000))⟩,
    ⟨2, 10, false, ((mkRat (877973) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (972791) 1000000))⟩,
    ⟨4, 1, true, ((mkRat (8499) 25000))⟩,
    ⟨10, 13, false, ((mkRat (429389) 500000))⟩,
    ⟨11, 12, false, ((mkRat (799307) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (279539) 1000000))⟩,
    ⟨25, 4, true, ((mkRat (62753) 500000))⟩,
    ⟨13, 5, true, ((mkRat (341033) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (32413) 100000))⟩,
    ⟨15, 6, false, ((mkRat (743041) 1000000))⟩,
    ⟨26, 12, true, ((mkRat (71271) 200000))⟩,
    ⟨27, 13, true, ((mkRat (48619) 100000))⟩,
    ⟨18, 8, true, ((mkRat (448633) 500000))⟩,
    ⟨29, 9, false, ((mkRat (10827) 12500))⟩,
    ⟨20, 5, false, ((mkRat (123131) 200000))⟩,
    ⟨21, 7, false, ((mkRat (600277) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (150607) 500000))⟩,
    ⟨30, 10, false, ((mkRat (877951) 1000000))⟩,
    ⟨31, 11, true, ((mkRat (709279) 1000000))⟩],
    [((mkRat (395029) 500000), (mkRat (972791) 1000000)), ((mkRat (8499) 25000), (mkRat (892307) 1000000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (260619) 1000000)), ((mkRat (62753) 500000), (mkRat (150607) 500000)), ((mkRat (341033) 1000000), (mkRat (123131) 200000)), ((mkRat (32413) 100000), (mkRat (743041) 1000000)), ((mkRat (279539) 1000000), (mkRat (600277) 1000000)), ((mkRat (448633) 500000), 1), ((mkRat (49427) 100000), (mkRat (10827) 12500)), ((mkRat (761597) 1000000), (mkRat (877951) 1000000)), ((mkRat (709279) 1000000), 1), ((mkRat (71271) 200000), (mkRat (799307) 1000000)), ((mkRat (48619) 100000), (mkRat (429389) 500000))]⟩⟩

def bittt_node_rmmppppmmmmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-440642979) 2000000000)),
    .box (0, 3, 6) true ((mkRat (72938723) 4000000000)),
    .box (0, 3, 9) true ((mkRat (-663470879) 4000000000)),
    .box (0, 4, 6) false ((mkRat (-167686408537) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-66270568209) 500000000000)),
    .box (1, 2, 9) true ((mkRat (43769270851) 500000000000)),
    .box (1, 3, 5) false ((mkRat (16097280981) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-33695197783) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-21698607177) 200000000000)),
    .box (1, 5, 9) true ((mkRat (29379914687) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (24749286281) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-42257265659) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-104605361259) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-34254771031) 200000000000)),
    .box (2, 5, 9) false ((mkRat (4257802289) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-3267433057) 20000000000)),
    .box (3, 5, 8) false ((mkRat (-164361749079) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (15723650577) 200000000000)),
    .box (3, 6, 8) false ((mkRat (-3171146793) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-255153317) 1250000000)),
    .box (4, 5, 9) true ((mkRat (1087142283) 200000000000)),
    .box (4, 6, 7) true ((mkRat (3496709451) 500000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (27681057469) 50000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (205371331043) 1000000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (123500942243) 500000000000)),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (395029) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (24789254837) 250000000000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (3582227743) 4000000000))),
    (.floor (0, 3, 8) true, ((mkRat (1429760547) 4000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (253527817629) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (972791) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (854062831241) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (3960192649) 4000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (36826425301) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (9527823869) 10000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (81019357713) 100000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (66635131059) 100000000000)))], #[⟨.relation (.fan (0, 4, 7) 6), [44, 31, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (580783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [44, 34, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (580783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 8⟩), [47, 41, 1, 14, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (10973) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [8, 12, 7, 17, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (126021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 9, 34, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (94973) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [23, 14, 27, 8, 24, 50, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (13877) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [25, 17, 34, 6, 26, 15, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (2627) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (110887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [52, 7, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (37127) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 53, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (7277) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [49, 21, 10, 2, 9, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (117631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [44, 30, 11, 7, 5, 54], ⟨areaIndex (0, 3, 5), true, ((mkRat (283889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [44, 31, 13, 55, 39, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (308863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 51, 17, 9, 54, 56, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (8177) 62500))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [7], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [57, 7, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (303631) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 60, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (9901) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 57, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (303631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [58, 1, 7, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (100881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 63, 34, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (97377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 9⟩), [27, 37, 28, 35, 62], ⟨areaIndex (3, 6, 7), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [64, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (129803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [59, 21, 10, 66, 63, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (12471) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [44, 65, 11, 7, 5, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (143791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 67, 17, 63, 69, 64, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (138717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [46, 35, 68, 27, 5, 7, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (306951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [70, 7, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (31071) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 72, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (324717) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 70, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (31071) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [71, 1, 7, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (101227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 74, 34, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (24517) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [75, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (267491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [59, 21, 10, 77, 74, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (7861) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [44, 76, 11, 7, 5, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (9011) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 78, 17, 74, 79, 75, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (140719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [80, 7, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (9743) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 82, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (326719) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 80, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (9743) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [81, 1, 7, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (1013) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 83, 34, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (24543) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [84, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (269493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [59, 21, 10, 86, 83, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (125937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [44, 85, 11, 7, 5, 88], ⟨areaIndex (0, 3, 5), true, ((mkRat (288547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 87, 17, 83, 88, 84, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [89, 7, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (311937) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 91, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (327213) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 89, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (311937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [90, 1, 7, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (50659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 92, 34, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (24547) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [93, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (269987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [59, 21, 10, 95, 92, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (125961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [44, 94, 11, 7, 5, 97], ⟨areaIndex (0, 3, 5), true, ((mkRat (57719) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 96, 17, 92, 97, 93, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [98, 7, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (311961) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 100, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (327333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [99, 1, 7, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (101323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 101, 34, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (9819) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [102, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (270107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [59, 21, 10, 103, 101, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (25193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 104, 17, 101, 105, 102, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (70681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [106, 7, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (62393) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 107, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (163681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 108, 34, 8, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (98191) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [109, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (33767) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 110, 17, 108, 111, 109, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 112, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (327369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [113, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (270143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 110, 17, 108, 114, 113, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141371) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 115, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (327371) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 38, 116, 17, 114, 110, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (18401) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 8 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 117 (3, 8, 9) true, [((mkRat (-18401) 125000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 7 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 11 (0, 5, 7) false, [((mkRat (-279) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 73 (0, 4, 6) false, [((mkRat (-306951) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 47 (0, 4, 6) false, [((mkRat (580783) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 108 (0, 4, 9) false, [((mkRat (-62393) 200000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 36 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 6, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 9]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 2, true, ((mkRat (3257) 31250))⟩,
    ⟨1, 3, false, ((mkRat (5187) 20000))⟩,
    ⟨1, 10, true, ((mkRat (761757) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (197619) 250000))⟩,
    ⟨3, 3, true, ((mkRat (95601) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (222999) 250000))⟩,
    ⟨5, 9, true, ((mkRat (494581) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (971547) 1000000))⟩,
    ⟨7, 1, true, ((mkRat (42611) 125000))⟩,
    ⟨8, 13, false, ((mkRat (858581) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (391811) 500000))⟩,
    ⟨10, 7, true, ((mkRat (140077) 500000))⟩,
    ⟨11, 4, true, ((mkRat (125603) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (1066) 3125))⟩,
    ⟨13, 6, true, ((mkRat (166867) 500000))⟩,
    ⟨14, 6, false, ((mkRat (147293) 200000))⟩,
    ⟨15, 12, true, ((mkRat (71689) 200000))⟩,
    ⟨16, 13, true, ((mkRat (60847) 125000))⟩,
    ⟨17, 2, false, ((mkRat (400703) 1000000))⟩,
    ⟨18, 8, true, ((mkRat (224569) 250000))⟩,
    ⟨19, 9, false, ((mkRat (216519) 250000))⟩,
    ⟨20, 5, false, ((mkRat (614793) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (11989) 20000))⟩,
    ⟨22, 4, false, ((mkRat (60151) 200000))⟩,
    ⟨23, 10, false, ((mkRat (87793) 100000))⟩,
    ⟨24, 11, true, ((mkRat (44333) 62500))⟩,
    ⟨0, 2, true, ((mkRat (5213) 50000))⟩,
    ⟨1, 3, false, ((mkRat (129651) 500000))⟩,
    ⟨1, 10, true, ((mkRat (190453) 250000))⟩,
    ⟨2, 0, true, ((mkRat (158099) 200000))⟩,
    ⟨3, 3, true, ((mkRat (95723) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (178369) 200000))⟩,
    ⟨5, 9, true, ((mkRat (494707) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (194301) 200000))⟩,
    ⟨7, 1, true, ((mkRat (341099) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (858247) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (78353) 100000))⟩,
    ⟨10, 7, true, ((mkRat (141003) 500000))⟩,
    ⟨11, 4, true, ((mkRat (125653) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (341161) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (66789) 200000))⟩,
    ⟨14, 6, false, ((mkRat (368111) 500000))⟩,
    ⟨15, 12, true, ((mkRat (2241) 6250))⟩,
    ⟨16, 13, true, ((mkRat (243427) 500000))⟩,
    ⟨17, 2, false, ((mkRat (200311) 500000))⟩,
    ⟨18, 8, true, ((mkRat (898343) 1000000))⟩,
    ⟨19, 9, false, ((mkRat (432967) 500000))⟩,
    ⟨20, 5, false, ((mkRat (153681) 250000))⟩,
    ⟨21, 7, false, ((mkRat (599319) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (300699) 1000000))⟩,
    ⟨23, 10, false, ((mkRat (877901) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (709383) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (52139) 500000))⟩,
    ⟨1, 3, false, ((mkRat (259241) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (47619) 62500))⟩,
    ⟨2, 0, true, ((mkRat (790521) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (111477) 125000))⟩,
    ⟨5, 9, true, ((mkRat (123719) 250000))⟩,
    ⟨6, 0, false, ((mkRat (194291) 200000))⟩,
    ⟨7, 1, true, ((mkRat (68243) 200000))⟩,
    ⟨8, 13, false, ((mkRat (214547) 250000))⟩,
    ⟨9, 12, false, ((mkRat (156701) 200000))⟩,
    ⟨10, 7, true, ((mkRat (282107) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (170591) 500000))⟩,
    ⟨13, 6, true, ((mkRat (66791) 200000))⟩,
    ⟨14, 6, false, ((mkRat (92019) 125000))⟩,
    ⟨16, 13, true, ((mkRat (60861) 125000))⟩,
    ⟨18, 8, true, ((mkRat (898429) 1000000))⟩,
    ⟨20, 5, false, ((mkRat (307333) 500000))⟩,
    ⟨21, 7, false, ((mkRat (599297) 1000000))⟩,
    ⟨22, 4, false, ((mkRat (300633) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (709393) 1000000))⟩],
    [((mkRat (790521) 1000000), (mkRat (194291) 200000)), ((mkRat (68243) 200000), (mkRat (111477) 125000)), ((mkRat (52139) 500000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (259241) 1000000)), ((mkRat (125653) 1000000), (mkRat (300633) 1000000)), ((mkRat (170591) 500000), (mkRat (307333) 500000)), ((mkRat (66791) 200000), (mkRat (92019) 125000)), ((mkRat (282107) 1000000), (mkRat (599297) 1000000)), ((mkRat (898429) 1000000), 1), ((mkRat (123719) 250000), (mkRat (432967) 500000)), ((mkRat (47619) 62500), (mkRat (877901) 1000000)), ((mkRat (709393) 1000000), 1), ((mkRat (2241) 6250), (mkRat (156701) 200000)), ((mkRat (60861) 125000), (mkRat (214547) 250000))]⟩⟩

def bittt_node_rmmppppmmmmmpppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-110370903137) 500000000000)),
    .box (0, 3, 6) true ((mkRat (800730409) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-17299865989) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-178592646423) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-34020621173) 250000000000)),
    .box (1, 2, 9) true ((mkRat (10477462359) 125000000000)),
    .box (1, 3, 5) false ((mkRat (30452291819) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-6911258851) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-13699359237) 125000000000)),
    .box (1, 5, 9) true ((mkRat (28227530889) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (1432452217) 31250000000)),
    .box (1, 6, 8) true ((mkRat (-268661847) 3125000000)),
    .box (2, 5, 7) false ((mkRat (-10509722239) 50000000000)),
    .box (2, 5, 8) false ((mkRat (-43080025281) 250000000000)),
    .box (2, 5, 9) false ((mkRat (4991802999) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-82453139249) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-164981227733) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (38482394869) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-4270611001) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-51451238741) 250000000000)),
    .box (4, 5, 9) true ((mkRat (1930873681) 500000000000)),
    .box (4, 6, 7) true ((mkRat (924677939) 500000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 7, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 2, ((2, 7, 9), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (138120836493) 250000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (204933527427) 1000000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (15177622903) 62500000000)),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true], ⟨[(.floor (0, 1, 3) false, ((mkRat (790521) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (99331335213) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (448071176049) 500000000000))),
    (.floor (0, 3, 8) true, ((mkRat (178843272789) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (50368193131) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (194291) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (170568263191) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (495009098503) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (28767192959) 31250000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (2564994001) 3125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (238157246163) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (809995773861) 1000000000000)))], #[⟨.relation (.fan (0, 4, 7) 5), [45, 6, 11], ⟨areaIndex (4, 5, 7), false, ((mkRat (580629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [45, 31, 13], ⟨areaIndex (0, 4, 6), false, ((mkRat (580629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [45, 34, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (580629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 8⟩), [48, 41, 1, 14, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (35053) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [8, 12, 6, 18, 49], ⟨areaIndex (0, 5, 8), true, ((mkRat (63027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 9, 34, 8, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (23747) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [22, 14, 26, 8, 23, 51, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (111033) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [24, 18, 34, 5, 25, 16, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (52567) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 7), [6, 27, 11, 23, 7, 26, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (47851) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (222513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [53, 6, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (297033) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 54, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (145567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 21, 10, 2, 9, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (58837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [44, 28, 15, 55, 16, 29, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (57037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [45, 30, 11, 6, 4, 56], ⟨areaIndex (0, 3, 5), true, ((mkRat (284179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [45, 31, 13, 57, 39, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (61669) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 52, 18, 9, 56, 58, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (16367) 125000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [6], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 3), [], ⟨areaIndex (5, 6, 9), false, ((mkRat (93) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [59, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (151837) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (150037) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 63, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (39617) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 59, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (151837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [61, 1, 6, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (50477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 66, 34, 8, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (97397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 9⟩), [26, 37, 28, 35, 65], ⟨areaIndex (3, 6, 7), true, ((mkRat (93) 800))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 7), [6, 72, 11, 23, 64, 26, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (48799) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [68, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (260449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [62, 21, 10, 70, 66, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (12477) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [44, 28, 15, 73, 67, 29, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (58231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [45, 69, 11, 6, 4, 74], ⟨areaIndex (0, 3, 5), true, ((mkRat (143941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 71, 18, 66, 74, 68, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (69423) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [75, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (31077) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 76], ⟨areaIndex (0, 7, 8), true, ((mkRat (151231) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 78, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (162423) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 75, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (31077) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [77, 1, 6, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (50651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 79, 34, 8, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (9809) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [81, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (268359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [62, 21, 10, 83, 79, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (1573) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [44, 28, 15, 73, 80, 29, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (29183) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [45, 82, 11, 6, 4, 85], ⟨areaIndex (0, 3, 5), true, ((mkRat (144327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 84, 18, 79, 85, 81, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (28171) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [86, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (1949) 6250))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 87], ⟨areaIndex (0, 7, 8), true, ((mkRat (75683) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 89, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (65371) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 86, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (1949) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [88, 1, 6, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (811) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 90, 34, 8, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (49097) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [92, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (8449) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [62, 21, 10, 94, 90, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (63001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [44, 28, 15, 73, 91, 29, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (116763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [45, 93, 11, 6, 4, 96], ⟨areaIndex (0, 3, 5), true, ((mkRat (288851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 95, 18, 90, 96, 92, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (17669) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [97, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (156001) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (302763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 100, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (40919) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [34, 97, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (156001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [99, 1, 6, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (101393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 101, 34, 8, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (9821) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [103, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (54173) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [62, 21, 10, 105, 101, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (63013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [44, 28, 15, 73, 102, 29, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (116767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [45, 104, 11, 6, 4, 107], ⟨areaIndex (0, 3, 5), true, ((mkRat (288899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 106, 18, 101, 107, 103, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (4421) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [108, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (156013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 14, 109], ⟨areaIndex (0, 7, 8), true, ((mkRat (302767) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 111, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (20467) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [110, 1, 6, 0, 42], ⟨areaIndex (0, 1, 5), true, ((mkRat (50699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 112, 34, 8, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (24553) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [114, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (54197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [62, 21, 10, 115, 112, 20, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (12603) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 116, 18, 112, 117, 114, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [118, 6, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (31203) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 119, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (327501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [33, 120, 34, 8, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (98213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [121, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (135507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 122, 18, 120, 123, 121, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (35377) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 124, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (81877) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [125, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (271021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 122, 18, 120, 126, 125, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (14151) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [25, 127, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (32751) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [128, 4, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (271023) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 3 false,
    .physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .physical ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .physical ⟨.endpoint 129 (0, 3, 7) true, [((mkRat (-271023) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 43 (0, 3, 8) true, [((mkRat (28767192959) 31250000000), []), (1, [2, 10]), (-1, [11])]⟩,
    .endpoint 10 false,
    .physical ⟨.endpoint 8 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 0 true,
    .endpoint 11 false,
    .physical ⟨.endpoint 46 (0, 4, 8) false, [((mkRat (809995773861) 1000000000000), []), (1, [3, 11]), (-1, [10])]⟩,
    .physical ⟨.endpoint 113 (0, 7, 8) true, [((mkRat (-302767) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    .endpoint 3 true,
    .endpoint 8 true,
    .physical ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 2 true,
    .physical ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .endpoint 10 true,
    .physical ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 3]), (-1, [3, 9]), (1, [8])]⟩,
    .endpoint 0 false,
    .physical ⟨.relation (.quad (0, 7, 8, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .endpoint 11 true,
    .physical ⟨.relation (.quad (0, 3, 7, 8) [6] false), [((mkRat (-449) 1000), []), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (1, 3, 7, 4) [9] true), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (1, 3, 8, 4) [9] false), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    .endpoint 9 true,
    .endpoint 1 false,
    .endpoint 2 false,
    .envelope ⟨[⟨1, (0, 1, 8), (0, 4, 8), false, false, 41, 8⟩], [((mkRat (-897) 1000), [.area (0, 1, 8) false]), ((mkRat (897) 1000), [.area (0, 1, 4) false])], some (.supportQuad (0, 8, 4, 1) [5, 9] true 2)⟩,
    .envelope ⟨[⟨1, (0, 4, 8), (0, 1, 8), false, false, 8, 41⟩], [((mkRat (-897) 1000), [.area (0, 4, 8) false]), ((mkRat (897) 1000), [.area (1, 4, 8) false])], some (.supportQuad (8, 0, 1, 4) [5, 9] false 2)⟩], [(1, [0, 1]), (1000, [2]), (8, [3, 1]), (5, [4, 5]), (93, [6, 7]), (68, [8, 9]), (123, [8, 10]), (3, [11, 5]), (40, [12, 13]), (75, [12, 14]), (117, [12, 7]), (13, [15, 16]), (143, [17, 18]), (64, [19, 20]), (22, [19, 14]), (40, [21, 1]), (35, [21, 22]), (75, [23, 5]), (5, [24, 9]), (27, [24, 7]), (38, [24, 10]), (22, [25, 5]), (17, [26, 5]), (3, [20, 20, 13]), (5, [20, 13, 27]), (8, [20, 13, 22]), (1, [9, 7, 10]), (1, [28, 16, 1]), (4, [16, 13, 10]), (3, [16, 14, 5]), (4, [16, 5, 7]), (2, [16, 14, 10]), (2, [29, 5, 22]), (2, [16, 18, 7]), (1, [1, 5, 22]), (5, [1, 10, 10]), (659, [30]), (36, [31, 14]), (107, [30, 29]), (373, [31, 22]), (32, [31, 18]), (45, [30, 20]), (30, [30, 27])]⟩⟩

def bittt_node_rmmppppmmmmmpppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]

def bittt_node_rmmppppmmmmmpppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmmpppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmmpppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmpppStage0Facts1 : List SFact := bittt_node_rmmppppmmmmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage0Facts0
theorem bittt_node_rmmppppmmmmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts0 bittt_node_rmmppppmmmmmpppStage0SignData1 = some bittt_node_rmmppppmmmmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmmpppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmpppStage0Facts2 : List SFact := bittt_node_rmmppppmmmmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage0Facts1
theorem bittt_node_rmmppppmmmmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts1 bittt_node_rmmppppmmmmmpppStage0SignData2 = some bittt_node_rmmppppmmmmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmmpppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmpppStage0Facts3 : List SFact := bittt_node_rmmppppmmmmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage0Facts2
theorem bittt_node_rmmppppmmmmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts2 bittt_node_rmmppppmmmmmpppStage0SignData3 = some bittt_node_rmmppppmmmmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmmpppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmpppStage0Facts4 : List SFact := bittt_node_rmmppppmmmmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage0Facts3
theorem bittt_node_rmmppppmmmmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts3 bittt_node_rmmppppmmmmmpppStage0SignData4 = some bittt_node_rmmppppmmmmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmmpppStage0.signs.drop 32).take 7
def bittt_node_rmmppppmmmmmpppStage0Facts5 : List SFact := bittt_node_rmmppppmmmmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage0Facts4
theorem bittt_node_rmmppppmmmmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts4 bittt_node_rmmppppmmmmmpppStage0SignData5 = some bittt_node_rmmppppmmmmmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts0 bittt_node_rmmppppmmmmmpppStage0.signs = some bittt_node_rmmppppmmmmmpppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmpppStage0SignData1 ++ (bittt_node_rmmppppmmmmmpppStage0SignData2 ++ (bittt_node_rmmppppmmmmmpppStage0SignData3 ++ (bittt_node_rmmppppmmmmmpppStage0SignData4 ++ (bittt_node_rmmppppmmmmmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts0 steps = some bittt_node_rmmppppmmmmmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppStage0Signs4_checked (bittt_node_rmmppppmmmmmpppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Seeds_checked : bittt_node_rmmppppmmmmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppStage0Seeds0_checked, bittt_node_rmmppppmmmmmpppStage0Seeds1_checked, bittt_node_rmmppppmmmmmpppStage0Seeds2_checked, bittt_node_rmmppppmmmmmpppStage0Seeds3_checked, bittt_node_rmmppppmmmmmpppStage0Seeds4_checked, bittt_node_rmmppppmmmmmpppStage0Seeds5_checked, bittt_node_rmmppppmmmmmpppStage0Seeds6_checked]

def bittt_node_rmmppppmmmmmpppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (38132112851) 45350000000))⟩,
    ⟨38, true, ((mkRat (80098281123) 226750000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (79101) 200000))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (878873) 1000000))⟩,
    ⟨34, false, ((mkRat (495285179) 500000000))⟩,
    ⟨38, false, ((mkRat (11988619361) 12500000000))⟩,
    ⟨47, false, ((mkRat (958478941) 1000000000))⟩,
    ⟨48, false, ((mkRat (406564627) 500000000))⟩,
    ⟨348, false, ((mkRat (353095096519) 500000000000))⟩,
    ⟨357, false, ((mkRat (672507152889) 1000000000000))⟩,
    ⟨458, false, ((mkRat (523076282927) 1000000000000))⟩,
    ⟨46, false, ((mkRat (586479) 1000000))⟩,
    ⟨49, false, ((mkRat (586479) 1000000))⟩,
    ⟨15, true, ((mkRat (11801) 125000))⟩,
    ⟨16, false, ((mkRat (91281) 125000))⟩,
    ⟨58, true, ((mkRat (124797) 1000000))⟩,
    ⟨489, true, ((mkRat (11801) 125000))⟩,
    ⟨456, true, ((mkRat (2129) 20000))⟩,
    ⟨379, true, ((mkRat (104221) 1000000))⟩,
    ⟨46, true, ((mkRat (5849) 20000))⟩,
    ⟨345, true, ((mkRat (5849) 20000))⟩,
    ⟨347, true, ((mkRat (290221) 1000000))⟩,
    ⟨459, true, ((mkRat (116687) 1000000))⟩,
    ⟨345, false, ((mkRat (144489) 250000))⟩,
    ⟨16, false, ((mkRat (650261) 1000000))⟩,
    ⟨468, false, ((mkRat (563091) 1000000))⟩,
    ⟨379, true, ((mkRat (31393) 250000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨49, true, ((mkRat (302687) 1000000))⟩,
    ⟨347, true, ((mkRat (77893) 250000))⟩,
    ⟨457, true, ((mkRat (302687) 1000000))⟩,
    ⟨489, true, ((mkRat (96707) 1000000))⟩,
    ⟨367, true, ((mkRat (93) 800))⟩,
    ⟨456, true, ((mkRat (53877) 500000))⟩,
    ⟨345, true, ((mkRat (146877) 500000))⟩,
    ⟨459, true, ((mkRat (122989) 1000000))⟩,
    ⟨345, false, ((mkRat (143971) 250000))⟩,
    ⟨468, false, ((mkRat (35161) 62500))⟩,
    ⟨46, true, ((mkRat (148713) 500000))⟩,
    ⟨379, true, ((mkRat (133129) 1000000))⟩,
    ⟨49, true, ((mkRat (308989) 1000000))⟩,
    ⟨347, true, ((mkRat (319129) 1000000))⟩,
    ⟨457, true, ((mkRat (308989) 1000000))⟩,
    ⟨489, true, ((mkRat (48659) 500000))⟩,
    ⟨456, true, ((mkRat (2697) 25000))⟩,
    ⟨345, true, ((mkRat (7347) 25000))⟩,
    ⟨459, true, ((mkRat (12389) 100000))⟩,
    ⟨345, false, ((mkRat (575151) 1000000))⟩,
    ⟨468, false, ((mkRat (562393) 1000000))⟩,
    ⟨379, true, ((mkRat (134417) 1000000))⟩,
    ⟨49, true, ((mkRat (30989) 100000))⟩,
    ⟨347, true, ((mkRat (320417) 1000000))⟩,
    ⟨457, true, ((mkRat (30989) 100000))⟩,
    ⟨489, true, ((mkRat (48703) 500000))⟩,
    ⟨456, true, ((mkRat (26973) 250000))⟩,
    ⟨345, true, ((mkRat (73473) 250000))⟩,
    ⟨459, true, ((mkRat (124019) 1000000))⟩,
    ⟨345, false, ((mkRat (287513) 500000))⟩,
    ⟨468, false, ((mkRat (281181) 500000))⟩,
    ⟨379, true, ((mkRat (26927) 200000))⟩,
    ⟨49, true, ((mkRat (310019) 1000000))⟩,
    ⟨347, true, ((mkRat (64127) 200000))⟩,
    ⟨457, true, ((mkRat (310019) 1000000))⟩,
    ⟨489, true, ((mkRat (48709) 500000))⟩,
    ⟨456, true, ((mkRat (53947) 500000))⟩,
    ⟨345, true, ((mkRat (146947) 500000))⟩,
    ⟨459, true, ((mkRat (124037) 1000000))⟩,
    ⟨345, false, ((mkRat (115001) 200000))⟩,
    ⟨468, false, ((mkRat (562357) 1000000))⟩,
    ⟨379, true, ((mkRat (8417) 62500))⟩,
    ⟨49, true, ((mkRat (310037) 1000000))⟩,
    ⟨347, true, ((mkRat (10021) 31250))⟩,
    ⟨457, true, ((mkRat (310037) 1000000))⟩,
    ⟨489, true, ((mkRat (4871) 50000))⟩,
    ⟨37, true, ((mkRat (203033) 1000000))⟩,
    ⟨468, true, ((mkRat (14171) 50000))⟩,
    ⟨459, true, ((mkRat (3101) 25000))⟩,
    ⟨35, true, ((mkRat (264457) 1000000))⟩,
    ⟨345, false, ((mkRat (575001) 1000000))⟩,
    ⟨468, false, ((mkRat (140589) 250000))⟩,
    ⟨379, true, ((mkRat (134679) 1000000))⟩,
    ⟨49, true, ((mkRat (7751) 25000))⟩,
    ⟨347, true, ((mkRat (320679) 1000000))⟩,
    ⟨457, true, ((mkRat (7751) 25000))⟩,
    ⟨389, true, ((mkRat (133337) 1000000))⟩,
    ⟨348, true, ((mkRat (323757) 1000000))⟩,
    ⟨458, true, ((mkRat (2363) 10000))⟩,
    ⟨379, true, ((mkRat (3367) 25000))⟩]
theorem bittt_node_rmmppppmmmmmpppStage0Records_eq : bittt_node_rmmppppmmmmmpppStage0Records = bittt_node_rmmppppmmmmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmpppStage0Area0_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Area1_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Area2_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Area3_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Area4_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Area5_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Area6_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records (72,6) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Area_checked :
    bittt_node_rmmppppmmmmmpppStage0.area.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 6)] bittt_node_rmmppppmmmmmpppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppStage0Area0_checked, bittt_node_rmmppppmmmmmpppStage0Area1_checked, bittt_node_rmmppppmmmmmpppStage0Area2_checked, bittt_node_rmmppppmmmmmpppStage0Area3_checked, bittt_node_rmmppppmmmmmpppStage0Area4_checked, bittt_node_rmmppppmmmmmpppStage0Area5_checked, bittt_node_rmmppppmmmmmpppStage0Area6_checked]

theorem bittt_node_rmmppppmmmmmpppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Factors_checked : bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppStage0Factors0_checked, bittt_node_rmmppppmmmmmpppStage0Factors1_checked, bittt_node_rmmppppmmmmmpppStage0Factors2_checked, bittt_node_rmmppppmmmmmpppStage0Factors3_checked, bittt_node_rmmppppmmmmmpppStage0Factors4_checked]

def bittt_node_rmmppppmmmmmpppStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox1 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (261519) 1000000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (869183) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0CutData1 = some bittt_node_rmmppppmmmmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox2 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (167273) 500000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (261519) 1000000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (174829) 250000)), ((mkRat (64099) 200000), (mkRat (205871) 250000)), ((mkRat (9927) 40000), (mkRat (639357) 1000000)), ((mkRat (864943) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (869183) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (206147) 250000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox1 bittt_node_rmmppppmmmmmpppStage0CutData2 = some bittt_node_rmmppppmmmmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox3 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (167273) 500000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (261519) 1000000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (339619) 1000000), (mkRat (174829) 250000)), ((mkRat (64099) 200000), (mkRat (205871) 250000)), ((mkRat (254527) 1000000), (mkRat (639357) 1000000)), ((mkRat (864943) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (869183) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (32089) 40000)), ((mkRat (467831) 1000000), (mkRat (859887) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox2 bittt_node_rmmppppmmmmmpppStage0CutData3 = some bittt_node_rmmppppmmmmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox4 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (167273) 500000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (261519) 1000000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (339619) 1000000), (mkRat (84419) 125000)), ((mkRat (321097) 1000000), (mkRat (188421) 250000)), ((mkRat (254527) 1000000), (mkRat (639357) 1000000)), ((mkRat (895133) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (869183) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (32089) 40000)), ((mkRat (473713) 1000000), (mkRat (859887) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox3 bittt_node_rmmppppmmmmmpppStage0CutData4 = some bittt_node_rmmppppmmmmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox5 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (167273) 500000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (9553) 100000), (mkRat (261519) 1000000)), ((mkRat (124099) 1000000), (mkRat (948) 3125)), ((mkRat (339619) 1000000), (mkRat (617653) 1000000)), ((mkRat (321097) 1000000), (mkRat (188421) 250000)), ((mkRat (254527) 1000000), (mkRat (603549) 1000000)), ((mkRat (895133) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (869183) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (32089) 40000)), ((mkRat (473713) 1000000), (mkRat (859887) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox4 bittt_node_rmmppppmmmmmpppStage0CutData5 = some bittt_node_rmmppppmmmmmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox6 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (3373) 10000), (mkRat (446361) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (9553) 100000), (mkRat (261519) 1000000)), ((mkRat (124099) 1000000), (mkRat (948) 3125)), ((mkRat (339619) 1000000), (mkRat (617653) 1000000)), ((mkRat (321097) 1000000), (mkRat (188421) 250000)), ((mkRat (137281) 500000), (mkRat (603549) 1000000)), ((mkRat (895133) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (869183) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (100179) 125000)), ((mkRat (473713) 1000000), (mkRat (859861) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox5 bittt_node_rmmppppmmmmmpppStage0CutData6 = some bittt_node_rmmppppmmmmmpppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox7 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (3373) 10000), (mkRat (446361) 500000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (9553) 100000), (mkRat (261519) 1000000)), ((mkRat (125443) 1000000), (mkRat (948) 3125)), ((mkRat (85069) 250000), (mkRat (617653) 1000000)), ((mkRat (161827) 500000), (mkRat (744319) 1000000)), ((mkRat (137281) 500000), (mkRat (603549) 1000000)), ((mkRat (895133) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (869183) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (355293) 1000000), (mkRat (100179) 125000)), ((mkRat (473713) 1000000), (mkRat (859861) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox6 bittt_node_rmmppppmmmmmpppStage0CutData7 = some bittt_node_rmmppppmmmmmpppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox8 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (3373) 10000), (mkRat (446361) 500000)), ((mkRat (50697) 500000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (261519) 1000000)), ((mkRat (125443) 1000000), (mkRat (948) 3125)), ((mkRat (85069) 250000), (mkRat (617001) 1000000)), ((mkRat (161827) 500000), (mkRat (744319) 1000000)), ((mkRat (137281) 500000), (mkRat (603549) 1000000)), ((mkRat (895133) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (866297) 1000000)), ((mkRat (759743) 1000000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (355293) 1000000), (mkRat (100179) 125000)), ((mkRat (242411) 500000), (mkRat (859861) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox7 bittt_node_rmmppppmmmmmpppStage0CutData8 = some bittt_node_rmmppppmmmmmpppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox9 : Box := [((mkRat (789647) 1000000), (mkRat (973509) 1000000)), ((mkRat (3373) 10000), (mkRat (446361) 500000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (261519) 1000000)), ((mkRat (125443) 1000000), (mkRat (303189) 1000000)), ((mkRat (85069) 250000), (mkRat (617001) 1000000)), ((mkRat (161827) 500000), (mkRat (744319) 1000000)), ((mkRat (137281) 500000), (mkRat (60073) 100000)), ((mkRat (895133) 1000000), 1), ((mkRat (488479) 1000000), (mkRat (866297) 1000000)), ((mkRat (759743) 1000000), (mkRat (54901) 62500)), ((mkRat (70761) 100000), 1), ((mkRat (355293) 1000000), (mkRat (100179) 125000)), ((mkRat (242411) 500000), (mkRat (859861) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox8 bittt_node_rmmppppmmmmmpppStage0CutData9 = some bittt_node_rmmppppmmmmmpppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox10 : Box := [((mkRat (395029) 500000), (mkRat (973509) 1000000)), ((mkRat (3373) 10000), (mkRat (892307) 1000000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (260619) 1000000)), ((mkRat (125443) 1000000), (mkRat (303189) 1000000)), ((mkRat (85069) 250000), (mkRat (617001) 1000000)), ((mkRat (161827) 500000), (mkRat (744319) 1000000)), ((mkRat (137281) 500000), (mkRat (60073) 100000)), ((mkRat (895133) 1000000), 1), ((mkRat (49427) 100000), (mkRat (866297) 1000000)), ((mkRat (761597) 1000000), (mkRat (54901) 62500)), ((mkRat (70761) 100000), 1), ((mkRat (355293) 1000000), (mkRat (100179) 125000)), ((mkRat (242411) 500000), (mkRat (859861) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox9 bittt_node_rmmppppmmmmmpppStage0CutData10 = some bittt_node_rmmppppmmmmmpppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox11 : Box := [((mkRat (395029) 500000), (mkRat (972791) 1000000)), ((mkRat (8499) 25000), (mkRat (892307) 1000000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (260619) 1000000)), ((mkRat (125443) 1000000), (mkRat (303189) 1000000)), ((mkRat (85069) 250000), (mkRat (617001) 1000000)), ((mkRat (161827) 500000), (mkRat (744319) 1000000)), ((mkRat (137281) 500000), (mkRat (60073) 100000)), ((mkRat (895133) 1000000), 1), ((mkRat (49427) 100000), (mkRat (866297) 1000000)), ((mkRat (761597) 1000000), (mkRat (877973) 1000000)), ((mkRat (70761) 100000), 1), ((mkRat (355293) 1000000), (mkRat (799307) 1000000)), ((mkRat (242411) 500000), (mkRat (429389) 500000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox10 bittt_node_rmmppppmmmmmpppStage0CutData11 = some bittt_node_rmmppppmmmmmpppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox12 : Box := [((mkRat (395029) 500000), (mkRat (972791) 1000000)), ((mkRat (8499) 25000), (mkRat (892307) 1000000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (260619) 1000000)), ((mkRat (62753) 500000), (mkRat (303189) 1000000)), ((mkRat (341033) 1000000), (mkRat (617001) 1000000)), ((mkRat (32413) 100000), (mkRat (743041) 1000000)), ((mkRat (279539) 1000000), (mkRat (60073) 100000)), ((mkRat (895133) 1000000), 1), ((mkRat (49427) 100000), (mkRat (866297) 1000000)), ((mkRat (761597) 1000000), (mkRat (877973) 1000000)), ((mkRat (70761) 100000), 1), ((mkRat (355293) 1000000), (mkRat (799307) 1000000)), ((mkRat (242411) 500000), (mkRat (429389) 500000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox11 bittt_node_rmmppppmmmmmpppStage0CutData12 = some bittt_node_rmmppppmmmmmpppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmmpppStage0CutBox13 : Box := [((mkRat (395029) 500000), (mkRat (972791) 1000000)), ((mkRat (8499) 25000), (mkRat (892307) 1000000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (260619) 1000000)), ((mkRat (62753) 500000), (mkRat (303189) 1000000)), ((mkRat (341033) 1000000), (mkRat (123131) 200000)), ((mkRat (32413) 100000), (mkRat (743041) 1000000)), ((mkRat (279539) 1000000), (mkRat (60073) 100000)), ((mkRat (448633) 500000), 1), ((mkRat (49427) 100000), (mkRat (10827) 12500)), ((mkRat (761597) 1000000), (mkRat (877973) 1000000)), ((mkRat (70761) 100000), 1), ((mkRat (71271) 200000), (mkRat (799307) 1000000)), ((mkRat (48619) 100000), (mkRat (429389) 500000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox12 bittt_node_rmmppppmmmmmpppStage0CutData13 = some bittt_node_rmmppppmmmmmpppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage0CutData14 : List Cut := (bittt_node_rmmppppmmmmmpppStage0.coordinate.updates.drop 65).take 4
def bittt_node_rmmppppmmmmmpppStage0CutBox14 : Box := [((mkRat (395029) 500000), (mkRat (972791) 1000000)), ((mkRat (8499) 25000), (mkRat (892307) 1000000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (260619) 1000000)), ((mkRat (62753) 500000), (mkRat (150607) 500000)), ((mkRat (341033) 1000000), (mkRat (123131) 200000)), ((mkRat (32413) 100000), (mkRat (743041) 1000000)), ((mkRat (279539) 1000000), (mkRat (600277) 1000000)), ((mkRat (448633) 500000), 1), ((mkRat (49427) 100000), (mkRat (10827) 12500)), ((mkRat (761597) 1000000), (mkRat (877951) 1000000)), ((mkRat (709279) 1000000), 1), ((mkRat (71271) 200000), (mkRat (799307) 1000000)), ((mkRat (48619) 100000), (mkRat (429389) 500000))]
theorem bittt_node_rmmppppmmmmmpppStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0CutBox13 bittt_node_rmmppppmmmmmpppStage0CutData14 = some bittt_node_rmmppppmmmmmpppStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0.coordinate.updates = some bittt_node_rmmppppmmmmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmpppStage0CutData1 ++ (bittt_node_rmmppppmmmmmpppStage0CutData2 ++ (bittt_node_rmmppppmmmmmpppStage0CutData3 ++ (bittt_node_rmmppppmmmmmpppStage0CutData4 ++ (bittt_node_rmmppppmmmmmpppStage0CutData5 ++ (bittt_node_rmmppppmmmmmpppStage0CutData6 ++ (bittt_node_rmmppppmmmmmpppStage0CutData7 ++ (bittt_node_rmmppppmmmmmpppStage0CutData8 ++ (bittt_node_rmmppppmmmmmpppStage0CutData9 ++ (bittt_node_rmmppppmmmmmpppStage0CutData10 ++ (bittt_node_rmmppppmmmmmpppStage0CutData11 ++ (bittt_node_rmmppppmmmmmpppStage0CutData12 ++ (bittt_node_rmmppppmmmmmpppStage0CutData13 ++ (bittt_node_rmmppppmmmmmpppStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmpppStage0CutBox14 = bittt_node_rmmppppmmmmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0Input updates = some bittt_node_rmmppppmmmmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage0Cut13_checked (bittt_node_rmmppppmmmmmpppStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmmppppmmmmmpppStage0Coordinate_checked :
    bittt_node_rmmppppmmmmmpppStage0.coordinate.check .bittt bittt_node_rmmppppmmmmmpppStage0Input bittt_node_rmmppppmmmmmpppStage0Facts5 bittt_node_rmmppppmmmmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmpppStage0Factors_checked bittt_node_rmmppppmmmmmpppStage0Cuts_checked

theorem bittt_node_rmmppppmmmmmpppStage0_checked : bittt_node_rmmppppmmmmmpppStage0.check .bittt bittt_node_rmmppppmmmmmpppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmpppStage0Signs_checked bittt_node_rmmppppmmmmmpppStage0Area_checked (bittt_node_rmmppppmmmmmpppStage0Records_eq ▸ bittt_node_rmmppppmmmmmpppStage0Coordinate_checked)

def bittt_node_rmmppppmmmmmpppStage1Input : Box := [((mkRat (395029) 500000), (mkRat (972791) 1000000)), ((mkRat (8499) 25000), (mkRat (892307) 1000000)), ((mkRat (4167) 40000), (mkRat (1603) 4000)), ((mkRat (9553) 100000), (mkRat (260619) 1000000)), ((mkRat (62753) 500000), (mkRat (150607) 500000)), ((mkRat (341033) 1000000), (mkRat (123131) 200000)), ((mkRat (32413) 100000), (mkRat (743041) 1000000)), ((mkRat (279539) 1000000), (mkRat (600277) 1000000)), ((mkRat (448633) 500000), 1), ((mkRat (49427) 100000), (mkRat (10827) 12500)), ((mkRat (761597) 1000000), (mkRat (877951) 1000000)), ((mkRat (709279) 1000000), 1), ((mkRat (71271) 200000), (mkRat (799307) 1000000)), ((mkRat (48619) 100000), (mkRat (429389) 500000))]

def bittt_node_rmmppppmmmmmpppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmmpppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmmpppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmpppStage1Facts1 : List SFact := bittt_node_rmmppppmmmmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage1Facts0
theorem bittt_node_rmmppppmmmmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts0 bittt_node_rmmppppmmmmmpppStage1SignData1 = some bittt_node_rmmppppmmmmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmmpppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmpppStage1Facts2 : List SFact := bittt_node_rmmppppmmmmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage1Facts1
theorem bittt_node_rmmppppmmmmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts1 bittt_node_rmmppppmmmmmpppStage1SignData2 = some bittt_node_rmmppppmmmmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmmpppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmpppStage1Facts3 : List SFact := bittt_node_rmmppppmmmmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage1Facts2
theorem bittt_node_rmmppppmmmmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts2 bittt_node_rmmppppmmmmmpppStage1SignData3 = some bittt_node_rmmppppmmmmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmmpppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmpppStage1Facts4 : List SFact := bittt_node_rmmppppmmmmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage1Facts3
theorem bittt_node_rmmppppmmmmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts3 bittt_node_rmmppppmmmmmpppStage1SignData4 = some bittt_node_rmmppppmmmmmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmmpppStage1.signs.drop 32).take 7
def bittt_node_rmmppppmmmmmpppStage1Facts5 : List SFact := bittt_node_rmmppppmmmmmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppStage1Facts4
theorem bittt_node_rmmppppmmmmmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts4 bittt_node_rmmppppmmmmmpppStage1SignData5 = some bittt_node_rmmppppmmmmmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts0 bittt_node_rmmppppmmmmmpppStage1.signs = some bittt_node_rmmppppmmmmmpppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmmpppStage1SignData1 ++ (bittt_node_rmmppppmmmmmpppStage1SignData2 ++ (bittt_node_rmmppppmmmmmpppStage1SignData3 ++ (bittt_node_rmmppppmmmmmpppStage1SignData4 ++ (bittt_node_rmmppppmmmmmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts0 steps = some bittt_node_rmmppppmmmmmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppStage1Signs4_checked (bittt_node_rmmppppmmmmmpppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Seeds_checked : bittt_node_rmmppppmmmmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppStage1Seeds0_checked, bittt_node_rmmppppmmmmmpppStage1Seeds1_checked, bittt_node_rmmppppmmmmmpppStage1Seeds2_checked, bittt_node_rmmppppmmmmmpppStage1Seeds3_checked, bittt_node_rmmppppmmmmmpppStage1Seeds4_checked, bittt_node_rmmppppmmmmmpppStage1Seeds5_checked]

def bittt_node_rmmppppmmmmmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (395029) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (24789254837) 250000000000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (3582227743) 4000000000))⟩,
    ⟨38, true, ((mkRat (1429760547) 4000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (253527817629) 1000000000000))⟩,
    ⟨17, false, ((mkRat (972791) 1000000))⟩,
    ⟨18, false, ((mkRat (854062831241) 1000000000000))⟩,
    ⟨34, false, ((mkRat (3960192649) 4000000000))⟩,
    ⟨38, false, ((mkRat (36826425301) 40000000000))⟩,
    ⟨47, false, ((mkRat (9527823869) 10000000000))⟩,
    ⟨48, false, ((mkRat (81019357713) 100000000000))⟩,
    ⟨357, false, ((mkRat (66635131059) 100000000000))⟩,
    ⟨46, false, ((mkRat (580783) 1000000))⟩,
    ⟨49, false, ((mkRat (580783) 1000000))⟩,
    ⟨16, false, ((mkRat (10973) 15625))⟩,
    ⟨58, true, ((mkRat (126021) 1000000))⟩,
    ⟨489, true, ((mkRat (94973) 1000000))⟩,
    ⟨456, true, ((mkRat (13877) 125000))⟩,
    ⟨379, true, ((mkRat (2627) 25000))⟩,
    ⟨37, true, ((mkRat (110887) 500000))⟩,
    ⟨46, true, ((mkRat (37127) 125000))⟩,
    ⟨347, true, ((mkRat (7277) 25000))⟩,
    ⟨459, true, ((mkRat (117631) 1000000))⟩,
    ⟨35, true, ((mkRat (283889) 1000000))⟩,
    ⟨16, false, ((mkRat (308863) 500000))⟩,
    ⟨379, true, ((mkRat (8177) 62500))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨49, true, ((mkRat (303631) 1000000))⟩,
    ⟨347, true, ((mkRat (9901) 31250))⟩,
    ⟨457, true, ((mkRat (303631) 1000000))⟩,
    ⟨15, true, ((mkRat (100881) 1000000))⟩,
    ⟨489, true, ((mkRat (97377) 1000000))⟩,
    ⟨367, true, ((mkRat (93) 800))⟩,
    ⟨37, true, ((mkRat (129803) 500000))⟩,
    ⟨459, true, ((mkRat (12471) 100000))⟩,
    ⟨35, true, ((mkRat (143791) 500000))⟩,
    ⟨379, true, ((mkRat (138717) 1000000))⟩,
    ⟨46, true, ((mkRat (306951) 1000000))⟩,
    ⟨49, true, ((mkRat (31071) 100000))⟩,
    ⟨347, true, ((mkRat (324717) 1000000))⟩,
    ⟨457, true, ((mkRat (31071) 100000))⟩,
    ⟨15, true, ((mkRat (101227) 1000000))⟩,
    ⟨489, true, ((mkRat (24517) 250000))⟩,
    ⟨37, true, ((mkRat (267491) 1000000))⟩,
    ⟨459, true, ((mkRat (7861) 62500))⟩,
    ⟨35, true, ((mkRat (9011) 31250))⟩,
    ⟨379, true, ((mkRat (140719) 1000000))⟩,
    ⟨49, true, ((mkRat (9743) 31250))⟩,
    ⟨347, true, ((mkRat (326719) 1000000))⟩,
    ⟨457, true, ((mkRat (9743) 31250))⟩,
    ⟨15, true, ((mkRat (1013) 10000))⟩,
    ⟨489, true, ((mkRat (24543) 250000))⟩,
    ⟨37, true, ((mkRat (269493) 1000000))⟩,
    ⟨459, true, ((mkRat (125937) 1000000))⟩,
    ⟨35, true, ((mkRat (288547) 1000000))⟩,
    ⟨379, true, ((mkRat (141213) 1000000))⟩,
    ⟨49, true, ((mkRat (311937) 1000000))⟩,
    ⟨347, true, ((mkRat (327213) 1000000))⟩,
    ⟨457, true, ((mkRat (311937) 1000000))⟩,
    ⟨15, true, ((mkRat (50659) 500000))⟩,
    ⟨489, true, ((mkRat (24547) 250000))⟩,
    ⟨37, true, ((mkRat (269987) 1000000))⟩,
    ⟨459, true, ((mkRat (125961) 1000000))⟩,
    ⟨35, true, ((mkRat (57719) 200000))⟩,
    ⟨379, true, ((mkRat (141333) 1000000))⟩,
    ⟨49, true, ((mkRat (311961) 1000000))⟩,
    ⟨347, true, ((mkRat (327333) 1000000))⟩,
    ⟨15, true, ((mkRat (101323) 1000000))⟩,
    ⟨489, true, ((mkRat (9819) 100000))⟩,
    ⟨37, true, ((mkRat (270107) 1000000))⟩,
    ⟨459, true, ((mkRat (25193) 200000))⟩,
    ⟨379, true, ((mkRat (70681) 500000))⟩,
    ⟨49, true, ((mkRat (62393) 200000))⟩,
    ⟨347, true, ((mkRat (163681) 500000))⟩,
    ⟨489, true, ((mkRat (98191) 1000000))⟩,
    ⟨37, true, ((mkRat (33767) 125000))⟩,
    ⟨379, true, ((mkRat (141369) 1000000))⟩,
    ⟨347, true, ((mkRat (327369) 1000000))⟩,
    ⟨37, true, ((mkRat (270143) 1000000))⟩,
    ⟨379, true, ((mkRat (141371) 1000000))⟩,
    ⟨347, true, ((mkRat (327371) 1000000))⟩,
    ⟨389, true, ((mkRat (18401) 125000))⟩]
theorem bittt_node_rmmppppmmmmmpppStage1Records_eq : bittt_node_rmmppppmmmmmpppStage1Records = bittt_node_rmmppppmmmmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmpppStage1Area0_checked :
    bittt_node_rmmppppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Area1_checked :
    bittt_node_rmmppppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Area2_checked :
    bittt_node_rmmppppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Area3_checked :
    bittt_node_rmmppppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Area4_checked :
    bittt_node_rmmppppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Area5_checked :
    bittt_node_rmmppppmmmmmpppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records (60,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Area_checked :
    bittt_node_rmmppppmmmmmpppStage1.area.check .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 11)] bittt_node_rmmppppmmmmmpppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppStage1Area0_checked, bittt_node_rmmppppmmmmmpppStage1Area1_checked, bittt_node_rmmppppmmmmmpppStage1Area2_checked, bittt_node_rmmppppmmmmmpppStage1Area3_checked, bittt_node_rmmppppmmmmmpppStage1Area4_checked, bittt_node_rmmppppmmmmmpppStage1Area5_checked]

theorem bittt_node_rmmppppmmmmmpppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmmpppStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Factors_checked : bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppStage1Factors0_checked, bittt_node_rmmppppmmmmmpppStage1Factors1_checked, bittt_node_rmmppppmmmmmpppStage1Factors2_checked, bittt_node_rmmppppmmmmmpppStage1Factors3_checked]

def bittt_node_rmmppppmmmmmpppStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox1 : Box := [((mkRat (197619) 250000), (mkRat (972791) 1000000)), ((mkRat (8499) 25000), (mkRat (892307) 1000000)), ((mkRat (3257) 31250), (mkRat (1603) 4000)), ((mkRat (95601) 1000000), (mkRat (5187) 20000)), ((mkRat (62753) 500000), (mkRat (150607) 500000)), ((mkRat (341033) 1000000), (mkRat (123131) 200000)), ((mkRat (32413) 100000), (mkRat (743041) 1000000)), ((mkRat (279539) 1000000), (mkRat (600277) 1000000)), ((mkRat (448633) 500000), 1), ((mkRat (49427) 100000), (mkRat (10827) 12500)), ((mkRat (761757) 1000000), (mkRat (877951) 1000000)), ((mkRat (709279) 1000000), 1), ((mkRat (71271) 200000), (mkRat (799307) 1000000)), ((mkRat (48619) 100000), (mkRat (429389) 500000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1CutData1 = some bittt_node_rmmppppmmmmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox2 : Box := [((mkRat (197619) 250000), (mkRat (971547) 1000000)), ((mkRat (42611) 125000), (mkRat (222999) 250000)), ((mkRat (3257) 31250), (mkRat (1603) 4000)), ((mkRat (95601) 1000000), (mkRat (5187) 20000)), ((mkRat (62753) 500000), (mkRat (150607) 500000)), ((mkRat (341033) 1000000), (mkRat (123131) 200000)), ((mkRat (32413) 100000), (mkRat (743041) 1000000)), ((mkRat (279539) 1000000), (mkRat (600277) 1000000)), ((mkRat (448633) 500000), 1), ((mkRat (494581) 1000000), (mkRat (10827) 12500)), ((mkRat (761757) 1000000), (mkRat (877951) 1000000)), ((mkRat (709279) 1000000), 1), ((mkRat (71271) 200000), (mkRat (799307) 1000000)), ((mkRat (48619) 100000), (mkRat (858581) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox1 bittt_node_rmmppppmmmmmpppStage1CutData2 = some bittt_node_rmmppppmmmmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox3 : Box := [((mkRat (197619) 250000), (mkRat (971547) 1000000)), ((mkRat (42611) 125000), (mkRat (222999) 250000)), ((mkRat (3257) 31250), (mkRat (1603) 4000)), ((mkRat (95601) 1000000), (mkRat (5187) 20000)), ((mkRat (125603) 1000000), (mkRat (150607) 500000)), ((mkRat (1066) 3125), (mkRat (123131) 200000)), ((mkRat (166867) 500000), (mkRat (743041) 1000000)), ((mkRat (140077) 500000), (mkRat (600277) 1000000)), ((mkRat (448633) 500000), 1), ((mkRat (494581) 1000000), (mkRat (10827) 12500)), ((mkRat (761757) 1000000), (mkRat (877951) 1000000)), ((mkRat (709279) 1000000), 1), ((mkRat (71271) 200000), (mkRat (391811) 500000)), ((mkRat (48619) 100000), (mkRat (858581) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox2 bittt_node_rmmppppmmmmmpppStage1CutData3 = some bittt_node_rmmppppmmmmmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox4 : Box := [((mkRat (197619) 250000), (mkRat (971547) 1000000)), ((mkRat (42611) 125000), (mkRat (222999) 250000)), ((mkRat (3257) 31250), (mkRat (400703) 1000000)), ((mkRat (95601) 1000000), (mkRat (5187) 20000)), ((mkRat (125603) 1000000), (mkRat (150607) 500000)), ((mkRat (1066) 3125), (mkRat (123131) 200000)), ((mkRat (166867) 500000), (mkRat (147293) 200000)), ((mkRat (140077) 500000), (mkRat (600277) 1000000)), ((mkRat (224569) 250000), 1), ((mkRat (494581) 1000000), (mkRat (10827) 12500)), ((mkRat (761757) 1000000), (mkRat (877951) 1000000)), ((mkRat (709279) 1000000), 1), ((mkRat (71689) 200000), (mkRat (391811) 500000)), ((mkRat (60847) 125000), (mkRat (858581) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox3 bittt_node_rmmppppmmmmmpppStage1CutData4 = some bittt_node_rmmppppmmmmmpppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox5 : Box := [((mkRat (197619) 250000), (mkRat (971547) 1000000)), ((mkRat (42611) 125000), (mkRat (222999) 250000)), ((mkRat (3257) 31250), (mkRat (400703) 1000000)), ((mkRat (95601) 1000000), (mkRat (5187) 20000)), ((mkRat (125603) 1000000), (mkRat (60151) 200000)), ((mkRat (1066) 3125), (mkRat (614793) 1000000)), ((mkRat (166867) 500000), (mkRat (147293) 200000)), ((mkRat (140077) 500000), (mkRat (11989) 20000)), ((mkRat (224569) 250000), 1), ((mkRat (494581) 1000000), (mkRat (216519) 250000)), ((mkRat (761757) 1000000), (mkRat (87793) 100000)), ((mkRat (709279) 1000000), 1), ((mkRat (71689) 200000), (mkRat (391811) 500000)), ((mkRat (60847) 125000), (mkRat (858581) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox4 bittt_node_rmmppppmmmmmpppStage1CutData5 = some bittt_node_rmmppppmmmmmpppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox6 : Box := [((mkRat (158099) 200000), (mkRat (971547) 1000000)), ((mkRat (42611) 125000), (mkRat (222999) 250000)), ((mkRat (5213) 50000), (mkRat (400703) 1000000)), ((mkRat (95601) 1000000), (mkRat (129651) 500000)), ((mkRat (125603) 1000000), (mkRat (60151) 200000)), ((mkRat (1066) 3125), (mkRat (614793) 1000000)), ((mkRat (166867) 500000), (mkRat (147293) 200000)), ((mkRat (140077) 500000), (mkRat (11989) 20000)), ((mkRat (224569) 250000), 1), ((mkRat (494581) 1000000), (mkRat (216519) 250000)), ((mkRat (190453) 250000), (mkRat (87793) 100000)), ((mkRat (44333) 62500), 1), ((mkRat (71689) 200000), (mkRat (391811) 500000)), ((mkRat (60847) 125000), (mkRat (858581) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox5 bittt_node_rmmppppmmmmmpppStage1CutData6 = some bittt_node_rmmppppmmmmmpppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox7 : Box := [((mkRat (158099) 200000), (mkRat (194301) 200000)), ((mkRat (341099) 1000000), (mkRat (178369) 200000)), ((mkRat (5213) 50000), (mkRat (400703) 1000000)), ((mkRat (95723) 1000000), (mkRat (129651) 500000)), ((mkRat (125603) 1000000), (mkRat (60151) 200000)), ((mkRat (1066) 3125), (mkRat (614793) 1000000)), ((mkRat (166867) 500000), (mkRat (147293) 200000)), ((mkRat (140077) 500000), (mkRat (11989) 20000)), ((mkRat (224569) 250000), 1), ((mkRat (494707) 1000000), (mkRat (216519) 250000)), ((mkRat (190453) 250000), (mkRat (87793) 100000)), ((mkRat (44333) 62500), 1), ((mkRat (71689) 200000), (mkRat (391811) 500000)), ((mkRat (60847) 125000), (mkRat (858581) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox6 bittt_node_rmmppppmmmmmpppStage1CutData7 = some bittt_node_rmmppppmmmmmpppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox8 : Box := [((mkRat (158099) 200000), (mkRat (194301) 200000)), ((mkRat (341099) 1000000), (mkRat (178369) 200000)), ((mkRat (5213) 50000), (mkRat (400703) 1000000)), ((mkRat (95723) 1000000), (mkRat (129651) 500000)), ((mkRat (125653) 1000000), (mkRat (60151) 200000)), ((mkRat (341161) 1000000), (mkRat (614793) 1000000)), ((mkRat (166867) 500000), (mkRat (147293) 200000)), ((mkRat (141003) 500000), (mkRat (11989) 20000)), ((mkRat (224569) 250000), 1), ((mkRat (494707) 1000000), (mkRat (216519) 250000)), ((mkRat (190453) 250000), (mkRat (87793) 100000)), ((mkRat (44333) 62500), 1), ((mkRat (71689) 200000), (mkRat (78353) 100000)), ((mkRat (60847) 125000), (mkRat (858247) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox7 bittt_node_rmmppppmmmmmpppStage1CutData8 = some bittt_node_rmmppppmmmmmpppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox9 : Box := [((mkRat (158099) 200000), (mkRat (194301) 200000)), ((mkRat (341099) 1000000), (mkRat (178369) 200000)), ((mkRat (5213) 50000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (129651) 500000)), ((mkRat (125653) 1000000), (mkRat (60151) 200000)), ((mkRat (341161) 1000000), (mkRat (614793) 1000000)), ((mkRat (66789) 200000), (mkRat (368111) 500000)), ((mkRat (141003) 500000), (mkRat (11989) 20000)), ((mkRat (224569) 250000), 1), ((mkRat (494707) 1000000), (mkRat (216519) 250000)), ((mkRat (190453) 250000), (mkRat (87793) 100000)), ((mkRat (44333) 62500), 1), ((mkRat (2241) 6250), (mkRat (78353) 100000)), ((mkRat (243427) 500000), (mkRat (858247) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox8 bittt_node_rmmppppmmmmmpppStage1CutData9 = some bittt_node_rmmppppmmmmmpppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox10 : Box := [((mkRat (158099) 200000), (mkRat (194301) 200000)), ((mkRat (341099) 1000000), (mkRat (178369) 200000)), ((mkRat (5213) 50000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (129651) 500000)), ((mkRat (125653) 1000000), (mkRat (300699) 1000000)), ((mkRat (341161) 1000000), (mkRat (153681) 250000)), ((mkRat (66789) 200000), (mkRat (368111) 500000)), ((mkRat (141003) 500000), (mkRat (599319) 1000000)), ((mkRat (898343) 1000000), 1), ((mkRat (494707) 1000000), (mkRat (432967) 500000)), ((mkRat (190453) 250000), (mkRat (87793) 100000)), ((mkRat (44333) 62500), 1), ((mkRat (2241) 6250), (mkRat (78353) 100000)), ((mkRat (243427) 500000), (mkRat (858247) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox9 bittt_node_rmmppppmmmmmpppStage1CutData10 = some bittt_node_rmmppppmmmmmpppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox11 : Box := [((mkRat (158099) 200000), (mkRat (194301) 200000)), ((mkRat (341099) 1000000), (mkRat (178369) 200000)), ((mkRat (52139) 500000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (259241) 1000000)), ((mkRat (125653) 1000000), (mkRat (300699) 1000000)), ((mkRat (341161) 1000000), (mkRat (153681) 250000)), ((mkRat (66789) 200000), (mkRat (368111) 500000)), ((mkRat (141003) 500000), (mkRat (599319) 1000000)), ((mkRat (898343) 1000000), 1), ((mkRat (494707) 1000000), (mkRat (432967) 500000)), ((mkRat (47619) 62500), (mkRat (877901) 1000000)), ((mkRat (709383) 1000000), 1), ((mkRat (2241) 6250), (mkRat (78353) 100000)), ((mkRat (243427) 500000), (mkRat (858247) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox10 bittt_node_rmmppppmmmmmpppStage1CutData11 = some bittt_node_rmmppppmmmmmpppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox12 : Box := [((mkRat (790521) 1000000), (mkRat (194291) 200000)), ((mkRat (68243) 200000), (mkRat (111477) 125000)), ((mkRat (52139) 500000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (259241) 1000000)), ((mkRat (125653) 1000000), (mkRat (300699) 1000000)), ((mkRat (341161) 1000000), (mkRat (153681) 250000)), ((mkRat (66789) 200000), (mkRat (368111) 500000)), ((mkRat (141003) 500000), (mkRat (599319) 1000000)), ((mkRat (898343) 1000000), 1), ((mkRat (123719) 250000), (mkRat (432967) 500000)), ((mkRat (47619) 62500), (mkRat (877901) 1000000)), ((mkRat (709383) 1000000), 1), ((mkRat (2241) 6250), (mkRat (78353) 100000)), ((mkRat (243427) 500000), (mkRat (858247) 1000000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox11 bittt_node_rmmppppmmmmmpppStage1CutData12 = some bittt_node_rmmppppmmmmmpppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox13 : Box := [((mkRat (790521) 1000000), (mkRat (194291) 200000)), ((mkRat (68243) 200000), (mkRat (111477) 125000)), ((mkRat (52139) 500000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (259241) 1000000)), ((mkRat (125653) 1000000), (mkRat (300699) 1000000)), ((mkRat (170591) 500000), (mkRat (153681) 250000)), ((mkRat (66791) 200000), (mkRat (368111) 500000)), ((mkRat (282107) 1000000), (mkRat (599319) 1000000)), ((mkRat (898343) 1000000), 1), ((mkRat (123719) 250000), (mkRat (432967) 500000)), ((mkRat (47619) 62500), (mkRat (877901) 1000000)), ((mkRat (709383) 1000000), 1), ((mkRat (2241) 6250), (mkRat (156701) 200000)), ((mkRat (243427) 500000), (mkRat (214547) 250000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox12 bittt_node_rmmppppmmmmmpppStage1CutData13 = some bittt_node_rmmppppmmmmmpppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData14 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmmpppStage1CutBox14 : Box := [((mkRat (790521) 1000000), (mkRat (194291) 200000)), ((mkRat (68243) 200000), (mkRat (111477) 125000)), ((mkRat (52139) 500000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (259241) 1000000)), ((mkRat (125653) 1000000), (mkRat (300699) 1000000)), ((mkRat (170591) 500000), (mkRat (307333) 500000)), ((mkRat (66791) 200000), (mkRat (92019) 125000)), ((mkRat (282107) 1000000), (mkRat (599297) 1000000)), ((mkRat (898429) 1000000), 1), ((mkRat (123719) 250000), (mkRat (432967) 500000)), ((mkRat (47619) 62500), (mkRat (877901) 1000000)), ((mkRat (709383) 1000000), 1), ((mkRat (2241) 6250), (mkRat (156701) 200000)), ((mkRat (60861) 125000), (mkRat (214547) 250000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox13 bittt_node_rmmppppmmmmmpppStage1CutData14 = some bittt_node_rmmppppmmmmmpppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppStage1CutData15 : List Cut := (bittt_node_rmmppppmmmmmpppStage1.coordinate.updates.drop 70).take 2
def bittt_node_rmmppppmmmmmpppStage1CutBox15 : Box := [((mkRat (790521) 1000000), (mkRat (194291) 200000)), ((mkRat (68243) 200000), (mkRat (111477) 125000)), ((mkRat (52139) 500000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (259241) 1000000)), ((mkRat (125653) 1000000), (mkRat (300633) 1000000)), ((mkRat (170591) 500000), (mkRat (307333) 500000)), ((mkRat (66791) 200000), (mkRat (92019) 125000)), ((mkRat (282107) 1000000), (mkRat (599297) 1000000)), ((mkRat (898429) 1000000), 1), ((mkRat (123719) 250000), (mkRat (432967) 500000)), ((mkRat (47619) 62500), (mkRat (877901) 1000000)), ((mkRat (709393) 1000000), 1), ((mkRat (2241) 6250), (mkRat (156701) 200000)), ((mkRat (60861) 125000), (mkRat (214547) 250000))]
theorem bittt_node_rmmppppmmmmmpppStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1CutBox14 bittt_node_rmmppppmmmmmpppStage1CutData15 = some bittt_node_rmmppppmmmmmpppStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1.coordinate.updates = some bittt_node_rmmppppmmmmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmmpppStage1CutData1 ++ (bittt_node_rmmppppmmmmmpppStage1CutData2 ++ (bittt_node_rmmppppmmmmmpppStage1CutData3 ++ (bittt_node_rmmppppmmmmmpppStage1CutData4 ++ (bittt_node_rmmppppmmmmmpppStage1CutData5 ++ (bittt_node_rmmppppmmmmmpppStage1CutData6 ++ (bittt_node_rmmppppmmmmmpppStage1CutData7 ++ (bittt_node_rmmppppmmmmmpppStage1CutData8 ++ (bittt_node_rmmppppmmmmmpppStage1CutData9 ++ (bittt_node_rmmppppmmmmmpppStage1CutData10 ++ (bittt_node_rmmppppmmmmmpppStage1CutData11 ++ (bittt_node_rmmppppmmmmmpppStage1CutData12 ++ (bittt_node_rmmppppmmmmmpppStage1CutData13 ++ (bittt_node_rmmppppmmmmmpppStage1CutData14 ++ (bittt_node_rmmppppmmmmmpppStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmmpppStage1CutBox15 = bittt_node_rmmppppmmmmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1Input updates = some bittt_node_rmmppppmmmmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmmpppStage1Cut14_checked (bittt_node_rmmppppmmmmmpppStage1Cut15_checked))))))))))))))))

theorem bittt_node_rmmppppmmmmmpppStage1Coordinate_checked :
    bittt_node_rmmppppmmmmmpppStage1.coordinate.check .bittt bittt_node_rmmppppmmmmmpppStage1Input bittt_node_rmmppppmmmmmpppStage1Facts5 bittt_node_rmmppppmmmmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmmpppStage1Factors_checked bittt_node_rmmppppmmmmmpppStage1Cuts_checked

theorem bittt_node_rmmppppmmmmmpppStage1_checked : bittt_node_rmmppppmmmmmpppStage1.check .bittt bittt_node_rmmppppmmmmmpppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmmpppStage1Signs_checked bittt_node_rmmppppmmmmmpppStage1Area_checked (bittt_node_rmmppppmmmmmpppStage1Records_eq ▸ bittt_node_rmmppppmmmmmpppStage1Coordinate_checked)

def bittt_node_rmmppppmmmmmpppEndInput : Box := [((mkRat (790521) 1000000), (mkRat (194291) 200000)), ((mkRat (68243) 200000), (mkRat (111477) 125000)), ((mkRat (52139) 500000), (mkRat (200311) 500000)), ((mkRat (95723) 1000000), (mkRat (259241) 1000000)), ((mkRat (125653) 1000000), (mkRat (300633) 1000000)), ((mkRat (170591) 500000), (mkRat (307333) 500000)), ((mkRat (66791) 200000), (mkRat (92019) 125000)), ((mkRat (282107) 1000000), (mkRat (599297) 1000000)), ((mkRat (898429) 1000000), 1), ((mkRat (123719) 250000), (mkRat (432967) 500000)), ((mkRat (47619) 62500), (mkRat (877901) 1000000)), ((mkRat (709393) 1000000), 1), ((mkRat (2241) 6250), (mkRat (156701) 200000)), ((mkRat (60861) 125000), (mkRat (214547) 250000))]

def bittt_node_rmmppppmmmmmpppEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))

def bittt_node_rmmppppmmmmmpppEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmmpppEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmmpppEndFacts1 : List SFact := bittt_node_rmmppppmmmmmpppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppEndFacts0
theorem bittt_node_rmmppppmmmmmpppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts0 bittt_node_rmmppppmmmmmpppEndSignData1 = some bittt_node_rmmppppmmmmmpppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmmpppEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmmpppEndFacts2 : List SFact := bittt_node_rmmppppmmmmmpppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppEndFacts1
theorem bittt_node_rmmppppmmmmmpppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts1 bittt_node_rmmppppmmmmmpppEndSignData2 = some bittt_node_rmmppppmmmmmpppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmmpppEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmmpppEndFacts3 : List SFact := bittt_node_rmmppppmmmmmpppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppEndFacts2
theorem bittt_node_rmmppppmmmmmpppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts2 bittt_node_rmmppppmmmmmpppEndSignData3 = some bittt_node_rmmppppmmmmmpppEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmmpppEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmmpppEndFacts4 : List SFact := bittt_node_rmmppppmmmmmpppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppEndFacts3
theorem bittt_node_rmmppppmmmmmpppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts3 bittt_node_rmmppppmmmmmpppEndSignData4 = some bittt_node_rmmppppmmmmmpppEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmmpppEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmmpppEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmmmmpppEndFacts5 : List SFact := bittt_node_rmmppppmmmmmpppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmmpppEndFacts4
theorem bittt_node_rmmppppmmmmmpppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts4 bittt_node_rmmppppmmmmmpppEndSignData5 = some bittt_node_rmmppppmmmmmpppEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts0 bittt_node_rmmppppmmmmmpppEnd.signs = some bittt_node_rmmppppmmmmmpppEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmmpppEndSignData1 ++ (bittt_node_rmmppppmmmmmpppEndSignData2 ++ (bittt_node_rmmppppmmmmmpppEndSignData3 ++ (bittt_node_rmmppppmmmmmpppEndSignData4 ++ (bittt_node_rmmppppmmmmmpppEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmmpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts0 steps = some bittt_node_rmmppppmmmmmpppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmmpppEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmmpppEndSigns4_checked (bittt_node_rmmppppmmmmmpppEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmmpppEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmmpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmmpppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmmpppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmmpppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmmpppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmmpppEnd.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndSeeds_checked : bittt_node_rmmppppmmmmmpppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppEndSeeds0_checked, bittt_node_rmmppppmmmmmpppEndSeeds1_checked, bittt_node_rmmppppmmmmmpppEndSeeds2_checked, bittt_node_rmmppppmmmmmpppEndSeeds3_checked, bittt_node_rmmppppmmmmmpppEndSeeds4_checked, bittt_node_rmmppppmmmmmpppEndSeeds5_checked]

def bittt_node_rmmppppmmmmmpppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (790521) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (99331335213) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (448071176049) 500000000000))⟩,
    ⟨38, true, ((mkRat (178843272789) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (50368193131) 200000000000))⟩,
    ⟨17, false, ((mkRat (194291) 200000))⟩,
    ⟨18, false, ((mkRat (170568263191) 200000000000))⟩,
    ⟨34, false, ((mkRat (495009098503) 500000000000))⟩,
    ⟨38, false, ((mkRat (28767192959) 31250000000))⟩,
    ⟨39, false, ((mkRat (2564994001) 3125000000))⟩,
    ⟨47, false, ((mkRat (238157246163) 250000000000))⟩,
    ⟨48, false, ((mkRat (809995773861) 1000000000000))⟩,
    ⟨457, false, ((mkRat (580629) 1000000))⟩,
    ⟨46, false, ((mkRat (580629) 1000000))⟩,
    ⟨49, false, ((mkRat (580629) 1000000))⟩,
    ⟨16, false, ((mkRat (35053) 50000))⟩,
    ⟨58, true, ((mkRat (63027) 500000))⟩,
    ⟨489, true, ((mkRat (23747) 250000))⟩,
    ⟨456, true, ((mkRat (111033) 1000000))⟩,
    ⟨379, true, ((mkRat (52567) 500000))⟩,
    ⟨36, true, ((mkRat (47851) 250000))⟩,
    ⟨37, true, ((mkRat (222513) 1000000))⟩,
    ⟨46, true, ((mkRat (297033) 1000000))⟩,
    ⟨347, true, ((mkRat (145567) 500000))⟩,
    ⟨459, true, ((mkRat (58837) 500000))⟩,
    ⟨678, true, ((mkRat (57037) 500000))⟩,
    ⟨35, true, ((mkRat (284179) 1000000))⟩,
    ⟨16, false, ((mkRat (61669) 100000))⟩,
    ⟨379, true, ((mkRat (16367) 125000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨569, false, ((mkRat (93) 625))⟩,
    ⟨49, true, ((mkRat (151837) 500000))⟩,
    ⟨78, true, ((mkRat (150037) 500000))⟩,
    ⟨347, true, ((mkRat (39617) 125000))⟩,
    ⟨457, true, ((mkRat (151837) 500000))⟩,
    ⟨15, true, ((mkRat (50477) 500000))⟩,
    ⟨489, true, ((mkRat (97397) 1000000))⟩,
    ⟨367, true, ((mkRat (93) 800))⟩,
    ⟨36, true, ((mkRat (48799) 250000))⟩,
    ⟨37, true, ((mkRat (260449) 1000000))⟩,
    ⟨459, true, ((mkRat (12477) 100000))⟩,
    ⟨678, true, ((mkRat (58231) 500000))⟩,
    ⟨35, true, ((mkRat (143941) 500000))⟩,
    ⟨379, true, ((mkRat (69423) 500000))⟩,
    ⟨49, true, ((mkRat (31077) 100000))⟩,
    ⟨78, true, ((mkRat (151231) 500000))⟩,
    ⟨347, true, ((mkRat (162423) 500000))⟩,
    ⟨457, true, ((mkRat (31077) 100000))⟩,
    ⟨15, true, ((mkRat (50651) 500000))⟩,
    ⟨489, true, ((mkRat (9809) 100000))⟩,
    ⟨37, true, ((mkRat (268359) 1000000))⟩,
    ⟨459, true, ((mkRat (1573) 12500))⟩,
    ⟨678, true, ((mkRat (29183) 250000))⟩,
    ⟨35, true, ((mkRat (144327) 500000))⟩,
    ⟨379, true, ((mkRat (28171) 200000))⟩,
    ⟨49, true, ((mkRat (1949) 6250))⟩,
    ⟨78, true, ((mkRat (75683) 250000))⟩,
    ⟨347, true, ((mkRat (65371) 200000))⟩,
    ⟨457, true, ((mkRat (1949) 6250))⟩,
    ⟨15, true, ((mkRat (811) 8000))⟩,
    ⟨489, true, ((mkRat (49097) 500000))⟩,
    ⟨37, true, ((mkRat (8449) 31250))⟩,
    ⟨459, true, ((mkRat (63001) 500000))⟩,
    ⟨678, true, ((mkRat (116763) 1000000))⟩,
    ⟨35, true, ((mkRat (288851) 1000000))⟩,
    ⟨379, true, ((mkRat (17669) 125000))⟩,
    ⟨49, true, ((mkRat (156001) 500000))⟩,
    ⟨78, true, ((mkRat (302763) 1000000))⟩,
    ⟨347, true, ((mkRat (40919) 125000))⟩,
    ⟨457, true, ((mkRat (156001) 500000))⟩,
    ⟨15, true, ((mkRat (101393) 1000000))⟩,
    ⟨489, true, ((mkRat (9821) 100000))⟩,
    ⟨37, true, ((mkRat (54173) 200000))⟩,
    ⟨459, true, ((mkRat (63013) 500000))⟩,
    ⟨678, true, ((mkRat (116767) 1000000))⟩,
    ⟨35, true, ((mkRat (288899) 1000000))⟩,
    ⟨379, true, ((mkRat (4421) 31250))⟩,
    ⟨49, true, ((mkRat (156013) 500000))⟩,
    ⟨78, true, ((mkRat (302767) 1000000))⟩,
    ⟨347, true, ((mkRat (20467) 62500))⟩,
    ⟨15, true, ((mkRat (50699) 500000))⟩,
    ⟨489, true, ((mkRat (24553) 250000))⟩,
    ⟨37, true, ((mkRat (54197) 200000))⟩,
    ⟨459, true, ((mkRat (12603) 100000))⟩,
    ⟨379, true, ((mkRat (141501) 1000000))⟩,
    ⟨49, true, ((mkRat (31203) 100000))⟩,
    ⟨347, true, ((mkRat (327501) 1000000))⟩,
    ⟨489, true, ((mkRat (98213) 1000000))⟩,
    ⟨37, true, ((mkRat (135507) 500000))⟩,
    ⟨379, true, ((mkRat (35377) 250000))⟩,
    ⟨347, true, ((mkRat (81877) 250000))⟩,
    ⟨37, true, ((mkRat (271021) 1000000))⟩,
    ⟨379, true, ((mkRat (14151) 100000))⟩,
    ⟨347, true, ((mkRat (32751) 100000))⟩,
    ⟨37, true, ((mkRat (271023) 1000000))⟩]
theorem bittt_node_rmmppppmmmmmpppEndRecords_eq : bittt_node_rmmppppmmmmmpppEndRecords = bittt_node_rmmppppmmmmmpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmmpppEndArea0_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 bittt_node_rmmppppmmmmmpppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndArea1_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 bittt_node_rmmppppmmmmmpppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndArea2_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 bittt_node_rmmppppmmmmmpppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndArea3_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 bittt_node_rmmppppmmmmmpppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndArea4_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 bittt_node_rmmppppmmmmmpppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndArea5_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 bittt_node_rmmppppmmmmmpppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndArea6_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 bittt_node_rmmppppmmmmmpppEndRecords (72,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmmpppEndArea_checked :
    bittt_node_rmmppppmmmmmpppEnd.area.check .bittt bittt_node_rmmppppmmmmmpppEndInput bittt_node_rmmppppmmmmmpppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmmpppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 11)] bittt_node_rmmppppmmmmmpppEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmmpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmmpppEndArea0_checked, bittt_node_rmmppppmmmmmpppEndArea1_checked, bittt_node_rmmppppmmmmmpppEndArea2_checked, bittt_node_rmmppppmmmmmpppEndArea3_checked, bittt_node_rmmppppmmmmmpppEndArea4_checked, bittt_node_rmmppppmmmmmpppEndArea5_checked, bittt_node_rmmppppmmmmmpppEndArea6_checked]

theorem bittt_node_rmmppppmmmmmpppEnd_checked : bittt_node_rmmppppmmmmmpppEnd.check .bittt bittt_node_rmmppppmmmmmpppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmmmmpppEndSigns_checked bittt_node_rmmppppmmmmmpppEndArea_checked
  rw [← bittt_node_rmmppppmmmmmpppEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmmppp : Branch :=
  .refine bittt_node_rmmppppmmmmmpppStage0 (.refine bittt_node_rmmppppmmmmmpppStage1 (.weighted bittt_node_rmmppppmmmmmpppEnd))

theorem bittt_node_rmmppppmmmmmppp_checked : bittt_node_rmmppppmmmmmppp.check .bittt [((mkRat (347) 500), 1), ((mkRat (32617) 100000), (mkRat (229299) 250000)), ((mkRat (50697) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (79101) 200000)), ((mkRat (124099) 1000000), (mkRat (185171) 500000)), ((mkRat (334401) 1000000), (mkRat (350617) 500000)), ((mkRat (64099) 200000), (mkRat (847349) 1000000)), ((mkRat (9927) 40000), (mkRat (329793) 500000)), ((mkRat (864943) 1000000), 1), ((mkRat (446463) 1000000), (mkRat (869183) 1000000)), ((mkRat (10087) 25000), (mkRat (878873) 1000000)), ((mkRat (353461) 500000), 1), ((mkRat (176771) 500000), (mkRat (423561) 500000)), ((mkRat (467831) 1000000), (mkRat (881667) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmmpppStage0.check .bittt bittt_node_rmmppppmmmmmpppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) && (bittt_node_rmmppppmmmmmpppStage1.check .bittt bittt_node_rmmppppmmmmmpppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))) && (bittt_node_rmmppppmmmmmpppEnd.check .bittt bittt_node_rmmppppmmmmmpppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmmpppStage0_checked, bittt_node_rmmppppmmmmmpppStage1_checked, bittt_node_rmmppppmmmmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
