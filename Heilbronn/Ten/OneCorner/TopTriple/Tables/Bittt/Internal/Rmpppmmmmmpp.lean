module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmmpp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1910725329) 45350000000)),
    .box (0, 4, 9) false ((mkRat (1742809847) 226750000000)),
    .box (2, 5, 7) false ((mkRat (8475698781) 125000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (14251736653) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (739824113) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (86584961603) 113375000000)))], #[⟨.relation (.fan (0, 4, 7) 5), [48, 38, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [48, 39, 18], ⟨areaIndex (0, 4, 6), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 40, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [9, 3, 1, 15, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (9399) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 18, 8, 10, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (53953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 22, 54, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (25201) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 6, 31, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (136029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (5863) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [31, 20, 40, 56, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (93993) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 55, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (40611) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [57, 15, 23, 56, 59, 11, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (46809) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [59, 18, 34, 3, 27, 56, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (156243) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [60, 18, 37, 56, 34, 11, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (90227) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 2, 11, 61, 56, 24, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (220991) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [57, 5, 6, 21, 1, 28, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (120597) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [59, 12, 7, 25, 53, 32, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (24373) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [57, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (100219) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [31, 14, 11, 34, 56, 66, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (117131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [63, 45, 18], ⟨areaIndex (0, 1, 6), false, ((mkRat (686009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 54, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (146953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [66, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (286219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [65, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (70873) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 67], ⟨areaIndex (0, 5, 7), true, ((mkRat (303131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 58, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (279993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 59, 70, 53, 72, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (70713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 59, 70, 53, 13, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (61607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [68, 27, 14, 53, 6, 57, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (122479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 77, 9, 70, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (653393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [78, 34, 14, 54, 11, 74, 38], ⟨areaIndex (4, 6, 7), true, ((mkRat (356571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [78, 34, 14, 54, 20, 58, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (23923) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 38, 73, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 38, 73, 9, 46, 74], ⟨areaIndex (3, 4, 5), false, ((mkRat (556403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 79, 18, 71, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (114381) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 79, 18, 71, 6, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (126831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 79, 18, 71, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (513173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 20, 13, 69, 74], ⟨areaIndex (3, 7, 9), true, ((mkRat (96047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [50, 67, 18, 14, 4, 28, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (122281) 1000000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [9], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 84, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (312831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [75, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (163713) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [76, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (154607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 80], ⟨areaIndex (0, 7, 9), true, ((mkRat (61123) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [87, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (308281) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 86, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (282047) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 76, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (154607) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [93, 9, 64, 89, 82], ⟨areaIndex (0, 2, 5), true, ((mkRat (119331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [94, 92, 40, 69, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (104439) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 61, 9, 85], ⟨areaIndex (1, 3, 5), true, ((mkRat (98523) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [98, 18, 34, 3, 27, 69, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (164569) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [77, 18, 66, 69, 34, 88, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (48593) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [57, 96, 6, 21, 1, 93, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (1241) 10000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [94, 14, 88, 34, 69, 66, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (23861) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [94, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (1967) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [95, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (56053) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 92], ⟨areaIndex (0, 4, 9), false, ((mkRat (564129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 102], ⟨areaIndex (0, 5, 7), true, ((mkRat (61061) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 97, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (290439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 98, 89, 81, 90, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (39277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 98, 89, 81, 91, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (33901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [83, 27, 14, 81, 6, 57, 100], ⟨areaIndex (3, 4, 5), true, ((mkRat (26707) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 110, 9, 89, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (631281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [111, 34, 14, 84, 88, 107, 95], ⟨areaIndex (4, 6, 7), true, ((mkRat (372729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [111, 34, 14, 84, 92, 97, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (126007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 95, 106, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 95, 106, 9, 46, 107], ⟨areaIndex (3, 4, 5), false, ((mkRat (110631) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 112, 18, 71, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (277561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 112, 18, 71, 6, 103], ⟨areaIndex (0, 3, 6), true, ((mkRat (127737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 112, 18, 71, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (99403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 92, 91, 103, 107], ⟨areaIndex (3, 7, 9), true, ((mkRat (53699) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [104, 102, 18, 14, 4, 93, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (64359) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 117, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (313737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [108, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (85777) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [109, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (80401) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 113], ⟨areaIndex (0, 7, 9), true, ((mkRat (312007) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [120, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (157359) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 119, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (146699) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 109, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (80401) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 105], ⟨areaIndex (1, 3, 4), true, ((mkRat (15349) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [125, 9, 101, 121, 115], ⟨areaIndex (0, 2, 5), true, ((mkRat (123299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [126, 124, 40, 103, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (22057) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 99, 9, 118], ⟨areaIndex (1, 3, 5), true, ((mkRat (20501) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [131, 18, 34, 3, 27, 103, 104], ⟨areaIndex (1, 3, 6), true, ((mkRat (87633) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [110, 18, 66, 103, 34, 88, 104], ⟨areaIndex (3, 4, 6), true, ((mkRat (209063) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [128, 129, 6, 21, 1, 125, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (126133) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [128, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (50431) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [126, 14, 88, 34, 103, 135, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (6039) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [126, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (168711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [135, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (143431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [127, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (27407) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 124], ⟨areaIndex (0, 4, 9), false, ((mkRat (557737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 136], ⟨areaIndex (0, 5, 7), true, ((mkRat (15339) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 130, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (59257) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 131, 121, 114, 122, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (162229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 131, 121, 114, 123, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (69933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [116, 27, 14, 114, 6, 128, 133], ⟨areaIndex (3, 4, 5), true, ((mkRat (277839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 145, 9, 121, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (19391) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [146, 34, 14, 117, 88, 142, 127], ⟨areaIndex (4, 6, 7), true, ((mkRat (190251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [146, 34, 14, 117, 124, 130, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (64207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 127, 141, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (48337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 127, 141, 9, 46, 142], ⟨areaIndex (3, 4, 5), false, ((mkRat (551071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 147, 18, 138, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (68381) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 147, 18, 138, 6, 137], ⟨areaIndex (0, 3, 6), true, ((mkRat (5249) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 147, 18, 138, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (244621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 124, 123, 137, 142], ⟨areaIndex (3, 7, 9), true, ((mkRat (112317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [139, 136, 18, 14, 4, 125, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (130617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 152, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (12689) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [143, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (348229) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [144, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (162933) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 148], ⟨areaIndex (0, 7, 9), true, ((mkRat (157207) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [155, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (316617) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 154, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (298317) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 144, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (162933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 140], ⟨areaIndex (1, 3, 4), true, ((mkRat (155249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [160, 9, 134, 156, 150], ⟨areaIndex (0, 2, 5), true, ((mkRat (126041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [161, 159, 40, 137, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (56861) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 132, 9, 153], ⟨areaIndex (1, 3, 5), true, ((mkRat (2103) 10000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [166, 18, 34, 3, 27, 137, 139], ⟨areaIndex (1, 3, 6), true, ((mkRat (45513) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [145, 18, 135, 137, 34, 88, 139], ⟨areaIndex (3, 4, 6), true, ((mkRat (217889) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [163, 164, 6, 21, 1, 160, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (15869) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [163, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (50513) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [161, 14, 88, 34, 137, 170, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (15303) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [161, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (17363) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 140], ⟨areaIndex (0, 3, 9), true, ((mkRat (9333) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [170, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (143513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [162, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (271939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 159], ⟨areaIndex (0, 4, 9), false, ((mkRat (55533) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 171], ⟨areaIndex (0, 5, 7), true, ((mkRat (38553) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 165, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (149861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 166, 156, 149, 157, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (10291) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 166, 156, 149, 158, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (141971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [151, 27, 14, 149, 6, 163, 168], ⟨areaIndex (3, 4, 5), true, ((mkRat (141199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 181, 9, 156, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (615953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [182, 34, 14, 152, 88, 178, 162], ⟨areaIndex (4, 6, 7), true, ((mkRat (192181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [182, 34, 14, 152, 159, 165, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (129559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 162, 177, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 162, 177, 9, 46, 178], ⟨areaIndex (3, 4, 5), false, ((mkRat (549047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 183, 18, 174, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (543039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 183, 18, 174, 6, 172], ⟨areaIndex (0, 3, 6), true, ((mkRat (1659) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 183, 18, 174, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (242691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 159, 158, 172, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (3583) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [175, 171, 18, 14, 4, 160, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (131237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 188, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (996) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [179, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (5479) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [180, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (327971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 184], ⟨areaIndex (0, 7, 9), true, ((mkRat (315559) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [191, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (317237) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 190, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (18791) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 180, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (327971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 176], ⟨areaIndex (1, 3, 4), true, ((mkRat (77961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [196, 9, 169, 192, 186], ⟨areaIndex (0, 2, 5), true, ((mkRat (12743) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 195, 40, 173, 176], ⟨areaIndex (3, 7, 9), true, ((mkRat (23073) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 167, 9, 189], ⟨areaIndex (1, 3, 5), true, ((mkRat (213273) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [202, 18, 34, 3, 27, 172, 175], ⟨areaIndex (1, 3, 6), true, ((mkRat (46207) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [181, 18, 170, 172, 34, 88, 175], ⟨areaIndex (3, 4, 6), true, ((mkRat (11067) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [199, 200, 6, 21, 1, 196, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (127311) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [199, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (101089) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [197, 14, 88, 34, 172, 206, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (30789) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [197, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (175969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 176], ⟨areaIndex (0, 3, 9), true, ((mkRat (375727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [206, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [198, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (541773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 195], ⟨areaIndex (0, 4, 9), false, ((mkRat (110837) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 207], ⟨areaIndex (0, 5, 7), true, ((mkRat (77289) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 201, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (60273) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 202, 192, 185, 193, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (82981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 202, 192, 185, 194, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (17889) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [187, 27, 14, 185, 6, 199, 204], ⟨areaIndex (3, 4, 5), true, ((mkRat (35551) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 217, 9, 192, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (613943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [218, 34, 14, 188, 88, 214, 198], ⟨areaIndex (4, 6, 7), true, ((mkRat (386197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [218, 34, 14, 188, 195, 201, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (130101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 198, 213, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 198, 213, 9, 46, 214], ⟨areaIndex (3, 4, 5), false, ((mkRat (274067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 219, 18, 210, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (541133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 219, 18, 210, 6, 208], ⟨areaIndex (0, 3, 6), true, ((mkRat (133429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 219, 18, 210, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (483547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 195, 194, 208, 214], ⟨areaIndex (3, 7, 9), true, ((mkRat (1809) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [211, 207, 18, 14, 4, 196, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (32873) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 224, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (319429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [215, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (175981) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [216, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (41139) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 220], ⟨areaIndex (0, 7, 9), true, ((mkRat (316101) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [227, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (79373) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 226, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (18861) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 216, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (41139) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 212], ⟨areaIndex (1, 3, 4), true, ((mkRat (39061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [232, 9, 205, 228, 222], ⟨areaIndex (0, 2, 5), true, ((mkRat (128059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 231, 40, 209, 212], ⟨areaIndex (3, 7, 9), true, ((mkRat (58049) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 203, 9, 225], ⟨areaIndex (1, 3, 5), true, ((mkRat (26827) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [238, 18, 34, 3, 27, 208, 211], ⟨areaIndex (1, 3, 6), true, ((mkRat (93089) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [217, 18, 206, 208, 34, 88, 211], ⟨areaIndex (3, 4, 6), true, ((mkRat (111501) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [235, 236, 6, 21, 1, 232, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (63737) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [235, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (101119) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [233, 14, 88, 34, 208, 242, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (24701) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [233, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (177089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 212], ⟨areaIndex (0, 3, 9), true, ((mkRat (47109) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [242, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [234, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (67579) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 231], ⟨areaIndex (0, 4, 9), false, ((mkRat (553643) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 243], ⟨areaIndex (0, 5, 7), true, ((mkRat (61901) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 237, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (151049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 238, 228, 221, 229, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (166601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 238, 228, 221, 230, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (143673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [223, 27, 14, 221, 6, 235, 240], ⟨areaIndex (3, 4, 5), true, ((mkRat (4459) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 253, 9, 228, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (24519) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [254, 34, 14, 224, 88, 250, 234], ⟨areaIndex (4, 6, 7), true, ((mkRat (387073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [254, 34, 14, 224, 231, 237, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (130353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 234, 249, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 234, 249, 9, 46, 250], ⟨areaIndex (3, 4, 5), false, ((mkRat (68463) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 255, 18, 246, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (540223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 255, 18, 246, 6, 244], ⟨areaIndex (0, 3, 6), true, ((mkRat (16721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 255, 18, 246, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (482671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 231, 230, 244, 250], ⟨areaIndex (3, 7, 9), true, ((mkRat (23259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [247, 243, 18, 14, 4, 232, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (131617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 260, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (39971) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [251, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (352601) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [252, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (329673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 256], ⟨areaIndex (0, 7, 9), true, ((mkRat (316353) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [263, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (317617) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 262, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (60459) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 252, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (329673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 248], ⟨areaIndex (1, 3, 4), true, ((mkRat (156397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [268, 9, 241, 264, 258], ⟨areaIndex (0, 2, 5), true, ((mkRat (64177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 267, 40, 245, 248], ⟨areaIndex (3, 7, 9), true, ((mkRat (58223) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 239, 9, 261], ⟨areaIndex (1, 3, 5), true, ((mkRat (107633) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [274, 18, 34, 3, 27, 244, 247], ⟨areaIndex (1, 3, 6), true, ((mkRat (299) 1600))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [253, 18, 242, 244, 34, 88, 247], ⟨areaIndex (3, 4, 6), true, ((mkRat (111929) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [271, 272, 6, 21, 1, 268, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (127551) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [271, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (101133) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [269, 14, 88, 34, 244, 278, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (12367) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [269, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (22201) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 248], ⟨areaIndex (0, 3, 9), true, ((mkRat (188707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [278, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [270, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (540071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 267], ⟨areaIndex (0, 4, 9), false, ((mkRat (553391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 279], ⟨areaIndex (0, 5, 7), true, ((mkRat (30967) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 273, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (151223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 274, 264, 257, 265, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (166913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 274, 264, 257, 266, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (143947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [259, 27, 14, 257, 6, 271, 276], ⟨areaIndex (3, 4, 5), true, ((mkRat (5717) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 289, 9, 264, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (612501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [290, 34, 14, 260, 88, 286, 270], ⟨areaIndex (4, 6, 7), true, ((mkRat (77499) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [290, 34, 14, 260, 267, 273, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (130473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 270, 285, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 270, 285, 9, 46, 286], ⟨areaIndex (3, 4, 5), false, ((mkRat (219) 400))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 291, 18, 282, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (107957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 291, 18, 282, 6, 280], ⟨areaIndex (0, 3, 6), true, ((mkRat (66963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 291, 18, 282, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (482249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 267, 266, 280, 286], ⟨areaIndex (3, 7, 9), true, ((mkRat (116539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [283, 279, 18, 14, 4, 268, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (65839) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 296, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (159963) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [287, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (352913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [288, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (329947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 292], ⟨areaIndex (0, 7, 9), true, ((mkRat (316473) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [299, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (158839) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 298, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (302539) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 288, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (329947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 284], ⟨areaIndex (1, 3, 4), true, ((mkRat (39117) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [304, 9, 277, 300, 294], ⟨areaIndex (0, 2, 5), true, ((mkRat (64247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 303, 40, 281, 284], ⟨areaIndex (3, 7, 9), true, ((mkRat (116611) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 275, 9, 297], ⟨areaIndex (1, 3, 5), true, ((mkRat (215589) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [310, 18, 34, 3, 27, 280, 283], ⟨areaIndex (1, 3, 6), true, ((mkRat (93607) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [289, 18, 278, 280, 34, 88, 283], ⟨areaIndex (3, 4, 6), true, ((mkRat (112137) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [307, 308, 6, 21, 1, 304, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (31897) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [307, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (101139) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [305, 14, 88, 34, 280, 314, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (123747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [305, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (44463) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 284], ⟨areaIndex (0, 3, 9), true, ((mkRat (188833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [314, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [306, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (539797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 303], ⟨areaIndex (0, 4, 9), false, ((mkRat (553271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 315], ⟨areaIndex (0, 5, 7), true, ((mkRat (309747) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 309, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (302611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 310, 300, 293, 301, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (167067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 310, 300, 293, 302, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (144083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [295, 27, 14, 293, 6, 307, 312], ⟨areaIndex (3, 4, 5), true, ((mkRat (143039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 325, 9, 300, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (612273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [326, 34, 14, 296, 88, 322, 306], ⟨areaIndex (4, 6, 7), true, ((mkRat (387697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [326, 34, 14, 296, 303, 309, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (13053) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 306, 321, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (303) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 306, 321, 9, 46, 322], ⟨areaIndex (3, 4, 5), false, ((mkRat (109481) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 327, 18, 318, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (21583) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 327, 18, 318, 6, 316], ⟨areaIndex (0, 3, 6), true, ((mkRat (133999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 327, 18, 318, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (482047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 303, 302, 316, 322], ⟨areaIndex (3, 7, 9), true, ((mkRat (58327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [319, 315, 18, 14, 4, 304, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (131709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 332, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (319999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [323, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (353067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [324, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (330083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 328], ⟨areaIndex (0, 7, 9), true, ((mkRat (31653) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [335, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (317709) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 334, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (151327) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 324, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (330083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 320], ⟨areaIndex (1, 3, 4), true, ((mkRat (78251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [340, 9, 313, 336, 330], ⟨areaIndex (0, 2, 5), true, ((mkRat (128561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 339, 40, 317, 320], ⟨areaIndex (3, 7, 9), true, ((mkRat (7293) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 311, 9, 333], ⟨areaIndex (1, 3, 5), true, ((mkRat (3371) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [346, 18, 34, 3, 27, 316, 319], ⟨areaIndex (1, 3, 6), true, ((mkRat (93689) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [325, 18, 314, 316, 34, 88, 319], ⟨areaIndex (3, 4, 6), true, ((mkRat (8979) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [343, 344, 6, 21, 1, 340, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (63803) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [343, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (101143) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [341, 14, 88, 34, 316, 350, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (15473) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [341, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (177967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 320], ⟨areaIndex (0, 3, 9), true, ((mkRat (188893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [350, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [342, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (539661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 339], ⟨areaIndex (0, 4, 9), false, ((mkRat (276607) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 351], ⟨areaIndex (0, 5, 7), true, ((mkRat (38723) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 345, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (9459) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 346, 336, 329, 337, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (83571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [43, 346, 336, 329, 338, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (144149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [331, 27, 14, 329, 6, 343, 348], ⟨areaIndex (3, 4, 5), true, ((mkRat (286187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 361, 9, 336, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (153041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [362, 34, 14, 332, 88, 358, 342], ⟨areaIndex (4, 6, 7), true, ((mkRat (193897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [362, 34, 14, 332, 339, 345, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (130557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 342, 357, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (24241) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 342, 357, 9, 46, 358], ⟨areaIndex (3, 4, 5), false, ((mkRat (3421) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 363, 18, 354, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (269737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 363, 18, 354, 6, 352], ⟨areaIndex (0, 3, 6), true, ((mkRat (67017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 363, 18, 354, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (9639) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 339, 338, 352, 358], ⟨areaIndex (3, 7, 9), true, ((mkRat (29177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [355, 351, 18, 14, 4, 340, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (32931) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [367, 27, 14], ⟨areaIndex (0, 1, 5), false, ((mkRat (176737) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 368, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (160017) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [359, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (176571) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [360, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (330149) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 364], ⟨areaIndex (0, 7, 9), true, ((mkRat (316557) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [371, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (79431) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 370, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (75677) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 360, 42], ⟨areaIndex (4, 5, 7), true, ((mkRat (330149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 356], ⟨areaIndex (1, 3, 4), true, ((mkRat (78259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [377, 9, 349, 373, 366], ⟨areaIndex (0, 2, 5), true, ((mkRat (8037) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 376, 40, 353, 356], ⟨areaIndex (3, 7, 9), true, ((mkRat (29181) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 347, 9, 369], ⟨areaIndex (1, 3, 5), true, ((mkRat (10791) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [361, 18, 350, 352, 34, 88, 355], ⟨areaIndex (3, 4, 6), true, ((mkRat (224573) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [380, 381, 6, 21, 1, 377, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (63807) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [380, 14, 6, 27, 1, 34, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (12643) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [378, 14, 88, 34, 352, 386, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (123801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [385, 381, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (174603) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [378, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (178021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 356], ⟨areaIndex (0, 3, 9), true, ((mkRat (377843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [386, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (35893) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 387], ⟨areaIndex (0, 5, 7), true, ((mkRat (309801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 382, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (75681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [367, 27, 14, 365, 6, 380, 384], ⟨areaIndex (3, 4, 5), true, ((mkRat (1789) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 394, 9, 373, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (612111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [395, 34, 14, 368, 88, 393, 379], ⟨areaIndex (4, 6, 7), true, ((mkRat (1212) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 396, 18, 391, 44, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (269713) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 396, 18, 391, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (30119) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 376, 375, 389, 393], ⟨areaIndex (3, 7, 9), true, ((mkRat (58367) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 388 (0, 2, 4) true, [((mkRat (-174603) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 88 (0, 4, 7) false, [((mkRat (-411711) 500000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 374 (0, 4, 8) false, [((mkRat (-176571) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 29 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 393 (3, 4, 7) false, [((mkRat (-325681) 250000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 372 (0, 1, 5) false, [((mkRat (176737) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 397 (0, 1, 6) false, [((mkRat (269713) 500000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 399 (3, 7, 9) true, [((mkRat (-58367) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 392 (0, 5, 7) false, [((mkRat (-309801) 1000000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 18 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 390 (0, 3, 9) true, [((mkRat (-377843) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 391 (0, 4, 6) false, [((mkRat (-35893) 125000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 398 (0, 4, 6) false, [((mkRat (30119) 62500), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 375 (0, 4, 9) false, [((mkRat (-330149) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 383 (1, 3, 5) false, [((mkRat (-10791) 50000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 396 (4, 6, 7) true, [((mkRat (-1212) 3125), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 376 (0, 7, 9) true, [((mkRat (-316557) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.relation (.quad (0, 7, 8, 4) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 41 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 40 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 379 (4, 5, 7) true, [((mkRat (-330149) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 42 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (174603) 500000))⟩,
    ⟨1, 8, true, ((mkRat (430339) 500000))⟩,
    ⟨2, 10, true, ((mkRat (102313) 250000))⟩,
    ⟨3, 1, false, ((mkRat (923013) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (106691) 250000))⟩,
    ⟨5, 4, false, ((mkRat (509329) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (777271) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (852079) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (10733) 31250))⟩,
    ⟨9, 5, true, ((mkRat (181543) 500000))⟩,
    ⟨10, 7, true, ((mkRat (4457) 20000))⟩,
    ⟨11, 13, true, ((mkRat (205071) 500000))⟩,
    ⟨12, 6, true, ((mkRat (307869) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (18601) 25000))⟩,
    ⟨14, 12, true, ((mkRat (92073) 250000))⟩,
    ⟨15, 5, false, ((mkRat (709567) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (544477) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (47373) 100000))⟩,
    ⟨18, 9, false, ((mkRat (869663) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (604973) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (47923) 125000))⟩,
    ⟨21, 2, true, ((mkRat (25189) 250000))⟩,
    ⟨1, 8, true, ((mkRat (863111) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (102351) 250000))⟩,
    ⟨3, 1, false, ((mkRat (459429) 500000))⟩,
    ⟨22, 10, false, ((mkRat (17581) 20000))⟩,
    ⟨4, 9, true, ((mkRat (10863) 25000))⟩,
    ⟨7, 12, false, ((mkRat (424091) 500000))⟩,
    ⟨23, 13, false, ((mkRat (881687) 1000000))⟩,
    ⟨24, 13, false, ((mkRat (219167) 250000))⟩,
    ⟨25, 12, false, ((mkRat (169283) 200000))⟩,
    ⟨26, 4, true, ((mkRat (63383) 500000))⟩,
    ⟨9, 5, true, ((mkRat (364883) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (9071) 40000))⟩,
    ⟨12, 6, true, ((mkRat (154117) 500000))⟩,
    ⟨13, 6, false, ((mkRat (350507) 500000))⟩,
    ⟨14, 12, true, ((mkRat (74841) 200000))⟩,
    ⟨15, 5, false, ((mkRat (177107) 250000))⟩,
    ⟨27, 5, false, ((mkRat (708371) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (67683) 125000))⟩,
    ⟨17, 13, true, ((mkRat (119789) 250000))⟩,
    ⟨28, 13, true, ((mkRat (98223) 200000))⟩,
    ⟨29, 3, false, ((mkRat (99317) 250000))⟩,
    ⟨18, 9, false, ((mkRat (434601) 500000))⟩,
    ⟨30, 5, false, ((mkRat (175991) 250000))⟩,
    ⟨19, 11, true, ((mkRat (153309) 250000))⟩,
    ⟨20, 4, false, ((mkRat (18831) 50000))⟩,
    ⟨21, 2, true, ((mkRat (25303) 250000))⟩,
    ⟨1, 8, true, ((mkRat (107979) 125000))⟩,
    ⟨2, 10, true, ((mkRat (102543) 250000))⟩,
    ⟨3, 1, false, ((mkRat (918157) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (175781) 200000))⟩,
    ⟨4, 9, true, ((mkRat (13593) 31250))⟩,
    ⟨24, 13, false, ((mkRat (867323) 1000000))⟩,
    ⟨25, 12, false, ((mkRat (210999) 250000))⟩,
    ⟨26, 4, true, ((mkRat (63467) 500000))⟩,
    ⟨9, 5, true, ((mkRat (182507) 500000))⟩,
    ⟨10, 7, true, ((mkRat (113537) 500000))⟩,
    ⟨12, 6, true, ((mkRat (308261) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (697011) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (187911) 500000))⟩,
    ⟨16, 7, false, ((mkRat (10827) 20000))⟩,
    ⟨28, 13, true, ((mkRat (491479) 1000000))⟩,
    ⟨29, 3, false, ((mkRat (198481) 500000))⟩,
    ⟨18, 9, false, ((mkRat (869181) 1000000))⟩,
    ⟨30, 5, false, ((mkRat (703573) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (153429) 250000))⟩,
    ⟨20, 4, false, ((mkRat (376201) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (918157) 1000000)), ((mkRat (25303) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198481) 500000)), ((mkRat (63467) 500000), (mkRat (376201) 1000000)), ((mkRat (182507) 500000), (mkRat (703573) 1000000)), ((mkRat (308261) 1000000), (mkRat (697011) 1000000)), ((mkRat (113537) 500000), (mkRat (10827) 20000)), ((mkRat (107979) 125000), 1), ((mkRat (13593) 31250), (mkRat (869181) 1000000)), ((mkRat (102543) 250000), (mkRat (175781) 200000)), ((mkRat (153429) 250000), 1), ((mkRat (187911) 500000), (mkRat (210999) 250000)), ((mkRat (491479) 1000000), (mkRat (867323) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-17214536123) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-933656213) 10000000000)),
    .box (0, 4, 9) false ((mkRat (-15763863637) 500000000000)),
    .box (1, 2, 9) true ((mkRat (91080115797) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (38616678649) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (84268176429) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (190150869) 3906250000)),
    .box (1, 6, 8) true ((mkRat (20279702331) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-164382153669) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (24797461909) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-3580407153) 250000000000)),
    .box (3, 5, 8) false ((mkRat (1039020150963) 22675000000000)),
    .box (4, 5, 7) true ((mkRat (-856000693) 12500000000)),
    .box (4, 5, 9) true ((mkRat (60177578727) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-191584149) 15625000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (63016328133) 250000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .capacity ⟨(0, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (5065310597) 7812500000)),
    .mesh (0, 4, 7, 9, 5, 6) true],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (31866269721) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (95263807231) 113375000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (198481) 500000))),
    (.cap (0, 1, 6) false .box, ((mkRat (697011) 1000000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (247646821) 250000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (86340719499) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (29985851) 31250000))),
    (.cap (2, 3, 4) true .box, ((mkRat (85473040397) 113375000000)))], #[⟨.relation (.fan (0, 4, 7) 5), [48, 38, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (146887) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [48, 39, 18], ⟨areaIndex (0, 4, 6), false, ((mkRat (146887) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 40, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (146887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [9, 3, 1, 15, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (94303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 18, 8, 10, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (54239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [22, 53, 27, 0, 44], ⟨areaIndex (1, 3, 5), true, ((mkRat (5259) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [34, 0, 55, 54, 47], ⟨areaIndex (1, 3, 6), true, ((mkRat (109959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [29, 6, 31, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (13807) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (3693) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [31, 20, 40, 57, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (11813) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 56, 9, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (41281) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [58, 15, 23, 57, 60, 11, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (189951) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [60, 18, 34, 3, 27, 57, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (1973) 12500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [61, 18, 37, 57, 34, 11, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (182189) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [31, 53, 11, 60, 57, 23, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (176711) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [31, 2, 11, 62, 57, 24, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (222679) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [60, 12, 7, 25, 53, 32, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (98327) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 57, 26, 3, 33, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (241553) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [58, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (10053) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [31, 14, 11, 34, 57, 68, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (117471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 53, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (280303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [65, 45, 18], ⟨areaIndex (0, 1, 6), false, ((mkRat (684321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [31, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (79853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [34, 54, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (147239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [68, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (28653) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [66, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (284327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 69], ⟨areaIndex (0, 5, 7), true, ((mkRat (303471) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 59, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (35063) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 60, 73, 53, 75, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (142133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 60, 73, 53, 13, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (123713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [71, 27, 14, 53, 6, 58, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (123293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [45, 65, 18, 70, 0, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (27327) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 80, 9, 73, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (325501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [82, 34, 14, 81, 3, 67, 64], ⟨areaIndex (1, 6, 7), true, ((mkRat (8121) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [82, 34, 14, 81, 11, 77, 38], ⟨areaIndex (4, 6, 7), true, ((mkRat (5577) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [82, 34, 14, 81, 20, 59, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (59893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 38, 76, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (3867) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 84, 18, 74, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (284789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 84, 18, 74, 6, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (129127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 84, 18, 74, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (25481) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 20, 13, 72, 77], ⟨areaIndex (3, 7, 9), true, ((mkRat (48519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [50, 69, 18, 14, 4, 28, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (3061) 25000))⟩⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [9], ⟨areaIndex (0, 4, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 88, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (315127) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [78, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (328133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [79, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (309713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 85], ⟨areaIndex (0, 7, 9), true, ((mkRat (152893) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [91, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (7711) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 90, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (141519) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 79, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (309713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [98, 96, 40, 72, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (26419) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 62, 9, 89], ⟨areaIndex (1, 3, 5), true, ((mkRat (24889) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 69, 1, 83, 9, 89], ⟨areaIndex (1, 5, 7), true, ((mkRat (109563) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [101, 18, 34, 3, 27, 72, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (33329) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [80, 18, 68, 72, 34, 92, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (196691) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 72, 26, 3, 33, 52], ⟨areaIndex (1, 3, 7), true, ((mkRat (122489) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [98, 14, 92, 34, 72, 68, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (60043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [98, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (5117) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [99, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (111367) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 96], ⟨areaIndex (0, 4, 9), false, ((mkRat (280381) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 106], ⟨areaIndex (0, 5, 7), true, ((mkRat (153043) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 100, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (72919) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 101, 93, 86, 94, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (157799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 101, 93, 86, 95, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (2723) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [87, 27, 14, 86, 6, 58, 104], ⟨areaIndex (3, 4, 5), true, ((mkRat (67277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 114, 9, 93, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (1964) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [115, 34, 14, 88, 3, 105, 102], ⟨areaIndex (1, 6, 7), true, ((mkRat (293221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [115, 34, 14, 88, 92, 111, 99], ⟨areaIndex (4, 6, 7), true, ((mkRat (374067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [115, 34, 14, 88, 96, 100, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (63181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 99, 110, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (96929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 117, 18, 74, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (551717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 117, 18, 74, 6, 107], ⟨areaIndex (0, 3, 6), true, ((mkRat (130333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 117, 18, 74, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (492481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 96, 95, 107, 111], ⟨areaIndex (3, 7, 9), true, ((mkRat (5441) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [108, 106, 18, 14, 4, 97, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (128981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 121, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (316333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [112, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (343799) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [113, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (6443) 20000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 118], ⟨areaIndex (0, 7, 9), true, ((mkRat (156181) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [124, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (314981) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 123, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (14741) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 113, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (6443) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 109], ⟨areaIndex (1, 3, 4), true, ((mkRat (19347) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [130, 128, 40, 107, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (111843) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 103, 9, 122], ⟨areaIndex (1, 3, 5), true, ((mkRat (25963) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 106, 1, 116, 9, 122], ⟨areaIndex (1, 5, 7), true, ((mkRat (233543) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [134, 18, 34, 3, 27, 107, 108], ⟨areaIndex (1, 3, 6), true, ((mkRat (88973) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [114, 18, 68, 107, 34, 92, 108], ⟨areaIndex (3, 4, 6), true, ((mkRat (212031) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [132, 5, 6, 21, 1, 129, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (25433) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 107, 26, 3, 33, 109], ⟨areaIndex (1, 3, 7), true, ((mkRat (5147) 20000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [132, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (50593) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [130, 14, 92, 34, 107, 140, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (12171) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [130, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (87763) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [140, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (143593) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [131, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (272199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 128], ⟨areaIndex (0, 4, 9), false, ((mkRat (277093) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 141], ⟨areaIndex (0, 5, 7), true, ((mkRat (30771) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 133, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (297843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 134, 125, 119, 126, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (2039) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 134, 125, 119, 127, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (28119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [120, 27, 14, 119, 6, 132, 137], ⟨areaIndex (3, 4, 5), true, ((mkRat (140191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 150, 9, 125, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (308603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [151, 34, 14, 121, 3, 139, 135], ⟨areaIndex (1, 6, 7), true, ((mkRat (306511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [151, 34, 14, 121, 92, 147, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (382169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [151, 34, 14, 121, 128, 133, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (32223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 131, 146, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (48543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 131, 146, 9, 46, 147], ⟨areaIndex (3, 4, 5), false, ((mkRat (34253) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 153, 18, 143, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (543273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 153, 18, 143, 6, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (133971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 153, 18, 143, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (484379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 128, 127, 142, 147], ⟨areaIndex (3, 7, 9), true, ((mkRat (113969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [144, 141, 18, 14, 4, 129, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (130921) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 158, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (319971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [148, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (1091) 3125))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [149, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (65319) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 154], ⟨areaIndex (0, 7, 9), true, ((mkRat (78723) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [161, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (316921) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 160, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (299969) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 149, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (65319) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 145], ⟨areaIndex (1, 3, 4), true, ((mkRat (39153) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [166, 9, 138, 162, 156], ⟨areaIndex (0, 2, 5), true, ((mkRat (128023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [167, 165, 40, 142, 48], ⟨areaIndex (3, 7, 9), true, ((mkRat (28863) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 136, 9, 159], ⟨areaIndex (1, 3, 5), true, ((mkRat (53337) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 141, 1, 152, 9, 159], ⟨areaIndex (1, 5, 7), true, ((mkRat (240313) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [172, 18, 34, 3, 27, 142, 144], ⟨areaIndex (1, 3, 6), true, ((mkRat (46247) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [150, 18, 140, 142, 34, 92, 144], ⟨areaIndex (3, 4, 6), true, ((mkRat (55297) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [169, 170, 6, 21, 1, 166, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (127667) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 142, 26, 3, 33, 145], ⟨areaIndex (1, 3, 7), true, ((mkRat (262381) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [169, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (101357) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [167, 14, 92, 34, 142, 178, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (123427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [167, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (7227) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 145], ⟨areaIndex (0, 3, 9), true, ((mkRat (94767) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [178, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [168, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (539953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 165], ⟨areaIndex (0, 4, 9), false, ((mkRat (68957) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 179], ⟨areaIndex (0, 5, 7), true, ((mkRat (309427) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 171, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (75363) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 172, 162, 155, 163, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (1657) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 172, 162, 155, 164, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (142837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [157, 27, 14, 155, 6, 169, 175], ⟨areaIndex (3, 4, 5), true, ((mkRat (285181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 189, 9, 162, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (612407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [190, 34, 14, 158, 3, 177, 173], ⟨areaIndex (1, 6, 7), true, ((mkRat (312561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [190, 34, 14, 158, 92, 186, 168], ⟨areaIndex (4, 6, 7), true, ((mkRat (193109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [190, 34, 14, 158, 165, 171, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (65053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 168, 185, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (24313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 168, 185, 9, 46, 186], ⟨areaIndex (3, 4, 5), false, ((mkRat (272963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 192, 18, 182, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (539053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 192, 18, 182, 6, 180], ⟨areaIndex (0, 3, 6), true, ((mkRat (27109) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 192, 18, 182, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (48033) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 165, 164, 180, 186], ⟨areaIndex (3, 7, 9), true, ((mkRat (116437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [183, 179, 18, 14, 4, 166, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (131567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 197, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (64309) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [187, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (3517) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [188, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (328837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 193], ⟨areaIndex (0, 7, 9), true, ((mkRat (158053) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [200, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (317567) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 199, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (302437) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 188, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (328837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 184], ⟨areaIndex (1, 3, 4), true, ((mkRat (157331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [205, 9, 176, 201, 195], ⟨areaIndex (0, 2, 5), true, ((mkRat (129293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 204, 40, 181, 184], ⟨areaIndex (3, 7, 9), true, ((mkRat (58597) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 174, 9, 198], ⟨areaIndex (1, 3, 5), true, ((mkRat (21651) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 179, 1, 191, 9, 198], ⟨areaIndex (1, 5, 7), true, ((mkRat (243843) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [211, 18, 34, 3, 27, 180, 183], ⟨areaIndex (1, 3, 6), true, ((mkRat (93971) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [189, 18, 178, 180, 34, 92, 183], ⟨areaIndex (3, 4, 6), true, ((mkRat (112429) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [208, 209, 6, 21, 1, 205, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (128019) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 180, 26, 3, 33, 184], ⟨areaIndex (1, 3, 7), true, ((mkRat (66113) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [208, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (6339) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [206, 14, 92, 34, 180, 217, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (62099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [206, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (183143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 184], ⟨areaIndex (0, 3, 9), true, ((mkRat (190799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [217, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (4491) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [207, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (537711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 204], ⟨areaIndex (0, 4, 9), false, ((mkRat (275221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 218], ⟨areaIndex (0, 5, 7), true, ((mkRat (155099) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 210, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (151597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 211, 201, 194, 202, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (1671) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 211, 201, 194, 203, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (144061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [196, 27, 14, 194, 6, 208, 214], ⟨areaIndex (3, 4, 5), true, ((mkRat (143667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 228, 9, 201, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (305127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [229, 34, 14, 197, 3, 216, 212], ⟨areaIndex (1, 6, 7), true, ((mkRat (63117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [229, 34, 14, 197, 92, 225, 207], ⟨areaIndex (4, 6, 7), true, ((mkRat (38817) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [229, 34, 14, 197, 204, 210, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (130687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 207, 224, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (97327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 207, 224, 9, 46, 225], ⟨areaIndex (3, 4, 5), false, ((mkRat (544961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 231, 18, 221, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (537019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 231, 18, 221, 6, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (17037) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 231, 18, 221, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (239189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 204, 203, 219, 225], ⟨areaIndex (3, 7, 9), true, ((mkRat (1838) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [222, 218, 18, 14, 4, 205, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (412) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 236, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (40287) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [226, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (3531) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [227, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (330061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 232], ⟨areaIndex (0, 7, 9), true, ((mkRat (316687) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [239, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (3973) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 238, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (18977) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 227, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (330061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 223], ⟨areaIndex (1, 3, 4), true, ((mkRat (78839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [244, 9, 215, 240, 234], ⟨areaIndex (0, 2, 5), true, ((mkRat (4061) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 243, 40, 220, 223], ⟨areaIndex (3, 7, 9), true, ((mkRat (58989) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 213, 9, 237], ⟨areaIndex (1, 3, 5), true, ((mkRat (13623) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 218, 1, 230, 9, 237], ⟨areaIndex (1, 5, 7), true, ((mkRat (9823) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [250, 18, 34, 3, 27, 219, 222], ⟨areaIndex (1, 3, 6), true, ((mkRat (37881) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [228, 18, 217, 219, 34, 92, 222], ⟨areaIndex (3, 4, 6), true, ((mkRat (45331) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [247, 248, 6, 21, 1, 244, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (128193) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 219, 26, 3, 33, 223], ⟨areaIndex (1, 3, 7), true, ((mkRat (66363) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [247, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (6341) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [245, 14, 92, 34, 219, 256, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (124569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [245, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (92169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 223], ⟨areaIndex (0, 3, 9), true, ((mkRat (95703) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [256, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (8983) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [246, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (536487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 243], ⟨areaIndex (0, 4, 9), false, ((mkRat (549861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 257], ⟨areaIndex (0, 5, 7), true, ((mkRat (310569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 249, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (151989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 250, 240, 233, 241, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (41949) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 250, 240, 233, 242, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (144671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [235, 27, 14, 233, 6, 247, 253], ⟨areaIndex (3, 4, 5), true, ((mkRat (144193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 267, 9, 240, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (304601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [268, 34, 14, 236, 3, 255, 251], ⟨areaIndex (1, 6, 7), true, ((mkRat (63413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [268, 34, 14, 236, 92, 264, 246], ⟨areaIndex (4, 6, 7), true, ((mkRat (389111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [268, 34, 14, 236, 243, 249, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (1637) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 246, 263, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (97363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 246, 263, 9, 46, 264], ⟨areaIndex (3, 4, 5), false, ((mkRat (272251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 270, 18, 260, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (268019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 270, 18, 260, 6, 258], ⟨areaIndex (0, 3, 6), true, ((mkRat (136661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 270, 18, 260, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (477437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 243, 242, 258, 264], ⟨areaIndex (3, 7, 9), true, ((mkRat (11819) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [261, 257, 18, 14, 4, 244, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (16497) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 275, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (322661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [265, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (88449) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [266, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (330671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 271], ⟨areaIndex (0, 7, 9), true, ((mkRat (1981) 6250))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [278, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (39747) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 277, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (30419) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 266, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (330671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 262], ⟨areaIndex (1, 3, 4), true, ((mkRat (39461) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [283, 9, 254, 279, 273], ⟨areaIndex (0, 2, 5), true, ((mkRat (65137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 282, 40, 259, 262], ⟨areaIndex (3, 7, 9), true, ((mkRat (59177) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 252, 9, 276], ⟨areaIndex (1, 3, 5), true, ((mkRat (109341) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 257, 1, 269, 9, 276], ⟨areaIndex (1, 5, 7), true, ((mkRat (12321) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [289, 18, 34, 3, 27, 258, 261], ⟨areaIndex (1, 3, 6), true, ((mkRat (23771) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [267, 18, 256, 258, 34, 92, 261], ⟨areaIndex (3, 4, 6), true, ((mkRat (28449) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [286, 287, 6, 21, 1, 283, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (64139) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 258, 26, 3, 33, 262], ⟨areaIndex (1, 3, 7), true, ((mkRat (53187) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [286, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (3171) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [284, 14, 92, 34, 258, 295, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (124747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [284, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (2889) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 262], ⟨areaIndex (0, 3, 9), true, ((mkRat (383393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [295, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (17967) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [285, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (535877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 282], ⟨areaIndex (0, 4, 9), false, ((mkRat (137397) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 296], ⟨areaIndex (0, 5, 7), true, ((mkRat (310747) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 288, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (152177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 289, 279, 272, 280, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (8407) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 289, 279, 272, 281, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (72487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [274, 27, 14, 272, 6, 286, 292], ⟨areaIndex (3, 4, 5), true, ((mkRat (288907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 306, 9, 279, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (608681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [307, 34, 14, 275, 3, 294, 290], ⟨areaIndex (1, 6, 7), true, ((mkRat (317787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [307, 34, 14, 275, 92, 303, 285], ⟨areaIndex (4, 6, 7), true, ((mkRat (38957) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [307, 34, 14, 275, 282, 288, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (32773) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 285, 302, 9, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (4869) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 285, 302, 9, 46, 303], ⟨areaIndex (3, 4, 5), false, ((mkRat (272141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 309, 18, 299, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (13389) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 309, 18, 299, 6, 297], ⟨areaIndex (0, 3, 6), true, ((mkRat (136831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 309, 18, 299, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (238489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 282, 281, 297, 303], ⟨areaIndex (3, 7, 9), true, ((mkRat (23691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [300, 296, 18, 14, 4, 283, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (132043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [27, 311, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (14169) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [308, 318, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (694167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 314, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (322831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [304, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (17707) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [305, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (165487) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 310], ⟨areaIndex (0, 7, 9), true, ((mkRat (79273) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [317, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (318043) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 316, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (60891) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 305, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (165487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [9, 319, 1, 302, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (24349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 301], ⟨areaIndex (1, 3, 4), true, ((mkRat (157923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [324, 9, 293, 320, 312], ⟨areaIndex (0, 2, 5), true, ((mkRat (32607) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 323, 40, 298, 301], ⟨areaIndex (3, 7, 9), true, ((mkRat (59267) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 291, 9, 315], ⟨areaIndex (1, 3, 5), true, ((mkRat (109521) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 296, 1, 308, 9, 315], ⟨areaIndex (1, 5, 7), true, ((mkRat (15427) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [331, 18, 34, 319, 27, 297, 300], ⟨areaIndex (1, 3, 6), true, ((mkRat (190573) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [306, 18, 295, 297, 34, 92, 300], ⟨areaIndex (3, 4, 6), true, ((mkRat (228053) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [328, 329, 6, 21, 1, 324, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (128319) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 297, 26, 319, 33, 301], ⟨areaIndex (1, 3, 7), true, ((mkRat (26619) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [328, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (101479) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [325, 14, 92, 34, 297, 337, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (12483) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 327, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (70849) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [308, 339, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (694183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [325, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (185161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 301], ⟨areaIndex (0, 3, 9), true, ((mkRat (191833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [337, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [326, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (267787) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 323], ⟨areaIndex (0, 4, 9), false, ((mkRat (34341) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 338], ⟨areaIndex (0, 5, 7), true, ((mkRat (31083) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 330, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (152267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 331, 320, 327, 321, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (42079) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 331, 320, 327, 322, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (72563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [313, 27, 14, 327, 6, 328, 334], ⟨areaIndex (3, 4, 5), true, ((mkRat (289163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 350, 9, 320, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (24337) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [351, 34, 14, 314, 340, 336, 332], ⟨areaIndex (1, 6, 7), true, ((mkRat (31817) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [351, 34, 14, 314, 92, 347, 326], ⟨areaIndex (4, 6, 7), true, ((mkRat (194897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [351, 34, 14, 314, 323, 330, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (32789) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 326, 346, 9, 1, 340], ⟨areaIndex (0, 1, 5), true, ((mkRat (48703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 326, 346, 9, 46, 347], ⟨areaIndex (3, 4, 5), false, ((mkRat (544179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 353, 18, 343, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (535327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 353, 18, 343, 6, 341], ⟨areaIndex (0, 3, 6), true, ((mkRat (136911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 353, 18, 343, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (238377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 323, 322, 341, 347], ⟨areaIndex (3, 7, 9), true, ((mkRat (59291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [344, 338, 18, 14, 4, 324, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (132077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [27, 355, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (141703) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [352, 362, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (43411) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 358, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (322911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [348, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (88579) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [349, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (165563) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 354], ⟨areaIndex (0, 7, 9), true, ((mkRat (79289) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [361, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (318077) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 360, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (152291) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 349, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (165563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [9, 363, 1, 346, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (24361) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 345], ⟨areaIndex (1, 3, 4), true, ((mkRat (157961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [368, 9, 335, 364, 356], ⟨areaIndex (0, 2, 5), true, ((mkRat (65251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 367, 40, 342, 345], ⟨areaIndex (3, 7, 9), true, ((mkRat (118619) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [34, 1, 27, 6, 333, 9, 359], ⟨areaIndex (1, 3, 5), true, ((mkRat (27403) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 7), [27, 92, 338, 1, 352, 9, 359], ⟨areaIndex (1, 5, 7), true, ((mkRat (247039) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [350, 18, 337, 341, 34, 92, 344], ⟨areaIndex (3, 4, 6), true, ((mkRat (228279) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [372, 373, 6, 21, 1, 368, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (128339) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 3 7), [0, 40, 341, 26, 363, 33, 345], ⟨areaIndex (1, 3, 7), true, ((mkRat (4162) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [372, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (101483) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [369, 14, 92, 34, 341, 380, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (12487) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 371, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (70861) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [352, 382, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (347307) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [369, 6, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (23161) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 6, 345], ⟨areaIndex (0, 3, 9), true, ((mkRat (191899) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [380, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (287483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [370, 48, 9], ⟨areaIndex (0, 5, 7), false, ((mkRat (267711) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 48, 367], ⟨areaIndex (0, 4, 9), false, ((mkRat (34337) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 381], ⟨areaIndex (0, 5, 7), true, ((mkRat (31087) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 374, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (304619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [42, 375, 364, 371, 365, 25, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (168411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [42, 375, 364, 371, 366, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (72601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [357, 27, 14, 371, 6, 372, 377], ⟨areaIndex (3, 4, 5), true, ((mkRat (72323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 393, 9, 364, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (76037) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [394, 34, 14, 358, 383, 379, 376], ⟨areaIndex (1, 6, 7), true, ((mkRat (159211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [394, 34, 14, 358, 92, 390, 370], ⟨areaIndex (4, 6, 7), true, ((mkRat (194951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 9, false⟩, [394, 34, 14, 358, 367, 374, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (131187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [48, 370, 389, 9, 1, 383], ⟨areaIndex (0, 1, 5), true, ((mkRat (24363) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [48, 370, 389, 9, 46, 390], ⟨areaIndex (3, 4, 5), false, ((mkRat (544129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [48, 396, 18, 386, 43, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (267607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [48, 396, 18, 386, 6, 384], ⟨areaIndex (0, 3, 6), true, ((mkRat (2739) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [48, 40, 367, 366, 384, 390], ⟨areaIndex (3, 7, 9), true, ((mkRat (59321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [387, 381, 18, 14, 4, 368, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (66047) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [27, 398, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (70863) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [395, 404, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (347437) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [34, 401, 14], ⟨areaIndex (0, 3, 5), true, ((mkRat (6459) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [391, 9, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (354411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [392, 9, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (165601) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [18, 19, 397], ⟨areaIndex (0, 7, 9), true, ((mkRat (317187) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [403, 30, 34], ⟨areaIndex (2, 3, 5), true, ((mkRat (159047) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 402, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (152321) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [40, 392, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (165601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [9, 405, 1, 389, 48], ⟨areaIndex (0, 1, 5), true, ((mkRat (97477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 1, 26, 6, 388], ⟨areaIndex (1, 3, 4), true, ((mkRat (157979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [410, 9, 378, 406, 399], ⟨areaIndex (0, 2, 5), true, ((mkRat (65269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 409, 40, 385, 388], ⟨areaIndex (3, 7, 9), true, ((mkRat (118661) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [393, 18, 380, 384, 34, 92, 387], ⟨areaIndex (3, 4, 6), true, ((mkRat (228391) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [414, 415, 6, 21, 1, 410, 42], ⟨areaIndex (2, 4, 5), true, ((mkRat (32087) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [414, 14, 6, 27, 1, 34, 42], ⟨areaIndex (4, 5, 6), true, ((mkRat (25371) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [411, 14, 92, 34, 384, 419, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (124889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [27, 413, 14], ⟨areaIndex (0, 1, 6), true, ((mkRat (283477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [395, 421, 18], ⟨areaIndex (0, 1, 7), true, ((mkRat (694899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [418, 415, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (175943) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [419, 9, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (71871) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [14, 18, 420], ⟨areaIndex (0, 5, 7), true, ((mkRat (310889) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 416, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (304661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [400, 27, 14, 413, 6, 414, 417], ⟨areaIndex (3, 4, 5), true, ((mkRat (72339) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 427, 9, 406, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (76029) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [428, 34, 14, 401, 92, 426, 412], ⟨areaIndex (4, 6, 7), true, ((mkRat (97489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [48, 429, 18, 424, 48], ⟨areaIndex (0, 4, 6), false, ((mkRat (29787) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 423 (0, 2, 4) true, [((mkRat (-175943) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 92 (0, 4, 7) false, [((mkRat (-411711) 500000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 422 (0, 1, 7) false, [((mkRat (-694899) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 407 (0, 4, 8) false, [((mkRat (-354411) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 29 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 426 (3, 4, 7) false, [((mkRat (-1304661) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 40 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 425 (0, 5, 7) false, [((mkRat (-310889) 1000000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 18 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 424 (0, 4, 6) false, [((mkRat (-71871) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 430 (0, 4, 6) false, [((mkRat (29787) 62500), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 408 (0, 4, 9) false, [((mkRat (-165601) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 412 (4, 5, 7) true, [((mkRat (-165601) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 429 (4, 6, 7) true, [((mkRat (-97489) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 41 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.mesh (0, 4, 7, 9, 5, 6) true 0), [((mkRat (-365211) 500000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [8])]⟩],
    [⟨0, 2, true, ((mkRat (101289) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (175943) 500000))⟩,
    ⟨2, 8, true, ((mkRat (431937) 500000))⟩,
    ⟨3, 0, true, ((mkRat (694899) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (205743) 500000))⟩,
    ⟨5, 1, false, ((mkRat (918117) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (87889) 100000))⟩,
    ⟨7, 9, true, ((mkRat (109297) 250000))⟩,
    ⟨8, 13, false, ((mkRat (865511) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (843937) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (63473) 500000))⟩,
    ⟨11, 5, true, ((mkRat (91597) 250000))⟩,
    ⟨12, 7, true, ((mkRat (28471) 125000))⟩,
    ⟨13, 6, true, ((mkRat (154333) 500000))⟩,
    ⟨14, 6, false, ((mkRat (21609) 31250))⟩,
    ⟨15, 12, true, ((mkRat (376909) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (351391) 500000))⟩,
    ⟨17, 7, false, ((mkRat (269477) 500000))⟩,
    ⟨18, 13, true, ((mkRat (493181) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (39691) 100000))⟩,
    ⟨20, 11, true, ((mkRat (122759) 200000))⟩,
    ⟨21, 4, false, ((mkRat (74999) 200000))⟩,
    ⟨2, 8, true, ((mkRat (10801) 12500))⟩,
    ⟨5, 1, false, ((mkRat (917939) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (43223) 50000))⟩,
    ⟨9, 12, false, ((mkRat (210927) 250000))⟩,
    ⟨10, 4, true, ((mkRat (63537) 500000))⟩,
    ⟨11, 5, true, ((mkRat (91611) 250000))⟩,
    ⟨12, 7, true, ((mkRat (45589) 200000))⟩,
    ⟨13, 6, true, ((mkRat (154341) 500000))⟩,
    ⟨14, 6, false, ((mkRat (690509) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (377067) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (8783) 12500))⟩,
    ⟨18, 13, true, ((mkRat (246621) 500000))⟩,
    ⟨21, 4, false, ((mkRat (374939) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (101313) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (109303) 250000))⟩,
    ⟨8, 13, false, ((mkRat (108039) 125000))⟩,
    ⟨12, 7, true, ((mkRat (227959) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (702629) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (198447) 500000))⟩,
    ⟨20, 11, true, ((mkRat (613819) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (374921) 1000000))⟩],
    [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198447) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109303) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (613819) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]⟩⟩

def bittt_node_rmpppmmmmmppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmmppStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppmmmmmppStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmmppStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmmppStage0Facts1 : List SFact := bittt_node_rmpppmmmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage0Facts0
theorem bittt_node_rmpppmmmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts0 bittt_node_rmpppmmmmmppStage0SignData1 = some bittt_node_rmpppmmmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmmppStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmmppStage0Facts2 : List SFact := bittt_node_rmpppmmmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage0Facts1
theorem bittt_node_rmpppmmmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts1 bittt_node_rmpppmmmmmppStage0SignData2 = some bittt_node_rmpppmmmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmmppStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmmppStage0Facts3 : List SFact := bittt_node_rmpppmmmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage0Facts2
theorem bittt_node_rmpppmmmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts2 bittt_node_rmpppmmmmmppStage0SignData3 = some bittt_node_rmpppmmmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmmppStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmmppStage0Facts4 : List SFact := bittt_node_rmpppmmmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage0Facts3
theorem bittt_node_rmpppmmmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts3 bittt_node_rmpppmmmmmppStage0SignData4 = some bittt_node_rmpppmmmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmmppStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmmppStage0Facts5 : List SFact := bittt_node_rmpppmmmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage0Facts4
theorem bittt_node_rmpppmmmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts4 bittt_node_rmpppmmmmmppStage0SignData5 = some bittt_node_rmpppmmmmmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts0 bittt_node_rmpppmmmmmppStage0.signs = some bittt_node_rmpppmmmmmppStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmmppStage0SignData1 ++ (bittt_node_rmpppmmmmmppStage0SignData2 ++ (bittt_node_rmpppmmmmmppStage0SignData3 ++ (bittt_node_rmpppmmmmmppStage0SignData4 ++ (bittt_node_rmpppmmmmmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts0 steps = some bittt_node_rmpppmmmmmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmppStage0Signs4_checked (bittt_node_rmpppmmmmmppStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.area.seeds (48,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Seeds_checked : bittt_node_rmpppmmmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppStage0Seeds0_checked, bittt_node_rmpppmmmmmppStage0Seeds1_checked, bittt_node_rmpppmmmmmppStage0Seeds2_checked, bittt_node_rmpppmmmmmppStage0Seeds3_checked, bittt_node_rmpppmmmmmppStage0Seeds4_checked, bittt_node_rmpppmmmmmppStage0Seeds5_checked, bittt_node_rmpppmmmmmppStage0Seeds6_checked]

def bittt_node_rmpppmmmmmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (14251736653) 125000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (739824113) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨234, false, ((mkRat (86584961603) 113375000000))⟩,
    ⟨57, false, ((mkRat (73843) 125000))⟩,
    ⟨46, false, ((mkRat (73843) 125000))⟩,
    ⟨49, false, ((mkRat (73843) 125000))⟩,
    ⟨15, true, ((mkRat (9399) 100000))⟩,
    ⟨36, true, ((mkRat (53953) 500000))⟩,
    ⟨136, true, ((mkRat (25201) 250000))⟩,
    ⟨37, true, ((mkRat (136029) 1000000))⟩,
    ⟨134, true, ((mkRat (5863) 40000))⟩,
    ⟨379, true, ((mkRat (93993) 1000000))⟩,
    ⟨135, true, ((mkRat (40611) 250000))⟩,
    ⟨345, true, ((mkRat (46809) 250000))⟩,
    ⟨136, true, ((mkRat (156243) 1000000))⟩,
    ⟨346, true, ((mkRat (90227) 500000))⟩,
    ⟨167, true, ((mkRat (220991) 1000000))⟩,
    ⟨245, true, ((mkRat (120597) 1000000))⟩,
    ⟨458, true, ((mkRat (24373) 250000))⟩,
    ⟨456, true, ((mkRat (100219) 1000000))⟩,
    ⟨567, true, ((mkRat (117131) 1000000))⟩,
    ⟨16, false, ((mkRat (686009) 1000000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨35, true, ((mkRat (146953) 500000))⟩,
    ⟨46, true, ((mkRat (286219) 1000000))⟩,
    ⟨48, true, ((mkRat (70873) 250000))⟩,
    ⟨57, true, ((mkRat (303131) 1000000))⟩,
    ⟨347, true, ((mkRat (279993) 1000000))⟩,
    ⟨458, true, ((mkRat (70713) 500000))⟩,
    ⟨459, true, ((mkRat (61607) 500000))⟩,
    ⟨345, true, ((mkRat (122479) 500000))⟩,
    ⟨35, false, ((mkRat (653393) 1000000))⟩,
    ⟨467, true, ((mkRat (356571) 1000000))⟩,
    ⟨679, true, ((mkRat (23923) 200000))⟩,
    ⟨15, true, ((mkRat (96321) 1000000))⟩,
    ⟨345, false, ((mkRat (556403) 1000000))⟩,
    ⟨16, false, ((mkRat (114381) 200000))⟩,
    ⟨36, true, ((mkRat (126831) 1000000))⟩,
    ⟨46, false, ((mkRat (513173) 1000000))⟩,
    ⟨379, true, ((mkRat (96047) 1000000))⟩,
    ⟨236, true, ((mkRat (122281) 1000000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨35, true, ((mkRat (312831) 1000000))⟩,
    ⟨48, true, ((mkRat (163713) 500000))⟩,
    ⟨49, true, ((mkRat (154607) 500000))⟩,
    ⟨79, true, ((mkRat (61123) 200000))⟩,
    ⟨235, true, ((mkRat (308281) 1000000))⟩,
    ⟨347, true, ((mkRat (282047) 1000000))⟩,
    ⟨457, true, ((mkRat (154607) 500000))⟩,
    ⟨25, true, ((mkRat (119331) 1000000))⟩,
    ⟨379, true, ((mkRat (104439) 1000000))⟩,
    ⟨135, true, ((mkRat (98523) 500000))⟩,
    ⟨136, true, ((mkRat (164569) 1000000))⟩,
    ⟨346, true, ((mkRat (48593) 250000))⟩,
    ⟨245, true, ((mkRat (1241) 10000))⟩,
    ⟨567, true, ((mkRat (23861) 200000))⟩,
    ⟨37, true, ((mkRat (1967) 12500))⟩,
    ⟨57, false, ((mkRat (56053) 100000))⟩,
    ⟨49, false, ((mkRat (564129) 1000000))⟩,
    ⟨57, true, ((mkRat (61061) 200000))⟩,
    ⟨347, true, ((mkRat (290439) 1000000))⟩,
    ⟨458, true, ((mkRat (39277) 250000))⟩,
    ⟨459, true, ((mkRat (33901) 250000))⟩,
    ⟨345, true, ((mkRat (26707) 100000))⟩,
    ⟨35, false, ((mkRat (631281) 1000000))⟩,
    ⟨467, true, ((mkRat (372729) 1000000))⟩,
    ⟨679, true, ((mkRat (126007) 1000000))⟩,
    ⟨15, true, ((mkRat (96531) 1000000))⟩,
    ⟨345, false, ((mkRat (110631) 200000))⟩,
    ⟨16, false, ((mkRat (277561) 500000))⟩,
    ⟨36, true, ((mkRat (127737) 1000000))⟩,
    ⟨46, false, ((mkRat (99403) 200000))⟩,
    ⟨379, true, ((mkRat (53699) 500000))⟩,
    ⟨236, true, ((mkRat (64359) 500000))⟩,
    ⟨35, true, ((mkRat (313737) 1000000))⟩,
    ⟨48, true, ((mkRat (85777) 250000))⟩,
    ⟨49, true, ((mkRat (80401) 250000))⟩,
    ⟨79, true, ((mkRat (312007) 1000000))⟩,
    ⟨235, true, ((mkRat (157359) 500000))⟩,
    ⟨347, true, ((mkRat (146699) 500000))⟩,
    ⟨457, true, ((mkRat (80401) 250000))⟩,
    ⟨134, true, ((mkRat (15349) 100000))⟩,
    ⟨25, true, ((mkRat (123299) 1000000))⟩,
    ⟨379, true, ((mkRat (22057) 200000))⟩,
    ⟨135, true, ((mkRat (20501) 100000))⟩,
    ⟨136, true, ((mkRat (87633) 500000))⟩,
    ⟨346, true, ((mkRat (209063) 1000000))⟩,
    ⟨245, true, ((mkRat (126133) 1000000))⟩,
    ⟨456, true, ((mkRat (50431) 500000))⟩,
    ⟨567, true, ((mkRat (6039) 50000))⟩,
    ⟨37, true, ((mkRat (168711) 1000000))⟩,
    ⟨46, true, ((mkRat (143431) 500000))⟩,
    ⟨57, false, ((mkRat (27407) 50000))⟩,
    ⟨49, false, ((mkRat (557737) 1000000))⟩,
    ⟨57, true, ((mkRat (15339) 50000))⟩,
    ⟨347, true, ((mkRat (59257) 200000))⟩,
    ⟨458, true, ((mkRat (162229) 1000000))⟩,
    ⟨459, true, ((mkRat (69933) 500000))⟩,
    ⟨345, true, ((mkRat (277839) 1000000))⟩,
    ⟨35, false, ((mkRat (19391) 31250))⟩,
    ⟨467, true, ((mkRat (190251) 500000))⟩,
    ⟨679, true, ((mkRat (64207) 500000))⟩,
    ⟨15, true, ((mkRat (48337) 500000))⟩,
    ⟨345, false, ((mkRat (551071) 1000000))⟩,
    ⟨16, false, ((mkRat (68381) 125000))⟩,
    ⟨36, true, ((mkRat (5249) 40000))⟩,
    ⟨46, false, ((mkRat (244621) 500000))⟩,
    ⟨379, true, ((mkRat (112317) 1000000))⟩,
    ⟨236, true, ((mkRat (130617) 1000000))⟩,
    ⟨35, true, ((mkRat (12689) 40000))⟩,
    ⟨48, true, ((mkRat (348229) 1000000))⟩,
    ⟨49, true, ((mkRat (162933) 500000))⟩,
    ⟨79, true, ((mkRat (157207) 500000))⟩,
    ⟨235, true, ((mkRat (316617) 1000000))⟩,
    ⟨347, true, ((mkRat (298317) 1000000))⟩,
    ⟨457, true, ((mkRat (162933) 500000))⟩,
    ⟨134, true, ((mkRat (155249) 1000000))⟩,
    ⟨25, true, ((mkRat (126041) 1000000))⟩,
    ⟨379, true, ((mkRat (56861) 500000))⟩,
    ⟨135, true, ((mkRat (2103) 10000))⟩,
    ⟨136, true, ((mkRat (45513) 250000))⟩,
    ⟨346, true, ((mkRat (217889) 1000000))⟩,
    ⟨245, true, ((mkRat (15869) 125000))⟩,
    ⟨456, true, ((mkRat (50513) 500000))⟩,
    ⟨567, true, ((mkRat (15303) 125000))⟩,
    ⟨37, true, ((mkRat (17363) 100000))⟩,
    ⟨39, true, ((mkRat (9333) 25000))⟩,
    ⟨46, true, ((mkRat (143513) 500000))⟩,
    ⟨57, false, ((mkRat (271939) 500000))⟩,
    ⟨49, false, ((mkRat (55533) 100000))⟩,
    ⟨57, true, ((mkRat (38553) 125000))⟩,
    ⟨347, true, ((mkRat (149861) 500000))⟩,
    ⟨458, true, ((mkRat (10291) 62500))⟩,
    ⟨459, true, ((mkRat (141971) 1000000))⟩,
    ⟨345, true, ((mkRat (141199) 500000))⟩,
    ⟨35, false, ((mkRat (615953) 1000000))⟩,
    ⟨467, true, ((mkRat (192181) 500000))⟩,
    ⟨679, true, ((mkRat (129559) 1000000))⟩,
    ⟨15, true, ((mkRat (96833) 1000000))⟩,
    ⟨345, false, ((mkRat (549047) 1000000))⟩,
    ⟨16, false, ((mkRat (543039) 1000000))⟩,
    ⟨36, true, ((mkRat (1659) 12500))⟩,
    ⟨46, false, ((mkRat (242691) 500000))⟩,
    ⟨379, true, ((mkRat (3583) 31250))⟩,
    ⟨236, true, ((mkRat (131237) 1000000))⟩,
    ⟨35, true, ((mkRat (996) 3125))⟩,
    ⟨48, true, ((mkRat (5479) 15625))⟩,
    ⟨49, true, ((mkRat (327971) 1000000))⟩,
    ⟨79, true, ((mkRat (315559) 1000000))⟩,
    ⟨235, true, ((mkRat (317237) 1000000))⟩,
    ⟨347, true, ((mkRat (18791) 62500))⟩,
    ⟨457, true, ((mkRat (327971) 1000000))⟩,
    ⟨134, true, ((mkRat (77961) 500000))⟩,
    ⟨25, true, ((mkRat (12743) 100000))⟩,
    ⟨379, true, ((mkRat (23073) 200000))⟩,
    ⟨135, true, ((mkRat (213273) 1000000))⟩,
    ⟨136, true, ((mkRat (46207) 250000))⟩,
    ⟨346, true, ((mkRat (11067) 50000))⟩,
    ⟨245, true, ((mkRat (127311) 1000000))⟩,
    ⟨456, true, ((mkRat (101089) 1000000))⟩,
    ⟨567, true, ((mkRat (30789) 250000))⟩,
    ⟨37, true, ((mkRat (175969) 1000000))⟩,
    ⟨39, true, ((mkRat (375727) 1000000))⟩,
    ⟨46, true, ((mkRat (287089) 1000000))⟩,
    ⟨57, false, ((mkRat (541773) 1000000))⟩,
    ⟨49, false, ((mkRat (110837) 200000))⟩,
    ⟨57, true, ((mkRat (77289) 250000))⟩,
    ⟨347, true, ((mkRat (60273) 200000))⟩,
    ⟨458, true, ((mkRat (82981) 500000))⟩,
    ⟨459, true, ((mkRat (17889) 125000))⟩,
    ⟨345, true, ((mkRat (35551) 125000))⟩,
    ⟨35, false, ((mkRat (613943) 1000000))⟩,
    ⟨467, true, ((mkRat (386197) 1000000))⟩,
    ⟨679, true, ((mkRat (130101) 1000000))⟩,
    ⟨15, true, ((mkRat (96903) 1000000))⟩,
    ⟨345, false, ((mkRat (274067) 500000))⟩,
    ⟨16, false, ((mkRat (541133) 1000000))⟩,
    ⟨36, true, ((mkRat (133429) 1000000))⟩,
    ⟨46, false, ((mkRat (483547) 1000000))⟩,
    ⟨379, true, ((mkRat (1809) 15625))⟩,
    ⟨236, true, ((mkRat (32873) 250000))⟩,
    ⟨35, true, ((mkRat (319429) 1000000))⟩,
    ⟨48, true, ((mkRat (175981) 500000))⟩,
    ⟨49, true, ((mkRat (41139) 125000))⟩,
    ⟨79, true, ((mkRat (316101) 1000000))⟩,
    ⟨235, true, ((mkRat (79373) 250000))⟩,
    ⟨347, true, ((mkRat (18861) 62500))⟩,
    ⟨457, true, ((mkRat (41139) 125000))⟩,
    ⟨134, true, ((mkRat (39061) 250000))⟩,
    ⟨25, true, ((mkRat (128059) 1000000))⟩,
    ⟨379, true, ((mkRat (58049) 500000))⟩,
    ⟨135, true, ((mkRat (26827) 125000))⟩,
    ⟨136, true, ((mkRat (93089) 500000))⟩,
    ⟨346, true, ((mkRat (111501) 500000))⟩,
    ⟨245, true, ((mkRat (63737) 500000))⟩,
    ⟨456, true, ((mkRat (101119) 1000000))⟩,
    ⟨567, true, ((mkRat (24701) 200000))⟩,
    ⟨37, true, ((mkRat (177089) 1000000))⟩,
    ⟨39, true, ((mkRat (47109) 125000))⟩,
    ⟨46, true, ((mkRat (287119) 1000000))⟩,
    ⟨57, false, ((mkRat (67579) 125000))⟩,
    ⟨49, false, ((mkRat (553643) 1000000))⟩,
    ⟨57, true, ((mkRat (61901) 200000))⟩,
    ⟨347, true, ((mkRat (151049) 500000))⟩,
    ⟨458, true, ((mkRat (166601) 1000000))⟩,
    ⟨459, true, ((mkRat (143673) 1000000))⟩,
    ⟨345, true, ((mkRat (4459) 15625))⟩,
    ⟨35, false, ((mkRat (24519) 40000))⟩,
    ⟨467, true, ((mkRat (387073) 1000000))⟩,
    ⟨679, true, ((mkRat (130353) 1000000))⟩,
    ⟨15, true, ((mkRat (96937) 1000000))⟩,
    ⟨345, false, ((mkRat (68463) 125000))⟩,
    ⟨16, false, ((mkRat (540223) 1000000))⟩,
    ⟨36, true, ((mkRat (16721) 125000))⟩,
    ⟨46, false, ((mkRat (482671) 1000000))⟩,
    ⟨379, true, ((mkRat (23259) 200000))⟩,
    ⟨236, true, ((mkRat (131617) 1000000))⟩,
    ⟨35, true, ((mkRat (39971) 125000))⟩,
    ⟨48, true, ((mkRat (352601) 1000000))⟩,
    ⟨49, true, ((mkRat (329673) 1000000))⟩,
    ⟨79, true, ((mkRat (316353) 1000000))⟩,
    ⟨235, true, ((mkRat (317617) 1000000))⟩,
    ⟨347, true, ((mkRat (60459) 200000))⟩,
    ⟨457, true, ((mkRat (329673) 1000000))⟩,
    ⟨134, true, ((mkRat (156397) 1000000))⟩,
    ⟨25, true, ((mkRat (64177) 500000))⟩,
    ⟨379, true, ((mkRat (58223) 500000))⟩,
    ⟨135, true, ((mkRat (107633) 500000))⟩,
    ⟨136, true, ((mkRat (299) 1600))⟩,
    ⟨346, true, ((mkRat (111929) 500000))⟩,
    ⟨245, true, ((mkRat (127551) 1000000))⟩,
    ⟨456, true, ((mkRat (101133) 1000000))⟩,
    ⟨567, true, ((mkRat (12367) 100000))⟩,
    ⟨37, true, ((mkRat (22201) 125000))⟩,
    ⟨39, true, ((mkRat (188707) 500000))⟩,
    ⟨46, true, ((mkRat (287133) 1000000))⟩,
    ⟨57, false, ((mkRat (540071) 1000000))⟩,
    ⟨49, false, ((mkRat (553391) 1000000))⟩,
    ⟨57, true, ((mkRat (30967) 100000))⟩,
    ⟨347, true, ((mkRat (151223) 500000))⟩,
    ⟨458, true, ((mkRat (166913) 1000000))⟩,
    ⟨459, true, ((mkRat (143947) 1000000))⟩,
    ⟨345, true, ((mkRat (5717) 20000))⟩,
    ⟨35, false, ((mkRat (612501) 1000000))⟩,
    ⟨467, true, ((mkRat (77499) 200000))⟩,
    ⟨679, true, ((mkRat (130473) 1000000))⟩,
    ⟨15, true, ((mkRat (96953) 1000000))⟩,
    ⟨345, false, ((mkRat (219) 400))⟩,
    ⟨16, false, ((mkRat (107957) 200000))⟩,
    ⟨36, true, ((mkRat (66963) 500000))⟩,
    ⟨46, false, ((mkRat (482249) 1000000))⟩,
    ⟨379, true, ((mkRat (116539) 1000000))⟩,
    ⟨236, true, ((mkRat (65839) 500000))⟩,
    ⟨35, true, ((mkRat (159963) 500000))⟩,
    ⟨48, true, ((mkRat (352913) 1000000))⟩,
    ⟨49, true, ((mkRat (329947) 1000000))⟩,
    ⟨79, true, ((mkRat (316473) 1000000))⟩,
    ⟨235, true, ((mkRat (158839) 500000))⟩,
    ⟨347, true, ((mkRat (302539) 1000000))⟩,
    ⟨457, true, ((mkRat (329947) 1000000))⟩,
    ⟨134, true, ((mkRat (39117) 250000))⟩,
    ⟨25, true, ((mkRat (64247) 500000))⟩,
    ⟨379, true, ((mkRat (116611) 1000000))⟩,
    ⟨135, true, ((mkRat (215589) 1000000))⟩,
    ⟨136, true, ((mkRat (93607) 500000))⟩,
    ⟨346, true, ((mkRat (112137) 500000))⟩,
    ⟨245, true, ((mkRat (31897) 250000))⟩,
    ⟨456, true, ((mkRat (101139) 1000000))⟩,
    ⟨567, true, ((mkRat (123747) 1000000))⟩,
    ⟨37, true, ((mkRat (44463) 250000))⟩,
    ⟨39, true, ((mkRat (188833) 500000))⟩,
    ⟨46, true, ((mkRat (287139) 1000000))⟩,
    ⟨57, false, ((mkRat (539797) 1000000))⟩,
    ⟨49, false, ((mkRat (553271) 1000000))⟩,
    ⟨57, true, ((mkRat (309747) 1000000))⟩,
    ⟨347, true, ((mkRat (302611) 1000000))⟩,
    ⟨458, true, ((mkRat (167067) 1000000))⟩,
    ⟨459, true, ((mkRat (144083) 1000000))⟩,
    ⟨345, true, ((mkRat (143039) 500000))⟩,
    ⟨35, false, ((mkRat (612273) 1000000))⟩,
    ⟨467, true, ((mkRat (387697) 1000000))⟩,
    ⟨679, true, ((mkRat (13053) 100000))⟩,
    ⟨15, true, ((mkRat (303) 3125))⟩,
    ⟨345, false, ((mkRat (109481) 200000))⟩,
    ⟨16, false, ((mkRat (21583) 40000))⟩,
    ⟨36, true, ((mkRat (133999) 1000000))⟩,
    ⟨46, false, ((mkRat (482047) 1000000))⟩,
    ⟨379, true, ((mkRat (58327) 500000))⟩,
    ⟨236, true, ((mkRat (131709) 1000000))⟩,
    ⟨35, true, ((mkRat (319999) 1000000))⟩,
    ⟨48, true, ((mkRat (353067) 1000000))⟩,
    ⟨49, true, ((mkRat (330083) 1000000))⟩,
    ⟨79, true, ((mkRat (31653) 100000))⟩,
    ⟨235, true, ((mkRat (317709) 1000000))⟩,
    ⟨347, true, ((mkRat (151327) 500000))⟩,
    ⟨457, true, ((mkRat (330083) 1000000))⟩,
    ⟨134, true, ((mkRat (78251) 500000))⟩,
    ⟨25, true, ((mkRat (128561) 1000000))⟩,
    ⟨379, true, ((mkRat (7293) 62500))⟩,
    ⟨135, true, ((mkRat (3371) 15625))⟩,
    ⟨136, true, ((mkRat (93689) 500000))⟩,
    ⟨346, true, ((mkRat (8979) 40000))⟩,
    ⟨245, true, ((mkRat (63803) 500000))⟩,
    ⟨456, true, ((mkRat (101143) 1000000))⟩,
    ⟨567, true, ((mkRat (15473) 125000))⟩,
    ⟨37, true, ((mkRat (177967) 1000000))⟩,
    ⟨39, true, ((mkRat (188893) 500000))⟩,
    ⟨46, true, ((mkRat (287143) 1000000))⟩,
    ⟨57, false, ((mkRat (539661) 1000000))⟩,
    ⟨49, false, ((mkRat (276607) 500000))⟩,
    ⟨57, true, ((mkRat (38723) 125000))⟩,
    ⟨347, true, ((mkRat (9459) 31250))⟩,
    ⟨458, true, ((mkRat (83571) 500000))⟩,
    ⟨459, true, ((mkRat (144149) 1000000))⟩,
    ⟨345, true, ((mkRat (286187) 1000000))⟩,
    ⟨35, false, ((mkRat (153041) 250000))⟩,
    ⟨467, true, ((mkRat (193897) 500000))⟩,
    ⟨679, true, ((mkRat (130557) 1000000))⟩,
    ⟨15, true, ((mkRat (24241) 250000))⟩,
    ⟨345, false, ((mkRat (3421) 6250))⟩,
    ⟨16, false, ((mkRat (269737) 500000))⟩,
    ⟨36, true, ((mkRat (67017) 500000))⟩,
    ⟨46, false, ((mkRat (9639) 20000))⟩,
    ⟨379, true, ((mkRat (29177) 250000))⟩,
    ⟨236, true, ((mkRat (32931) 250000))⟩,
    ⟨15, false, ((mkRat (176737) 500000))⟩,
    ⟨35, true, ((mkRat (160017) 500000))⟩,
    ⟨48, true, ((mkRat (176571) 500000))⟩,
    ⟨49, true, ((mkRat (330149) 1000000))⟩,
    ⟨79, true, ((mkRat (316557) 1000000))⟩,
    ⟨235, true, ((mkRat (79431) 250000))⟩,
    ⟨347, true, ((mkRat (75677) 250000))⟩,
    ⟨457, true, ((mkRat (330149) 1000000))⟩,
    ⟨134, true, ((mkRat (78259) 500000))⟩,
    ⟨25, true, ((mkRat (8037) 62500))⟩,
    ⟨379, true, ((mkRat (29181) 250000))⟩,
    ⟨135, true, ((mkRat (10791) 50000))⟩,
    ⟨346, true, ((mkRat (224573) 1000000))⟩,
    ⟨245, true, ((mkRat (63807) 500000))⟩,
    ⟨456, true, ((mkRat (12643) 125000))⟩,
    ⟨567, true, ((mkRat (123801) 1000000))⟩,
    ⟨24, true, ((mkRat (174603) 500000))⟩,
    ⟨37, true, ((mkRat (178021) 1000000))⟩,
    ⟨39, true, ((mkRat (377843) 1000000))⟩,
    ⟨46, true, ((mkRat (35893) 125000))⟩,
    ⟨57, true, ((mkRat (309801) 1000000))⟩,
    ⟨347, true, ((mkRat (75681) 250000))⟩,
    ⟨345, true, ((mkRat (1789) 6250))⟩,
    ⟨35, false, ((mkRat (612111) 1000000))⟩,
    ⟨467, true, ((mkRat (1212) 3125))⟩,
    ⟨16, false, ((mkRat (269713) 500000))⟩,
    ⟨46, false, ((mkRat (30119) 62500))⟩,
    ⟨379, true, ((mkRat (58367) 500000))⟩]
theorem bittt_node_rmpppmmmmmppStage0Records_eq : bittt_node_rmpppmmmmmppStage0Records = bittt_node_rmpppmmmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmppStage0Area0_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area1_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area2_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area3_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area4_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area5_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area6_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area7_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area8_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area9_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area10_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area11_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area12_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area13_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area14_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area15_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area16_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area17_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area18_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area19_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area20_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area21_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area22_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area23_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area24_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area25_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area26_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area27_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area28_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area29_checked :
    bittt_node_rmpppmmmmmppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records (348,2) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Area_checked :
    bittt_node_rmpppmmmmmppStage0.area.check .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 2)] bittt_node_rmpppmmmmmppStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppStage0Area0_checked, bittt_node_rmpppmmmmmppStage0Area1_checked, bittt_node_rmpppmmmmmppStage0Area2_checked, bittt_node_rmpppmmmmmppStage0Area3_checked, bittt_node_rmpppmmmmmppStage0Area4_checked, bittt_node_rmpppmmmmmppStage0Area5_checked, bittt_node_rmpppmmmmmppStage0Area6_checked, bittt_node_rmpppmmmmmppStage0Area7_checked, bittt_node_rmpppmmmmmppStage0Area8_checked, bittt_node_rmpppmmmmmppStage0Area9_checked, bittt_node_rmpppmmmmmppStage0Area10_checked, bittt_node_rmpppmmmmmppStage0Area11_checked, bittt_node_rmpppmmmmmppStage0Area12_checked, bittt_node_rmpppmmmmmppStage0Area13_checked, bittt_node_rmpppmmmmmppStage0Area14_checked, bittt_node_rmpppmmmmmppStage0Area15_checked, bittt_node_rmpppmmmmmppStage0Area16_checked, bittt_node_rmpppmmmmmppStage0Area17_checked, bittt_node_rmpppmmmmmppStage0Area18_checked, bittt_node_rmpppmmmmmppStage0Area19_checked, bittt_node_rmpppmmmmmppStage0Area20_checked, bittt_node_rmpppmmmmmppStage0Area21_checked, bittt_node_rmpppmmmmmppStage0Area22_checked, bittt_node_rmpppmmmmmppStage0Area23_checked, bittt_node_rmpppmmmmmppStage0Area24_checked, bittt_node_rmpppmmmmmppStage0Area25_checked, bittt_node_rmpppmmmmmppStage0Area26_checked, bittt_node_rmpppmmmmmppStage0Area27_checked, bittt_node_rmpppmmmmmppStage0Area28_checked, bittt_node_rmpppmmmmmppStage0Area29_checked]

theorem bittt_node_rmpppmmmmmppStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmmppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Factors_checked : bittt_node_rmpppmmmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppStage0Factors0_checked, bittt_node_rmpppmmmmmppStage0Factors1_checked, bittt_node_rmpppmmmmmppStage0Factors2_checked, bittt_node_rmpppmmmmmppStage0Factors3_checked]

def bittt_node_rmpppmmmmmppStage0CutData1 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (923013) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (430339) 500000), 1), ((mkRat (106691) 250000), (mkRat (11027) 12500)), ((mkRat (102313) 250000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0CutData1 = some bittt_node_rmpppmmmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData2 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (923013) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (509329) 1000000)), ((mkRat (181543) 500000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (777271) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (430339) 500000), 1), ((mkRat (106691) 250000), (mkRat (11027) 12500)), ((mkRat (102313) 250000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (852079) 1000000)), ((mkRat (10733) 31250), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox1 bittt_node_rmpppmmmmmppStage0CutData2 = some bittt_node_rmpppmmmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData3 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmppStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (923013) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (509329) 1000000)), ((mkRat (181543) 500000), (mkRat (187859) 250000)), ((mkRat (307869) 1000000), (mkRat (18601) 25000)), ((mkRat (4457) 20000), (mkRat (130279) 200000)), ((mkRat (430339) 500000), 1), ((mkRat (106691) 250000), (mkRat (11027) 12500)), ((mkRat (102313) 250000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (92073) 250000), (mkRat (852079) 1000000)), ((mkRat (205071) 500000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox2 bittt_node_rmpppmmmmmppStage0CutData3 = some bittt_node_rmpppmmmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData4 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmppStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (923013) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (509329) 1000000)), ((mkRat (181543) 500000), (mkRat (709567) 1000000)), ((mkRat (307869) 1000000), (mkRat (18601) 25000)), ((mkRat (4457) 20000), (mkRat (544477) 1000000)), ((mkRat (430339) 500000), 1), ((mkRat (106691) 250000), (mkRat (869663) 1000000)), ((mkRat (102313) 250000), (mkRat (441077) 500000)), ((mkRat (604973) 1000000), 1), ((mkRat (92073) 250000), (mkRat (852079) 1000000)), ((mkRat (47373) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox3 bittt_node_rmpppmmmmmppStage0CutData4 = some bittt_node_rmpppmmmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData5 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmppStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (459429) 500000)), ((mkRat (25189) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (47923) 125000)), ((mkRat (181543) 500000), (mkRat (709567) 1000000)), ((mkRat (307869) 1000000), (mkRat (18601) 25000)), ((mkRat (4457) 20000), (mkRat (544477) 1000000)), ((mkRat (863111) 1000000), 1), ((mkRat (106691) 250000), (mkRat (869663) 1000000)), ((mkRat (102351) 250000), (mkRat (441077) 500000)), ((mkRat (604973) 1000000), 1), ((mkRat (92073) 250000), (mkRat (852079) 1000000)), ((mkRat (47373) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox4 bittt_node_rmpppmmmmmppStage0CutData5 = some bittt_node_rmpppmmmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData6 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmppStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (459429) 500000)), ((mkRat (25189) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (47923) 125000)), ((mkRat (181543) 500000), (mkRat (709567) 1000000)), ((mkRat (307869) 1000000), (mkRat (18601) 25000)), ((mkRat (4457) 20000), (mkRat (544477) 1000000)), ((mkRat (863111) 1000000), 1), ((mkRat (10863) 25000), (mkRat (869663) 1000000)), ((mkRat (102351) 250000), (mkRat (17581) 20000)), ((mkRat (604973) 1000000), 1), ((mkRat (92073) 250000), (mkRat (424091) 500000)), ((mkRat (47373) 100000), (mkRat (219167) 250000))]
theorem bittt_node_rmpppmmmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox5 bittt_node_rmpppmmmmmppStage0CutData6 = some bittt_node_rmpppmmmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData7 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmppStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (459429) 500000)), ((mkRat (25189) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (63383) 500000), (mkRat (47923) 125000)), ((mkRat (364883) 1000000), (mkRat (709567) 1000000)), ((mkRat (154117) 500000), (mkRat (18601) 25000)), ((mkRat (9071) 40000), (mkRat (544477) 1000000)), ((mkRat (863111) 1000000), 1), ((mkRat (10863) 25000), (mkRat (869663) 1000000)), ((mkRat (102351) 250000), (mkRat (17581) 20000)), ((mkRat (604973) 1000000), 1), ((mkRat (92073) 250000), (mkRat (169283) 200000)), ((mkRat (47373) 100000), (mkRat (219167) 250000))]
theorem bittt_node_rmpppmmmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox6 bittt_node_rmpppmmmmmppStage0CutData7 = some bittt_node_rmpppmmmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData8 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmppStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (459429) 500000)), ((mkRat (25189) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (63383) 500000), (mkRat (47923) 125000)), ((mkRat (364883) 1000000), (mkRat (708371) 1000000)), ((mkRat (154117) 500000), (mkRat (350507) 500000)), ((mkRat (9071) 40000), (mkRat (67683) 125000)), ((mkRat (863111) 1000000), 1), ((mkRat (10863) 25000), (mkRat (869663) 1000000)), ((mkRat (102351) 250000), (mkRat (17581) 20000)), ((mkRat (604973) 1000000), 1), ((mkRat (74841) 200000), (mkRat (169283) 200000)), ((mkRat (47373) 100000), (mkRat (219167) 250000))]
theorem bittt_node_rmpppmmmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox7 bittt_node_rmpppmmmmmppStage0CutData8 = some bittt_node_rmpppmmmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData9 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmmppStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (459429) 500000)), ((mkRat (25189) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (99317) 250000)), ((mkRat (63383) 500000), (mkRat (47923) 125000)), ((mkRat (364883) 1000000), (mkRat (175991) 250000)), ((mkRat (154117) 500000), (mkRat (350507) 500000)), ((mkRat (9071) 40000), (mkRat (67683) 125000)), ((mkRat (863111) 1000000), 1), ((mkRat (10863) 25000), (mkRat (434601) 500000)), ((mkRat (102351) 250000), (mkRat (17581) 20000)), ((mkRat (604973) 1000000), 1), ((mkRat (74841) 200000), (mkRat (169283) 200000)), ((mkRat (98223) 200000), (mkRat (219167) 250000))]
theorem bittt_node_rmpppmmmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox8 bittt_node_rmpppmmmmmppStage0CutData9 = some bittt_node_rmpppmmmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData10 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmmppStage0CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (459429) 500000)), ((mkRat (25303) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (99317) 250000)), ((mkRat (63383) 500000), (mkRat (18831) 50000)), ((mkRat (364883) 1000000), (mkRat (175991) 250000)), ((mkRat (154117) 500000), (mkRat (350507) 500000)), ((mkRat (9071) 40000), (mkRat (67683) 125000)), ((mkRat (107979) 125000), 1), ((mkRat (10863) 25000), (mkRat (434601) 500000)), ((mkRat (102543) 250000), (mkRat (17581) 20000)), ((mkRat (153309) 250000), 1), ((mkRat (74841) 200000), (mkRat (169283) 200000)), ((mkRat (98223) 200000), (mkRat (219167) 250000))]
theorem bittt_node_rmpppmmmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox9 bittt_node_rmpppmmmmmppStage0CutData10 = some bittt_node_rmpppmmmmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData11 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmmppStage0CutBox11 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (918157) 1000000)), ((mkRat (25303) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (99317) 250000)), ((mkRat (63383) 500000), (mkRat (18831) 50000)), ((mkRat (364883) 1000000), (mkRat (175991) 250000)), ((mkRat (154117) 500000), (mkRat (350507) 500000)), ((mkRat (9071) 40000), (mkRat (67683) 125000)), ((mkRat (107979) 125000), 1), ((mkRat (13593) 31250), (mkRat (434601) 500000)), ((mkRat (102543) 250000), (mkRat (175781) 200000)), ((mkRat (153309) 250000), 1), ((mkRat (74841) 200000), (mkRat (210999) 250000)), ((mkRat (98223) 200000), (mkRat (867323) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox10 bittt_node_rmpppmmmmmppStage0CutData11 = some bittt_node_rmpppmmmmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData12 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmmppStage0CutBox12 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (918157) 1000000)), ((mkRat (25303) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (99317) 250000)), ((mkRat (63467) 500000), (mkRat (18831) 50000)), ((mkRat (182507) 500000), (mkRat (175991) 250000)), ((mkRat (308261) 1000000), (mkRat (697011) 1000000)), ((mkRat (113537) 500000), (mkRat (67683) 125000)), ((mkRat (107979) 125000), 1), ((mkRat (13593) 31250), (mkRat (434601) 500000)), ((mkRat (102543) 250000), (mkRat (175781) 200000)), ((mkRat (153309) 250000), 1), ((mkRat (74841) 200000), (mkRat (210999) 250000)), ((mkRat (98223) 200000), (mkRat (867323) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox11 bittt_node_rmpppmmmmmppStage0CutData12 = some bittt_node_rmpppmmmmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData13 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmmppStage0CutBox13 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (918157) 1000000)), ((mkRat (25303) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198481) 500000)), ((mkRat (63467) 500000), (mkRat (18831) 50000)), ((mkRat (182507) 500000), (mkRat (175991) 250000)), ((mkRat (308261) 1000000), (mkRat (697011) 1000000)), ((mkRat (113537) 500000), (mkRat (10827) 20000)), ((mkRat (107979) 125000), 1), ((mkRat (13593) 31250), (mkRat (869181) 1000000)), ((mkRat (102543) 250000), (mkRat (175781) 200000)), ((mkRat (153309) 250000), 1), ((mkRat (187911) 500000), (mkRat (210999) 250000)), ((mkRat (491479) 1000000), (mkRat (867323) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox12 bittt_node_rmpppmmmmmppStage0CutData13 = some bittt_node_rmpppmmmmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage0CutData14 : List Cut := (bittt_node_rmpppmmmmmppStage0.coordinate.updates.drop 65).take 3
def bittt_node_rmpppmmmmmppStage0CutBox14 : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (918157) 1000000)), ((mkRat (25303) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198481) 500000)), ((mkRat (63467) 500000), (mkRat (376201) 1000000)), ((mkRat (182507) 500000), (mkRat (703573) 1000000)), ((mkRat (308261) 1000000), (mkRat (697011) 1000000)), ((mkRat (113537) 500000), (mkRat (10827) 20000)), ((mkRat (107979) 125000), 1), ((mkRat (13593) 31250), (mkRat (869181) 1000000)), ((mkRat (102543) 250000), (mkRat (175781) 200000)), ((mkRat (153429) 250000), 1), ((mkRat (187911) 500000), (mkRat (210999) 250000)), ((mkRat (491479) 1000000), (mkRat (867323) 1000000))]
theorem bittt_node_rmpppmmmmmppStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0CutBox13 bittt_node_rmpppmmmmmppStage0CutData14 = some bittt_node_rmpppmmmmmppStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0.coordinate.updates = some bittt_node_rmpppmmmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmppStage0CutData1 ++ (bittt_node_rmpppmmmmmppStage0CutData2 ++ (bittt_node_rmpppmmmmmppStage0CutData3 ++ (bittt_node_rmpppmmmmmppStage0CutData4 ++ (bittt_node_rmpppmmmmmppStage0CutData5 ++ (bittt_node_rmpppmmmmmppStage0CutData6 ++ (bittt_node_rmpppmmmmmppStage0CutData7 ++ (bittt_node_rmpppmmmmmppStage0CutData8 ++ (bittt_node_rmpppmmmmmppStage0CutData9 ++ (bittt_node_rmpppmmmmmppStage0CutData10 ++ (bittt_node_rmpppmmmmmppStage0CutData11 ++ (bittt_node_rmpppmmmmmppStage0CutData12 ++ (bittt_node_rmpppmmmmmppStage0CutData13 ++ (bittt_node_rmpppmmmmmppStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmppStage0CutBox14 = bittt_node_rmpppmmmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0Input updates = some bittt_node_rmpppmmmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage0Cut13_checked (bittt_node_rmpppmmmmmppStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmpppmmmmmppStage0Coordinate_checked :
    bittt_node_rmpppmmmmmppStage0.coordinate.check .bittt bittt_node_rmpppmmmmmppStage0Input bittt_node_rmpppmmmmmppStage0Facts5 bittt_node_rmpppmmmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmppStage0Factors_checked bittt_node_rmpppmmmmmppStage0Cuts_checked

theorem bittt_node_rmpppmmmmmppStage0_checked : bittt_node_rmpppmmmmmppStage0.check .bittt bittt_node_rmpppmmmmmppStage0Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmppStage0Signs_checked bittt_node_rmpppmmmmmppStage0Area_checked (bittt_node_rmpppmmmmmppStage0Records_eq ▸ bittt_node_rmpppmmmmmppStage0Coordinate_checked)

def bittt_node_rmpppmmmmmppStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (174603) 500000), (mkRat (918157) 1000000)), ((mkRat (25303) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198481) 500000)), ((mkRat (63467) 500000), (mkRat (376201) 1000000)), ((mkRat (182507) 500000), (mkRat (703573) 1000000)), ((mkRat (308261) 1000000), (mkRat (697011) 1000000)), ((mkRat (113537) 500000), (mkRat (10827) 20000)), ((mkRat (107979) 125000), 1), ((mkRat (13593) 31250), (mkRat (869181) 1000000)), ((mkRat (102543) 250000), (mkRat (175781) 200000)), ((mkRat (153429) 250000), 1), ((mkRat (187911) 500000), (mkRat (210999) 250000)), ((mkRat (491479) 1000000), (mkRat (867323) 1000000))]

def bittt_node_rmpppmmmmmppStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppmmmmmppStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmmppStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmmppStage1Facts1 : List SFact := bittt_node_rmpppmmmmmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage1Facts0
theorem bittt_node_rmpppmmmmmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts0 bittt_node_rmpppmmmmmppStage1SignData1 = some bittt_node_rmpppmmmmmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmmppStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmmppStage1Facts2 : List SFact := bittt_node_rmpppmmmmmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage1Facts1
theorem bittt_node_rmpppmmmmmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts1 bittt_node_rmpppmmmmmppStage1SignData2 = some bittt_node_rmpppmmmmmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmmppStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmmppStage1Facts3 : List SFact := bittt_node_rmpppmmmmmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage1Facts2
theorem bittt_node_rmpppmmmmmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts2 bittt_node_rmpppmmmmmppStage1SignData3 = some bittt_node_rmpppmmmmmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmmppStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmmppStage1Facts4 : List SFact := bittt_node_rmpppmmmmmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage1Facts3
theorem bittt_node_rmpppmmmmmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts3 bittt_node_rmpppmmmmmppStage1SignData4 = some bittt_node_rmpppmmmmmppStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmmppStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmmppStage1Facts5 : List SFact := bittt_node_rmpppmmmmmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmppStage1Facts4
theorem bittt_node_rmpppmmmmmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts4 bittt_node_rmpppmmmmmppStage1SignData5 = some bittt_node_rmpppmmmmmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts0 bittt_node_rmpppmmmmmppStage1.signs = some bittt_node_rmpppmmmmmppStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmmppStage1SignData1 ++ (bittt_node_rmpppmmmmmppStage1SignData2 ++ (bittt_node_rmpppmmmmmppStage1SignData3 ++ (bittt_node_rmpppmmmmmppStage1SignData4 ++ (bittt_node_rmpppmmmmmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts0 steps = some bittt_node_rmpppmmmmmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmppStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmppStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmppStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmppStage1Signs4_checked (bittt_node_rmpppmmmmmppStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmmppStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.area.seeds (48,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Seeds_checked : bittt_node_rmpppmmmmmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppStage1Seeds0_checked, bittt_node_rmpppmmmmmppStage1Seeds1_checked, bittt_node_rmpppmmmmmppStage1Seeds2_checked, bittt_node_rmpppmmmmmppStage1Seeds3_checked, bittt_node_rmpppmmmmmppStage1Seeds4_checked, bittt_node_rmpppmmmmmppStage1Seeds5_checked, bittt_node_rmpppmmmmmppStage1Seeds6_checked]

def bittt_node_rmpppmmmmmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (31866269721) 250000000000))⟩,
    ⟨34, true, ((mkRat (95263807231) 113375000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (823) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (198481) 500000))⟩,
    ⟨16, false, ((mkRat (697011) 1000000))⟩,
    ⟨17, false, (1)⟩,
    ⟨34, false, ((mkRat (247646821) 250000000))⟩,
    ⟨35, false, ((mkRat (86340719499) 125000000000))⟩,
    ⟨47, false, ((mkRat (29985851) 31250000))⟩,
    ⟨234, false, ((mkRat (85473040397) 113375000000))⟩,
    ⟨57, false, ((mkRat (146887) 250000))⟩,
    ⟨46, false, ((mkRat (146887) 250000))⟩,
    ⟨49, false, ((mkRat (146887) 250000))⟩,
    ⟨15, true, ((mkRat (94303) 1000000))⟩,
    ⟨36, true, ((mkRat (54239) 500000))⟩,
    ⟨135, true, ((mkRat (5259) 50000))⟩,
    ⟨136, true, ((mkRat (109959) 1000000))⟩,
    ⟨37, true, ((mkRat (13807) 100000))⟩,
    ⟨134, true, ((mkRat (3693) 25000))⟩,
    ⟨379, true, ((mkRat (11813) 125000))⟩,
    ⟨135, true, ((mkRat (41281) 250000))⟩,
    ⟨345, true, ((mkRat (189951) 1000000))⟩,
    ⟨136, true, ((mkRat (1973) 12500))⟩,
    ⟨346, true, ((mkRat (182189) 1000000))⟩,
    ⟨157, true, ((mkRat (176711) 1000000))⟩,
    ⟨167, true, ((mkRat (222679) 1000000))⟩,
    ⟨458, true, ((mkRat (98327) 1000000))⟩,
    ⟨137, true, ((mkRat (241553) 1000000))⟩,
    ⟨456, true, ((mkRat (10053) 100000))⟩,
    ⟨567, true, ((mkRat (117471) 1000000))⟩,
    ⟨16, true, ((mkRat (280303) 1000000))⟩,
    ⟨16, false, ((mkRat (684321) 1000000))⟩,
    ⟨37, true, ((mkRat (79853) 500000))⟩,
    ⟨35, true, ((mkRat (147239) 500000))⟩,
    ⟨46, true, ((mkRat (28653) 100000))⟩,
    ⟨48, true, ((mkRat (284327) 1000000))⟩,
    ⟨57, true, ((mkRat (303471) 1000000))⟩,
    ⟨347, true, ((mkRat (35063) 125000))⟩,
    ⟨458, true, ((mkRat (142133) 1000000))⟩,
    ⟨459, true, ((mkRat (123713) 1000000))⟩,
    ⟨345, true, ((mkRat (123293) 500000))⟩,
    ⟨36, true, ((mkRat (27327) 250000))⟩,
    ⟨35, false, ((mkRat (325501) 500000))⟩,
    ⟨167, true, ((mkRat (8121) 31250))⟩,
    ⟨467, true, ((mkRat (5577) 15625))⟩,
    ⟨679, true, ((mkRat (59893) 500000))⟩,
    ⟨15, true, ((mkRat (3867) 40000))⟩,
    ⟨16, false, ((mkRat (284789) 500000))⟩,
    ⟨36, true, ((mkRat (129127) 1000000))⟩,
    ⟨46, false, ((mkRat (25481) 50000))⟩,
    ⟨379, true, ((mkRat (48519) 500000))⟩,
    ⟨236, true, ((mkRat (3061) 25000))⟩,
    ⟨47, true, ((mkRat (411711) 500000))⟩,
    ⟨35, true, ((mkRat (315127) 1000000))⟩,
    ⟨48, true, ((mkRat (328133) 1000000))⟩,
    ⟨49, true, ((mkRat (309713) 1000000))⟩,
    ⟨79, true, ((mkRat (152893) 500000))⟩,
    ⟨235, true, ((mkRat (7711) 25000))⟩,
    ⟨347, true, ((mkRat (141519) 500000))⟩,
    ⟨457, true, ((mkRat (309713) 1000000))⟩,
    ⟨379, true, ((mkRat (26419) 250000))⟩,
    ⟨135, true, ((mkRat (24889) 125000))⟩,
    ⟨157, true, ((mkRat (109563) 500000))⟩,
    ⟨136, true, ((mkRat (33329) 200000))⟩,
    ⟨346, true, ((mkRat (196691) 1000000))⟩,
    ⟨137, true, ((mkRat (122489) 500000))⟩,
    ⟨567, true, ((mkRat (60043) 500000))⟩,
    ⟨37, true, ((mkRat (5117) 31250))⟩,
    ⟨57, false, ((mkRat (111367) 200000))⟩,
    ⟨49, false, ((mkRat (280381) 500000))⟩,
    ⟨57, true, ((mkRat (153043) 500000))⟩,
    ⟨347, true, ((mkRat (72919) 250000))⟩,
    ⟨458, true, ((mkRat (157799) 1000000))⟩,
    ⟨459, true, ((mkRat (2723) 20000))⟩,
    ⟨345, true, ((mkRat (67277) 250000))⟩,
    ⟨35, false, ((mkRat (1964) 3125))⟩,
    ⟨167, true, ((mkRat (293221) 1000000))⟩,
    ⟨467, true, ((mkRat (374067) 1000000))⟩,
    ⟨679, true, ((mkRat (63181) 500000))⟩,
    ⟨15, true, ((mkRat (96929) 1000000))⟩,
    ⟨16, false, ((mkRat (551717) 1000000))⟩,
    ⟨36, true, ((mkRat (130333) 1000000))⟩,
    ⟨46, false, ((mkRat (492481) 1000000))⟩,
    ⟨379, true, ((mkRat (5441) 50000))⟩,
    ⟨236, true, ((mkRat (128981) 1000000))⟩,
    ⟨35, true, ((mkRat (316333) 1000000))⟩,
    ⟨48, true, ((mkRat (343799) 1000000))⟩,
    ⟨49, true, ((mkRat (6443) 20000))⟩,
    ⟨79, true, ((mkRat (156181) 500000))⟩,
    ⟨235, true, ((mkRat (314981) 1000000))⟩,
    ⟨347, true, ((mkRat (14741) 50000))⟩,
    ⟨457, true, ((mkRat (6443) 20000))⟩,
    ⟨134, true, ((mkRat (19347) 125000))⟩,
    ⟨379, true, ((mkRat (111843) 1000000))⟩,
    ⟨135, true, ((mkRat (25963) 125000))⟩,
    ⟨157, true, ((mkRat (233543) 1000000))⟩,
    ⟨136, true, ((mkRat (88973) 500000))⟩,
    ⟨346, true, ((mkRat (212031) 1000000))⟩,
    ⟨245, true, ((mkRat (25433) 200000))⟩,
    ⟨137, true, ((mkRat (5147) 20000))⟩,
    ⟨456, true, ((mkRat (50593) 500000))⟩,
    ⟨567, true, ((mkRat (12171) 100000))⟩,
    ⟨37, true, ((mkRat (87763) 500000))⟩,
    ⟨46, true, ((mkRat (143593) 500000))⟩,
    ⟨57, false, ((mkRat (272199) 500000))⟩,
    ⟨49, false, ((mkRat (277093) 500000))⟩,
    ⟨57, true, ((mkRat (30771) 100000))⟩,
    ⟨347, true, ((mkRat (297843) 1000000))⟩,
    ⟨458, true, ((mkRat (2039) 12500))⟩,
    ⟨459, true, ((mkRat (28119) 200000))⟩,
    ⟨345, true, ((mkRat (140191) 500000))⟩,
    ⟨35, false, ((mkRat (308603) 500000))⟩,
    ⟨167, true, ((mkRat (306511) 1000000))⟩,
    ⟨467, true, ((mkRat (382169) 1000000))⟩,
    ⟨679, true, ((mkRat (32223) 250000))⟩,
    ⟨15, true, ((mkRat (48543) 500000))⟩,
    ⟨345, false, ((mkRat (34253) 62500))⟩,
    ⟨16, false, ((mkRat (543273) 1000000))⟩,
    ⟨36, true, ((mkRat (133971) 1000000))⟩,
    ⟨46, false, ((mkRat (484379) 1000000))⟩,
    ⟨379, true, ((mkRat (113969) 1000000))⟩,
    ⟨236, true, ((mkRat (130921) 1000000))⟩,
    ⟨35, true, ((mkRat (319971) 1000000))⟩,
    ⟨48, true, ((mkRat (1091) 3125))⟩,
    ⟨49, true, ((mkRat (65319) 200000))⟩,
    ⟨79, true, ((mkRat (78723) 250000))⟩,
    ⟨235, true, ((mkRat (316921) 1000000))⟩,
    ⟨347, true, ((mkRat (299969) 1000000))⟩,
    ⟨457, true, ((mkRat (65319) 200000))⟩,
    ⟨134, true, ((mkRat (39153) 250000))⟩,
    ⟨25, true, ((mkRat (128023) 1000000))⟩,
    ⟨379, true, ((mkRat (28863) 250000))⟩,
    ⟨135, true, ((mkRat (53337) 250000))⟩,
    ⟨157, true, ((mkRat (240313) 1000000))⟩,
    ⟨136, true, ((mkRat (46247) 250000))⟩,
    ⟨346, true, ((mkRat (55297) 250000))⟩,
    ⟨245, true, ((mkRat (127667) 1000000))⟩,
    ⟨137, true, ((mkRat (262381) 1000000))⟩,
    ⟨456, true, ((mkRat (101357) 1000000))⟩,
    ⟨567, true, ((mkRat (123427) 1000000))⟩,
    ⟨37, true, ((mkRat (7227) 40000))⟩,
    ⟨39, true, ((mkRat (94767) 250000))⟩,
    ⟨46, true, ((mkRat (287357) 1000000))⟩,
    ⟨57, false, ((mkRat (539953) 1000000))⟩,
    ⟨49, false, ((mkRat (68957) 125000))⟩,
    ⟨57, true, ((mkRat (309427) 1000000))⟩,
    ⟨347, true, ((mkRat (75363) 250000))⟩,
    ⟨458, true, ((mkRat (1657) 10000))⟩,
    ⟨459, true, ((mkRat (142837) 1000000))⟩,
    ⟨345, true, ((mkRat (285181) 1000000))⟩,
    ⟨35, false, ((mkRat (612407) 1000000))⟩,
    ⟨167, true, ((mkRat (312561) 1000000))⟩,
    ⟨467, true, ((mkRat (193109) 500000))⟩,
    ⟨679, true, ((mkRat (65053) 500000))⟩,
    ⟨15, true, ((mkRat (24313) 250000))⟩,
    ⟨345, false, ((mkRat (272963) 500000))⟩,
    ⟨16, false, ((mkRat (539053) 1000000))⟩,
    ⟨36, true, ((mkRat (27109) 200000))⟩,
    ⟨46, false, ((mkRat (48033) 100000))⟩,
    ⟨379, true, ((mkRat (116437) 1000000))⟩,
    ⟨236, true, ((mkRat (131567) 1000000))⟩,
    ⟨35, true, ((mkRat (64309) 200000))⟩,
    ⟨48, true, ((mkRat (3517) 10000))⟩,
    ⟨49, true, ((mkRat (328837) 1000000))⟩,
    ⟨79, true, ((mkRat (158053) 500000))⟩,
    ⟨235, true, ((mkRat (317567) 1000000))⟩,
    ⟨347, true, ((mkRat (302437) 1000000))⟩,
    ⟨457, true, ((mkRat (328837) 1000000))⟩,
    ⟨134, true, ((mkRat (157331) 1000000))⟩,
    ⟨25, true, ((mkRat (129293) 1000000))⟩,
    ⟨379, true, ((mkRat (58597) 500000))⟩,
    ⟨135, true, ((mkRat (21651) 100000))⟩,
    ⟨157, true, ((mkRat (243843) 1000000))⟩,
    ⟨136, true, ((mkRat (93971) 500000))⟩,
    ⟨346, true, ((mkRat (112429) 500000))⟩,
    ⟨245, true, ((mkRat (128019) 1000000))⟩,
    ⟨137, true, ((mkRat (66113) 250000))⟩,
    ⟨456, true, ((mkRat (6339) 62500))⟩,
    ⟨567, true, ((mkRat (62099) 500000))⟩,
    ⟨37, true, ((mkRat (183143) 1000000))⟩,
    ⟨39, true, ((mkRat (190799) 500000))⟩,
    ⟨46, true, ((mkRat (4491) 15625))⟩,
    ⟨57, false, ((mkRat (537711) 1000000))⟩,
    ⟨49, false, ((mkRat (275221) 500000))⟩,
    ⟨57, true, ((mkRat (155099) 500000))⟩,
    ⟨347, true, ((mkRat (151597) 500000))⟩,
    ⟨458, true, ((mkRat (1671) 10000))⟩,
    ⟨459, true, ((mkRat (144061) 1000000))⟩,
    ⟨345, true, ((mkRat (143667) 500000))⟩,
    ⟨35, false, ((mkRat (305127) 500000))⟩,
    ⟨167, true, ((mkRat (63117) 200000))⟩,
    ⟨467, true, ((mkRat (38817) 100000))⟩,
    ⟨679, true, ((mkRat (130687) 1000000))⟩,
    ⟨15, true, ((mkRat (97327) 1000000))⟩,
    ⟨345, false, ((mkRat (544961) 1000000))⟩,
    ⟨16, false, ((mkRat (537019) 1000000))⟩,
    ⟨36, true, ((mkRat (17037) 125000))⟩,
    ⟨46, false, ((mkRat (239189) 500000))⟩,
    ⟨379, true, ((mkRat (1838) 15625))⟩,
    ⟨236, true, ((mkRat (412) 3125))⟩,
    ⟨35, true, ((mkRat (40287) 125000))⟩,
    ⟨48, true, ((mkRat (3531) 10000))⟩,
    ⟨49, true, ((mkRat (330061) 1000000))⟩,
    ⟨79, true, ((mkRat (316687) 1000000))⟩,
    ⟨235, true, ((mkRat (3973) 12500))⟩,
    ⟨347, true, ((mkRat (18977) 62500))⟩,
    ⟨457, true, ((mkRat (330061) 1000000))⟩,
    ⟨134, true, ((mkRat (78839) 500000))⟩,
    ⟨25, true, ((mkRat (4061) 31250))⟩,
    ⟨379, true, ((mkRat (58989) 500000))⟩,
    ⟨135, true, ((mkRat (13623) 62500))⟩,
    ⟨157, true, ((mkRat (9823) 40000))⟩,
    ⟨136, true, ((mkRat (37881) 200000))⟩,
    ⟨346, true, ((mkRat (45331) 200000))⟩,
    ⟨245, true, ((mkRat (128193) 1000000))⟩,
    ⟨137, true, ((mkRat (66363) 250000))⟩,
    ⟨456, true, ((mkRat (6341) 62500))⟩,
    ⟨567, true, ((mkRat (124569) 1000000))⟩,
    ⟨37, true, ((mkRat (92169) 500000))⟩,
    ⟨39, true, ((mkRat (95703) 250000))⟩,
    ⟨46, true, ((mkRat (8983) 31250))⟩,
    ⟨57, false, ((mkRat (536487) 1000000))⟩,
    ⟨49, false, ((mkRat (549861) 1000000))⟩,
    ⟨57, true, ((mkRat (310569) 1000000))⟩,
    ⟨347, true, ((mkRat (151989) 500000))⟩,
    ⟨458, true, ((mkRat (41949) 250000))⟩,
    ⟨459, true, ((mkRat (144671) 1000000))⟩,
    ⟨345, true, ((mkRat (144193) 500000))⟩,
    ⟨35, false, ((mkRat (304601) 500000))⟩,
    ⟨167, true, ((mkRat (63413) 200000))⟩,
    ⟨467, true, ((mkRat (389111) 1000000))⟩,
    ⟨679, true, ((mkRat (1637) 12500))⟩,
    ⟨15, true, ((mkRat (97363) 1000000))⟩,
    ⟨345, false, ((mkRat (272251) 500000))⟩,
    ⟨16, false, ((mkRat (268019) 500000))⟩,
    ⟨36, true, ((mkRat (136661) 1000000))⟩,
    ⟨46, false, ((mkRat (477437) 1000000))⟩,
    ⟨379, true, ((mkRat (11819) 100000))⟩,
    ⟨236, true, ((mkRat (16497) 125000))⟩,
    ⟨35, true, ((mkRat (322661) 1000000))⟩,
    ⟨48, true, ((mkRat (88449) 250000))⟩,
    ⟨49, true, ((mkRat (330671) 1000000))⟩,
    ⟨79, true, ((mkRat (1981) 6250))⟩,
    ⟨235, true, ((mkRat (39747) 125000))⟩,
    ⟨347, true, ((mkRat (30419) 100000))⟩,
    ⟨457, true, ((mkRat (330671) 1000000))⟩,
    ⟨134, true, ((mkRat (39461) 250000))⟩,
    ⟨25, true, ((mkRat (65137) 500000))⟩,
    ⟨379, true, ((mkRat (59177) 500000))⟩,
    ⟨135, true, ((mkRat (109341) 500000))⟩,
    ⟨157, true, ((mkRat (12321) 50000))⟩,
    ⟨136, true, ((mkRat (23771) 125000))⟩,
    ⟨346, true, ((mkRat (28449) 125000))⟩,
    ⟨245, true, ((mkRat (64139) 500000))⟩,
    ⟨137, true, ((mkRat (53187) 200000))⟩,
    ⟨456, true, ((mkRat (3171) 31250))⟩,
    ⟨567, true, ((mkRat (124747) 1000000))⟩,
    ⟨37, true, ((mkRat (2889) 15625))⟩,
    ⟨39, true, ((mkRat (383393) 1000000))⟩,
    ⟨46, true, ((mkRat (17967) 62500))⟩,
    ⟨57, false, ((mkRat (535877) 1000000))⟩,
    ⟨49, false, ((mkRat (137397) 250000))⟩,
    ⟨57, true, ((mkRat (310747) 1000000))⟩,
    ⟨347, true, ((mkRat (152177) 500000))⟩,
    ⟨458, true, ((mkRat (8407) 50000))⟩,
    ⟨459, true, ((mkRat (72487) 500000))⟩,
    ⟨345, true, ((mkRat (288907) 1000000))⟩,
    ⟨35, false, ((mkRat (608681) 1000000))⟩,
    ⟨167, true, ((mkRat (317787) 1000000))⟩,
    ⟨467, true, ((mkRat (38957) 100000))⟩,
    ⟨679, true, ((mkRat (32773) 250000))⟩,
    ⟨15, true, ((mkRat (4869) 50000))⟩,
    ⟨345, false, ((mkRat (272141) 500000))⟩,
    ⟨16, false, ((mkRat (13389) 25000))⟩,
    ⟨36, true, ((mkRat (136831) 1000000))⟩,
    ⟨46, false, ((mkRat (238489) 500000))⟩,
    ⟨379, true, ((mkRat (23691) 200000))⟩,
    ⟨236, true, ((mkRat (132043) 1000000))⟩,
    ⟨16, true, ((mkRat (14169) 50000))⟩,
    ⟨17, true, ((mkRat (694167) 1000000))⟩,
    ⟨35, true, ((mkRat (322831) 1000000))⟩,
    ⟨48, true, ((mkRat (17707) 50000))⟩,
    ⟨49, true, ((mkRat (165487) 500000))⟩,
    ⟨79, true, ((mkRat (79273) 250000))⟩,
    ⟨235, true, ((mkRat (318043) 1000000))⟩,
    ⟨347, true, ((mkRat (60891) 200000))⟩,
    ⟨457, true, ((mkRat (165487) 500000))⟩,
    ⟨15, true, ((mkRat (24349) 250000))⟩,
    ⟨134, true, ((mkRat (157923) 1000000))⟩,
    ⟨25, true, ((mkRat (32607) 250000))⟩,
    ⟨379, true, ((mkRat (59267) 500000))⟩,
    ⟨135, true, ((mkRat (109521) 500000))⟩,
    ⟨157, true, ((mkRat (15427) 62500))⟩,
    ⟨136, true, ((mkRat (190573) 1000000))⟩,
    ⟨346, true, ((mkRat (228053) 1000000))⟩,
    ⟨245, true, ((mkRat (128319) 1000000))⟩,
    ⟨137, true, ((mkRat (26619) 100000))⟩,
    ⟨456, true, ((mkRat (101479) 1000000))⟩,
    ⟨567, true, ((mkRat (12483) 100000))⟩,
    ⟨16, true, ((mkRat (70849) 250000))⟩,
    ⟨17, true, ((mkRat (694183) 1000000))⟩,
    ⟨37, true, ((mkRat (185161) 1000000))⟩,
    ⟨39, true, ((mkRat (191833) 500000))⟩,
    ⟨46, true, ((mkRat (287479) 1000000))⟩,
    ⟨57, false, ((mkRat (267787) 500000))⟩,
    ⟨49, false, ((mkRat (34341) 62500))⟩,
    ⟨57, true, ((mkRat (31083) 100000))⟩,
    ⟨347, true, ((mkRat (152267) 500000))⟩,
    ⟨458, true, ((mkRat (42079) 250000))⟩,
    ⟨459, true, ((mkRat (72563) 500000))⟩,
    ⟨345, true, ((mkRat (289163) 1000000))⟩,
    ⟨35, false, ((mkRat (24337) 40000))⟩,
    ⟨167, true, ((mkRat (31817) 100000))⟩,
    ⟨467, true, ((mkRat (194897) 500000))⟩,
    ⟨679, true, ((mkRat (32789) 250000))⟩,
    ⟨15, true, ((mkRat (48703) 500000))⟩,
    ⟨345, false, ((mkRat (544179) 1000000))⟩,
    ⟨16, false, ((mkRat (535327) 1000000))⟩,
    ⟨36, true, ((mkRat (136911) 1000000))⟩,
    ⟨46, false, ((mkRat (238377) 500000))⟩,
    ⟨379, true, ((mkRat (59291) 500000))⟩,
    ⟨236, true, ((mkRat (132077) 1000000))⟩,
    ⟨16, true, ((mkRat (141703) 500000))⟩,
    ⟨17, true, ((mkRat (43411) 62500))⟩,
    ⟨35, true, ((mkRat (322911) 1000000))⟩,
    ⟨48, true, ((mkRat (88579) 250000))⟩,
    ⟨49, true, ((mkRat (165563) 500000))⟩,
    ⟨79, true, ((mkRat (79289) 250000))⟩,
    ⟨235, true, ((mkRat (318077) 1000000))⟩,
    ⟨347, true, ((mkRat (152291) 500000))⟩,
    ⟨457, true, ((mkRat (165563) 500000))⟩,
    ⟨15, true, ((mkRat (24361) 250000))⟩,
    ⟨134, true, ((mkRat (157961) 1000000))⟩,
    ⟨25, true, ((mkRat (65251) 500000))⟩,
    ⟨379, true, ((mkRat (118619) 1000000))⟩,
    ⟨135, true, ((mkRat (27403) 125000))⟩,
    ⟨157, true, ((mkRat (247039) 1000000))⟩,
    ⟨346, true, ((mkRat (228279) 1000000))⟩,
    ⟨245, true, ((mkRat (128339) 1000000))⟩,
    ⟨137, true, ((mkRat (4162) 15625))⟩,
    ⟨456, true, ((mkRat (101483) 1000000))⟩,
    ⟨567, true, ((mkRat (12487) 100000))⟩,
    ⟨16, true, ((mkRat (70861) 250000))⟩,
    ⟨17, true, ((mkRat (347307) 500000))⟩,
    ⟨37, true, ((mkRat (23161) 125000))⟩,
    ⟨39, true, ((mkRat (191899) 500000))⟩,
    ⟨46, true, ((mkRat (287483) 1000000))⟩,
    ⟨57, false, ((mkRat (267711) 500000))⟩,
    ⟨49, false, ((mkRat (34337) 62500))⟩,
    ⟨57, true, ((mkRat (31087) 100000))⟩,
    ⟨347, true, ((mkRat (304619) 1000000))⟩,
    ⟨458, true, ((mkRat (168411) 1000000))⟩,
    ⟨459, true, ((mkRat (72601) 500000))⟩,
    ⟨345, true, ((mkRat (72323) 250000))⟩,
    ⟨35, false, ((mkRat (76037) 125000))⟩,
    ⟨167, true, ((mkRat (159211) 500000))⟩,
    ⟨467, true, ((mkRat (194951) 500000))⟩,
    ⟨679, true, ((mkRat (131187) 1000000))⟩,
    ⟨15, true, ((mkRat (24363) 250000))⟩,
    ⟨345, false, ((mkRat (544129) 1000000))⟩,
    ⟨16, false, ((mkRat (267607) 500000))⟩,
    ⟨36, true, ((mkRat (2739) 20000))⟩,
    ⟨379, true, ((mkRat (59321) 500000))⟩,
    ⟨236, true, ((mkRat (66047) 500000))⟩,
    ⟨16, true, ((mkRat (70863) 250000))⟩,
    ⟨17, true, ((mkRat (347437) 500000))⟩,
    ⟨35, true, ((mkRat (6459) 20000))⟩,
    ⟨48, true, ((mkRat (354411) 1000000))⟩,
    ⟨49, true, ((mkRat (165601) 500000))⟩,
    ⟨79, true, ((mkRat (317187) 1000000))⟩,
    ⟨235, true, ((mkRat (159047) 500000))⟩,
    ⟨347, true, ((mkRat (152321) 500000))⟩,
    ⟨457, true, ((mkRat (165601) 500000))⟩,
    ⟨15, true, ((mkRat (97477) 1000000))⟩,
    ⟨134, true, ((mkRat (157979) 1000000))⟩,
    ⟨25, true, ((mkRat (65269) 500000))⟩,
    ⟨379, true, ((mkRat (118661) 1000000))⟩,
    ⟨346, true, ((mkRat (228391) 1000000))⟩,
    ⟨245, true, ((mkRat (32087) 250000))⟩,
    ⟨456, true, ((mkRat (25371) 250000))⟩,
    ⟨567, true, ((mkRat (124889) 1000000))⟩,
    ⟨16, true, ((mkRat (283477) 1000000))⟩,
    ⟨17, true, ((mkRat (694899) 1000000))⟩,
    ⟨24, true, ((mkRat (175943) 500000))⟩,
    ⟨46, true, ((mkRat (71871) 250000))⟩,
    ⟨57, true, ((mkRat (310889) 1000000))⟩,
    ⟨347, true, ((mkRat (304661) 1000000))⟩,
    ⟨345, true, ((mkRat (72339) 250000))⟩,
    ⟨35, false, ((mkRat (76029) 125000))⟩,
    ⟨467, true, ((mkRat (97489) 250000))⟩,
    ⟨46, false, ((mkRat (29787) 62500))⟩]
theorem bittt_node_rmpppmmmmmppStage1Records_eq : bittt_node_rmpppmmmmmppStage1Records = bittt_node_rmpppmmmmmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmppStage1Area0_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area1_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area2_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area3_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area4_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area5_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area6_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area7_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area8_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area9_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area10_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area11_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area12_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area13_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area14_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area15_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area16_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area17_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area18_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area19_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area20_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area21_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area22_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area23_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area24_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area25_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area26_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area27_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area28_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area29_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area30_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area31_checked :
    bittt_node_rmpppmmmmmppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records (372,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Area_checked :
    bittt_node_rmpppmmmmmppStage1.area.check .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 9)] bittt_node_rmpppmmmmmppStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppStage1Area0_checked, bittt_node_rmpppmmmmmppStage1Area1_checked, bittt_node_rmpppmmmmmppStage1Area2_checked, bittt_node_rmpppmmmmmppStage1Area3_checked, bittt_node_rmpppmmmmmppStage1Area4_checked, bittt_node_rmpppmmmmmppStage1Area5_checked, bittt_node_rmpppmmmmmppStage1Area6_checked, bittt_node_rmpppmmmmmppStage1Area7_checked, bittt_node_rmpppmmmmmppStage1Area8_checked, bittt_node_rmpppmmmmmppStage1Area9_checked, bittt_node_rmpppmmmmmppStage1Area10_checked, bittt_node_rmpppmmmmmppStage1Area11_checked, bittt_node_rmpppmmmmmppStage1Area12_checked, bittt_node_rmpppmmmmmppStage1Area13_checked, bittt_node_rmpppmmmmmppStage1Area14_checked, bittt_node_rmpppmmmmmppStage1Area15_checked, bittt_node_rmpppmmmmmppStage1Area16_checked, bittt_node_rmpppmmmmmppStage1Area17_checked, bittt_node_rmpppmmmmmppStage1Area18_checked, bittt_node_rmpppmmmmmppStage1Area19_checked, bittt_node_rmpppmmmmmppStage1Area20_checked, bittt_node_rmpppmmmmmppStage1Area21_checked, bittt_node_rmpppmmmmmppStage1Area22_checked, bittt_node_rmpppmmmmmppStage1Area23_checked, bittt_node_rmpppmmmmmppStage1Area24_checked, bittt_node_rmpppmmmmmppStage1Area25_checked, bittt_node_rmpppmmmmmppStage1Area26_checked, bittt_node_rmpppmmmmmppStage1Area27_checked, bittt_node_rmpppmmmmmppStage1Area28_checked, bittt_node_rmpppmmmmmppStage1Area29_checked, bittt_node_rmpppmmmmmppStage1Area30_checked, bittt_node_rmpppmmmmmppStage1Area31_checked]

theorem bittt_node_rmpppmmmmmppStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmppStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Factors_checked : bittt_node_rmpppmmmmmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmppStage1Factors0_checked, bittt_node_rmpppmmmmmppStage1Factors1_checked, bittt_node_rmpppmmmmmppStage1Factors2_checked]

def bittt_node_rmpppmmmmmppStage1CutData1 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmppStage1CutBox1 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (918157) 1000000)), ((mkRat (101289) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198481) 500000)), ((mkRat (63467) 500000), (mkRat (376201) 1000000)), ((mkRat (182507) 500000), (mkRat (703573) 1000000)), ((mkRat (308261) 1000000), (mkRat (697011) 1000000)), ((mkRat (113537) 500000), (mkRat (10827) 20000)), ((mkRat (431937) 500000), 1), ((mkRat (13593) 31250), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (175781) 200000)), ((mkRat (153429) 250000), 1), ((mkRat (187911) 500000), (mkRat (210999) 250000)), ((mkRat (491479) 1000000), (mkRat (867323) 1000000))]
theorem bittt_node_rmpppmmmmmppStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1CutData1 = some bittt_node_rmpppmmmmmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData2 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmppStage1CutBox2 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (918117) 1000000)), ((mkRat (101289) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198481) 500000)), ((mkRat (63467) 500000), (mkRat (376201) 1000000)), ((mkRat (182507) 500000), (mkRat (703573) 1000000)), ((mkRat (308261) 1000000), (mkRat (697011) 1000000)), ((mkRat (113537) 500000), (mkRat (10827) 20000)), ((mkRat (431937) 500000), 1), ((mkRat (109297) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (153429) 250000), 1), ((mkRat (187911) 500000), (mkRat (843937) 1000000)), ((mkRat (491479) 1000000), (mkRat (865511) 1000000))]
theorem bittt_node_rmpppmmmmmppStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox1 bittt_node_rmpppmmmmmppStage1CutData2 = some bittt_node_rmpppmmmmmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData3 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmppStage1CutBox3 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (918117) 1000000)), ((mkRat (101289) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198481) 500000)), ((mkRat (63473) 500000), (mkRat (376201) 1000000)), ((mkRat (91597) 250000), (mkRat (703573) 1000000)), ((mkRat (154333) 500000), (mkRat (21609) 31250)), ((mkRat (28471) 125000), (mkRat (10827) 20000)), ((mkRat (431937) 500000), 1), ((mkRat (109297) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (153429) 250000), 1), ((mkRat (187911) 500000), (mkRat (843937) 1000000)), ((mkRat (491479) 1000000), (mkRat (865511) 1000000))]
theorem bittt_node_rmpppmmmmmppStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox2 bittt_node_rmpppmmmmmppStage1CutData3 = some bittt_node_rmpppmmmmmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData4 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmppStage1CutBox4 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (918117) 1000000)), ((mkRat (101289) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39691) 100000)), ((mkRat (63473) 500000), (mkRat (376201) 1000000)), ((mkRat (91597) 250000), (mkRat (351391) 500000)), ((mkRat (154333) 500000), (mkRat (21609) 31250)), ((mkRat (28471) 125000), (mkRat (269477) 500000)), ((mkRat (431937) 500000), 1), ((mkRat (109297) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (153429) 250000), 1), ((mkRat (376909) 1000000), (mkRat (843937) 1000000)), ((mkRat (493181) 1000000), (mkRat (865511) 1000000))]
theorem bittt_node_rmpppmmmmmppStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox3 bittt_node_rmpppmmmmmppStage1CutData4 = some bittt_node_rmpppmmmmmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData5 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmppStage1CutBox5 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101289) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39691) 100000)), ((mkRat (63473) 500000), (mkRat (74999) 200000)), ((mkRat (91597) 250000), (mkRat (351391) 500000)), ((mkRat (154333) 500000), (mkRat (21609) 31250)), ((mkRat (28471) 125000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109297) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (122759) 200000), 1), ((mkRat (376909) 1000000), (mkRat (843937) 1000000)), ((mkRat (493181) 1000000), (mkRat (43223) 50000))]
theorem bittt_node_rmpppmmmmmppStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox4 bittt_node_rmpppmmmmmppStage1CutData5 = some bittt_node_rmpppmmmmmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData6 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmppStage1CutBox6 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101289) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39691) 100000)), ((mkRat (63537) 500000), (mkRat (74999) 200000)), ((mkRat (91611) 250000), (mkRat (351391) 500000)), ((mkRat (154341) 500000), (mkRat (21609) 31250)), ((mkRat (45589) 200000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109297) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (122759) 200000), 1), ((mkRat (376909) 1000000), (mkRat (210927) 250000)), ((mkRat (493181) 1000000), (mkRat (43223) 50000))]
theorem bittt_node_rmpppmmmmmppStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox5 bittt_node_rmpppmmmmmppStage1CutData6 = some bittt_node_rmpppmmmmmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData7 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmppStage1CutBox7 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101289) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39691) 100000)), ((mkRat (63537) 500000), (mkRat (374939) 1000000)), ((mkRat (91611) 250000), (mkRat (8783) 12500)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (45589) 200000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109297) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (122759) 200000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (43223) 50000))]
theorem bittt_node_rmpppmmmmmppStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox6 bittt_node_rmpppmmmmmppStage1CutData7 = some bittt_node_rmpppmmmmmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData8 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmppStage1CutBox8 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39691) 100000)), ((mkRat (63537) 500000), (mkRat (374939) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109303) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (122759) 200000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]
theorem bittt_node_rmpppmmmmmppStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox7 bittt_node_rmpppmmmmmppStage1CutData8 = some bittt_node_rmpppmmmmmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmppStage1CutData9 : List Cut := (bittt_node_rmpppmmmmmppStage1.coordinate.updates.drop 40).take 3
def bittt_node_rmpppmmmmmppStage1CutBox9 : Box := [((mkRat (694899) 1000000), 1), ((mkRat (175943) 500000), (mkRat (917939) 1000000)), ((mkRat (101313) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (198447) 500000)), ((mkRat (63537) 500000), (mkRat (374921) 1000000)), ((mkRat (91611) 250000), (mkRat (702629) 1000000)), ((mkRat (154341) 500000), (mkRat (690509) 1000000)), ((mkRat (227959) 1000000), (mkRat (269477) 500000)), ((mkRat (10801) 12500), 1), ((mkRat (109303) 250000), (mkRat (869181) 1000000)), ((mkRat (205743) 500000), (mkRat (87889) 100000)), ((mkRat (613819) 1000000), 1), ((mkRat (377067) 1000000), (mkRat (210927) 250000)), ((mkRat (246621) 500000), (mkRat (108039) 125000))]
theorem bittt_node_rmpppmmmmmppStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1CutBox8 bittt_node_rmpppmmmmmppStage1CutData9 = some bittt_node_rmpppmmmmmppStage1CutBox9 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1.coordinate.updates = some bittt_node_rmpppmmmmmppStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmppStage1CutData1 ++ (bittt_node_rmpppmmmmmppStage1CutData2 ++ (bittt_node_rmpppmmmmmppStage1CutData3 ++ (bittt_node_rmpppmmmmmppStage1CutData4 ++ (bittt_node_rmpppmmmmmppStage1CutData5 ++ (bittt_node_rmpppmmmmmppStage1CutData6 ++ (bittt_node_rmpppmmmmmppStage1CutData7 ++ (bittt_node_rmpppmmmmmppStage1CutData8 ++ (bittt_node_rmpppmmmmmppStage1CutData9))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmppStage1CutBox9 = bittt_node_rmpppmmmmmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1Input updates = some bittt_node_rmpppmmmmmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmppStage1Cut8_checked (bittt_node_rmpppmmmmmppStage1Cut9_checked))))))))))

theorem bittt_node_rmpppmmmmmppStage1Coordinate_checked :
    bittt_node_rmpppmmmmmppStage1.coordinate.check .bittt bittt_node_rmpppmmmmmppStage1Input bittt_node_rmpppmmmmmppStage1Facts5 bittt_node_rmpppmmmmmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmppStage1Factors_checked bittt_node_rmpppmmmmmppStage1Cuts_checked

theorem bittt_node_rmpppmmmmmppStage1_checked : bittt_node_rmpppmmmmmppStage1.check .bittt bittt_node_rmpppmmmmmppStage1Input (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmppStage1Signs_checked bittt_node_rmpppmmmmmppStage1Area_checked (bittt_node_rmpppmmmmmppStage1Records_eq ▸ bittt_node_rmpppmmmmmppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
