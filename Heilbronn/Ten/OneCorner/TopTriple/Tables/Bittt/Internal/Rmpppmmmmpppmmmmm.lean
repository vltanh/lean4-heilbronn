module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmpppmmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (8923961193) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-61462359711) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-5604950239) 62500000000)),
    .box (1, 5, 8) true ((mkRat (51826675989) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (4147698051) 62500000000)),
    .box (2, 5, 7) false ((mkRat (19011834021) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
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
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (31849) 100000))),
    (.floor (0, 3, 4) true, ((mkRat (438974572361) 500000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (939520246077) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (978187) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (148843868481) 500000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (431148636681) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (960471) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (846896264721) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (1238493317) 1250000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (29873243883) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (1877896309) 1953125000))),
    (.cap (0, 4, 8) false .box, ((mkRat (25361646497) 31250000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (23686827459) 25000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (168970255439) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (385556229577) 500000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (596285579243) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (439254522459) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (393227) 500000))),
    (.cap (2, 5, 7) false .box, ((mkRat (770514704661) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11098461177) 15625000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (771259954973) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (638867773763) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [65, 8, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (123759) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [73, 38, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (69251) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 12, 6, 8, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (98413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [22, 2, 23, 0, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (48157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [26, 1, 30, 0, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (104939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [25, 27, 23, 29, 70], ⟨areaIndex (1, 2, 4), true, ((mkRat (108289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [39, 23, 42, 84, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (100007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [39, 44, 38, 45, 74], ⟨areaIndex (2, 6, 7), true, ((mkRat (11633) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [83, 8, 82, 7, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (931) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [87, 9, 49, 7, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (123819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [47, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (132577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 85, 29, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (115583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 90, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (19147) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [37, 55, 39, 52, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (51521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [39, 58, 86, 56, 80], ⟨areaIndex (2, 7, 9), true, ((mkRat (52849) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [90, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (62639) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [22, 12, 35, 1, 23, 7, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (139039) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 42, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (161411) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [38, 20, 44, 13, 40, 19, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (27497) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 7 9), [25, 48, 93, 89, 33, 34, 76], ⟨areaIndex (1, 2, 9), true, ((mkRat (147123) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 50, 96, 36, 25, 49, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (114471) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [89, 16, 7, 32, 1, 49, 60], ⟨areaIndex (4, 5, 6), true, ((mkRat (26229) 250000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [46, 41, 39, 49, 37, 100, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (65001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [100, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (72729) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 24, 99], ⟨areaIndex (1, 2, 3), true, ((mkRat (300471) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 38, 88], ⟨areaIndex (2, 3, 4), true, ((mkRat (309819) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [38, 44, 97], ⟨areaIndex (2, 4, 8), true, ((mkRat (64697) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [59, 23, 81, 2, 7, 89, 104], ⟨areaIndex (3, 4, 5), true, ((mkRat (223903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 81, 2, 102, 28, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (112591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 7, true⟩, [59, 23, 81, 2, 13, 91, 39], ⟨areaIndex (4, 5, 7), true, ((mkRat (8567) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 95, 8, 2, 14, 30, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (137121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [60, 95, 8, 2, 15, 31, 48], ⟨areaIndex (4, 5, 9), true, ((mkRat (119437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [60, 99, 9, 3, 1, 65], ⟨areaIndex (0, 4, 6), false, ((mkRat (24119) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 106, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (168473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [112, 49, 16, 9, 0, 95], ⟨areaIndex (1, 3, 6), true, ((mkRat (57481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [112, 49, 16, 9, 7, 106], ⟨areaIndex (3, 4, 6), true, ((mkRat (7603) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [112, 49, 16, 9, 15, 48, 110], ⟨areaIndex (4, 6, 9), true, ((mkRat (122317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [111, 107, 16, 12, 11, 48, 51], ⟨areaIndex (3, 5, 9), true, ((mkRat (120133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 93, 33, 98, 30, 105, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (115623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 90, 89, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (51347) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [72, 49, 41, 36, 39, 46, 108], ⟨areaIndex (4, 6, 7), true, ((mkRat (299121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 105, 47, 109], ⟨areaIndex (4, 6, 8), true, ((mkRat (37663) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 119, 86, 38, 23, 27, 96], ⟨areaIndex (1, 5, 6), true, ((mkRat (50121) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [74, 120, 44, 38, 39, 92], ⟨areaIndex (2, 6, 7), true, ((mkRat (23563) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [74, 120, 44, 38, 37, 46, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (57497) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [74, 120, 44, 38, 73, 55], ⟨areaIndex (4, 6, 7), false, ((mkRat (659741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 103, 90, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (107761) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 116, 89, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (24443) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [124, 58, 56, 115, 104, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (123563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [124, 58, 56, 115, 39, 122], ⟨areaIndex (2, 7, 9), true, ((mkRat (22223) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 114, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (149147) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [123, 9, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (150497) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [107, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (298591) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [109, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (323121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [110, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (305437) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 114], ⟨areaIndex (2, 3, 4), true, ((mkRat (16903) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 120], ⟨areaIndex (2, 4, 8), true, ((mkRat (74863) 200000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [41, 122, 101], ⟨areaIndex (2, 5, 7), true, ((mkRat (158627) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (301623) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 115, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (308317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [137, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (135169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 94, 91, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (59899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 140, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (96233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 94, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (6151) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [140, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (1581) 12500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 136, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (33023) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 121, 7, 113, 12, 129], ⟨areaIndex (1, 3, 5), true, ((mkRat (143949) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [139, 21, 48, 4, 126, 130, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (110809) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 123, 144, 36, 25, 49, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (117573) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [46, 41, 39, 49, 37, 107, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (130927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [147, 9, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (383807) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 24, 147], ⟨areaIndex (1, 2, 3), true, ((mkRat (303573) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [41, 122, 148], ⟨areaIndex (2, 5, 7), true, ((mkRat (318179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 142, 2, 11, 146, 127], ⟨areaIndex (3, 5, 9), true, ((mkRat (1609) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 142, 2, 131, 118, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (57183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 145, 8, 2, 132, 30, 137], ⟨areaIndex (4, 5, 8), true, ((mkRat (73349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [149, 121, 16, 2, 7, 139, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (117107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [149, 121, 16, 2, 133, 126, 115], ⟨areaIndex (4, 5, 9), true, ((mkRat (15983) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 155, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (663581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 114, 131, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (191047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [157, 49, 16, 9, 7, 155], ⟨areaIndex (3, 4, 6), true, ((mkRat (38967) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [157, 49, 16, 9, 133, 48, 156], ⟨areaIndex (4, 6, 9), true, ((mkRat (63829) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 125, 30, 135, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (30153) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 140, 139, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (25939) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 135, 137, 154], ⟨areaIndex (4, 6, 8), true, ((mkRat (206361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 138, 122, 38, 23, 27, 144], ⟨areaIndex (1, 5, 6), true, ((mkRat (50317) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 150, 140, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (1369) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 152, 139, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (24521) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [124, 58, 56, 160, 134, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (15943) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 159, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (741927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [153, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (150183) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [154, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (166349) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [156, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (39233) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 159], ⟨areaIndex (2, 3, 4), true, ((mkRat (85467) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 163], ⟨areaIndex (2, 4, 8), true, ((mkRat (392361) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (76653) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 160, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (156829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [174, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (135741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 143, 141, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (120077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 177, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (48133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 143, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (49479) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [177, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (791) 6250))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 151, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (33041) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 164, 7, 147, 12, 168], ⟨areaIndex (1, 3, 5), true, ((mkRat (145479) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [176, 21, 48, 4, 166, 130, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (55481) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 123, 181, 36, 25, 49, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (7349) 62500))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [46, 41, 39, 49, 37, 153, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (131141) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 24, 184], ⟨areaIndex (1, 2, 3), true, ((mkRat (9487) 31250))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [41, 122, 185], ⟨areaIndex (2, 5, 7), true, ((mkRat (318393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 179, 2, 11, 183, 167], ⟨areaIndex (3, 5, 9), true, ((mkRat (32309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 179, 2, 169, 162, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (114659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 182, 8, 2, 170, 30, 174], ⟨areaIndex (4, 5, 8), true, ((mkRat (148957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [158, 164, 16, 2, 7, 176, 159], ⟨areaIndex (3, 4, 5), true, ((mkRat (235929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [158, 164, 16, 2, 171, 166, 160], ⟨areaIndex (4, 5, 9), true, ((mkRat (65049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 191, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (330933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 159, 169, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (190107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [193, 49, 16, 9, 0, 182], ⟨areaIndex (1, 3, 6), true, ((mkRat (29489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [193, 49, 16, 9, 7, 191], ⟨areaIndex (3, 4, 6), true, ((mkRat (156513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [193, 49, 16, 9, 171, 48, 192], ⟨areaIndex (4, 6, 9), true, ((mkRat (64623) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 165, 30, 173, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (7649) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 177, 176, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (103889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 173, 174, 190], ⟨areaIndex (4, 6, 8), true, ((mkRat (52877) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 175, 122, 38, 23, 27, 181], ⟨areaIndex (1, 5, 6), true, ((mkRat (100643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 186, 177, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (219247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 188, 176, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (98153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [124, 58, 56, 197, 172, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (128081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 196, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (370641) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [189, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (300659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [190, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (334957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [192, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (158049) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 195], ⟨areaIndex (1, 2, 3), true, ((mkRat (75989) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 196], ⟨areaIndex (2, 3, 4), true, ((mkRat (342513) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 200], ⟨areaIndex (2, 4, 8), true, ((mkRat (99377) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 198], ⟨areaIndex (3, 4, 8), true, ((mkRat (9637) 31250))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 197, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (157623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [212, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (16993) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 180, 178, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (24019) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 215, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (24067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 180, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (49497) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [215, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (25313) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 187, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (6609) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 201, 7, 195, 12, 205], ⟨areaIndex (1, 3, 5), true, ((mkRat (2276) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [214, 21, 48, 4, 203, 130, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (111003) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [46, 41, 39, 49, 37, 189, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (131177) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [41, 122, 222], ⟨areaIndex (2, 5, 7), true, ((mkRat (318429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 217, 2, 11, 221, 204], ⟨areaIndex (3, 5, 9), true, ((mkRat (64661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 217, 2, 206, 199, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (57351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 220, 8, 2, 207, 30, 212], ⟨areaIndex (4, 5, 8), true, ((mkRat (149507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [194, 201, 16, 2, 7, 214, 196], ⟨areaIndex (3, 4, 5), true, ((mkRat (29583) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [194, 201, 16, 2, 208, 203, 197], ⟨areaIndex (4, 5, 9), true, ((mkRat (327) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 227, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (661131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 196, 206, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (47487) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [229, 49, 16, 9, 0, 220], ⟨areaIndex (1, 3, 6), true, ((mkRat (118113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [229, 49, 16, 9, 7, 227], ⟨areaIndex (3, 4, 6), true, ((mkRat (15679) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [229, 49, 16, 9, 208, 48, 228], ⟨areaIndex (4, 6, 9), true, ((mkRat (1297) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 202, 30, 211, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (122889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 215, 214, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (103923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 211, 212, 226], ⟨areaIndex (4, 6, 8), true, ((mkRat (42593) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 213, 122, 38, 23, 27, 219], ⟨areaIndex (1, 5, 6), true, ((mkRat (20129) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 209, 215, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (219309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 224, 214, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (49089) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [124, 58, 56, 233, 210, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (32043) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 232, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (148201) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [225, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (150351) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [226, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (335507) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [228, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (198) 625))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 231], ⟨areaIndex (1, 2, 3), true, ((mkRat (304113) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 232], ⟨areaIndex (2, 3, 4), true, ((mkRat (34279) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 236], ⟨areaIndex (2, 4, 8), true, ((mkRat (79793) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 234], ⟨areaIndex (3, 4, 8), true, ((mkRat (308889) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 233, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (3157) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [248, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (68001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 218, 216, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (120097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 218, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (24749) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [251, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (63283) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 223, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (165229) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 237, 7, 231, 12, 241], ⟨areaIndex (1, 3, 5), true, ((mkRat (7287) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [250, 21, 48, 4, 239, 130, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (111017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 252, 2, 11, 256, 240], ⟨areaIndex (3, 5, 9), true, ((mkRat (129343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 252, 2, 242, 235, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (11471) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 255, 8, 2, 243, 30, 248], ⟨areaIndex (4, 5, 8), true, ((mkRat (18707) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [230, 237, 16, 2, 7, 250, 232], ⟨areaIndex (3, 4, 5), true, ((mkRat (236827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [230, 237, 16, 2, 244, 239, 233], ⟨areaIndex (4, 5, 9), true, ((mkRat (26199) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 260, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (82621) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 232, 242, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (379759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [262, 49, 16, 9, 0, 255], ⟨areaIndex (1, 3, 6), true, ((mkRat (118153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [262, 49, 16, 9, 7, 260], ⟨areaIndex (3, 4, 6), true, ((mkRat (39213) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [262, 49, 16, 9, 244, 48, 261], ⟨areaIndex (4, 6, 9), true, ((mkRat (25967) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 238, 30, 247, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (15379) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 251, 250, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (103933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 247, 248, 259], ⟨areaIndex (4, 6, 8), true, ((mkRat (106687) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 249, 122, 38, 23, 27, 254], ⟨areaIndex (1, 5, 6), true, ((mkRat (50323) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 245, 251, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (219331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 257, 250, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (19637) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [124, 58, 56, 266, 246, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (128211) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 265, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (740943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [258, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (30071) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [259, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (41957) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [261, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (63399) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 264], ⟨areaIndex (1, 2, 3), true, ((mkRat (304153) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 269], ⟨areaIndex (2, 4, 8), true, ((mkRat (199687) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 267], ⟨areaIndex (3, 4, 8), true, ((mkRat (38629) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [280, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (68009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 253, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (98997) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 270, 7, 264, 12, 274], ⟨areaIndex (1, 3, 5), true, ((mkRat (145759) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [281, 21, 48, 4, 272, 130, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (5551) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [253, 282, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (318563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 282, 2, 11, 284, 273], ⟨areaIndex (3, 5, 9), true, ((mkRat (129349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 282, 2, 275, 268, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (14339) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 283, 8, 2, 276, 30, 280], ⟨areaIndex (4, 5, 8), true, ((mkRat (149697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [263, 270, 16, 2, 7, 281, 265], ⟨areaIndex (3, 4, 5), true, ((mkRat (59221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [263, 270, 16, 2, 277, 272, 266], ⟨areaIndex (4, 5, 9), true, ((mkRat (26211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 289, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (660911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 265, 275, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (759457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [291, 49, 16, 9, 0, 283], ⟨areaIndex (1, 3, 6), true, ((mkRat (59083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [291, 49, 16, 9, 7, 289], ⟨areaIndex (3, 4, 6), true, ((mkRat (156873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [291, 49, 16, 9, 277, 48, 290], ⟨areaIndex (4, 6, 9), true, ((mkRat (64937) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 271, 30, 279, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (1923) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 279, 280, 288], ⟨areaIndex (4, 6, 8), true, ((mkRat (13343) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 278, 251, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (27417) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 286, 281, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (98187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 294, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (370461) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [287, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (37589) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [288, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (335697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [290, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (63411) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 293], ⟨areaIndex (1, 2, 3), true, ((mkRat (152083) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 297], ⟨areaIndex (2, 4, 8), true, ((mkRat (6242) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 296], ⟨areaIndex (3, 4, 8), true, ((mkRat (19317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [306, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (136023) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 270, 7, 293, 12, 300], ⟨areaIndex (1, 3, 5), true, ((mkRat (29153) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 308, 8, 2, 302, 30, 306], ⟨areaIndex (4, 5, 8), true, ((mkRat (37427) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [292, 270, 16, 2, 7, 307, 294], ⟨areaIndex (3, 4, 5), true, ((mkRat (118449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [292, 270, 16, 2, 303, 299, 295], ⟨areaIndex (4, 5, 9), true, ((mkRat (2048) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 310, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (660897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 294, 301, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (189859) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [312, 49, 16, 9, 0, 308], ⟨areaIndex (1, 3, 6), true, ((mkRat (118169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [312, 49, 16, 9, 7, 310], ⟨areaIndex (3, 4, 6), true, ((mkRat (78439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [312, 49, 16, 9, 303, 48, 311], ⟨areaIndex (4, 6, 9), true, ((mkRat (25977) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 298, 30, 305, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (123083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 251, 307, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (1624) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 305, 306, 309], ⟨areaIndex (4, 6, 8), true, ((mkRat (2669) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 304, 251, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (109669) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 315, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (740917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [309, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (83927) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [311, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (19817) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 319], ⟨areaIndex (2, 4, 8), true, ((mkRat (2497) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 317], ⟨areaIndex (3, 4, 8), true, ((mkRat (309083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [325, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (17003) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 270, 7, 314, 12, 321], ⟨areaIndex (1, 3, 5), true, ((mkRat (72883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 282, 2, 301, 318, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (114713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 327, 8, 2, 322, 30, 325], ⟨areaIndex (4, 5, 8), true, ((mkRat (149711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [313, 270, 16, 2, 7, 326, 315], ⟨areaIndex (3, 4, 5), true, ((mkRat (236903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [313, 270, 16, 2, 323, 299, 316], ⟨areaIndex (4, 5, 9), true, ((mkRat (32769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 330, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (165223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 315, 301, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (759431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [332, 49, 16, 9, 7, 330], ⟨areaIndex (3, 4, 6), true, ((mkRat (1961) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [332, 49, 16, 9, 323, 48, 331], ⟨areaIndex (4, 6, 9), true, ((mkRat (129889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 320, 30, 324, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (61543) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 324, 325, 329], ⟨areaIndex (4, 6, 8), true, ((mkRat (213529) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [328, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (300713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [329, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (335711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [331, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (79269) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 337], ⟨areaIndex (2, 4, 8), true, ((mkRat (399529) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 336], ⟨areaIndex (3, 4, 8), true, ((mkRat (154543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [342, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (5441) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 327, 8, 2, 339, 30, 342], ⟨areaIndex (4, 5, 8), true, ((mkRat (9357) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [333, 270, 16, 2, 7, 343, 334], ⟨areaIndex (3, 4, 5), true, ((mkRat (29613) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [333, 270, 16, 2, 340, 299, 335], ⟨areaIndex (4, 5, 9), true, ((mkRat (65539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 345, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (660891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [347, 49, 16, 9, 340, 48, 346], ⟨areaIndex (4, 6, 9), true, ((mkRat (12989) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 128, 33, 320, 30, 341, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (123087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 341, 342, 344], ⟨areaIndex (4, 6, 8), true, ((mkRat (213531) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 350], ⟨areaIndex (2, 4, 8), true, ((mkRat (399531) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 348, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (31589) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 285 (0, 2, 4) true, [((mkRat (-318563) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 39 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 351 (2, 4, 8) false, [((mkRat (-399531) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 30 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 123 (3, 6, 7) false, [((mkRat (-57497) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 349 (4, 8, 9) false, [((mkRat (-123087) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 48 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 44 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 338 (0, 4, 6) false, [((mkRat (-300713) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 352 (4, 6, 7) true, [((mkRat (-31589) 100000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 46 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 55 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 53 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (318563) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (76079) 250000))⟩,
    ⟨2, 10, true, ((mkRat (494603) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (15284) 15625))⟩,
    ⟨4, 5, false, ((mkRat (23703) 31250))⟩,
    ⟨5, 6, false, ((mkRat (86741) 100000))⟩,
    ⟨6, 13, false, ((mkRat (210873) 250000))⟩,
    ⟨7, 12, true, ((mkRat (354853) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (428871) 500000))⟩,
    ⟨9, 6, true, ((mkRat (31243) 100000))⟩,
    ⟨10, 7, false, ((mkRat (15563) 25000))⟩,
    ⟨11, 4, false, ((mkRat (106273) 200000))⟩,
    ⟨12, 11, true, ((mkRat (741889) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (487481) 500000))⟩,
    ⟨4, 5, false, ((mkRat (377843) 500000))⟩,
    ⟨13, 3, true, ((mkRat (23847) 250000))⟩,
    ⟨1, 8, true, ((mkRat (407889) 500000))⟩,
    ⟨2, 10, true, ((mkRat (494919) 1000000))⟩,
    ⟨14, 9, true, ((mkRat (101311) 250000))⟩,
    ⟨15, 9, false, ((mkRat (881701) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (88151) 100000))⟩,
    ⟨6, 13, false, ((mkRat (843429) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (177589) 500000))⟩,
    ⟨7, 13, true, ((mkRat (317933) 1000000))⟩,
    ⟨17, 4, true, ((mkRat (60363) 500000))⟩,
    ⟨9, 6, true, ((mkRat (312469) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (622413) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (100211) 250000))⟩,
    ⟨11, 4, false, ((mkRat (106231) 200000))⟩,
    ⟨19, 10, false, ((mkRat (88151) 100000))⟩],
    [((mkRat (347) 500), (mkRat (487481) 500000)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (76079) 250000)), ((mkRat (60363) 500000), (mkRat (106231) 200000)), ((mkRat (290673) 1000000), (mkRat (377843) 500000)), ((mkRat (312469) 1000000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (622413) 1000000)), ((mkRat (407889) 500000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (494919) 1000000), (mkRat (88151) 100000)), ((mkRat (741889) 1000000), 1), ((mkRat (177589) 500000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (843429) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (885374861) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-30764691373) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-24627265109) 250000000000)),
    .box (1, 5, 8) true ((mkRat (24297689223) 500000000000)),
    .box (1, 6, 8) true ((mkRat (5086660527) 200000000000)),
    .box (2, 5, 7) false ((mkRat (42915603297) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (30343141661) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (649794339) 7812500000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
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
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (318563) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (54876047331) 62500000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (468211363551) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (487481) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (37087066999) 125000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (42971937631) 50000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (960471) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (846848241171) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (9907640569) 10000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (14879934101) 20000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60084036583) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (202685673017) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (945252496057) 1000000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (336514986257) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (7708953597) 10000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (59425417521) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (35128424827) 40000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (393061) 500000))),
    (.cap (2, 5, 7) false .box, ((mkRat (770275518139) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (44375515507) 62500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (77116924543) 100000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (319334128031) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [65, 8, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (123753) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [73, 38, 43], ⟨areaIndex (4, 6, 7), false, ((mkRat (692211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 12, 6, 8, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (98437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [22, 2, 23, 0, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (12079) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [26, 1, 30, 0, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (13161) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [25, 27, 23, 29, 70], ⟨areaIndex (1, 2, 4), true, ((mkRat (27187) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 7⟩), [39, 23, 42, 84, 69], ⟨areaIndex (2, 4, 5), true, ((mkRat (50189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 8⟩), [39, 44, 38, 45, 74], ⟨areaIndex (2, 6, 7), true, ((mkRat (93103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [83, 8, 82, 7, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (117153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [87, 9, 49, 7, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (31099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [47, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (1659) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 85, 29, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (115673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 90, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (47893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [37, 55, 39, 52, 76], ⟨areaIndex (2, 7, 8), true, ((mkRat (25771) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 9⟩), [39, 58, 86, 56, 80], ⟨areaIndex (2, 7, 9), true, ((mkRat (26437) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [90, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (5029) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [22, 12, 35, 1, 23, 7, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (27809) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 42, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (161411) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [38, 20, 44, 13, 40, 19, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (137493) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 7 9), [25, 48, 93, 89, 33, 34, 76], ⟨areaIndex (1, 2, 9), true, ((mkRat (29443) 200000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 50, 96, 36, 25, 49, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (114507) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [95, 14, 8, 30, 2, 47, 60], ⟨areaIndex (4, 5, 8), true, ((mkRat (11627) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [89, 16, 7, 32, 1, 49, 60], ⟨areaIndex (4, 5, 6), true, ((mkRat (105283) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [46, 41, 39, 49, 37, 101, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (65041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [101, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (291283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [100, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (34877) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 24, 99], ⟨areaIndex (1, 2, 3), true, ((mkRat (300507) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [36, 38, 88], ⟨areaIndex (2, 3, 4), true, ((mkRat (77599) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [38, 44, 97], ⟨areaIndex (2, 4, 8), true, ((mkRat (323493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [59, 23, 81, 2, 7, 89, 106], ⟨areaIndex (3, 4, 5), true, ((mkRat (3506) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 81, 2, 103, 28, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (28173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 7, true⟩, [59, 23, 81, 2, 13, 91, 39], ⟨areaIndex (4, 5, 7), true, ((mkRat (13413) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 95, 8, 2, 104, 30, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (137271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [60, 95, 8, 2, 15, 31, 48], ⟨areaIndex (4, 5, 9), true, ((mkRat (59763) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [60, 99, 9, 3, 1, 65], ⟨areaIndex (0, 4, 6), false, ((mkRat (771023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 108, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (673381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [114, 49, 16, 9, 0, 95], ⟨areaIndex (1, 3, 6), true, ((mkRat (115051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [114, 49, 16, 9, 7, 108], ⟨areaIndex (3, 4, 6), true, ((mkRat (152251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [114, 49, 16, 9, 15, 48, 112], ⟨areaIndex (4, 6, 9), true, ((mkRat (122351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [113, 109, 16, 12, 11, 48, 51], ⟨areaIndex (3, 5, 9), true, ((mkRat (24037) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 93, 33, 98, 30, 107, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (115677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 90, 89, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (25691) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [72, 49, 41, 36, 39, 46, 110], ⟨areaIndex (4, 6, 7), true, ((mkRat (299709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 107, 47, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (94297) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 121, 86, 38, 23, 27, 96], ⟨areaIndex (1, 5, 6), true, ((mkRat (25061) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 7, false⟩, [74, 122, 44, 38, 39, 92], ⟨areaIndex (2, 6, 7), true, ((mkRat (11787) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 3, 7, false⟩, [74, 122, 44, 38, 37, 46, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (28751) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 7, false⟩, [74, 122, 44, 38, 73, 55], ⟨areaIndex (4, 6, 7), false, ((mkRat (32971) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 105, 90, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (43127) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 118, 89, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (9779) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [126, 58, 56, 117, 106, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (6183) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 7, false⟩, [126, 58, 56, 117, 39, 124], ⟨areaIndex (2, 7, 9), true, ((mkRat (4447) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 116, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (372757) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [125, 9, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (75251) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [109, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (74673) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [111, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (323271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [112, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (152763) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 116], ⟨areaIndex (2, 3, 4), true, ((mkRat (338251) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 122], ⟨areaIndex (2, 4, 8), true, ((mkRat (187297) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [41, 124, 102], ⟨areaIndex (2, 5, 7), true, ((mkRat (158689) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (301677) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 117, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (308351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [139, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (67661) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 94, 91, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (119913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 142, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (96287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 94, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (49311) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [142, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (63469) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 138, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (165127) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 123, 7, 115, 12, 131], ⟨areaIndex (1, 3, 5), true, ((mkRat (72007) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [141, 21, 48, 4, 128, 132, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (55423) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 125, 146, 36, 25, 49, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (29403) 250000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [46, 41, 39, 49, 37, 109, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (4093) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [149, 9, 60], ⟨areaIndex (0, 1, 6), false, ((mkRat (15287) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 24, 149], ⟨areaIndex (1, 2, 3), true, ((mkRat (75903) 250000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [41, 124, 150], ⟨areaIndex (2, 5, 7), true, ((mkRat (4973) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 144, 2, 11, 148, 129], ⟨areaIndex (3, 5, 9), true, ((mkRat (64409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 144, 2, 133, 120, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (14307) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 147, 8, 2, 134, 30, 139], ⟨areaIndex (4, 5, 8), true, ((mkRat (146919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [151, 123, 16, 2, 7, 141, 116], ⟨areaIndex (3, 4, 5), true, ((mkRat (46957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [151, 123, 16, 2, 135, 128, 117], ⟨areaIndex (4, 5, 9), true, ((mkRat (64011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 157, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (33149) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 116, 133, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (761473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [159, 49, 16, 9, 7, 157], ⟨areaIndex (3, 4, 6), true, ((mkRat (156099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [159, 49, 16, 9, 135, 48, 158], ⟨areaIndex (4, 6, 9), true, ((mkRat (31931) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 127, 30, 137, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (24141) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 142, 141, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (20767) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 137, 139, 156], ⟨areaIndex (4, 6, 8), true, ((mkRat (206769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 140, 124, 38, 23, 27, 146], ⟨areaIndex (1, 5, 6), true, ((mkRat (50319) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 152, 142, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (219171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 154, 141, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (98103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [126, 58, 56, 162, 136, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (31897) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 161, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (370833) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [155, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (37557) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [156, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (332919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [158, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (157011) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 161], ⟨areaIndex (2, 3, 4), true, ((mkRat (342099) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 165], ⟨areaIndex (2, 4, 8), true, ((mkRat (392769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (61341) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 162, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (78431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [176, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (135899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 145, 143, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (60097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 179, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (301) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 145, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (99169) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [179, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (63509) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 153, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (82607) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 166, 7, 149, 12, 170], ⟨areaIndex (1, 3, 5), true, ((mkRat (145549) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [178, 21, 48, 4, 168, 132, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (111) 1000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [23, 125, 183, 36, 25, 49, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (117623) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [46, 41, 39, 49, 37, 155, 71], ⟨areaIndex (5, 6, 7), true, ((mkRat (131189) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 24, 186], ⟨areaIndex (1, 2, 3), true, ((mkRat (303623) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [41, 124, 187], ⟨areaIndex (2, 5, 7), true, ((mkRat (63697) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 181, 2, 11, 185, 169], ⟨areaIndex (3, 5, 9), true, ((mkRat (32333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 181, 2, 171, 164, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (459) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 184, 8, 2, 172, 30, 176], ⟨areaIndex (4, 5, 8), true, ((mkRat (149201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [160, 166, 16, 2, 7, 178, 161], ⟨areaIndex (3, 4, 5), true, ((mkRat (118223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [160, 166, 16, 2, 173, 168, 162], ⟨areaIndex (4, 5, 9), true, ((mkRat (130257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 193, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (661319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 161, 171, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (378843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [195, 49, 16, 9, 0, 184], ⟨areaIndex (1, 3, 6), true, ((mkRat (7379) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [195, 49, 16, 9, 7, 193], ⟨areaIndex (3, 4, 6), true, ((mkRat (39181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [195, 49, 16, 9, 173, 48, 194], ⟨areaIndex (4, 6, 9), true, ((mkRat (129321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 167, 30, 175, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (122493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 179, 178, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (103969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 175, 176, 192], ⟨areaIndex (4, 6, 8), true, ((mkRat (3312) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 177, 124, 38, 23, 27, 183], ⟨areaIndex (1, 5, 6), true, ((mkRat (100647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 188, 179, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (219379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 190, 178, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (98173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [126, 58, 56, 199, 174, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (128131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 198, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (741041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [191, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (1203) 4000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [192, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (335201) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [194, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (316257) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 197], ⟨areaIndex (1, 2, 3), true, ((mkRat (4751) 15625))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 198], ⟨areaIndex (2, 3, 4), true, ((mkRat (85681) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 202], ⟨areaIndex (2, 4, 8), true, ((mkRat (24873) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 200], ⟨areaIndex (3, 4, 8), true, ((mkRat (308493) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 199, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (315321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [214, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (17013) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 182, 180, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (120213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [39, 30, 55, 217, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (96323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 182, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (19841) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [217, 8, 27, 5, 23, 7, 60], ⟨areaIndex (2, 4, 5), true, ((mkRat (7939) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 7), [23, 13, 189, 1, 25, 12, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (82617) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 203, 7, 197, 12, 207], ⟨areaIndex (1, 3, 5), true, ((mkRat (145739) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [216, 21, 48, 4, 205, 132, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (55521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 219, 2, 11, 223, 206], ⟨areaIndex (3, 5, 9), true, ((mkRat (129419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 219, 2, 208, 201, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (57397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 222, 8, 2, 209, 30, 214], ⟨areaIndex (4, 5, 8), true, ((mkRat (468) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [196, 203, 16, 2, 7, 216, 198], ⟨areaIndex (3, 4, 5), true, ((mkRat (118593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [196, 203, 16, 2, 210, 205, 199], ⟨areaIndex (4, 5, 9), true, ((mkRat (26193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 227, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (660579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 198, 208, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (757071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [229, 49, 16, 9, 0, 222], ⟨areaIndex (1, 3, 6), true, ((mkRat (118223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [229, 49, 16, 9, 7, 227], ⟨areaIndex (3, 4, 6), true, ((mkRat (39251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [229, 49, 16, 9, 210, 48, 228], ⟨areaIndex (4, 6, 9), true, ((mkRat (8111) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 204, 30, 213, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (30751) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 217, 216, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (26001) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 213, 214, 226], ⟨areaIndex (4, 6, 8), true, ((mkRat (42689) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 5, false⟩, [73, 215, 124, 38, 23, 27, 221], ⟨areaIndex (1, 5, 6), true, ((mkRat (100649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 211, 217, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (219451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 224, 216, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (49099) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [126, 58, 56, 233, 212, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (128219) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 232, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (740761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [225, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (150397) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [226, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (4197) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [228, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (63393) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 231], ⟨areaIndex (1, 2, 3), true, ((mkRat (304223) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [36, 38, 232], ⟨areaIndex (2, 3, 4), true, ((mkRat (85751) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 236], ⟨areaIndex (2, 4, 8), true, ((mkRat (79889) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 234], ⟨areaIndex (3, 4, 8), true, ((mkRat (77251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [248, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (68081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 5, 7⟩), [39, 27, 220, 218, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (60107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [35, 12, 220, 8, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (12401) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 237, 7, 231, 12, 241], ⟨areaIndex (1, 3, 5), true, ((mkRat (18227) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [249, 21, 48, 4, 239, 132, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (22211) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [220, 251, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (4988) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 251, 2, 11, 253, 240], ⟨areaIndex (3, 5, 9), true, ((mkRat (64719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 251, 2, 242, 235, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (57401) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 252, 8, 2, 243, 30, 248], ⟨areaIndex (4, 5, 8), true, ((mkRat (149911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [230, 237, 16, 2, 7, 249, 232], ⟨areaIndex (3, 4, 5), true, ((mkRat (59337) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [230, 237, 16, 2, 244, 239, 233], ⟨areaIndex (4, 5, 9), true, ((mkRat (131161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 258, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (660417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 232, 242, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (189199) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [260, 49, 16, 9, 0, 252], ⟨areaIndex (1, 3, 6), true, ((mkRat (59131) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [260, 49, 16, 9, 7, 258], ⟨areaIndex (3, 4, 6), true, ((mkRat (31413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [260, 49, 16, 9, 244, 48, 259], ⟨areaIndex (4, 6, 9), true, ((mkRat (16239) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 238, 30, 247, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (2463) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 250, 249, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (104013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 247, 248, 257], ⟨areaIndex (4, 6, 8), true, ((mkRat (10693) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 245, 250, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (219473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 255, 249, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (19641) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [126, 58, 56, 264, 246, 36, 37], ⟨areaIndex (2, 3, 9), true, ((mkRat (64129) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 263, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (7407) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [256, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (150401) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [257, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (335911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [259, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (317161) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 262], ⟨areaIndex (1, 2, 3), true, ((mkRat (152131) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 267], ⟨areaIndex (2, 4, 8), true, ((mkRat (19993) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 265], ⟨areaIndex (3, 4, 8), true, ((mkRat (6183) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [277, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (136179) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 237, 7, 262, 12, 271], ⟨areaIndex (1, 3, 5), true, ((mkRat (145833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [278, 21, 48, 4, 269, 132, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (111059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [59, 23, 251, 2, 11, 280, 270], ⟨areaIndex (3, 5, 9), true, ((mkRat (64723) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 251, 2, 272, 266, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (28701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 279, 8, 2, 273, 30, 277], ⟨areaIndex (4, 5, 8), true, ((mkRat (2343) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [261, 237, 16, 2, 7, 278, 263], ⟨areaIndex (3, 4, 5), true, ((mkRat (47481) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [261, 237, 16, 2, 274, 269, 264], ⟨areaIndex (4, 5, 9), true, ((mkRat (131221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 284, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (16509) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 263, 272, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (11824) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [286, 49, 16, 9, 0, 279], ⟨areaIndex (1, 3, 6), true, ((mkRat (4731) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [286, 49, 16, 9, 7, 284], ⟨areaIndex (3, 4, 6), true, ((mkRat (157087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [286, 49, 16, 9, 274, 48, 285], ⟨areaIndex (4, 6, 9), true, ((mkRat (129951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 268, 30, 276, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (12319) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 276, 277, 283], ⟨areaIndex (4, 6, 8), true, ((mkRat (26747) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 275, 250, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (109739) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [77, 57, 54, 281, 278, 27, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (98207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 289, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (370339) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [282, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (75201) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [283, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (20997) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [285, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (317221) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 24, 288], ⟨areaIndex (1, 2, 3), true, ((mkRat (12171) 40000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 292], ⟨areaIndex (2, 4, 8), true, ((mkRat (49997) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 291], ⟨areaIndex (3, 4, 8), true, ((mkRat (30919) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [301, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (17023) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 237, 7, 288, 12, 295], ⟨areaIndex (1, 3, 5), true, ((mkRat (145839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 303, 8, 2, 297, 30, 301], ⟨areaIndex (4, 5, 8), true, ((mkRat (149963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [287, 237, 16, 2, 7, 302, 289], ⟨areaIndex (3, 4, 5), true, ((mkRat (237419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [287, 237, 16, 2, 298, 294, 290], ⟨areaIndex (4, 5, 9), true, ((mkRat (131237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 305, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (330173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 289, 296, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (378357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [307, 49, 16, 9, 0, 303], ⟨areaIndex (1, 3, 6), true, ((mkRat (59139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [307, 49, 16, 9, 7, 305], ⟨areaIndex (3, 4, 6), true, ((mkRat (39273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [307, 49, 16, 9, 298, 48, 306], ⟨areaIndex (4, 6, 9), true, ((mkRat (129963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 293, 30, 300, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (61601) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [72, 49, 41, 36, 250, 302, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (104017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 300, 301, 304], ⟨areaIndex (4, 6, 8), true, ((mkRat (26751) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [76, 56, 53, 48, 299, 250, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (5487) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 310, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (740673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [304, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (335963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [306, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (317237) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 314], ⟨areaIndex (2, 4, 8), true, ((mkRat (50001) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 312], ⟨areaIndex (3, 4, 8), true, ((mkRat (154601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [320, 1, 30, 7, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (27237) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 237, 7, 309, 12, 316], ⟨areaIndex (1, 3, 5), true, ((mkRat (1823) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [59, 23, 251, 2, 296, 313, 38], ⟨areaIndex (4, 5, 6), true, ((mkRat (22961) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 322, 8, 2, 317, 30, 320], ⟨areaIndex (4, 5, 8), true, ((mkRat (74983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [308, 237, 16, 2, 7, 321, 310], ⟨areaIndex (3, 4, 5), true, ((mkRat (14839) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [308, 237, 16, 2, 318, 294, 311], ⟨areaIndex (4, 5, 9), true, ((mkRat (65621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [65, 325, 12, 8, 65], ⟨areaIndex (0, 3, 5), false, ((mkRat (660341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [65, 310, 296, 9, 60, 61], ⟨areaIndex (0, 1, 6), false, ((mkRat (756709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [327, 49, 16, 9, 0, 322], ⟨areaIndex (1, 3, 6), true, ((mkRat (118279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [327, 49, 16, 9, 7, 325], ⟨areaIndex (3, 4, 6), true, ((mkRat (78547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [327, 49, 16, 9, 318, 48, 326], ⟨areaIndex (4, 6, 9), true, ((mkRat (64983) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 315, 30, 319, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (24641) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 319, 320, 324], ⟨areaIndex (4, 6, 8), true, ((mkRat (214017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [65, 330, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (740671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [323, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (60161) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [324, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (167983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [326, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (158621) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 333], ⟨areaIndex (2, 4, 8), true, ((mkRat (400017) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 54, 332], ⟨areaIndex (3, 4, 8), true, ((mkRat (61841) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [49, 1, 237, 7, 329, 12, 334], ⟨areaIndex (1, 3, 5), true, ((mkRat (145841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [60, 340, 8, 2, 336, 30, 339], ⟨areaIndex (4, 5, 8), true, ((mkRat (149967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [328, 237, 16, 2, 337, 294, 331], ⟨areaIndex (4, 5, 9), true, ((mkRat (131243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [327, 49, 16, 9, 337, 48, 342], ⟨areaIndex (4, 6, 9), true, ((mkRat (129967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 4, 8, true⟩, [69, 130, 33, 315, 30, 338, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (61603) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 8, true⟩, [72, 49, 41, 36, 338, 339, 341], ⟨areaIndex (4, 6, 8), true, ((mkRat (10701) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [38, 44, 345], ⟨areaIndex (2, 4, 8), true, ((mkRat (20001) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [56, 343, 58], ⟨areaIndex (4, 6, 7), true, ((mkRat (315967) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 254 (0, 2, 4) true, [((mkRat (-4988) 15625), []), (1, [1])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 37 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 39 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 346 (2, 4, 8) false, [((mkRat (-20001) 50000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 30 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 344 (4, 8, 9) false, [((mkRat (-61603) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 48 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 44 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 335 (0, 4, 6) false, [((mkRat (-60161) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 347 (4, 6, 7) true, [((mkRat (-315967) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (2, 7, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (-1, [1, 5]), (1, [1, 9]), (-1, [4, 11]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 46 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (4988) 15625))⟩,
    ⟨1, 11, true, ((mkRat (4637) 6250))⟩,
    ⟨2, 1, false, ((mkRat (240041) 250000))⟩,
    ⟨3, 3, false, ((mkRat (12169) 40000))⟩,
    ⟨3, 8, true, ((mkRat (203967) 250000))⟩,
    ⟨4, 10, true, ((mkRat (30963) 62500))⟩,
    ⟨5, 0, false, ((mkRat (243727) 250000))⟩,
    ⟨6, 5, false, ((mkRat (75547) 100000))⟩,
    ⟨7, 13, false, ((mkRat (421637) 500000))⟩,
    ⟨8, 12, true, ((mkRat (355333) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (290689) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (857471) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (312561) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (155579) 250000))⟩,
    ⟨13, 4, false, ((mkRat (530677) 1000000))⟩,
    ⟨14, 2, true, ((mkRat (48429) 500000))⟩,
    ⟨1, 11, true, ((mkRat (23187) 31250))⟩,
    ⟨2, 1, false, ((mkRat (960089) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (405277) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (487437) 500000))⟩,
    ⟨6, 5, false, ((mkRat (755423) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (317961) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (61637) 500000))⟩,
    ⟨10, 6, false, ((mkRat (857403) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (530633) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (487437) 500000)), ((mkRat (4988) 15625), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (530633) 1000000)), ((mkRat (290689) 1000000), (mkRat (755423) 1000000)), ((mkRat (312561) 1000000), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (155579) 250000)), ((mkRat (203967) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421637) 500000))]⟩⟩

def bittt_node_rmpppmmmmpppmmmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (978187) 1000000)), ((mkRat (31849) 100000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (152163) 500000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (758511) 1000000)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (431651) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]

def bittt_node_rmpppmmmmpppmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage0Facts0
theorem bittt_node_rmpppmmmmpppmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmmStage0SignData1 = some bittt_node_rmpppmmmmpppmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage0Facts1
theorem bittt_node_rmpppmmmmpppmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts1 bittt_node_rmpppmmmmpppmmmmmStage0SignData2 = some bittt_node_rmpppmmmmpppmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage0Facts2
theorem bittt_node_rmpppmmmmpppmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts2 bittt_node_rmpppmmmmpppmmmmmStage0SignData3 = some bittt_node_rmpppmmmmpppmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage0Facts3
theorem bittt_node_rmpppmmmmpppmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts3 bittt_node_rmpppmmmmpppmmmmmStage0SignData4 = some bittt_node_rmpppmmmmpppmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage0Facts4
theorem bittt_node_rmpppmmmmpppmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts4 bittt_node_rmpppmmmmpppmmmmmStage0SignData5 = some bittt_node_rmpppmmmmpppmmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts0 bittt_node_rmpppmmmmpppmmmmmStage0.signs = some bittt_node_rmpppmmmmpppmmmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmmmmStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmmmmStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmmmmStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage0Signs4_checked (bittt_node_rmpppmmmmpppmmmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds (72,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Seeds_checked : bittt_node_rmpppmmmmpppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds7_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds8_checked, bittt_node_rmpppmmmmpppmmmmmStage0Seeds9_checked]

def bittt_node_rmpppmmmmpppmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (31849) 100000))⟩,
    ⟨34, true, ((mkRat (438974572361) 500000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (939520246077) 1000000000000))⟩,
    ⟨13, false, ((mkRat (978187) 1000000))⟩,
    ⟨14, false, ((mkRat (148843868481) 500000000000))⟩,
    ⟨18, false, ((mkRat (431148636681) 500000000000))⟩,
    ⟨24, false, ((mkRat (960471) 1000000))⟩,
    ⟨27, false, ((mkRat (846896264721) 1000000000000))⟩,
    ⟨34, false, ((mkRat (1238493317) 1250000000))⟩,
    ⟨35, false, ((mkRat (29873243883) 40000000000))⟩,
    ⟨47, false, ((mkRat (1877896309) 1953125000))⟩,
    ⟨48, false, ((mkRat (25361646497) 31250000000))⟩,
    ⟨127, false, ((mkRat (23686827459) 25000000000))⟩,
    ⟨157, false, ((mkRat (168970255439) 250000000000))⟩,
    ⟨234, false, ((mkRat (385556229577) 500000000000))⟩,
    ⟨235, false, ((mkRat (596285579243) 1000000000000))⟩,
    ⟨247, false, ((mkRat (439254522459) 500000000000))⟩,
    ⟨248, false, ((mkRat (393227) 500000))⟩,
    ⟨257, false, ((mkRat (770514704661) 1000000000000))⟩,
    ⟨347, false, ((mkRat (11098461177) 15625000000))⟩,
    ⟨358, false, ((mkRat (771259954973) 1000000000000))⟩,
    ⟨457, false, ((mkRat (638867773763) 1000000000000))⟩,
    ⟨345, false, ((mkRat (123759) 200000))⟩,
    ⟨467, false, ((mkRat (69251) 100000))⟩,
    ⟨25, true, ((mkRat (98413) 1000000))⟩,
    ⟨135, true, ((mkRat (48157) 500000))⟩,
    ⟨134, true, ((mkRat (104939) 1000000))⟩,
    ⟨124, true, ((mkRat (108289) 1000000))⟩,
    ⟨245, true, ((mkRat (100007) 1000000))⟩,
    ⟨267, true, ((mkRat (11633) 125000))⟩,
    ⟨345, true, ((mkRat (931) 8000))⟩,
    ⟨346, true, ((mkRat (123819) 1000000))⟩,
    ⟨134, true, ((mkRat (132577) 1000000))⟩,
    ⟨124, true, ((mkRat (115583) 1000000))⟩,
    ⟨147, true, ((mkRat (19147) 200000))⟩,
    ⟨278, true, ((mkRat (51521) 500000))⟩,
    ⟨279, true, ((mkRat (52849) 500000))⟩,
    ⟨245, true, ((mkRat (62639) 500000))⟩,
    ⟨135, true, ((mkRat (139039) 1000000))⟩,
    ⟨157, true, ((mkRat (161411) 1000000))⟩,
    ⟨468, true, ((mkRat (27497) 200000))⟩,
    ⟨129, true, ((mkRat (147123) 1000000))⟩,
    ⟨136, true, ((mkRat (114471) 1000000))⟩,
    ⟨456, true, ((mkRat (26229) 250000))⟩,
    ⟨567, true, ((mkRat (65001) 500000))⟩,
    ⟨46, true, ((mkRat (72729) 250000))⟩,
    ⟨123, true, ((mkRat (300471) 1000000))⟩,
    ⟨234, true, ((mkRat (309819) 1000000))⟩,
    ⟨248, true, ((mkRat (64697) 200000))⟩,
    ⟨345, true, ((mkRat (223903) 1000000))⟩,
    ⟨456, true, ((mkRat (112591) 1000000))⟩,
    ⟨457, true, ((mkRat (8567) 40000))⟩,
    ⟨458, true, ((mkRat (137121) 1000000))⟩,
    ⟨459, true, ((mkRat (119437) 1000000))⟩,
    ⟨46, false, ((mkRat (24119) 31250))⟩,
    ⟨35, false, ((mkRat (168473) 250000))⟩,
    ⟨136, true, ((mkRat (57481) 500000))⟩,
    ⟨346, true, ((mkRat (7603) 50000))⟩,
    ⟨469, true, ((mkRat (122317) 1000000))⟩,
    ⟨359, true, ((mkRat (120133) 1000000))⟩,
    ⟨489, true, ((mkRat (115623) 1000000))⟩,
    ⟨146, true, ((mkRat (51347) 500000))⟩,
    ⟨467, true, ((mkRat (299121) 1000000))⟩,
    ⟨468, true, ((mkRat (37663) 200000))⟩,
    ⟨156, true, ((mkRat (50121) 500000))⟩,
    ⟨267, true, ((mkRat (23563) 250000))⟩,
    ⟨367, true, ((mkRat (57497) 500000))⟩,
    ⟨467, false, ((mkRat (659741) 1000000))⟩,
    ⟨129, true, ((mkRat (107761) 500000))⟩,
    ⟨149, true, ((mkRat (24443) 250000))⟩,
    ⟨239, true, ((mkRat (123563) 1000000))⟩,
    ⟨279, true, ((mkRat (22223) 200000))⟩,
    ⟨46, false, ((mkRat (149147) 200000))⟩,
    ⟨37, true, ((mkRat (150497) 500000))⟩,
    ⟨46, true, ((mkRat (298591) 1000000))⟩,
    ⟨48, true, ((mkRat (323121) 1000000))⟩,
    ⟨49, true, ((mkRat (305437) 1000000))⟩,
    ⟨234, true, ((mkRat (16903) 50000))⟩,
    ⟨248, true, ((mkRat (74863) 200000))⟩,
    ⟨257, true, ((mkRat (158627) 500000))⟩,
    ⟨348, true, ((mkRat (301623) 1000000))⟩,
    ⟨467, true, ((mkRat (308317) 1000000))⟩,
    ⟨134, true, ((mkRat (135169) 1000000))⟩,
    ⟨124, true, ((mkRat (59899) 500000))⟩,
    ⟨147, true, ((mkRat (96233) 1000000))⟩,
    ⟨25, true, ((mkRat (6151) 62500))⟩,
    ⟨245, true, ((mkRat (1581) 12500))⟩,
    ⟨157, true, ((mkRat (33023) 200000))⟩,
    ⟨135, true, ((mkRat (143949) 1000000))⟩,
    ⟨139, true, ((mkRat (110809) 1000000))⟩,
    ⟨136, true, ((mkRat (117573) 1000000))⟩,
    ⟨567, true, ((mkRat (130927) 1000000))⟩,
    ⟨16, false, ((mkRat (383807) 500000))⟩,
    ⟨123, true, ((mkRat (303573) 1000000))⟩,
    ⟨257, true, ((mkRat (318179) 1000000))⟩,
    ⟨359, true, ((mkRat (1609) 12500))⟩,
    ⟨456, true, ((mkRat (57183) 500000))⟩,
    ⟨458, true, ((mkRat (73349) 500000))⟩,
    ⟨345, true, ((mkRat (117107) 500000))⟩,
    ⟨459, true, ((mkRat (15983) 125000))⟩,
    ⟨35, false, ((mkRat (663581) 1000000))⟩,
    ⟨16, false, ((mkRat (191047) 250000))⟩,
    ⟨346, true, ((mkRat (38967) 250000))⟩,
    ⟨469, true, ((mkRat (63829) 500000))⟩,
    ⟨489, true, ((mkRat (30153) 250000))⟩,
    ⟨146, true, ((mkRat (25939) 250000))⟩,
    ⟨468, true, ((mkRat (206361) 1000000))⟩,
    ⟨156, true, ((mkRat (50317) 500000))⟩,
    ⟨129, true, ((mkRat (1369) 6250))⟩,
    ⟨149, true, ((mkRat (24521) 250000))⟩,
    ⟨239, true, ((mkRat (15943) 125000))⟩,
    ⟨46, false, ((mkRat (741927) 1000000))⟩,
    ⟨46, true, ((mkRat (150183) 500000))⟩,
    ⟨48, true, ((mkRat (166349) 500000))⟩,
    ⟨49, true, ((mkRat (39233) 125000))⟩,
    ⟨234, true, ((mkRat (85467) 250000))⟩,
    ⟨248, true, ((mkRat (392361) 1000000))⟩,
    ⟨348, true, ((mkRat (76653) 250000))⟩,
    ⟨467, true, ((mkRat (156829) 500000))⟩,
    ⟨134, true, ((mkRat (135741) 1000000))⟩,
    ⟨124, true, ((mkRat (120077) 1000000))⟩,
    ⟨147, true, ((mkRat (48133) 500000))⟩,
    ⟨25, true, ((mkRat (49479) 500000))⟩,
    ⟨245, true, ((mkRat (791) 6250))⟩,
    ⟨157, true, ((mkRat (33041) 200000))⟩,
    ⟨135, true, ((mkRat (145479) 1000000))⟩,
    ⟨139, true, ((mkRat (55481) 500000))⟩,
    ⟨136, true, ((mkRat (7349) 62500))⟩,
    ⟨567, true, ((mkRat (131141) 1000000))⟩,
    ⟨123, true, ((mkRat (9487) 31250))⟩,
    ⟨257, true, ((mkRat (318393) 1000000))⟩,
    ⟨359, true, ((mkRat (32309) 250000))⟩,
    ⟨456, true, ((mkRat (114659) 1000000))⟩,
    ⟨458, true, ((mkRat (148957) 1000000))⟩,
    ⟨345, true, ((mkRat (235929) 1000000))⟩,
    ⟨459, true, ((mkRat (65049) 500000))⟩,
    ⟨35, false, ((mkRat (330933) 500000))⟩,
    ⟨16, false, ((mkRat (190107) 250000))⟩,
    ⟨136, true, ((mkRat (29489) 250000))⟩,
    ⟨346, true, ((mkRat (156513) 1000000))⟩,
    ⟨469, true, ((mkRat (64623) 500000))⟩,
    ⟨489, true, ((mkRat (7649) 62500))⟩,
    ⟨146, true, ((mkRat (103889) 1000000))⟩,
    ⟨468, true, ((mkRat (52877) 250000))⟩,
    ⟨156, true, ((mkRat (100643) 1000000))⟩,
    ⟨129, true, ((mkRat (219247) 1000000))⟩,
    ⟨149, true, ((mkRat (98153) 1000000))⟩,
    ⟨239, true, ((mkRat (128081) 1000000))⟩,
    ⟨46, false, ((mkRat (370641) 500000))⟩,
    ⟨46, true, ((mkRat (300659) 1000000))⟩,
    ⟨48, true, ((mkRat (334957) 1000000))⟩,
    ⟨49, true, ((mkRat (158049) 500000))⟩,
    ⟨123, true, ((mkRat (75989) 250000))⟩,
    ⟨234, true, ((mkRat (342513) 1000000))⟩,
    ⟨248, true, ((mkRat (99377) 250000))⟩,
    ⟨348, true, ((mkRat (9637) 31250))⟩,
    ⟨467, true, ((mkRat (157623) 500000))⟩,
    ⟨134, true, ((mkRat (16993) 125000))⟩,
    ⟨124, true, ((mkRat (24019) 200000))⟩,
    ⟨147, true, ((mkRat (24067) 250000))⟩,
    ⟨25, true, ((mkRat (49497) 500000))⟩,
    ⟨245, true, ((mkRat (25313) 200000))⟩,
    ⟨157, true, ((mkRat (6609) 40000))⟩,
    ⟨135, true, ((mkRat (2276) 15625))⟩,
    ⟨139, true, ((mkRat (111003) 1000000))⟩,
    ⟨567, true, ((mkRat (131177) 1000000))⟩,
    ⟨257, true, ((mkRat (318429) 1000000))⟩,
    ⟨359, true, ((mkRat (64661) 500000))⟩,
    ⟨456, true, ((mkRat (57351) 500000))⟩,
    ⟨458, true, ((mkRat (149507) 1000000))⟩,
    ⟨345, true, ((mkRat (29583) 125000))⟩,
    ⟨459, true, ((mkRat (327) 2500))⟩,
    ⟨35, false, ((mkRat (661131) 1000000))⟩,
    ⟨16, false, ((mkRat (47487) 62500))⟩,
    ⟨136, true, ((mkRat (118113) 1000000))⟩,
    ⟨346, true, ((mkRat (15679) 100000))⟩,
    ⟨469, true, ((mkRat (1297) 10000))⟩,
    ⟨489, true, ((mkRat (122889) 1000000))⟩,
    ⟨146, true, ((mkRat (103923) 1000000))⟩,
    ⟨468, true, ((mkRat (42593) 200000))⟩,
    ⟨156, true, ((mkRat (20129) 200000))⟩,
    ⟨129, true, ((mkRat (219309) 1000000))⟩,
    ⟨149, true, ((mkRat (49089) 500000))⟩,
    ⟨239, true, ((mkRat (32043) 250000))⟩,
    ⟨46, false, ((mkRat (148201) 200000))⟩,
    ⟨46, true, ((mkRat (150351) 500000))⟩,
    ⟨48, true, ((mkRat (335507) 1000000))⟩,
    ⟨49, true, ((mkRat (198) 625))⟩,
    ⟨123, true, ((mkRat (304113) 1000000))⟩,
    ⟨234, true, ((mkRat (34279) 100000))⟩,
    ⟨248, true, ((mkRat (79793) 200000))⟩,
    ⟨348, true, ((mkRat (308889) 1000000))⟩,
    ⟨467, true, ((mkRat (3157) 10000))⟩,
    ⟨134, true, ((mkRat (68001) 500000))⟩,
    ⟨124, true, ((mkRat (120097) 1000000))⟩,
    ⟨25, true, ((mkRat (24749) 250000))⟩,
    ⟨245, true, ((mkRat (63283) 500000))⟩,
    ⟨157, true, ((mkRat (165229) 1000000))⟩,
    ⟨135, true, ((mkRat (7287) 50000))⟩,
    ⟨139, true, ((mkRat (111017) 1000000))⟩,
    ⟨359, true, ((mkRat (129343) 1000000))⟩,
    ⟨456, true, ((mkRat (11471) 100000))⟩,
    ⟨458, true, ((mkRat (18707) 125000))⟩,
    ⟨345, true, ((mkRat (236827) 1000000))⟩,
    ⟨459, true, ((mkRat (26199) 200000))⟩,
    ⟨35, false, ((mkRat (82621) 125000))⟩,
    ⟨16, false, ((mkRat (379759) 500000))⟩,
    ⟨136, true, ((mkRat (118153) 1000000))⟩,
    ⟨346, true, ((mkRat (39213) 250000))⟩,
    ⟨469, true, ((mkRat (25967) 200000))⟩,
    ⟨489, true, ((mkRat (15379) 125000))⟩,
    ⟨146, true, ((mkRat (103933) 1000000))⟩,
    ⟨468, true, ((mkRat (106687) 500000))⟩,
    ⟨156, true, ((mkRat (50323) 500000))⟩,
    ⟨129, true, ((mkRat (219331) 1000000))⟩,
    ⟨149, true, ((mkRat (19637) 200000))⟩,
    ⟨239, true, ((mkRat (128211) 1000000))⟩,
    ⟨46, false, ((mkRat (740943) 1000000))⟩,
    ⟨46, true, ((mkRat (30071) 100000))⟩,
    ⟨48, true, ((mkRat (41957) 125000))⟩,
    ⟨49, true, ((mkRat (63399) 200000))⟩,
    ⟨123, true, ((mkRat (304153) 1000000))⟩,
    ⟨248, true, ((mkRat (199687) 500000))⟩,
    ⟨348, true, ((mkRat (38629) 125000))⟩,
    ⟨134, true, ((mkRat (68009) 500000))⟩,
    ⟨25, true, ((mkRat (98997) 1000000))⟩,
    ⟨135, true, ((mkRat (145759) 1000000))⟩,
    ⟨139, true, ((mkRat (5551) 50000))⟩,
    ⟨24, true, ((mkRat (318563) 1000000))⟩,
    ⟨359, true, ((mkRat (129349) 1000000))⟩,
    ⟨456, true, ((mkRat (14339) 125000))⟩,
    ⟨458, true, ((mkRat (149697) 1000000))⟩,
    ⟨345, true, ((mkRat (59221) 250000))⟩,
    ⟨459, true, ((mkRat (26211) 200000))⟩,
    ⟨35, false, ((mkRat (660911) 1000000))⟩,
    ⟨16, false, ((mkRat (759457) 1000000))⟩,
    ⟨136, true, ((mkRat (59083) 500000))⟩,
    ⟨346, true, ((mkRat (156873) 1000000))⟩,
    ⟨469, true, ((mkRat (64937) 500000))⟩,
    ⟨489, true, ((mkRat (1923) 15625))⟩,
    ⟨468, true, ((mkRat (13343) 62500))⟩,
    ⟨129, true, ((mkRat (27417) 125000))⟩,
    ⟨149, true, ((mkRat (98187) 1000000))⟩,
    ⟨46, false, ((mkRat (370461) 500000))⟩,
    ⟨46, true, ((mkRat (37589) 125000))⟩,
    ⟨48, true, ((mkRat (335697) 1000000))⟩,
    ⟨49, true, ((mkRat (63411) 200000))⟩,
    ⟨123, true, ((mkRat (152083) 500000))⟩,
    ⟨248, true, ((mkRat (6242) 15625))⟩,
    ⟨348, true, ((mkRat (19317) 62500))⟩,
    ⟨134, true, ((mkRat (136023) 1000000))⟩,
    ⟨135, true, ((mkRat (29153) 200000))⟩,
    ⟨458, true, ((mkRat (37427) 250000))⟩,
    ⟨345, true, ((mkRat (118449) 500000))⟩,
    ⟨459, true, ((mkRat (2048) 15625))⟩,
    ⟨35, false, ((mkRat (660897) 1000000))⟩,
    ⟨16, false, ((mkRat (189859) 250000))⟩,
    ⟨136, true, ((mkRat (118169) 1000000))⟩,
    ⟨346, true, ((mkRat (78439) 500000))⟩,
    ⟨469, true, ((mkRat (25977) 200000))⟩,
    ⟨489, true, ((mkRat (123083) 1000000))⟩,
    ⟨146, true, ((mkRat (1624) 15625))⟩,
    ⟨468, true, ((mkRat (2669) 12500))⟩,
    ⟨129, true, ((mkRat (109669) 500000))⟩,
    ⟨46, false, ((mkRat (740917) 1000000))⟩,
    ⟨48, true, ((mkRat (83927) 250000))⟩,
    ⟨49, true, ((mkRat (19817) 62500))⟩,
    ⟨248, true, ((mkRat (2497) 6250))⟩,
    ⟨348, true, ((mkRat (309083) 1000000))⟩,
    ⟨134, true, ((mkRat (17003) 125000))⟩,
    ⟨135, true, ((mkRat (72883) 500000))⟩,
    ⟨456, true, ((mkRat (114713) 1000000))⟩,
    ⟨458, true, ((mkRat (149711) 1000000))⟩,
    ⟨345, true, ((mkRat (236903) 1000000))⟩,
    ⟨459, true, ((mkRat (32769) 250000))⟩,
    ⟨35, false, ((mkRat (165223) 250000))⟩,
    ⟨16, false, ((mkRat (759431) 1000000))⟩,
    ⟨346, true, ((mkRat (1961) 12500))⟩,
    ⟨469, true, ((mkRat (129889) 1000000))⟩,
    ⟨489, true, ((mkRat (61543) 500000))⟩,
    ⟨468, true, ((mkRat (213529) 1000000))⟩,
    ⟨46, true, ((mkRat (300713) 1000000))⟩,
    ⟨48, true, ((mkRat (335711) 1000000))⟩,
    ⟨49, true, ((mkRat (79269) 250000))⟩,
    ⟨248, true, ((mkRat (399529) 1000000))⟩,
    ⟨348, true, ((mkRat (154543) 500000))⟩,
    ⟨134, true, ((mkRat (5441) 40000))⟩,
    ⟨458, true, ((mkRat (9357) 62500))⟩,
    ⟨345, true, ((mkRat (29613) 125000))⟩,
    ⟨459, true, ((mkRat (65539) 500000))⟩,
    ⟨35, false, ((mkRat (660891) 1000000))⟩,
    ⟨469, true, ((mkRat (12989) 100000))⟩,
    ⟨489, true, ((mkRat (123087) 1000000))⟩,
    ⟨468, true, ((mkRat (213531) 1000000))⟩,
    ⟨248, true, ((mkRat (399531) 1000000))⟩,
    ⟨467, true, ((mkRat (31589) 100000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmStage0Records_eq : bittt_node_rmpppmmmmpppmmmmmStage0Records = bittt_node_rmpppmmmmpppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area11_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area12_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area13_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area14_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area15_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area16_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area17_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area18_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area19_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area20_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area21_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area22_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records (264,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Area_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.area.check .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 10)] bittt_node_rmpppmmmmpppmmmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmStage0Area0_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area1_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area2_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area3_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area4_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area5_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area6_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area7_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area8_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area9_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area10_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area11_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area12_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area13_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area14_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area15_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area16_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area17_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area18_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area19_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area20_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area21_checked, bittt_node_rmpppmmmmpppmmmmmStage0Area22_checked]

theorem bittt_node_rmpppmmmmpppmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Factors_checked : bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmStage0Factors0_checked, bittt_node_rmpppmmmmpppmmmmmStage0Factors1_checked, bittt_node_rmpppmmmmpppmmmmmStage0Factors2_checked]

def bittt_node_rmpppmmmmpppmmmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (15284) 15625)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (76079) 250000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (23703) 31250)), ((mkRat (312399) 1000000), (mkRat (907) 1000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (494603) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (348349) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (106247) 125000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0CutData1 = some bittt_node_rmpppmmmmpppmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (15284) 15625)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (76079) 250000)), ((mkRat (120629) 1000000), (mkRat (284287) 500000)), ((mkRat (290673) 1000000), (mkRat (23703) 31250)), ((mkRat (31243) 100000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (622603) 1000000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (494603) 1000000), (mkRat (440763) 500000)), ((mkRat (735793) 1000000), 1), ((mkRat (354853) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (210873) 250000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0CutBox1 bittt_node_rmpppmmmmpppmmmmmStage0CutData2 = some bittt_node_rmpppmmmmpppmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (487481) 500000)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (2971) 31250), (mkRat (76079) 250000)), ((mkRat (120629) 1000000), (mkRat (106273) 200000)), ((mkRat (290673) 1000000), (mkRat (377843) 500000)), ((mkRat (31243) 100000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (15563) 25000)), ((mkRat (81549) 100000), 1), ((mkRat (25321) 62500), (mkRat (881751) 1000000)), ((mkRat (494603) 1000000), (mkRat (440763) 500000)), ((mkRat (741889) 1000000), 1), ((mkRat (354853) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (210873) 250000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0CutBox2 bittt_node_rmpppmmmmpppmmmmmStage0CutData3 = some bittt_node_rmpppmmmmpppmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (487481) 500000)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (23847) 250000), (mkRat (76079) 250000)), ((mkRat (120629) 1000000), (mkRat (106273) 200000)), ((mkRat (290673) 1000000), (mkRat (377843) 500000)), ((mkRat (31243) 100000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (15563) 25000)), ((mkRat (407889) 500000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (494919) 1000000), (mkRat (440763) 500000)), ((mkRat (741889) 1000000), 1), ((mkRat (354853) 1000000), (mkRat (220381) 250000)), ((mkRat (158921) 500000), (mkRat (210873) 250000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0CutBox3 bittt_node_rmpppmmmmpppmmmmmStage0CutData4 = some bittt_node_rmpppmmmmpppmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (487481) 500000)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (401053) 1000000)), ((mkRat (23847) 250000), (mkRat (76079) 250000)), ((mkRat (60363) 500000), (mkRat (106273) 200000)), ((mkRat (290673) 1000000), (mkRat (377843) 500000)), ((mkRat (31243) 100000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (15563) 25000)), ((mkRat (407889) 500000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (494919) 1000000), (mkRat (440763) 500000)), ((mkRat (741889) 1000000), 1), ((mkRat (177589) 500000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (843429) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0CutBox4 bittt_node_rmpppmmmmpppmmmmmStage0CutData5 = some bittt_node_rmpppmmmmpppmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpppmmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (487481) 500000)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (76079) 250000)), ((mkRat (60363) 500000), (mkRat (106231) 200000)), ((mkRat (290673) 1000000), (mkRat (377843) 500000)), ((mkRat (312469) 1000000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (622413) 1000000)), ((mkRat (407889) 500000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (494919) 1000000), (mkRat (88151) 100000)), ((mkRat (741889) 1000000), 1), ((mkRat (177589) 500000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (843429) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0CutBox5 bittt_node_rmpppmmmmpppmmmmmStage0CutData6 = some bittt_node_rmpppmmmmpppmmmmmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmmmmStage0CutData2 ++ (bittt_node_rmpppmmmmpppmmmmmStage0CutData3 ++ (bittt_node_rmpppmmmmpppmmmmmStage0CutData4 ++ (bittt_node_rmpppmmmmpppmmmmmStage0CutData5 ++ (bittt_node_rmpppmmmmpppmmmmmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmmStage0CutBox6 = bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0Input updates = some bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage0Cut5_checked (bittt_node_rmpppmmmmpppmmmmmStage0Cut6_checked)))))))

theorem bittt_node_rmpppmmmmpppmmmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input bittt_node_rmpppmmmmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmpppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmmStage0Factors_checked bittt_node_rmpppmmmmpppmmmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmmStage0_checked : bittt_node_rmpppmmmmpppmmmmmStage0.check .bittt bittt_node_rmpppmmmmpppmmmmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmmStage0Signs_checked bittt_node_rmpppmmmmpppmmmmmStage0Area_checked (bittt_node_rmpppmmmmpppmmmmmStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (487481) 500000)), ((mkRat (318563) 1000000), (mkRat (960471) 1000000)), ((mkRat (3873) 40000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (76079) 250000)), ((mkRat (60363) 500000), (mkRat (106231) 200000)), ((mkRat (290673) 1000000), (mkRat (377843) 500000)), ((mkRat (312469) 1000000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (622413) 1000000)), ((mkRat (407889) 500000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (494919) 1000000), (mkRat (88151) 100000)), ((mkRat (741889) 1000000), 1), ((mkRat (177589) 500000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (843429) 1000000))]

def bittt_node_rmpppmmmmpppmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage1Facts0
theorem bittt_node_rmpppmmmmpppmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmmStage1SignData1 = some bittt_node_rmpppmmmmpppmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage1Facts1
theorem bittt_node_rmpppmmmmpppmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts1 bittt_node_rmpppmmmmpppmmmmmStage1SignData2 = some bittt_node_rmpppmmmmpppmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage1Facts2
theorem bittt_node_rmpppmmmmpppmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts2 bittt_node_rmpppmmmmpppmmmmmStage1SignData3 = some bittt_node_rmpppmmmmpppmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage1Facts3
theorem bittt_node_rmpppmmmmpppmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts3 bittt_node_rmpppmmmmpppmmmmmStage1SignData4 = some bittt_node_rmpppmmmmpppmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmStage1.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmStage1Facts4
theorem bittt_node_rmpppmmmmpppmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts4 bittt_node_rmpppmmmmpppmmmmmStage1SignData5 = some bittt_node_rmpppmmmmpppmmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts0 bittt_node_rmpppmmmmpppmmmmmStage1.signs = some bittt_node_rmpppmmmmpppmmmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmmmmStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmmmmStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmmmmStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmStage1Signs4_checked (bittt_node_rmpppmmmmpppmmmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds (72,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Seeds_checked : bittt_node_rmpppmmmmpppmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmStage1Seeds0_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds1_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds2_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds3_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds4_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds5_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds6_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds7_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds8_checked, bittt_node_rmpppmmmmpppmmmmmStage1Seeds9_checked]

def bittt_node_rmpppmmmmpppmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (318563) 1000000))⟩,
    ⟨34, true, ((mkRat (54876047331) 62500000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (468211363551) 500000000000))⟩,
    ⟨13, false, ((mkRat (487481) 500000))⟩,
    ⟨14, false, ((mkRat (37087066999) 125000000000))⟩,
    ⟨18, false, ((mkRat (42971937631) 50000000000))⟩,
    ⟨24, false, ((mkRat (960471) 1000000))⟩,
    ⟨27, false, ((mkRat (846848241171) 1000000000000))⟩,
    ⟨34, false, ((mkRat (9907640569) 10000000000))⟩,
    ⟨35, false, ((mkRat (14879934101) 20000000000))⟩,
    ⟨47, false, ((mkRat (60084036583) 62500000000))⟩,
    ⟨48, false, ((mkRat (202685673017) 250000000000))⟩,
    ⟨127, false, ((mkRat (945252496057) 1000000000000))⟩,
    ⟨157, false, ((mkRat (336514986257) 500000000000))⟩,
    ⟨234, false, ((mkRat (7708953597) 10000000000))⟩,
    ⟨235, false, ((mkRat (59425417521) 100000000000))⟩,
    ⟨247, false, ((mkRat (35128424827) 40000000000))⟩,
    ⟨248, false, ((mkRat (393061) 500000))⟩,
    ⟨257, false, ((mkRat (770275518139) 1000000000000))⟩,
    ⟨347, false, ((mkRat (44375515507) 62500000000))⟩,
    ⟨358, false, ((mkRat (77116924543) 100000000000))⟩,
    ⟨457, false, ((mkRat (319334128031) 500000000000))⟩,
    ⟨345, false, ((mkRat (123753) 200000))⟩,
    ⟨467, false, ((mkRat (692211) 1000000))⟩,
    ⟨25, true, ((mkRat (98437) 1000000))⟩,
    ⟨135, true, ((mkRat (12079) 125000))⟩,
    ⟨134, true, ((mkRat (13161) 125000))⟩,
    ⟨124, true, ((mkRat (27187) 250000))⟩,
    ⟨245, true, ((mkRat (50189) 500000))⟩,
    ⟨267, true, ((mkRat (93103) 1000000))⟩,
    ⟨345, true, ((mkRat (117153) 1000000))⟩,
    ⟨346, true, ((mkRat (31099) 250000))⟩,
    ⟨134, true, ((mkRat (1659) 12500))⟩,
    ⟨124, true, ((mkRat (115673) 1000000))⟩,
    ⟨147, true, ((mkRat (47893) 500000))⟩,
    ⟨278, true, ((mkRat (25771) 250000))⟩,
    ⟨279, true, ((mkRat (26437) 250000))⟩,
    ⟨245, true, ((mkRat (5029) 40000))⟩,
    ⟨135, true, ((mkRat (27809) 200000))⟩,
    ⟨157, true, ((mkRat (161411) 1000000))⟩,
    ⟨468, true, ((mkRat (137493) 1000000))⟩,
    ⟨129, true, ((mkRat (29443) 200000))⟩,
    ⟨136, true, ((mkRat (114507) 1000000))⟩,
    ⟨458, true, ((mkRat (11627) 125000))⟩,
    ⟨456, true, ((mkRat (105283) 1000000))⟩,
    ⟨567, true, ((mkRat (65041) 500000))⟩,
    ⟨46, true, ((mkRat (291283) 1000000))⟩,
    ⟨48, true, ((mkRat (34877) 125000))⟩,
    ⟨123, true, ((mkRat (300507) 1000000))⟩,
    ⟨234, true, ((mkRat (77599) 250000))⟩,
    ⟨248, true, ((mkRat (323493) 1000000))⟩,
    ⟨345, true, ((mkRat (3506) 15625))⟩,
    ⟨456, true, ((mkRat (28173) 250000))⟩,
    ⟨457, true, ((mkRat (13413) 62500))⟩,
    ⟨458, true, ((mkRat (137271) 1000000))⟩,
    ⟨459, true, ((mkRat (59763) 500000))⟩,
    ⟨46, false, ((mkRat (771023) 1000000))⟩,
    ⟨35, false, ((mkRat (673381) 1000000))⟩,
    ⟨136, true, ((mkRat (115051) 1000000))⟩,
    ⟨346, true, ((mkRat (152251) 1000000))⟩,
    ⟨469, true, ((mkRat (122351) 1000000))⟩,
    ⟨359, true, ((mkRat (24037) 200000))⟩,
    ⟨489, true, ((mkRat (115677) 1000000))⟩,
    ⟨146, true, ((mkRat (25691) 250000))⟩,
    ⟨467, true, ((mkRat (299709) 1000000))⟩,
    ⟨468, true, ((mkRat (94297) 500000))⟩,
    ⟨156, true, ((mkRat (25061) 250000))⟩,
    ⟨267, true, ((mkRat (11787) 125000))⟩,
    ⟨367, true, ((mkRat (28751) 250000))⟩,
    ⟨467, false, ((mkRat (32971) 50000))⟩,
    ⟨129, true, ((mkRat (43127) 200000))⟩,
    ⟨149, true, ((mkRat (9779) 100000))⟩,
    ⟨239, true, ((mkRat (6183) 50000))⟩,
    ⟨279, true, ((mkRat (4447) 40000))⟩,
    ⟨46, false, ((mkRat (372757) 500000))⟩,
    ⟨37, true, ((mkRat (75251) 250000))⟩,
    ⟨46, true, ((mkRat (74673) 250000))⟩,
    ⟨48, true, ((mkRat (323271) 1000000))⟩,
    ⟨49, true, ((mkRat (152763) 500000))⟩,
    ⟨234, true, ((mkRat (338251) 1000000))⟩,
    ⟨248, true, ((mkRat (187297) 500000))⟩,
    ⟨257, true, ((mkRat (158689) 500000))⟩,
    ⟨348, true, ((mkRat (301677) 1000000))⟩,
    ⟨467, true, ((mkRat (308351) 1000000))⟩,
    ⟨134, true, ((mkRat (67661) 500000))⟩,
    ⟨124, true, ((mkRat (119913) 1000000))⟩,
    ⟨147, true, ((mkRat (96287) 1000000))⟩,
    ⟨25, true, ((mkRat (49311) 500000))⟩,
    ⟨245, true, ((mkRat (63469) 500000))⟩,
    ⟨157, true, ((mkRat (165127) 1000000))⟩,
    ⟨135, true, ((mkRat (72007) 500000))⟩,
    ⟨139, true, ((mkRat (55423) 500000))⟩,
    ⟨136, true, ((mkRat (29403) 250000))⟩,
    ⟨567, true, ((mkRat (4093) 31250))⟩,
    ⟨16, false, ((mkRat (15287) 20000))⟩,
    ⟨123, true, ((mkRat (75903) 250000))⟩,
    ⟨257, true, ((mkRat (4973) 15625))⟩,
    ⟨359, true, ((mkRat (64409) 500000))⟩,
    ⟨456, true, ((mkRat (14307) 125000))⟩,
    ⟨458, true, ((mkRat (146919) 1000000))⟩,
    ⟨345, true, ((mkRat (46957) 200000))⟩,
    ⟨459, true, ((mkRat (64011) 500000))⟩,
    ⟨35, false, ((mkRat (33149) 50000))⟩,
    ⟨16, false, ((mkRat (761473) 1000000))⟩,
    ⟨346, true, ((mkRat (156099) 1000000))⟩,
    ⟨469, true, ((mkRat (31931) 250000))⟩,
    ⟨489, true, ((mkRat (24141) 200000))⟩,
    ⟨146, true, ((mkRat (20767) 200000))⟩,
    ⟨468, true, ((mkRat (206769) 1000000))⟩,
    ⟨156, true, ((mkRat (50319) 500000))⟩,
    ⟨129, true, ((mkRat (219171) 1000000))⟩,
    ⟨149, true, ((mkRat (98103) 1000000))⟩,
    ⟨239, true, ((mkRat (31897) 250000))⟩,
    ⟨46, false, ((mkRat (370833) 500000))⟩,
    ⟨46, true, ((mkRat (37557) 125000))⟩,
    ⟨48, true, ((mkRat (332919) 1000000))⟩,
    ⟨49, true, ((mkRat (157011) 500000))⟩,
    ⟨234, true, ((mkRat (342099) 1000000))⟩,
    ⟨248, true, ((mkRat (392769) 1000000))⟩,
    ⟨348, true, ((mkRat (61341) 200000))⟩,
    ⟨467, true, ((mkRat (78431) 250000))⟩,
    ⟨134, true, ((mkRat (135899) 1000000))⟩,
    ⟨124, true, ((mkRat (60097) 500000))⟩,
    ⟨147, true, ((mkRat (301) 3125))⟩,
    ⟨25, true, ((mkRat (99169) 1000000))⟩,
    ⟨245, true, ((mkRat (63509) 500000))⟩,
    ⟨157, true, ((mkRat (82607) 500000))⟩,
    ⟨135, true, ((mkRat (145549) 1000000))⟩,
    ⟨139, true, ((mkRat (111) 1000))⟩,
    ⟨136, true, ((mkRat (117623) 1000000))⟩,
    ⟨567, true, ((mkRat (131189) 1000000))⟩,
    ⟨123, true, ((mkRat (303623) 1000000))⟩,
    ⟨257, true, ((mkRat (63697) 200000))⟩,
    ⟨359, true, ((mkRat (32333) 250000))⟩,
    ⟨456, true, ((mkRat (459) 4000))⟩,
    ⟨458, true, ((mkRat (149201) 1000000))⟩,
    ⟨345, true, ((mkRat (118223) 500000))⟩,
    ⟨459, true, ((mkRat (130257) 1000000))⟩,
    ⟨35, false, ((mkRat (661319) 1000000))⟩,
    ⟨16, false, ((mkRat (378843) 500000))⟩,
    ⟨136, true, ((mkRat (7379) 62500))⟩,
    ⟨346, true, ((mkRat (39181) 250000))⟩,
    ⟨469, true, ((mkRat (129321) 1000000))⟩,
    ⟨489, true, ((mkRat (122493) 1000000))⟩,
    ⟨146, true, ((mkRat (103969) 1000000))⟩,
    ⟨468, true, ((mkRat (3312) 15625))⟩,
    ⟨156, true, ((mkRat (100647) 1000000))⟩,
    ⟨129, true, ((mkRat (219379) 1000000))⟩,
    ⟨149, true, ((mkRat (98173) 1000000))⟩,
    ⟨239, true, ((mkRat (128131) 1000000))⟩,
    ⟨46, false, ((mkRat (741041) 1000000))⟩,
    ⟨46, true, ((mkRat (1203) 4000))⟩,
    ⟨48, true, ((mkRat (335201) 1000000))⟩,
    ⟨49, true, ((mkRat (316257) 1000000))⟩,
    ⟨123, true, ((mkRat (4751) 15625))⟩,
    ⟨234, true, ((mkRat (85681) 250000))⟩,
    ⟨248, true, ((mkRat (24873) 62500))⟩,
    ⟨348, true, ((mkRat (308493) 1000000))⟩,
    ⟨467, true, ((mkRat (315321) 1000000))⟩,
    ⟨134, true, ((mkRat (17013) 125000))⟩,
    ⟨124, true, ((mkRat (120213) 1000000))⟩,
    ⟨147, true, ((mkRat (96323) 1000000))⟩,
    ⟨25, true, ((mkRat (19841) 200000))⟩,
    ⟨245, true, ((mkRat (7939) 62500))⟩,
    ⟨157, true, ((mkRat (82617) 500000))⟩,
    ⟨135, true, ((mkRat (145739) 1000000))⟩,
    ⟨139, true, ((mkRat (55521) 500000))⟩,
    ⟨359, true, ((mkRat (129419) 1000000))⟩,
    ⟨456, true, ((mkRat (57397) 500000))⟩,
    ⟨458, true, ((mkRat (468) 3125))⟩,
    ⟨345, true, ((mkRat (118593) 500000))⟩,
    ⟨459, true, ((mkRat (26193) 200000))⟩,
    ⟨35, false, ((mkRat (660579) 1000000))⟩,
    ⟨16, false, ((mkRat (757071) 1000000))⟩,
    ⟨136, true, ((mkRat (118223) 1000000))⟩,
    ⟨346, true, ((mkRat (39251) 250000))⟩,
    ⟨469, true, ((mkRat (8111) 62500))⟩,
    ⟨489, true, ((mkRat (30751) 250000))⟩,
    ⟨146, true, ((mkRat (26001) 250000))⟩,
    ⟨468, true, ((mkRat (42689) 200000))⟩,
    ⟨156, true, ((mkRat (100649) 1000000))⟩,
    ⟨129, true, ((mkRat (219451) 1000000))⟩,
    ⟨149, true, ((mkRat (49099) 500000))⟩,
    ⟨239, true, ((mkRat (128219) 1000000))⟩,
    ⟨46, false, ((mkRat (740761) 1000000))⟩,
    ⟨46, true, ((mkRat (150397) 500000))⟩,
    ⟨48, true, ((mkRat (4197) 12500))⟩,
    ⟨49, true, ((mkRat (63393) 200000))⟩,
    ⟨123, true, ((mkRat (304223) 1000000))⟩,
    ⟨234, true, ((mkRat (85751) 250000))⟩,
    ⟨248, true, ((mkRat (79889) 200000))⟩,
    ⟨348, true, ((mkRat (77251) 250000))⟩,
    ⟨134, true, ((mkRat (68081) 500000))⟩,
    ⟨124, true, ((mkRat (60107) 500000))⟩,
    ⟨25, true, ((mkRat (12401) 125000))⟩,
    ⟨135, true, ((mkRat (18227) 125000))⟩,
    ⟨139, true, ((mkRat (22211) 200000))⟩,
    ⟨24, true, ((mkRat (4988) 15625))⟩,
    ⟨359, true, ((mkRat (64719) 500000))⟩,
    ⟨456, true, ((mkRat (57401) 500000))⟩,
    ⟨458, true, ((mkRat (149911) 1000000))⟩,
    ⟨345, true, ((mkRat (59337) 250000))⟩,
    ⟨459, true, ((mkRat (131161) 1000000))⟩,
    ⟨35, false, ((mkRat (660417) 1000000))⟩,
    ⟨16, false, ((mkRat (189199) 250000))⟩,
    ⟨136, true, ((mkRat (59131) 500000))⟩,
    ⟨346, true, ((mkRat (31413) 200000))⟩,
    ⟨469, true, ((mkRat (16239) 125000))⟩,
    ⟨489, true, ((mkRat (2463) 20000))⟩,
    ⟨146, true, ((mkRat (104013) 1000000))⟩,
    ⟨468, true, ((mkRat (10693) 50000))⟩,
    ⟨129, true, ((mkRat (219473) 1000000))⟩,
    ⟨149, true, ((mkRat (19641) 200000))⟩,
    ⟨239, true, ((mkRat (64129) 500000))⟩,
    ⟨46, false, ((mkRat (7407) 10000))⟩,
    ⟨46, true, ((mkRat (150401) 500000))⟩,
    ⟨48, true, ((mkRat (335911) 1000000))⟩,
    ⟨49, true, ((mkRat (317161) 1000000))⟩,
    ⟨123, true, ((mkRat (152131) 500000))⟩,
    ⟨248, true, ((mkRat (19993) 50000))⟩,
    ⟨348, true, ((mkRat (6183) 20000))⟩,
    ⟨134, true, ((mkRat (136179) 1000000))⟩,
    ⟨135, true, ((mkRat (145833) 1000000))⟩,
    ⟨139, true, ((mkRat (111059) 1000000))⟩,
    ⟨359, true, ((mkRat (64723) 500000))⟩,
    ⟨456, true, ((mkRat (28701) 250000))⟩,
    ⟨458, true, ((mkRat (2343) 15625))⟩,
    ⟨345, true, ((mkRat (47481) 200000))⟩,
    ⟨459, true, ((mkRat (131221) 1000000))⟩,
    ⟨35, false, ((mkRat (16509) 25000))⟩,
    ⟨16, false, ((mkRat (11824) 15625))⟩,
    ⟨136, true, ((mkRat (4731) 40000))⟩,
    ⟨346, true, ((mkRat (157087) 1000000))⟩,
    ⟨469, true, ((mkRat (129951) 1000000))⟩,
    ⟨489, true, ((mkRat (12319) 100000))⟩,
    ⟨468, true, ((mkRat (26747) 125000))⟩,
    ⟨129, true, ((mkRat (109739) 500000))⟩,
    ⟨149, true, ((mkRat (98207) 1000000))⟩,
    ⟨46, false, ((mkRat (370339) 500000))⟩,
    ⟨46, true, ((mkRat (75201) 250000))⟩,
    ⟨48, true, ((mkRat (20997) 62500))⟩,
    ⟨49, true, ((mkRat (317221) 1000000))⟩,
    ⟨123, true, ((mkRat (12171) 40000))⟩,
    ⟨248, true, ((mkRat (49997) 125000))⟩,
    ⟨348, true, ((mkRat (30919) 100000))⟩,
    ⟨134, true, ((mkRat (17023) 125000))⟩,
    ⟨135, true, ((mkRat (145839) 1000000))⟩,
    ⟨458, true, ((mkRat (149963) 1000000))⟩,
    ⟨345, true, ((mkRat (237419) 1000000))⟩,
    ⟨459, true, ((mkRat (131237) 1000000))⟩,
    ⟨35, false, ((mkRat (330173) 500000))⟩,
    ⟨16, false, ((mkRat (378357) 500000))⟩,
    ⟨136, true, ((mkRat (59139) 500000))⟩,
    ⟨346, true, ((mkRat (39273) 250000))⟩,
    ⟨469, true, ((mkRat (129963) 1000000))⟩,
    ⟨489, true, ((mkRat (61601) 500000))⟩,
    ⟨146, true, ((mkRat (104017) 1000000))⟩,
    ⟨468, true, ((mkRat (26751) 125000))⟩,
    ⟨129, true, ((mkRat (5487) 25000))⟩,
    ⟨46, false, ((mkRat (740673) 1000000))⟩,
    ⟨48, true, ((mkRat (335963) 1000000))⟩,
    ⟨49, true, ((mkRat (317237) 1000000))⟩,
    ⟨248, true, ((mkRat (50001) 125000))⟩,
    ⟨348, true, ((mkRat (154601) 500000))⟩,
    ⟨134, true, ((mkRat (27237) 200000))⟩,
    ⟨135, true, ((mkRat (1823) 12500))⟩,
    ⟨456, true, ((mkRat (22961) 200000))⟩,
    ⟨458, true, ((mkRat (74983) 500000))⟩,
    ⟨345, true, ((mkRat (14839) 62500))⟩,
    ⟨459, true, ((mkRat (65621) 500000))⟩,
    ⟨35, false, ((mkRat (660341) 1000000))⟩,
    ⟨16, false, ((mkRat (756709) 1000000))⟩,
    ⟨136, true, ((mkRat (118279) 1000000))⟩,
    ⟨346, true, ((mkRat (78547) 500000))⟩,
    ⟨469, true, ((mkRat (64983) 500000))⟩,
    ⟨489, true, ((mkRat (24641) 200000))⟩,
    ⟨468, true, ((mkRat (214017) 1000000))⟩,
    ⟨46, false, ((mkRat (740671) 1000000))⟩,
    ⟨46, true, ((mkRat (60161) 200000))⟩,
    ⟨48, true, ((mkRat (167983) 500000))⟩,
    ⟨49, true, ((mkRat (158621) 500000))⟩,
    ⟨248, true, ((mkRat (400017) 1000000))⟩,
    ⟨348, true, ((mkRat (61841) 200000))⟩,
    ⟨135, true, ((mkRat (145841) 1000000))⟩,
    ⟨458, true, ((mkRat (149967) 1000000))⟩,
    ⟨459, true, ((mkRat (131243) 1000000))⟩,
    ⟨469, true, ((mkRat (129967) 1000000))⟩,
    ⟨489, true, ((mkRat (61603) 500000))⟩,
    ⟨468, true, ((mkRat (10701) 50000))⟩,
    ⟨248, true, ((mkRat (20001) 50000))⟩,
    ⟨467, true, ((mkRat (315967) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmStage1Records_eq : bittt_node_rmpppmmmmpppmmmmmStage1Records = bittt_node_rmpppmmmmpppmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area0_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area1_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area2_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area3_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area4_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area5_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area6_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area7_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area8_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area9_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area10_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area11_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area12_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area13_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area14_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area15_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area16_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area17_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area18_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area19_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area20_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area21_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area22_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records (264,5) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Area_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.area.check .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 5)] bittt_node_rmpppmmmmpppmmmmmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmStage1Area0_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area1_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area2_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area3_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area4_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area5_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area6_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area7_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area8_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area9_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area10_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area11_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area12_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area13_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area14_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area15_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area16_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area17_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area18_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area19_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area20_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area21_checked, bittt_node_rmpppmmmmpppmmmmmStage1Area22_checked]

theorem bittt_node_rmpppmmmmpppmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors (16,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Factors_checked : bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmStage1Factors0_checked, bittt_node_rmpppmmmmpppmmmmmStage1Factors1_checked, bittt_node_rmpppmmmmpppmmmmmStage1Factors2_checked]

def bittt_node_rmpppmmmmpppmmmmmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (487481) 500000)), ((mkRat (4988) 15625), (mkRat (240041) 250000)), ((mkRat (3873) 40000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (106231) 200000)), ((mkRat (290673) 1000000), (mkRat (377843) 500000)), ((mkRat (312469) 1000000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (622413) 1000000)), ((mkRat (203967) 250000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (494919) 1000000), (mkRat (88151) 100000)), ((mkRat (4637) 6250), 1), ((mkRat (177589) 500000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (843429) 1000000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1CutData1 = some bittt_node_rmpppmmmmpppmmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpppmmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (243727) 250000)), ((mkRat (4988) 15625), (mkRat (240041) 250000)), ((mkRat (3873) 40000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (106231) 200000)), ((mkRat (290673) 1000000), (mkRat (75547) 100000)), ((mkRat (312469) 1000000), (mkRat (428871) 500000)), ((mkRat (7703) 62500), (mkRat (622413) 1000000)), ((mkRat (203967) 250000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (4637) 6250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (421637) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1CutBox1 bittt_node_rmpppmmmmpppmmmmmStage1CutData2 = some bittt_node_rmpppmmmmpppmmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpppmmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (243727) 250000)), ((mkRat (4988) 15625), (mkRat (240041) 250000)), ((mkRat (3873) 40000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (530677) 1000000)), ((mkRat (290689) 1000000), (mkRat (75547) 100000)), ((mkRat (312561) 1000000), (mkRat (857471) 1000000)), ((mkRat (7703) 62500), (mkRat (155579) 250000)), ((mkRat (203967) 250000), 1), ((mkRat (101311) 250000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (4637) 6250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (421637) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1CutBox2 bittt_node_rmpppmmmmpppmmmmmStage1CutData3 = some bittt_node_rmpppmmmmpppmmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpppmmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (487437) 500000)), ((mkRat (4988) 15625), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (530677) 1000000)), ((mkRat (290689) 1000000), (mkRat (75547) 100000)), ((mkRat (312561) 1000000), (mkRat (857471) 1000000)), ((mkRat (7703) 62500), (mkRat (155579) 250000)), ((mkRat (203967) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317933) 1000000), (mkRat (421637) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1CutBox3 bittt_node_rmpppmmmmpppmmmmmStage1CutData4 = some bittt_node_rmpppmmmmpppmmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpppmmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (487437) 500000)), ((mkRat (4988) 15625), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (530633) 1000000)), ((mkRat (290689) 1000000), (mkRat (755423) 1000000)), ((mkRat (312561) 1000000), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (155579) 250000)), ((mkRat (203967) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421637) 500000))]
theorem bittt_node_rmpppmmmmpppmmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1CutBox4 bittt_node_rmpppmmmmpppmmmmmStage1CutData5 = some bittt_node_rmpppmmmmpppmmmmmStage1CutBox5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmStage1CutData1 ++ (bittt_node_rmpppmmmmpppmmmmmStage1CutData2 ++ (bittt_node_rmpppmmmmpppmmmmmStage1CutData3 ++ (bittt_node_rmpppmmmmpppmmmmmStage1CutData4 ++ (bittt_node_rmpppmmmmpppmmmmmStage1CutData5))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmmmmStage1CutBox5 = bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1Input updates = some bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpppmmmmmStage1Cut4_checked (bittt_node_rmpppmmmmpppmmmmmStage1Cut5_checked))))))

theorem bittt_node_rmpppmmmmpppmmmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input bittt_node_rmpppmmmmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmpppmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmmmmStage1Factors_checked bittt_node_rmpppmmmmpppmmmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmmmmStage1_checked : bittt_node_rmpppmmmmpppmmmmmStage1.check .bittt bittt_node_rmpppmmmmpppmmmmmStage1Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmmmmStage1Signs_checked bittt_node_rmpppmmmmpppmmmmmStage1Area_checked (bittt_node_rmpppmmmmpppmmmmmStage1Records_eq ▸ bittt_node_rmpppmmmmpppmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
