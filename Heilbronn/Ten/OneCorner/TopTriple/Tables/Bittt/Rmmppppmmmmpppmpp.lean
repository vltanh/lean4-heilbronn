module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181114914193) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-77695819303) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-302369265143) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-14298211081) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3159387503) 125000000000)),
    .box (1, 2, 9) true ((mkRat (18623378259) 500000000000)),
    .box (1, 5, 8) true ((mkRat (10523718129) 125000000000)),
    .box (1, 6, 8) true ((mkRat (5630371263) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-13888157459) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-173858148281) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-105107097041) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-2903130749) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-5259423801) 20000000000)),
    .box (3, 5, 8) false ((mkRat (-335698760457) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (645099223) 20000000000)),
    .box (4, 5, 7) true ((mkRat (-80273249741) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-98446599) 25000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 5, .triangle (0, 1, 2), 5, true⟩],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (222427) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (43713) 100000))),
    (.floor (0, 2, 8) true, ((mkRat (19805180049) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (159095974003) 1000000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (199254211641) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (446379) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (117885366469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (802868331183) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (238206715003) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (190400930819) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (39567535263) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (137941339027) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (171000593783) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (553490650421) 1000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (605097982419) 1000000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [55, 42, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (766827) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [61, 45, 28], ⟨areaIndex (1, 4, 9), false, ((mkRat (367491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 1, 13, 0, 52], ⟨areaIndex (0, 1, 7), true, ((mkRat (338347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [6, 16, 7, 11, 57], ⟨areaIndex (0, 2, 5), true, ((mkRat (98617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 10, 11, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [32, 0, 21, 8, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (183493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [33, 1, 25, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (147847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [31, 16, 37, 11, 53], ⟨areaIndex (4, 5, 8), true, ((mkRat (1919) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [35, 28, 45, 23, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (94141) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [25, 17, 45, 2, 28, 11, 65], ⟨areaIndex (0, 5, 7), true, ((mkRat (29419) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [45, 3, 28, 12, 27, 18, 61], ⟨areaIndex (0, 6, 9), true, ((mkRat (109383) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [70, 18, 32, 66, 21, 13, 54], ⟨areaIndex (1, 4, 6), true, ((mkRat (153833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [31, 18, 36, 13, 32, 73, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (63169) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [25, 19, 45, 4, 28, 14, 58], ⟨areaIndex (1, 4, 9), true, ((mkRat (24591) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 24, 29, 2, 8, 20, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (121679) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 43, 70, 18, 1, 39, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (8101) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 45, 8, 28, 1, 72, 59], ⟨areaIndex (0, 7, 9), true, ((mkRat (196187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [39, 69, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (369493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [40, 69, 74], ⟨areaIndex (0, 3, 9), true, ((mkRat (96469) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [76, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (156169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [71, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (1061) 3125))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 21, 75], ⟨areaIndex (1, 3, 4), true, ((mkRat (339833) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [39, 21, 79], ⟨areaIndex (1, 3, 7), true, ((mkRat (17401) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [45, 77, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (71091) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 36, 76], ⟨areaIndex (3, 4, 5), true, ((mkRat (156169) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 72, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (280141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [50, 20, 67, 2, 69, 21, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (103559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 88, 11, 68, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (583811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [54, 39, 18, 69, 1, 85, 87], ⟨areaIndex (1, 4, 6), true, ((mkRat (165327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 42, 19, 82, 1, 85, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (117091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [61, 45, 28, 93, 0, 8, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (59247) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [61, 45, 28, 93, 1, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (616459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [61, 45, 28, 93, 3, 83, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (80553) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [61, 45, 28, 93, 86, 89], ⟨areaIndex (3, 7, 9), true, ((mkRat (52773) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [62, 47, 42, 38, 85, 24, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (61273) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [32, 21, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (351327) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 98, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (154273) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 97, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (145773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 17, 94, 11, 95], ⟨areaIndex (0, 3, 5), true, ((mkRat (209689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [13, 17, 11, 80, 95], ⟨areaIndex (0, 5, 7), true, ((mkRat (26859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 8⟩), [34, 78, 37, 99, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (2599) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [104, 16, 37, 11, 91], ⟨areaIndex (4, 5, 8), true, ((mkRat (2536) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [101, 28, 45, 86, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (53731) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [78, 84, 37, 1, 22, 11, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (34453) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [104, 18, 90, 13, 32, 103, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (8919) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [78, 46, 37, 98, 107, 35, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (65721) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 43, 99, 18, 1, 39, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (167251) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 45, 8, 28, 1, 106, 59], ⟨areaIndex (0, 7, 9), true, ((mkRat (197983) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [78, 49, 37, 28, 107, 106, 60], ⟨areaIndex (5, 7, 9), true, ((mkRat (110373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [105, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (21769) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [39, 21, 110], ⟨areaIndex (1, 3, 7), true, ((mkRat (353251) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 90, 108], ⟨areaIndex (3, 4, 5), true, ((mkRat (339263) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 106, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (146731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 115, 11, 102, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (278443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [54, 39, 18, 69, 1, 99, 100], ⟨areaIndex (1, 4, 6), true, ((mkRat (34437) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [64, 40, 96, 69, 16, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (109633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [95, 109, 17, 11, 13, 111], ⟨areaIndex (0, 5, 7), true, ((mkRat (26913) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [95, 109, 17, 11, 52, 35], ⟨areaIndex (3, 4, 5), false, ((mkRat (67667) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [95, 109, 17, 11, 18, 43, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (6053) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [61, 45, 28, 98, 114, 116], ⟨areaIndex (3, 7, 9), true, ((mkRat (108663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [121, 108, 90, 32, 34, 37], ⟨areaIndex (3, 6, 8), true, ((mkRat (863) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 119, 124, 90, 8, 11, 113], ⟨areaIndex (0, 4, 6), true, ((mkRat (89823) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [63, 49, 47, 112, 24, 100, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (7883) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [32, 21, 118], ⟨areaIndex (1, 3, 4), true, ((mkRat (71637) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 126, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (4877) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 123, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (294663) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [90, 39, 122], ⟨areaIndex (3, 5, 7), true, ((mkRat (317619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [115, 16, 37, 11, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (86277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [129, 28, 45, 114, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (21773) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [78, 113, 37, 1, 22, 11, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (86673) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [115, 18, 90, 13, 32, 120, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (72201) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [78, 46, 37, 126, 133, 35, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (134467) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 43, 127, 18, 1, 39, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (20987) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 45, 8, 28, 1, 132, 59], ⟨areaIndex (0, 7, 9), true, ((mkRat (49543) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [78, 49, 37, 28, 133, 132, 60], ⟨areaIndex (5, 7, 9), true, ((mkRat (55397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [131, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (179277) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [39, 21, 136], ⟨areaIndex (1, 3, 7), true, ((mkRat (44237) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 90, 134], ⟨areaIndex (3, 4, 5), true, ((mkRat (340961) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 132, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (58973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 141, 11, 102, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (138797) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [54, 39, 18, 69, 1, 127, 128], ⟨areaIndex (1, 4, 6), true, ((mkRat (86899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [95, 135, 17, 11, 13, 137], ⟨areaIndex (0, 5, 7), true, ((mkRat (67297) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [61, 45, 28, 126, 3, 125, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (42249) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [61, 45, 28, 126, 140, 142], ⟨areaIndex (3, 7, 9), true, ((mkRat (109007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [63, 49, 47, 138, 24, 128, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (63339) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [32, 21, 144], ⟨areaIndex (1, 3, 4), true, ((mkRat (179899) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 148, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (156339) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 147, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (295007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [141, 16, 37, 11, 143], ⟨areaIndex (4, 5, 8), true, ((mkRat (173367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [151, 28, 45, 140, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (109031) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [78, 139, 37, 1, 22, 11, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (174607) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [141, 18, 90, 13, 32, 145, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (72301) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [78, 46, 37, 148, 154, 35, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (135051) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 43, 149, 18, 1, 39, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (168047) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 45, 8, 28, 1, 153, 59], ⟨areaIndex (0, 7, 9), true, ((mkRat (39639) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [78, 49, 37, 28, 154, 153, 60], ⟨areaIndex (5, 7, 9), true, ((mkRat (27747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [152, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (359367) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [39, 21, 157], ⟨areaIndex (1, 3, 7), true, ((mkRat (354047) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 90, 155], ⟨areaIndex (3, 4, 5), true, ((mkRat (341161) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 153, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (295031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 162, 11, 102, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (138747) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [54, 39, 18, 69, 1, 149, 150], ⟨areaIndex (1, 4, 6), true, ((mkRat (174111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [64, 40, 146, 69, 16, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (4509) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [95, 156, 17, 11, 13, 158], ⟨areaIndex (0, 5, 7), true, ((mkRat (134597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [61, 45, 28, 148, 161, 163], ⟨areaIndex (3, 7, 9), true, ((mkRat (109061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 166, 124, 90, 8, 11, 160], ⟨areaIndex (0, 4, 6), true, ((mkRat (183659) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [63, 49, 47, 159, 24, 150, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (126763) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [32, 21, 165], ⟨areaIndex (1, 3, 4), true, ((mkRat (360111) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 170, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (312763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 168, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (295061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [162, 16, 37, 11, 164], ⟨areaIndex (4, 5, 8), true, ((mkRat (173463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [173, 28, 45, 161, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (54533) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [78, 160, 37, 1, 22, 11, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (174707) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [162, 18, 90, 13, 32, 167, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (1157) 8000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [78, 46, 37, 170, 176, 35, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (135131) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 43, 171, 18, 1, 39, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (168077) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 45, 8, 28, 1, 175, 59], ⟨areaIndex (0, 7, 9), true, ((mkRat (198199) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [78, 49, 37, 28, 176, 175, 60], ⟨areaIndex (5, 7, 9), true, ((mkRat (3469) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [174, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (359463) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [39, 21, 179], ⟨areaIndex (1, 3, 7), true, ((mkRat (354077) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 90, 177], ⟨areaIndex (3, 4, 5), true, ((mkRat (5331) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 175, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (147533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 184, 11, 102, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (110993) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [54, 39, 18, 69, 1, 171, 172], ⟨areaIndex (1, 4, 6), true, ((mkRat (87083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [95, 178, 17, 11, 13, 180], ⟨areaIndex (0, 5, 7), true, ((mkRat (67299) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [61, 45, 28, 170, 3, 169, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (21293) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [61, 45, 28, 170, 183, 185], ⟨areaIndex (3, 7, 9), true, ((mkRat (109071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [63, 49, 47, 181, 24, 172, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (15847) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [32, 21, 187], ⟨areaIndex (1, 3, 4), true, ((mkRat (180083) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 191, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (39097) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [35, 190, 45], ⟨areaIndex (3, 4, 7), true, ((mkRat (295071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [184, 16, 37, 11, 186], ⟨areaIndex (4, 5, 8), true, ((mkRat (86737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [194, 28, 45, 183, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (6817) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [78, 182, 37, 1, 22, 11, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (174719) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [184, 18, 90, 13, 32, 188, 54], ⟨areaIndex (4, 5, 6), true, ((mkRat (36157) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [78, 49, 37, 28, 197, 196, 60], ⟨areaIndex (5, 7, 9), true, ((mkRat (111011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [195, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (179737) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 90, 198], ⟨areaIndex (3, 4, 5), true, ((mkRat (341187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 201, 11, 102, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (277481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [54, 39, 18, 69, 1, 192, 193], ⟨areaIndex (1, 4, 6), true, ((mkRat (5443) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [64, 40, 189, 69, 16, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (113253) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 204, 124, 90, 8, 11, 200], ⟨areaIndex (0, 4, 6), true, ((mkRat (368451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [63, 49, 47, 199, 24, 193, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (63389) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [32, 21, 203], ⟨areaIndex (1, 3, 4), true, ((mkRat (22511) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [45, 206, 28], ⟨areaIndex (1, 4, 7), true, ((mkRat (156389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [201, 16, 37, 11, 202], ⟨areaIndex (4, 5, 8), true, ((mkRat (6939) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [78, 200, 37, 1, 22, 11, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (546) 3125))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [78, 46, 37, 206, 210, 35, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (16893) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 43, 207, 18, 1, 39, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (168083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [209, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (14379) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [211, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (40143) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [39, 21, 212], ⟨areaIndex (1, 3, 7), true, ((mkRat (354083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [61, 45, 28, 206, 3, 205, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (34107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [64, 40, 216, 69, 16, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (7083) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 217, 124, 90, 8, 11, 213], ⟨areaIndex (0, 4, 6), true, ((mkRat (36861) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [61, 45, 28, 206, 3, 218, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (170561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [64, 40, 219, 69, 16, 37, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (226677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [62, 220, 124, 90, 8, 11, 213], ⟨areaIndex (0, 4, 6), true, ((mkRat (46079) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 213 (0, 4, 8) false, [((mkRat (-14379) 40000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 208 (1, 4, 7) false, [((mkRat (-156389) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 130 (3, 5, 7) false, [((mkRat (-317619) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 45 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 202 (0, 3, 5) true, [((mkRat (277481) 500000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 221 (0, 4, 6) false, [((mkRat (-46079) 125000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 214 (0, 4, 9) false, [((mkRat (-40143) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 43 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 124 (3, 6, 8) false, [((mkRat (-863) 6250), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 13 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 41 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 215 (1, 3, 7) true, [((mkRat (-354083) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 44 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 42 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 16 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 21 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 37 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 10, true, ((mkRat (453867) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (83507) 100000))⟩,
    ⟨2, 9, true, ((mkRat (463667) 1000000))⟩,
    ⟨3, 13, false, ((mkRat (10869) 12500))⟩,
    ⟨4, 13, true, ((mkRat (537141) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (7493) 12500))⟩,
    ⟨6, 6, true, ((mkRat (24697) 62500))⟩,
    ⟨7, 12, true, ((mkRat (377097) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (20301) 31250))⟩,
    ⟨9, 6, false, ((mkRat (412871) 500000))⟩,
    ⟨10, 1, false, ((mkRat (83507) 100000))⟩,
    ⟨11, 10, true, ((mkRat (456403) 1000000))⟩,
    ⟨12, 2, true, ((mkRat (111367) 1000000))⟩,
    ⟨13, 8, true, ((mkRat (742299) 1000000))⟩,
    ⟨14, 3, true, ((mkRat (111367) 1000000))⟩,
    ⟨15, 10, false, ((mkRat (109879) 125000))⟩,
    ⟨16, 9, true, ((mkRat (9309) 20000))⟩,
    ⟨17, 9, false, ((mkRat (439427) 500000))⟩,
    ⟨1, 0, false, ((mkRat (415999) 500000))⟩,
    ⟨2, 9, true, ((mkRat (94173) 200000))⟩,
    ⟨3, 13, false, ((mkRat (861921) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (418693) 500000))⟩,
    ⟨19, 4, true, ((mkRat (118123) 1000000))⟩,
    ⟨20, 5, true, ((mkRat (56891) 250000))⟩,
    ⟨21, 7, true, ((mkRat (262479) 1000000))⟩,
    ⟨4, 13, true, ((mkRat (273831) 500000))⟩,
    ⟨6, 6, true, ((mkRat (397863) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (76427) 200000))⟩,
    ⟨22, 2, false, ((mkRat (105367) 500000))⟩,
    ⟨22, 4, false, ((mkRat (25401) 125000))⟩,
    ⟨22, 11, true, ((mkRat (914263) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (323489) 500000))⟩,
    ⟨9, 6, false, ((mkRat (164809) 200000))⟩,
    ⟨10, 1, false, ((mkRat (415999) 500000))⟩,
    ⟨23, 3, false, ((mkRat (39007) 100000))⟩,
    ⟨11, 10, true, ((mkRat (458161) 1000000))⟩,
    ⟨24, 10, false, ((mkRat (439413) 500000))⟩,
    ⟨25, 9, false, ((mkRat (878821) 1000000))⟩,
    ⟨12, 1, true, ((mkRat (220657) 500000))⟩,
    ⟨12, 2, true, ((mkRat (111779) 1000000))⟩,
    ⟨13, 8, true, ((mkRat (373219) 500000))⟩,
    ⟨0, 10, true, ((mkRat (461293) 1000000))⟩,
    ⟨14, 3, true, ((mkRat (111779) 1000000))⟩,
    ⟨15, 10, false, ((mkRat (219689) 250000))⟩,
    ⟨17, 9, false, ((mkRat (175749) 200000))⟩,
    ⟨1, 0, false, ((mkRat (82559) 100000))⟩,
    ⟨26, 0, true, ((mkRat (457659) 1000000))⟩,
    ⟨27, 5, false, ((mkRat (298299) 500000))⟩,
    ⟨2, 9, true, ((mkRat (471941) 1000000))⟩,
    ⟨3, 13, false, ((mkRat (858389) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (417899) 500000))⟩,
    ⟨19, 4, true, ((mkRat (29609) 250000))⟩,
    ⟨20, 5, true, ((mkRat (57263) 250000))⟩,
    ⟨21, 7, true, ((mkRat (132819) 500000))⟩,
    ⟨4, 13, true, ((mkRat (110839) 200000))⟩,
    ⟨6, 6, true, ((mkRat (99581) 250000))⟩,
    ⟨7, 12, true, ((mkRat (383091) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (105083) 500000))⟩,
    ⟨22, 4, false, ((mkRat (40531) 200000))⟩,
    ⟨22, 11, true, ((mkRat (183029) 200000))⟩,
    ⟨8, 7, false, ((mkRat (161693) 250000))⟩,
    ⟨9, 6, false, ((mkRat (411771) 500000))⟩,
    ⟨10, 1, false, ((mkRat (82559) 100000))⟩,
    ⟨23, 3, false, ((mkRat (97447) 250000))⟩,
    ⟨24, 10, false, ((mkRat (878743) 1000000))⟩],
    [((mkRat (457659) 1000000), (mkRat (82559) 100000)), ((mkRat (220657) 500000), (mkRat (82559) 100000)), ((mkRat (111779) 1000000), (mkRat (105083) 500000)), ((mkRat (111779) 1000000), (mkRat (97447) 250000)), ((mkRat (29609) 250000), (mkRat (40531) 200000)), ((mkRat (57263) 250000), (mkRat (298299) 500000)), ((mkRat (99581) 250000), (mkRat (411771) 500000)), ((mkRat (132819) 500000), (mkRat (161693) 250000)), ((mkRat (373219) 500000), 1), ((mkRat (471941) 1000000), (mkRat (175749) 200000)), ((mkRat (461293) 1000000), (mkRat (878743) 1000000)), ((mkRat (183029) 200000), 1), ((mkRat (383091) 1000000), (mkRat (417899) 500000)), ((mkRat (110839) 200000), (mkRat (858389) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-18646080927) 100000000000)),
    .box (0, 3, 6) true ((mkRat (-23139368007) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-94634669383) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-9138752229) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-12125317117) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-576344379) 6250000000)),
    .box (1, 3, 9) true ((mkRat (556743819) 15625000000)),
    .box (1, 5, 8) true ((mkRat (67908861781) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-3209185701) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-4205907807) 100000000000)),
    .box (2, 5, 6) false ((mkRat (44715416769) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-182522229567) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-222983820463) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-81233443923) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-138796078123) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-353937857331) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-35916424317) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-33312827043) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-21337052507) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 5, .triangle (0, 1, 2), 5, true⟩],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (457659) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (220657) 500000))),
    (.floor (0, 2, 7) true, ((mkRat (104137085237) 500000000000))),
    (.floor (0, 2, 8) true, ((mkRat (40386630053) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (114759976899) 125000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (365231549331) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (430259827) 2500000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (111561755879) 500000000000))),
    (.floor (2, 3, 5) true, ((mkRat (21916002137) 200000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (6815988481) 10000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (82559) 100000))),
    (.cap (0, 2, 4) true .box, ((mkRat (82559) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (987505455159) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (397654453399) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (948437129753) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (947246906961) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (155289801409) 200000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (782296920287) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (4232255459) 6250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (383483) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (21157015721) 25000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (270372286161) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (768803485483) 1000000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (596363808799) 1000000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [58, 45, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (381219) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [65, 48, 30], ⟨areaIndex (1, 4, 9), false, ((mkRat (70949) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [10, 1, 14, 0, 56], ⟨areaIndex (0, 1, 7), true, ((mkRat (347909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [6, 17, 8, 12, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (6327) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 11, 12, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (39491) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [35, 0, 23, 9, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (188941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [36, 1, 27, 9, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (297801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [38, 30, 48, 25, 69], ⟨areaIndex (3, 7, 9), true, ((mkRat (97523) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 12, 32, 1, 22, 9, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (135149) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [76, 15, 40, 1, 24, 12, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (1689) 10000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [27, 18, 48, 2, 30, 12, 69], ⟨areaIndex (0, 5, 7), true, ((mkRat (7619) 62500))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [48, 3, 30, 13, 29, 19, 65], ⟨areaIndex (0, 6, 9), true, ((mkRat (55981) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [74, 19, 35, 70, 23, 14, 57], ⟨areaIndex (1, 4, 6), true, ((mkRat (156659) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [34, 19, 39, 14, 35, 78, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (128033) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [27, 20, 48, 4, 30, 15, 61], ⟨areaIndex (1, 4, 9), true, ((mkRat (99503) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 74, 15, 76, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (31479) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 26, 31, 2, 9, 22, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (34757) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [84, 49, 40, 82, 77, 38, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (115437) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 46, 74, 19, 1, 42, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (83053) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 48, 9, 30, 1, 75, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (40467) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 71, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (4488) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [42, 73, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (374941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [43, 73, 79], ⟨areaIndex (0, 3, 9), true, ((mkRat (393903) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [81, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (314033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [83, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (68679) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [85, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (301437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [87, 20, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (77667) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 23, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (342659) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [42, 23, 86], ⟨areaIndex (1, 3, 7), true, ((mkRat (176053) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [48, 82, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (285503) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 75, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (283523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [53, 22, 71, 2, 73, 23, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (10609) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [54, 84, 72, 2, 14, 97, 98], ⟨areaIndex (4, 5, 7), true, ((mkRat (2207) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [54, 84, 72, 2, 93, 82, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (25931) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [57, 42, 19, 73, 1, 95, 97], ⟨areaIndex (1, 4, 6), true, ((mkRat (83963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [58, 45, 20, 90, 1, 95, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (2937) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [68, 43, 79, 73, 94, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (2016) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [60, 83, 17, 12, 19, 46, 104], ⟨areaIndex (5, 6, 7), true, ((mkRat (119593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [65, 48, 30, 103, 88, 6, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (261933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [65, 48, 30, 103, 0, 9, 89], ⟨areaIndex (0, 3, 9), true, ((mkRat (482579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [65, 48, 30, 103, 1, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (151357) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [65, 48, 30, 103, 3, 91, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (163003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [65, 48, 30, 103, 96, 98], ⟨areaIndex (3, 7, 9), true, ((mkRat (54659) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [66, 50, 45, 41, 95, 26, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (77) 625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [101, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (63131) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 102], ⟨areaIndex (1, 3, 4), true, ((mkRat (176963) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 111, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (773) 2500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 110, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (147659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 14, 6, 89, 56], ⟨areaIndex (0, 2, 7), true, ((mkRat (116459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 106, 12, 108], ⟨areaIndex (0, 2, 5), true, ((mkRat (54013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 18, 107, 12, 108], ⟨areaIndex (0, 3, 5), true, ((mkRat (43031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 112, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (56441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [115, 30, 48, 96, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (111347) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [84, 92, 40, 1, 24, 12, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (89531) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 113, 92, 84, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (2748) 15625))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [105, 113, 46, 84, 100, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (7429) 50000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [84, 49, 40, 111, 121, 38, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (135987) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 46, 113, 19, 1, 42, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (2678) 15625))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [84, 52, 40, 30, 121, 120, 64], ⟨areaIndex (5, 7, 9), true, ((mkRat (115103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 117, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (147013) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [122, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (22617) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [124, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (321987) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [42, 23, 125], ⟨areaIndex (1, 3, 7), true, ((mkRat (22337) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 120, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (297347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 117, 2, 129, 111, 119], ⟨areaIndex (4, 5, 9), true, ((mkRat (17881) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [57, 42, 19, 73, 1, 113, 114], ⟨areaIndex (1, 4, 6), true, ((mkRat (87437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [68, 43, 109, 73, 17, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (13843) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [108, 132, 18, 12, 56, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (334919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [108, 132, 18, 12, 19, 46, 51], ⟨areaIndex (5, 6, 7), true, ((mkRat (121571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [65, 48, 30, 111, 127, 6, 116], ⟨areaIndex (0, 2, 9), true, ((mkRat (69817) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [65, 48, 30, 111, 130, 131], ⟨areaIndex (3, 7, 9), true, ((mkRat (22521) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [135, 123, 99, 35, 37, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (140543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [66, 134, 139, 99, 9, 12, 128], ⟨areaIndex (0, 4, 6), true, ((mkRat (367803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 52, 50, 126, 26, 114, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (25343) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [132, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (41131) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 133], ⟨areaIndex (1, 3, 4), true, ((mkRat (180437) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 141, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (62543) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 138, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (59721) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [99, 42, 136], ⟨areaIndex (3, 5, 7), true, ((mkRat (320661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 137, 12, 108], ⟨areaIndex (0, 2, 5), true, ((mkRat (3459) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 142, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (28977) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [145, 30, 48, 130, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (112821) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [84, 128, 40, 1, 24, 12, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (5677) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 143, 128, 84, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (89883) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 46, 143, 19, 1, 42, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (86023) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [84, 52, 40, 30, 150, 149, 64], ⟨areaIndex (5, 7, 9), true, ((mkRat (115761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 147, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (18543) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [151, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (182883) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [42, 23, 152], ⟨areaIndex (1, 3, 7), true, ((mkRat (179023) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 149, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (298821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 147, 2, 142, 141, 148], ⟨areaIndex (4, 5, 9), true, ((mkRat (18343) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [57, 42, 19, 73, 1, 143, 144], ⟨areaIndex (1, 4, 6), true, ((mkRat (176521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [65, 48, 30, 141, 154, 6, 116], ⟨areaIndex (0, 2, 9), true, ((mkRat (139863) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [65, 48, 30, 141, 3, 140, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (172251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [65, 48, 30, 141, 156, 157], ⟨areaIndex (3, 7, 9), true, ((mkRat (112971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 52, 50, 153, 26, 144, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (127263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [158, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (41593) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 159], ⟨areaIndex (1, 3, 4), true, ((mkRat (362521) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 163, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (313263) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 162, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (298971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 160, 12, 108], ⟨areaIndex (0, 2, 5), true, ((mkRat (110759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 164, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (116743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [167, 30, 48, 156, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (112997) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [84, 155, 40, 1, 24, 12, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (45553) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 165, 155, 84, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (2822) 15625))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 46, 165, 19, 1, 42, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (172201) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [84, 52, 40, 30, 171, 170, 64], ⟨areaIndex (5, 7, 9), true, ((mkRat (3621) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 168, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (296759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [172, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (22913) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [42, 23, 173], ⟨areaIndex (1, 3, 7), true, ((mkRat (358201) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 170, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (298997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 168, 2, 164, 163, 169], ⟨areaIndex (4, 5, 9), true, ((mkRat (36981) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [57, 42, 19, 73, 1, 165, 166], ⟨areaIndex (1, 4, 6), true, ((mkRat (44211) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [68, 43, 161, 73, 17, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (114389) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [65, 48, 30, 163, 175, 6, 116], ⟨areaIndex (0, 2, 9), true, ((mkRat (139869) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [65, 48, 30, 163, 177, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (28257) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [66, 181, 139, 99, 9, 12, 176], ⟨areaIndex (0, 4, 6), true, ((mkRat (9407) 25000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 52, 50, 174, 26, 166, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (31837) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [179, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (83481) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 180], ⟨areaIndex (1, 3, 4), true, ((mkRat (90711) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 185, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (78337) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 183, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (74757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 182, 12, 108], ⟨areaIndex (0, 2, 5), true, ((mkRat (110761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 186, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (11701) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [189, 30, 48, 177, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (113033) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [84, 176, 40, 1, 24, 12, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (18233) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 187, 176, 84, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (90393) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 46, 187, 19, 1, 42, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (21529) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [84, 52, 40, 30, 193, 192, 64], ⟨areaIndex (5, 7, 9), true, ((mkRat (14487) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [194, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (183393) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [42, 23, 195], ⟨areaIndex (1, 3, 7), true, ((mkRat (44779) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 192, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (299033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 190, 2, 186, 185, 191], ⟨areaIndex (4, 5, 9), true, ((mkRat (74143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [57, 42, 19, 73, 1, 187, 188], ⟨areaIndex (1, 4, 6), true, ((mkRat (88451) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [65, 48, 30, 185, 3, 184, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (173709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [65, 48, 30, 185, 198, 199], ⟨areaIndex (3, 7, 9), true, ((mkRat (113039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 52, 50, 196, 26, 188, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (63681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [200, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (167143) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 201], ⟨areaIndex (1, 3, 4), true, ((mkRat (181451) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 204, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (156681) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 203, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (299039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 205, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (29273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [208, 30, 48, 198, 65], ⟨areaIndex (3, 7, 9), true, ((mkRat (1413) 12500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [84, 197, 40, 1, 24, 12, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (36471) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 206, 197, 84, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (90411) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [84, 52, 40, 30, 211, 210, 64], ⟨areaIndex (5, 7, 9), true, ((mkRat (115901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [212, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (183411) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 210, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (1869) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 190, 2, 205, 204, 209], ⟨areaIndex (4, 5, 9), true, ((mkRat (29679) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [54, 84, 118, 2, 14, 207, 215], ⟨areaIndex (4, 5, 7), true, ((mkRat (369283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [57, 42, 19, 73, 1, 206, 207], ⟨areaIndex (1, 4, 6), true, ((mkRat (11057) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [68, 43, 202, 73, 17, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (229927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [66, 219, 139, 99, 9, 12, 214], ⟨areaIndex (0, 4, 6), true, ((mkRat (377543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 52, 50, 213, 26, 207, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (31841) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [216, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (66879) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 218], ⟨areaIndex (1, 3, 4), true, ((mkRat (11341) 31250))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [48, 221, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (78341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 222, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (29279) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 223, 214, 84, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (180829) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [136, 223, 46, 84, 217, 23, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (152877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [226, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (366829) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [35, 99, 227], ⟨areaIndex (3, 4, 5), true, ((mkRat (351967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 190, 2, 222, 221, 225], ⟨areaIndex (4, 5, 9), true, ((mkRat (148427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [56, 229, 12, 118, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (542539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [57, 42, 19, 73, 1, 223, 224], ⟨areaIndex (1, 4, 6), true, ((mkRat (88457) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [65, 48, 30, 221, 3, 220, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (86963) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [230, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (334427) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 232], ⟨areaIndex (1, 3, 4), true, ((mkRat (181457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 234, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (29281) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 235, 228, 84, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (180831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [237, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (366831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 190, 2, 234, 221, 236], ⟨areaIndex (4, 5, 9), true, ((mkRat (148437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [68, 43, 233, 73, 17, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (230099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [66, 240, 139, 99, 9, 12, 238], ⟨areaIndex (0, 4, 6), true, ((mkRat (377729) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [239, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (334437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 242, 38, 6, 56], ⟨areaIndex (2, 4, 9), true, ((mkRat (58563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [53, 22, 190, 2, 242, 221, 243], ⟨areaIndex (4, 5, 9), true, ((mkRat (3711) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [65, 48, 30, 221, 3, 241, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (86979) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [244, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (8361) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [68, 43, 245, 73, 17, 40, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (57531) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [66, 247, 139, 99, 9, 12, 238], ⟨areaIndex (0, 4, 6), true, ((mkRat (75551) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 14 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 238 (0, 4, 8) false, [((mkRat (-366831) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 44 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 47 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 224 (1, 4, 7) false, [((mkRat (-78341) 250000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 146 (3, 5, 7) false, [((mkRat (-320661) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 48 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 45 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 17 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 23 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 30 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 231 (0, 3, 5) true, [((mkRat (542539) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 248 (0, 4, 6) false, [((mkRat (-75551) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 246 (0, 4, 9) false, [((mkRat (-8361) 25000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 40 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 46 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 139 (3, 6, 8) false, [((mkRat (-140543) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 1, true, ((mkRat (442507) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (56323) 500000))⟩,
    ⟨1, 8, true, ((mkRat (746753) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (117281) 250000))⟩,
    ⟨3, 3, true, ((mkRat (56323) 500000))⟩,
    ⟨4, 10, false, ((mkRat (439303) 500000))⟩,
    ⟨5, 9, false, ((mkRat (109823) 125000))⟩,
    ⟨6, 0, false, ((mkRat (411889) 500000))⟩,
    ⟨7, 0, true, ((mkRat (458907) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (148239) 250000))⟩,
    ⟨9, 9, true, ((mkRat (476387) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (85819) 100000))⟩,
    ⟨11, 12, false, ((mkRat (834789) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (118801) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (229591) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (133373) 500000))⟩,
    ⟨15, 13, true, ((mkRat (558603) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (585131) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (203901) 500000))⟩,
    ⟨18, 12, true, ((mkRat (99341) 250000))⟩,
    ⟨19, 2, false, ((mkRat (6553) 31250))⟩,
    ⟨19, 4, false, ((mkRat (201901) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (916319) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (645197) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (164107) 200000))⟩,
    ⟨22, 1, false, ((mkRat (411889) 500000))⟩,
    ⟨23, 3, false, ((mkRat (389191) 1000000))⟩,
    ⟨24, 10, false, ((mkRat (878581) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (443499) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (56447) 500000))⟩,
    ⟨1, 8, true, ((mkRat (747663) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (9401) 20000))⟩,
    ⟨3, 3, true, ((mkRat (56447) 500000))⟩,
    ⟨4, 10, false, ((mkRat (878541) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (175707) 200000))⟩,
    ⟨6, 0, false, ((mkRat (820601) 1000000))⟩,
    ⟨7, 0, true, ((mkRat (460621) 1000000))⟩,
    ⟨9, 9, true, ((mkRat (95357) 200000))⟩,
    ⟨10, 13, false, ((mkRat (171243) 200000))⟩,
    ⟨11, 12, false, ((mkRat (834141) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (118919) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (229889) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (134149) 500000))⟩,
    ⟨15, 13, true, ((mkRat (560043) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (584877) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (102011) 250000))⟩,
    ⟨18, 12, true, ((mkRat (79533) 200000))⟩,
    ⟨19, 2, false, ((mkRat (52381) 250000))⟩,
    ⟨19, 4, false, ((mkRat (201663) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (91669) 100000))⟩,
    ⟨20, 7, false, ((mkRat (322541) 500000))⟩,
    ⟨21, 6, false, ((mkRat (164059) 200000))⟩,
    ⟨22, 1, false, ((mkRat (820601) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (389021) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (443863) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (113331) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (373913) 500000))⟩,
    ⟨2, 10, true, ((mkRat (470319) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (113331) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (13726) 15625))⟩,
    ⟨5, 9, false, ((mkRat (878453) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (205063) 250000))⟩,
    ⟨7, 0, true, ((mkRat (92233) 200000))⟩,
    ⟨9, 9, true, ((mkRat (477271) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (107017) 125000))⟩,
    ⟨11, 12, false, ((mkRat (833883) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (119053) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (2301) 10000))⟩,
    ⟨14, 7, true, ((mkRat (134419) 500000))⟩,
    ⟨15, 13, true, ((mkRat (560569) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (584793) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (204111) 500000))⟩,
    ⟨18, 12, true, ((mkRat (397969) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (209349) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (20129) 100000))⟩,
    ⟨19, 11, true, ((mkRat (917229) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (128983) 200000))⟩,
    ⟨21, 6, false, ((mkRat (410089) 500000))⟩,
    ⟨22, 1, false, ((mkRat (205063) 250000))⟩,
    ⟨23, 3, false, ((mkRat (388719) 1000000))⟩,
    ⟨24, 10, false, ((mkRat (878451) 1000000))⟩],
    [((mkRat (92233) 200000), (mkRat (205063) 250000)), ((mkRat (443863) 1000000), (mkRat (205063) 250000)), ((mkRat (113331) 1000000), (mkRat (209349) 1000000)), ((mkRat (113331) 1000000), (mkRat (388719) 1000000)), ((mkRat (119053) 1000000), (mkRat (20129) 100000)), ((mkRat (2301) 10000), (mkRat (584793) 1000000)), ((mkRat (204111) 500000), (mkRat (410089) 500000)), ((mkRat (134419) 500000), (mkRat (128983) 200000)), ((mkRat (373913) 500000), 1), ((mkRat (477271) 1000000), (mkRat (878453) 1000000)), ((mkRat (470319) 1000000), (mkRat (878451) 1000000)), ((mkRat (917229) 1000000), 1), ((mkRat (397969) 1000000), (mkRat (833883) 1000000)), ((mkRat (560569) 1000000), (mkRat (107017) 125000))]⟩⟩

def bittt_node_rmmppppmmmmpppmppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-18796013979) 100000000000)),
    .box (0, 3, 6) true ((mkRat (-48567277939) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-385996427833) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-31506257223) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-8146583777) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-14178671009) 125000000000)),
    .box (1, 3, 9) true ((mkRat (16562543993) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (13576338209) 250000000000)),
    .box (1, 5, 9) true ((mkRat (11407117889) 125000000000)),
    .box (1, 6, 8) true ((mkRat (-12379993479) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-12320050031) 250000000000)),
    .box (2, 5, 6) false ((mkRat (37275876817) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-185714944583) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-228582515817) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-100022766959) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-18135041057) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-91631320359) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-13623499859) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-42971293203) 250000000000)),
    .box (4, 5, 9) true ((mkRat (-15402475203) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 5, .triangle (0, 1, 2), 5, true⟩], ⟨[(.floor (0, 1, 3) false, ((mkRat (92233) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (443863) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (211842937873) 1000000000000))),
    (.floor (0, 2, 8) true, ((mkRat (407124015627) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (918622066069) 1000000000000))),
    (.floor (0, 3, 6) true, ((mkRat (48567277939) 500000000000))),
    (.floor (0, 3, 8) true, ((mkRat (733326161601) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (21981683229) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (228654066423) 1000000000000))),
    (.floor (2, 3, 5) true, ((mkRat (55753798611) 500000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (18135041057) 62500000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (42050833969) 62500000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (205063) 250000))),
    (.cap (0, 2, 4) true .box, ((mkRat (205063) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (987156084439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (571300604457) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (396850565797) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (946698277411) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (945910400299) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (774500520201) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (775530380551) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (337022342323) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (382561) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (422195062567) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (268504845457) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (383457620181) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (230313581391) 500000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (295709163407) 500000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [41, 10, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (141567) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [57, 44, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (760699) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [64, 46, 30], ⟨areaIndex (1, 4, 9), false, ((mkRat (35101) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [68, 1, 14, 0, 54], ⟨areaIndex (0, 1, 7), true, ((mkRat (175443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [6, 17, 8, 12, 59], ⟨areaIndex (0, 2, 5), true, ((mkRat (12773) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 11, 12, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (198361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [35, 0, 23, 9, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (190373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [36, 1, 27, 9, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (298381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [34, 17, 40, 12, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (10013) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [38, 30, 46, 25, 70], ⟨areaIndex (3, 7, 9), true, ((mkRat (98561) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 12, 32, 1, 22, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (68367) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [78, 15, 40, 1, 24, 12, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (2647) 15625))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [27, 18, 46, 2, 30, 12, 70], ⟨areaIndex (0, 5, 7), true, ((mkRat (123201) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [46, 3, 30, 13, 29, 19, 64], ⟨areaIndex (0, 6, 9), true, ((mkRat (5637) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [75, 19, 35, 71, 23, 14, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (78697) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [34, 19, 39, 14, 35, 80, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (16219) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [27, 20, 46, 4, 30, 15, 60], ⟨areaIndex (1, 4, 9), true, ((mkRat (100371) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 26, 31, 2, 9, 22, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (70311) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [85, 47, 40, 84, 79, 38, 63], ⟨areaIndex (4, 5, 9), true, ((mkRat (729) 6250))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 45, 75, 19, 1, 41, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (167211) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 46, 9, 30, 1, 77, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (50993) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [85, 50, 40, 30, 79, 77, 63], ⟨areaIndex (5, 7, 9), true, ((mkRat (55849) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 72, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (36023) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [41, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (376373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [42, 74, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (396113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [83, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (39469) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [76, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (10819) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [86, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (3783) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [46, 58, 88], ⟨areaIndex (0, 4, 9), false, ((mkRat (648939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [88, 20, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (97493) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 23, 82], ⟨areaIndex (1, 3, 4), true, ((mkRat (171697) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [41, 23, 87], ⟨areaIndex (1, 3, 7), true, ((mkRat (353211) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [46, 84, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (286371) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 77, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (284561) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 7, 8, 9)), [50, 89, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (148849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [51, 22, 72, 2, 74, 23, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (106459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [52, 85, 73, 2, 14, 100, 101], ⟨areaIndex (4, 5, 7), true, ((mkRat (355191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [52, 85, 73, 2, 95, 84, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (65361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [52, 85, 73, 2, 88, 30, 77], ⟨areaIndex (5, 7, 9), true, ((mkRat (22531) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [56, 41, 19, 74, 1, 98, 100], ⟨areaIndex (1, 4, 6), true, ((mkRat (2109) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [56, 41, 19, 74, 17, 40, 102], ⟨areaIndex (5, 6, 8), true, ((mkRat (106259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [57, 44, 20, 92, 1, 98, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (117597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [69, 42, 81, 74, 97, 43, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (64653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [59, 76, 17, 12, 19, 45, 110], ⟨areaIndex (5, 6, 7), true, ((mkRat (119693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [96, 105, 18, 12, 54, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (86361) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [64, 46, 30, 109, 90, 6, 7], ⟨areaIndex (0, 2, 9), true, ((mkRat (53049) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [64, 46, 30, 109, 1, 58], ⟨areaIndex (0, 4, 9), false, ((mkRat (602177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [64, 46, 30, 109, 3, 93, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (40947) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [64, 46, 30, 109, 99, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (2209) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [112, 83, 103, 35, 37, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (13641) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 108, 117, 103, 9, 12, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (71387) 200000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 50, 48, 106, 26, 100, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (123407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [105, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (158361) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 107], ⟨areaIndex (1, 3, 4), true, ((mkRat (2217) 6250))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [46, 119, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (309407) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 116, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (5929) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 14, 6, 91, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (234613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 113, 12, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (54757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 120, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (57589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [123, 30, 46, 99, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (112509) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [85, 94, 40, 1, 24, 12, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (180081) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 121, 94, 85, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (11141) 62500))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [111, 121, 45, 85, 104, 23, 62], ⟨areaIndex (4, 5, 6), true, ((mkRat (149941) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [85, 47, 40, 119, 128, 38, 63], ⟨areaIndex (4, 5, 9), true, ((mkRat (136749) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 45, 121, 19, 1, 41, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (86259) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [85, 50, 40, 30, 128, 127, 63], ⟨areaIndex (5, 7, 9), true, ((mkRat (57959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 125, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (147757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [129, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (11383) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [131, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (322749) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [41, 23, 132], ⟨areaIndex (1, 3, 7), true, ((mkRat (179259) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 127, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (298509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 125, 2, 136, 119, 126], ⟨areaIndex (4, 5, 9), true, ((mkRat (145209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [54, 35, 118, 74, 91, 138], ⟨areaIndex (3, 6, 7), true, ((mkRat (3721) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [56, 140, 19, 74, 1, 121, 122], ⟨areaIndex (1, 4, 6), true, ((mkRat (43893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [69, 42, 115, 74, 17, 40, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (111201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [114, 139, 18, 12, 54, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (333941) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [64, 46, 30, 119, 134, 6, 124], ⟨areaIndex (0, 2, 9), true, ((mkRat (140699) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [64, 46, 30, 119, 3, 118, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (4273) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [64, 46, 30, 119, 137, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (14223) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [143, 130, 103, 35, 37, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (35277) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 142, 147, 103, 9, 12, 135], ⟨areaIndex (0, 4, 6), true, ((mkRat (2313) 6250))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 50, 48, 133, 26, 122, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (127029) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [140, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (188199) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [139, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (331209) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 141], ⟨areaIndex (1, 3, 4), true, ((mkRat (90393) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [140, 23, 132], ⟨areaIndex (1, 3, 7), true, ((mkRat (358543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [46, 149, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (313029) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 146, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (37473) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 14, 6, 150, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (3666) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 144, 12, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (112009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [155, 74, 35, 150, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (93273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 151, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (118533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [155, 30, 46, 153, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (114009) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [85, 135, 40, 1, 24, 12, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (45663) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 152, 135, 85, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (182127) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 45, 152, 19, 1, 158, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (17319) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [85, 50, 40, 30, 161, 160, 63], ⟨areaIndex (5, 7, 9), true, ((mkRat (23317) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 157, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (298009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [158, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (188323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [162, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (368127) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [158, 23, 163], ⟨areaIndex (1, 3, 7), true, ((mkRat (359463) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 160, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (300009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 157, 2, 151, 149, 159], ⟨areaIndex (4, 5, 9), true, ((mkRat (4667) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [54, 35, 148, 74, 166, 169], ⟨areaIndex (3, 6, 7), true, ((mkRat (4667) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [56, 171, 19, 74, 1, 152, 154], ⟨areaIndex (1, 4, 6), true, ((mkRat (44311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [69, 42, 145, 74, 17, 40, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (228037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [64, 46, 30, 149, 165, 6, 156], ⟨areaIndex (0, 2, 9), true, ((mkRat (281837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [64, 46, 30, 149, 3, 148, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (43299) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [64, 46, 30, 149, 168, 169], ⟨areaIndex (3, 7, 9), true, ((mkRat (3569) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 173, 147, 103, 9, 12, 167], ⟨areaIndex (0, 4, 6), true, ((mkRat (94171) 250000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 50, 48, 164, 26, 154, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (127599) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [171, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (376713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [170, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (20959) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 172], ⟨areaIndex (1, 3, 4), true, ((mkRat (90811) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [171, 23, 163], ⟨areaIndex (1, 3, 7), true, ((mkRat (35953) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [46, 178, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (313599) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 176, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (18763) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 14, 6, 179, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (117383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 174, 12, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (28019) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [184, 74, 35, 179, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (18677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 180, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (119491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [184, 30, 46, 182, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (57127) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [85, 167, 40, 1, 24, 12, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (183203) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 181, 167, 85, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (9149) 50000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 45, 181, 19, 1, 187, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (86679) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [85, 50, 40, 30, 190, 189, 63], ⟨areaIndex (5, 7, 9), true, ((mkRat (116713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 186, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (74519) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [187, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (188379) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [191, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (18449) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [187, 23, 192], ⟨areaIndex (1, 3, 7), true, ((mkRat (359743) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 189, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (150127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 186, 2, 180, 178, 188], ⟨areaIndex (4, 5, 9), true, ((mkRat (75339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [54, 35, 177, 74, 195, 198], ⟨areaIndex (3, 6, 7), true, ((mkRat (46699) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [56, 200, 19, 74, 1, 181, 183], ⟨areaIndex (1, 4, 6), true, ((mkRat (22197) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [69, 42, 175, 74, 17, 40, 48], ⟨areaIndex (5, 6, 8), true, ((mkRat (45967) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [64, 46, 30, 178, 194, 6, 185], ⟨areaIndex (0, 2, 9), true, ((mkRat (281941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [64, 46, 30, 178, 197, 198], ⟨areaIndex (3, 7, 9), true, ((mkRat (114299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 202, 147, 103, 9, 12, 196], ⟨areaIndex (0, 4, 6), true, ((mkRat (189369) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 50, 48, 193, 26, 183, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (15961) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [200, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (376771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [199, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (168339) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 201], ⟨areaIndex (1, 3, 4), true, ((mkRat (45447) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [200, 23, 192], ⟨areaIndex (1, 3, 7), true, ((mkRat (89939) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [46, 206, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (39211) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 204, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (300299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 14, 6, 207, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (29349) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 203, 12, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (28023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [212, 74, 35, 207, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (2919) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 208, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (599) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [212, 30, 46, 210, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (114309) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [85, 196, 40, 1, 24, 12, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (7333) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 24, 17, 209, 196, 85, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (45791) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 45, 209, 19, 1, 215, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (173391) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [85, 50, 40, 30, 218, 217, 63], ⟨areaIndex (5, 7, 9), true, ((mkRat (116741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 214, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (74523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [215, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (376781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [219, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (92291) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [215, 23, 220], ⟨areaIndex (1, 3, 7), true, ((mkRat (359799) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 217, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (300309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 214, 2, 208, 206, 216], ⟨areaIndex (4, 5, 9), true, ((mkRat (37773) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [54, 35, 205, 74, 223, 226], ⟨areaIndex (3, 6, 7), true, ((mkRat (93411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [56, 228, 19, 74, 1, 209, 211], ⟨areaIndex (1, 4, 6), true, ((mkRat (177637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [64, 46, 30, 206, 222, 6, 213], ⟨areaIndex (0, 2, 9), true, ((mkRat (281961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [64, 46, 30, 206, 225, 226], ⟨areaIndex (3, 7, 9), true, ((mkRat (57159) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 50, 48, 221, 26, 211, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (63851) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [228, 74, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (23549) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [227, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (84273) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 23, 229], ⟨areaIndex (1, 3, 4), true, ((mkRat (363637) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [228, 23, 220], ⟨areaIndex (1, 3, 7), true, ((mkRat (179901) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [46, 232, 30], ⟨areaIndex (1, 4, 7), true, ((mkRat (156851) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 231, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (150159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 14, 6, 233, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (117399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 230, 12, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (22419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [238, 74, 35, 233, 54], ⟨areaIndex (3, 6, 7), true, ((mkRat (93413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 234, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (14987) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [238, 30, 46, 236, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (1429) 12500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [85, 224, 40, 1, 24, 12, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (183351) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 45, 235, 19, 1, 241, 54], ⟨areaIndex (1, 6, 7), true, ((mkRat (173397) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 5 8), [85, 50, 40, 30, 244, 243, 63], ⟨areaIndex (5, 7, 9), true, ((mkRat (116747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 240, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (59619) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [241, 23, 245], ⟨areaIndex (1, 3, 7), true, ((mkRat (35981) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 243, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (1877) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 240, 2, 234, 232, 242], ⟨areaIndex (4, 5, 9), true, ((mkRat (75609) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 2, false⟩, [64, 46, 30, 232, 247, 6, 239], ⟨areaIndex (0, 2, 9), true, ((mkRat (56393) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [64, 46, 30, 232, 248, 249], ⟨areaIndex (3, 7, 9), true, ((mkRat (57161) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [67, 50, 48, 246, 26, 237, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (25541) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [250, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (168609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 251, 12, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (3503) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 254, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (4797) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 255, 2, 254, 253, 256], ⟨areaIndex (4, 5, 9), true, ((mkRat (18907) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [257, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (42157) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 258, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (59967) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 255, 2, 258, 253, 259], ⟨areaIndex (4, 5, 9), true, ((mkRat (37817) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [260, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (84317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [31, 261, 38, 6, 54], ⟨areaIndex (2, 4, 9), true, ((mkRat (119937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [51, 22, 255, 2, 261, 253, 262], ⟨areaIndex (4, 5, 9), true, ((mkRat (151271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [263, 12, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (337271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [46, 58, 264], ⟨areaIndex (0, 7, 9), false, ((mkRat (12891) 25000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 2 true,
    .endpoint 3 true,
    .endpoint 4 true,
    .endpoint 6 false,
    .endpoint 8 true,
    .endpoint 10 true,
    .endpoint 12 false,
    .endpoint 13 true,
    .physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .physical ⟨.endpoint 52 (0, 1, 3) false, [((mkRat (205063) 250000), []), (-1, [0])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    .endpoint 9 true,
    .endpoint 13 false,
    .physical ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    .endpoint 3 false,
    .endpoint 10 false,
    .endpoint 11 true,
    .physical ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 0 false,
    .endpoint 6 true,
    .physical ⟨.endpoint 57 (0, 3, 8) true, [((mkRat (946698277411) 1000000000000), []), (1, [2, 10]), (-1, [11])]⟩,
    .endpoint 11 false,
    .physical ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 1 true,
    .endpoint 9 false,
    .endpoint 12 true,
    .physical ⟨.endpoint 17 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    .endpoint 0 true,
    .physical ⟨.endpoint 18 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    .physical ⟨.endpoint 19 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    .endpoint 2 false,
    .physical ⟨.endpoint 265 (0, 7, 9) true, [((mkRat (12891) 25000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    .physical ⟨.endpoint 20 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    .endpoint 5 true,
    .physical ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .physical ⟨.endpoint 23 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 30 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.endpoint 35 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    .endpoint 7 false,
    .physical ⟨.endpoint 40 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    .endpoint 1 false,
    .physical ⟨.endpoint 42 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 43 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .physical ⟨.endpoint 252 (3, 7, 9) true, [((mkRat (-57161) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 66 (3, 7, 9) true, [((mkRat (230313581391) 500000000000), []), (1, [2, 8]), (-1, [2, 12]), (-1, [8, 13]), (-1, [9]), (1, [9, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 46 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 48 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 49 (6, 7, 9) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [6, 13]), (-1, [7, 8]), (1, [7, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.endpoint 50 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 6, 8, 4) [5] true), [((mkRat (-449) 1000), []), (-1, [3, 11]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (1, 2, 3, 8) [6, 9] false), [((mkRat (-93) 125), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (2, 3, 8, 4) [9] false), [((mkRat (-449) 1000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (3, 8, 4, 5) [6, 9] true), [((mkRat (-93) 125), []), (1, [2, 4]), (-1, [2, 10]), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (-1, [5]), (1, [10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (3, 7, 4, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (-1, [7]), (1, [8]), (1, [9])]⟩,
    .endpoint 7 true,
    .endpoint 4 false,
    .endpoint 5 false], [(64, [0, 1]), (21, [0, 2]), (3, [0, 3]), (26, [0, 4]), (89, [0, 5]), (57, [0, 6]), (166, [0, 7]), (17, [0, 8]), (97, [9, 7]), (66, [10, 11]), (23, [12, 13]), (17, [12, 14]), (59, [15, 16]), (1000, [15, 4]), (411, [15, 5]), (689, [15, 17]), (166, [15, 18]), (761, [15, 7]), (280, [15, 14]), (585, [19]), (357, [19, 20]), (103, [19, 2]), (8, [19, 3]), (22, [19, 21]), (70, [19, 5]), (316, [19, 6]), (12, [19, 18]), (11, [22, 23]), (129, [24]), (80, [24, 25]), (114, [24, 2]), (40, [24, 11]), (412, [24, 26]), (5, [24, 18]), (452, [24, 27]), (303, [24, 8]), (374, [28, 29]), (103, [28, 25]), (6, [28, 4]), (5, [28, 5]), (352, [28, 17]), (127, [28, 8]), (340, [30, 20]), (286, [30, 2]), (31, [30, 4]), (26, [30, 5]), (32, [30, 26]), (171, [30, 17]), (28, [30, 23]), (165, [31]), (20, [31, 20]), (26, [31, 25]), (4, [31, 32]), (86, [31, 2]), (112, [31, 3]), (1, [31, 11]), (4, [31, 26]), (92, [31, 27]), (20, [33, 23]), (71, [34]), (18, [34, 2]), (18, [34, 3]), (121, [34, 35]), (46, [36]), (59, [36, 16]), (79, [36, 4]), (125, [36, 5]), (216, [36, 7]), (582, [37]), (73, [37, 25]), (4, [37, 32]), (112, [37, 3]), (67, [37, 5]), (12, [37, 13]), (5, [37, 6]), (28, [37, 7]), (899, [38]), (186, [38, 25]), (3, [38, 32]), (110, [38, 16]), (103, [38, 3]), (336, [38, 35]), (87, [38, 21]), (1, [38, 5]), (9, [38, 26]), (315, [39]), (23, [39, 29]), (53, [39, 25]), (8, [39, 32]), (47, [39, 2]), (32, [39, 40]), (11, [39, 5]), (52, [39, 13]), (1, [39, 18]), (753, [41]), (96, [41, 20]), (38, [41, 42]), (26, [41, 21]), (6, [41, 13]), (147, [41, 6]), (2, [41, 27]), (181, [43]), (10, [43, 20]), (53, [43, 5]), (2, [43, 26]), (31, [43, 6]), (1, [44, 32]), (5, [44, 35]), (3, [45, 29]), (1, [45, 11]), (1, [46, 23]), (943, [47]), (20, [47, 29]), (186, [47, 25]), (4, [47, 32]), (39, [47, 2]), (103, [47, 3]), (364, [47, 35]), (6, [47, 26]), (9, [47, 17]), (22, [47, 18]), (263, [48]), (31, [48, 4]), (26, [48, 5]), (82, [48, 17]), (10, [49, 29]), (2, [49, 13]), (82, [50, 17]), (2, [51, 23]), (5, [52, 23]), (6, [53, 23]), (1, [54, 23]), (32, [55, 56]), (13, [20, 42, 1]), (8, [20, 42, 2]), (1, [20, 42, 23]), (4, [20, 1, 6]), (2, [20, 2, 56]), (10, [20, 16, 11]), (17, [29, 16, 7]), (11, [29, 57, 4]), (1, [20, 3, 11]), (20, [29, 57, 17]), (3, [20, 57, 23]), (30, [20, 35, 11]), (40, [29, 35, 17]), (2, [20, 4, 11]), (1, [29, 21, 17]), (9, [29, 4, 27]), (1, [20, 40, 11]), (1, [20, 11, 26]), (1, [20, 11, 8]), (1, [20, 6, 23]), (2, [42, 1, 2]), (3, [42, 32, 11]), (13, [42, 1, 6]), (5, [42, 2, 56]), (15, [25, 2, 14]), (11, [25, 35, 4]), (4, [25, 58, 11]), (13, [42, 35, 11]), (9, [25, 35, 17]), (29, [25, 35, 7]), (4, [25, 4, 13]), (2, [25, 40, 11]), (2, [1, 2, 4]), (4, [32, 3, 4]), (1, [32, 57, 17]), (1, [1, 21, 26]), (1, [1, 4, 27]), (1, [32, 17, 17]), (2, [32, 17, 7]), (1, [2, 2, 40]), (4, [2, 16, 56]), (3, [2, 2, 14]), (1, [2, 3, 14]), (4, [16, 58, 11]), (1, [2, 58, 23]), (14, [2, 4, 13]), (7, [2, 40, 11]), (2, [2, 56, 26]), (5, [2, 11, 14]), (6, [16, 11, 8]), (1, [2, 13, 26]), (1, [16, 26, 17]), (2, [2, 26, 23]), (26, [2, 13, 7]), (3, [16, 17, 17]), (3, [2, 17, 14]), (1, [2, 23, 27]), (2, [2, 23, 8]), (18, [3, 4, 13]), (11, [3, 40, 11]), (1, [3, 13, 14]), (2, [3, 6, 23]), (1, [3, 23, 27]), (2, [35, 4, 17]), (4, [58, 11, 17]), (2, [35, 11, 14]), (42, [35, 17, 17]), (13, [35, 17, 7]), (4, [35, 17, 8]), (1, [4, 23, 27]), (5, [40, 17, 7]), (10, [11, 13, 7]), (3, [5, 6, 23]), (5, [11, 17, 18]), (4, [11, 17, 14]), (1, [5, 23, 27]), (13, [26, 17, 17])]⟩⟩

def bittt_node_rmmppppmmmmpppmppStage0Input : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (92149) 200000), (mkRat (880161) 1000000)), ((mkRat (113213) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))]

def bittt_node_rmmppppmmmmpppmppStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmppStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage0Facts0
theorem bittt_node_rmmppppmmmmpppmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts0 bittt_node_rmmppppmmmmpppmppStage0SignData1 = some bittt_node_rmmppppmmmmpppmppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmppStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage0Facts1
theorem bittt_node_rmmppppmmmmpppmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts1 bittt_node_rmmppppmmmmpppmppStage0SignData2 = some bittt_node_rmmppppmmmmpppmppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmppStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage0Facts2
theorem bittt_node_rmmppppmmmmpppmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts2 bittt_node_rmmppppmmmmpppmppStage0SignData3 = some bittt_node_rmmppppmmmmpppmppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmppStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage0Facts3
theorem bittt_node_rmmppppmmmmpppmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts3 bittt_node_rmmppppmmmmpppmppStage0SignData4 = some bittt_node_rmmppppmmmmpppmppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmppStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage0Facts4
theorem bittt_node_rmmppppmmmmpppmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts4 bittt_node_rmmppppmmmmpppmppStage0SignData5 = some bittt_node_rmmppppmmmmpppmppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts0 bittt_node_rmmppppmmmmpppmppStage0.signs = some bittt_node_rmmppppmmmmpppmppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmppStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmppStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmppStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmppStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage0Signs4_checked (bittt_node_rmmppppmmmmpppmppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Seeds_checked : bittt_node_rmmppppmmmmpppmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmppStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmppStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmppStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmppStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmppStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmppStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmppStage0Seeds7_checked]

def bittt_node_rmmppppmmmmpppmppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (222427) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (43713) 100000))⟩,
    ⟨28, true, ((mkRat (19805180049) 50000000000))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (159095974003) 1000000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (199254211641) 250000000000))⟩,
    ⟨24, false, ((mkRat (446379) 500000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (117885366469) 200000000000))⟩,
    ⟨37, false, ((mkRat (802868331183) 1000000000000))⟩,
    ⟨38, false, ((mkRat (238206715003) 250000000000))⟩,
    ⟨47, false, ((mkRat (190400930819) 200000000000))⟩,
    ⟨48, false, ((mkRat (392883338663) 500000000000))⟩,
    ⟨78, false, ((mkRat (39567535263) 50000000000))⟩,
    ⟨134, false, ((mkRat (137941339027) 200000000000))⟩,
    ⟨138, false, ((mkRat (171000593783) 200000000000))⟩,
    ⟨147, false, ((mkRat (553490650421) 1000000000000))⟩,
    ⟨358, false, ((mkRat (97114964239) 125000000000))⟩,
    ⟨578, false, ((mkRat (605097982419) 1000000000000))⟩,
    ⟨39, false, ((mkRat (766827) 1000000))⟩,
    ⟨149, false, ((mkRat (367491) 1000000))⟩,
    ⟨17, true, ((mkRat (338347) 1000000))⟩,
    ⟨25, true, ((mkRat (98617) 1000000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨36, true, ((mkRat (183493) 1000000))⟩,
    ⟨134, true, ((mkRat (147847) 500000))⟩,
    ⟨458, true, ((mkRat (1919) 12500))⟩,
    ⟨379, true, ((mkRat (94141) 1000000))⟩,
    ⟨57, true, ((mkRat (29419) 250000))⟩,
    ⟨69, true, ((mkRat (109383) 1000000))⟩,
    ⟨146, true, ((mkRat (153833) 1000000))⟩,
    ⟨456, true, ((mkRat (63169) 500000))⟩,
    ⟨149, true, ((mkRat (24591) 250000))⟩,
    ⟨135, true, ((mkRat (121679) 1000000))⟩,
    ⟨167, true, ((mkRat (8101) 50000))⟩,
    ⟨79, true, ((mkRat (196187) 1000000))⟩,
    ⟨37, true, ((mkRat (369493) 1000000))⟩,
    ⟨39, true, ((mkRat (96469) 250000))⟩,
    ⟨46, true, ((mkRat (156169) 500000))⟩,
    ⟨48, true, ((mkRat (1061) 3125))⟩,
    ⟨134, true, ((mkRat (339833) 1000000))⟩,
    ⟨137, true, ((mkRat (17401) 50000))⟩,
    ⟨147, true, ((mkRat (71091) 250000))⟩,
    ⟨345, true, ((mkRat (156169) 500000))⟩,
    ⟨347, true, ((mkRat (280141) 1000000))⟩,
    ⟨356, true, ((mkRat (103559) 1000000))⟩,
    ⟨35, false, ((mkRat (583811) 1000000))⟩,
    ⟨146, true, ((mkRat (165327) 1000000))⟩,
    ⟨149, true, ((mkRat (117091) 1000000))⟩,
    ⟨39, true, ((mkRat (59247) 125000))⟩,
    ⟨49, false, ((mkRat (616459) 1000000))⟩,
    ⟨69, true, ((mkRat (80553) 500000))⟩,
    ⟨379, true, ((mkRat (52773) 500000))⟩,
    ⟨149, true, ((mkRat (61273) 500000))⟩,
    ⟨134, true, ((mkRat (351327) 1000000))⟩,
    ⟨147, true, ((mkRat (154273) 500000))⟩,
    ⟨347, true, ((mkRat (145773) 500000))⟩,
    ⟨35, true, ((mkRat (209689) 1000000))⟩,
    ⟨57, true, ((mkRat (26859) 200000))⟩,
    ⟨345, true, ((mkRat (2599) 8000))⟩,
    ⟨458, true, ((mkRat (2536) 15625))⟩,
    ⟨379, true, ((mkRat (53731) 500000))⟩,
    ⟨158, true, ((mkRat (34453) 200000))⟩,
    ⟨456, true, ((mkRat (8919) 62500))⟩,
    ⟨459, true, ((mkRat (65721) 500000))⟩,
    ⟨167, true, ((mkRat (167251) 1000000))⟩,
    ⟨79, true, ((mkRat (197983) 1000000))⟩,
    ⟨579, true, ((mkRat (110373) 1000000))⟩,
    ⟨48, true, ((mkRat (21769) 62500))⟩,
    ⟨137, true, ((mkRat (353251) 1000000))⟩,
    ⟨345, true, ((mkRat (339263) 1000000))⟩,
    ⟨347, true, ((mkRat (146731) 500000))⟩,
    ⟨35, false, ((mkRat (278443) 500000))⟩,
    ⟨146, true, ((mkRat (34437) 200000))⟩,
    ⟨568, true, ((mkRat (109633) 500000))⟩,
    ⟨57, true, ((mkRat (26913) 200000))⟩,
    ⟨345, false, ((mkRat (67667) 100000))⟩,
    ⟨567, true, ((mkRat (6053) 50000))⟩,
    ⟨379, true, ((mkRat (108663) 1000000))⟩,
    ⟨368, true, ((mkRat (863) 6250))⟩,
    ⟨46, true, ((mkRat (89823) 250000))⟩,
    ⟨149, true, ((mkRat (7883) 62500))⟩,
    ⟨134, true, ((mkRat (71637) 200000))⟩,
    ⟨147, true, ((mkRat (4877) 15625))⟩,
    ⟨347, true, ((mkRat (294663) 1000000))⟩,
    ⟨357, true, ((mkRat (317619) 1000000))⟩,
    ⟨458, true, ((mkRat (86277) 500000))⟩,
    ⟨379, true, ((mkRat (21773) 200000))⟩,
    ⟨158, true, ((mkRat (86673) 500000))⟩,
    ⟨456, true, ((mkRat (72201) 500000))⟩,
    ⟨459, true, ((mkRat (134467) 1000000))⟩,
    ⟨167, true, ((mkRat (20987) 125000))⟩,
    ⟨79, true, ((mkRat (49543) 250000))⟩,
    ⟨579, true, ((mkRat (55397) 500000))⟩,
    ⟨48, true, ((mkRat (179277) 500000))⟩,
    ⟨137, true, ((mkRat (44237) 125000))⟩,
    ⟨345, true, ((mkRat (340961) 1000000))⟩,
    ⟨347, true, ((mkRat (58973) 200000))⟩,
    ⟨35, false, ((mkRat (138797) 250000))⟩,
    ⟨146, true, ((mkRat (86899) 500000))⟩,
    ⟨57, true, ((mkRat (67297) 500000))⟩,
    ⟨69, true, ((mkRat (42249) 250000))⟩,
    ⟨379, true, ((mkRat (109007) 1000000))⟩,
    ⟨149, true, ((mkRat (63339) 500000))⟩,
    ⟨134, true, ((mkRat (179899) 500000))⟩,
    ⟨147, true, ((mkRat (156339) 500000))⟩,
    ⟨347, true, ((mkRat (295007) 1000000))⟩,
    ⟨458, true, ((mkRat (173367) 1000000))⟩,
    ⟨379, true, ((mkRat (109031) 1000000))⟩,
    ⟨158, true, ((mkRat (174607) 1000000))⟩,
    ⟨456, true, ((mkRat (72301) 500000))⟩,
    ⟨459, true, ((mkRat (135051) 1000000))⟩,
    ⟨167, true, ((mkRat (168047) 1000000))⟩,
    ⟨79, true, ((mkRat (39639) 200000))⟩,
    ⟨579, true, ((mkRat (27747) 250000))⟩,
    ⟨48, true, ((mkRat (359367) 1000000))⟩,
    ⟨137, true, ((mkRat (354047) 1000000))⟩,
    ⟨345, true, ((mkRat (341161) 1000000))⟩,
    ⟨347, true, ((mkRat (295031) 1000000))⟩,
    ⟨35, false, ((mkRat (138747) 250000))⟩,
    ⟨146, true, ((mkRat (174111) 1000000))⟩,
    ⟨568, true, ((mkRat (4509) 20000))⟩,
    ⟨57, true, ((mkRat (134597) 1000000))⟩,
    ⟨379, true, ((mkRat (109061) 1000000))⟩,
    ⟨46, true, ((mkRat (183659) 500000))⟩,
    ⟨149, true, ((mkRat (126763) 1000000))⟩,
    ⟨134, true, ((mkRat (360111) 1000000))⟩,
    ⟨147, true, ((mkRat (312763) 1000000))⟩,
    ⟨347, true, ((mkRat (295061) 1000000))⟩,
    ⟨458, true, ((mkRat (173463) 1000000))⟩,
    ⟨379, true, ((mkRat (54533) 500000))⟩,
    ⟨158, true, ((mkRat (174707) 1000000))⟩,
    ⟨456, true, ((mkRat (1157) 8000))⟩,
    ⟨459, true, ((mkRat (135131) 1000000))⟩,
    ⟨167, true, ((mkRat (168077) 1000000))⟩,
    ⟨79, true, ((mkRat (198199) 1000000))⟩,
    ⟨579, true, ((mkRat (3469) 31250))⟩,
    ⟨48, true, ((mkRat (359463) 1000000))⟩,
    ⟨137, true, ((mkRat (354077) 1000000))⟩,
    ⟨345, true, ((mkRat (5331) 15625))⟩,
    ⟨347, true, ((mkRat (147533) 500000))⟩,
    ⟨35, false, ((mkRat (110993) 200000))⟩,
    ⟨146, true, ((mkRat (87083) 500000))⟩,
    ⟨57, true, ((mkRat (67299) 500000))⟩,
    ⟨69, true, ((mkRat (21293) 125000))⟩,
    ⟨379, true, ((mkRat (109071) 1000000))⟩,
    ⟨149, true, ((mkRat (15847) 125000))⟩,
    ⟨134, true, ((mkRat (180083) 500000))⟩,
    ⟨147, true, ((mkRat (39097) 125000))⟩,
    ⟨347, true, ((mkRat (295071) 1000000))⟩,
    ⟨458, true, ((mkRat (86737) 500000))⟩,
    ⟨379, true, ((mkRat (6817) 62500))⟩,
    ⟨158, true, ((mkRat (174719) 1000000))⟩,
    ⟨456, true, ((mkRat (36157) 250000))⟩,
    ⟨579, true, ((mkRat (111011) 1000000))⟩,
    ⟨48, true, ((mkRat (179737) 500000))⟩,
    ⟨345, true, ((mkRat (341187) 1000000))⟩,
    ⟨35, false, ((mkRat (277481) 500000))⟩,
    ⟨146, true, ((mkRat (5443) 31250))⟩,
    ⟨568, true, ((mkRat (113253) 500000))⟩,
    ⟨46, true, ((mkRat (368451) 1000000))⟩,
    ⟨149, true, ((mkRat (63389) 500000))⟩,
    ⟨134, true, ((mkRat (22511) 62500))⟩,
    ⟨147, true, ((mkRat (156389) 500000))⟩,
    ⟨458, true, ((mkRat (6939) 40000))⟩,
    ⟨158, true, ((mkRat (546) 3125))⟩,
    ⟨459, true, ((mkRat (16893) 125000))⟩,
    ⟨167, true, ((mkRat (168083) 1000000))⟩,
    ⟨48, true, ((mkRat (14379) 40000))⟩,
    ⟨49, true, ((mkRat (40143) 125000))⟩,
    ⟨137, true, ((mkRat (354083) 1000000))⟩,
    ⟨69, true, ((mkRat (34107) 200000))⟩,
    ⟨568, true, ((mkRat (7083) 31250))⟩,
    ⟨46, true, ((mkRat (36861) 100000))⟩,
    ⟨69, true, ((mkRat (170561) 1000000))⟩,
    ⟨568, true, ((mkRat (226677) 1000000))⟩,
    ⟨46, true, ((mkRat (46079) 125000))⟩]
theorem bittt_node_rmmppppmmmmpppmppStage0Records_eq : bittt_node_rmmppppmmmmpppmppStage0Records = bittt_node_rmmppppmmmmpppmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmppStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records (156,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Area_checked :
    bittt_node_rmmppppmmmmpppmppStage0.area.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 2)] bittt_node_rmmppppmmmmpppmppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppStage0Area0_checked, bittt_node_rmmppppmmmmpppmppStage0Area1_checked, bittt_node_rmmppppmmmmpppmppStage0Area2_checked, bittt_node_rmmppppmmmmpppmppStage0Area3_checked, bittt_node_rmmppppmmmmpppmppStage0Area4_checked, bittt_node_rmmppppmmmmpppmppStage0Area5_checked, bittt_node_rmmppppmmmmpppmppStage0Area6_checked, bittt_node_rmmppppmmmmpppmppStage0Area7_checked, bittt_node_rmmppppmmmmpppmppStage0Area8_checked, bittt_node_rmmppppmmmmpppmppStage0Area9_checked, bittt_node_rmmppppmmmmpppmppStage0Area10_checked, bittt_node_rmmppppmmmmpppmppStage0Area11_checked, bittt_node_rmmppppmmmmpppmppStage0Area12_checked, bittt_node_rmmppppmmmmpppmppStage0Area13_checked]

theorem bittt_node_rmmppppmmmmpppmppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors (24,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Factors_checked : bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppStage0Factors0_checked, bittt_node_rmmppppmmmmpppmppStage0Factors1_checked, bittt_node_rmmppppmmmmpppmppStage0Factors2_checked, bittt_node_rmmppppmmmmpppmppStage0Factors3_checked]

def bittt_node_rmmppppmmmmpppmppStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox1 : Box := [((mkRat (222427) 500000), (mkRat (83507) 100000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (463667) 1000000), (mkRat (880161) 1000000)), ((mkRat (453867) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (537141) 1000000), (mkRat (10869) 12500))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0CutData1 = some bittt_node_rmmppppmmmmpppmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox2 : Box := [((mkRat (222427) 500000), (mkRat (83507) 100000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (7493) 12500)), ((mkRat (24697) 62500), (mkRat (412871) 500000)), ((mkRat (254587) 1000000), (mkRat (20301) 31250)), ((mkRat (741993) 1000000), 1), ((mkRat (463667) 1000000), (mkRat (880161) 1000000)), ((mkRat (453867) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (377097) 1000000), (mkRat (845607) 1000000)), ((mkRat (537141) 1000000), (mkRat (10869) 12500))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox1 bittt_node_rmmppppmmmmpppmppStage0CutData2 = some bittt_node_rmmppppmmmmpppmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox3 : Box := [((mkRat (222427) 500000), (mkRat (83507) 100000)), ((mkRat (43713) 100000), (mkRat (83507) 100000)), ((mkRat (111367) 1000000), (mkRat (212751) 1000000)), ((mkRat (111367) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (7493) 12500)), ((mkRat (24697) 62500), (mkRat (412871) 500000)), ((mkRat (254587) 1000000), (mkRat (20301) 31250)), ((mkRat (742299) 1000000), 1), ((mkRat (463667) 1000000), (mkRat (880161) 1000000)), ((mkRat (456403) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (377097) 1000000), (mkRat (845607) 1000000)), ((mkRat (537141) 1000000), (mkRat (10869) 12500))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox2 bittt_node_rmmppppmmmmpppmppStage0CutData3 = some bittt_node_rmmppppmmmmpppmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox4 : Box := [((mkRat (222427) 500000), (mkRat (415999) 500000)), ((mkRat (43713) 100000), (mkRat (83507) 100000)), ((mkRat (111367) 1000000), (mkRat (212751) 1000000)), ((mkRat (111367) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (7493) 12500)), ((mkRat (24697) 62500), (mkRat (412871) 500000)), ((mkRat (254587) 1000000), (mkRat (20301) 31250)), ((mkRat (742299) 1000000), 1), ((mkRat (94173) 200000), (mkRat (439427) 500000)), ((mkRat (456403) 1000000), (mkRat (109879) 125000)), ((mkRat (453073) 500000), 1), ((mkRat (377097) 1000000), (mkRat (845607) 1000000)), ((mkRat (537141) 1000000), (mkRat (10869) 12500))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox3 bittt_node_rmmppppmmmmpppmppStage0CutData4 = some bittt_node_rmmppppmmmmpppmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox5 : Box := [((mkRat (222427) 500000), (mkRat (415999) 500000)), ((mkRat (43713) 100000), (mkRat (83507) 100000)), ((mkRat (111367) 1000000), (mkRat (212751) 1000000)), ((mkRat (111367) 1000000), (mkRat (394971) 1000000)), ((mkRat (118123) 1000000), (mkRat (209057) 1000000)), ((mkRat (56891) 250000), (mkRat (7493) 12500)), ((mkRat (24697) 62500), (mkRat (412871) 500000)), ((mkRat (262479) 1000000), (mkRat (20301) 31250)), ((mkRat (742299) 1000000), 1), ((mkRat (94173) 200000), (mkRat (439427) 500000)), ((mkRat (456403) 1000000), (mkRat (109879) 125000)), ((mkRat (453073) 500000), 1), ((mkRat (377097) 1000000), (mkRat (418693) 500000)), ((mkRat (537141) 1000000), (mkRat (861921) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox4 bittt_node_rmmppppmmmmpppmppStage0CutData5 = some bittt_node_rmmppppmmmmpppmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox6 : Box := [((mkRat (222427) 500000), (mkRat (415999) 500000)), ((mkRat (43713) 100000), (mkRat (83507) 100000)), ((mkRat (111367) 1000000), (mkRat (105367) 500000)), ((mkRat (111367) 1000000), (mkRat (394971) 1000000)), ((mkRat (118123) 1000000), (mkRat (25401) 125000)), ((mkRat (56891) 250000), (mkRat (7493) 12500)), ((mkRat (397863) 1000000), (mkRat (412871) 500000)), ((mkRat (262479) 1000000), (mkRat (20301) 31250)), ((mkRat (742299) 1000000), 1), ((mkRat (94173) 200000), (mkRat (439427) 500000)), ((mkRat (456403) 1000000), (mkRat (109879) 125000)), ((mkRat (453073) 500000), 1), ((mkRat (76427) 200000), (mkRat (418693) 500000)), ((mkRat (273831) 500000), (mkRat (861921) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox5 bittt_node_rmmppppmmmmpppmppStage0CutData6 = some bittt_node_rmmppppmmmmpppmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox7 : Box := [((mkRat (222427) 500000), (mkRat (415999) 500000)), ((mkRat (43713) 100000), (mkRat (415999) 500000)), ((mkRat (111367) 1000000), (mkRat (105367) 500000)), ((mkRat (111367) 1000000), (mkRat (39007) 100000)), ((mkRat (118123) 1000000), (mkRat (25401) 125000)), ((mkRat (56891) 250000), (mkRat (7493) 12500)), ((mkRat (397863) 1000000), (mkRat (164809) 200000)), ((mkRat (262479) 1000000), (mkRat (323489) 500000)), ((mkRat (742299) 1000000), 1), ((mkRat (94173) 200000), (mkRat (439427) 500000)), ((mkRat (456403) 1000000), (mkRat (109879) 125000)), ((mkRat (914263) 1000000), 1), ((mkRat (76427) 200000), (mkRat (418693) 500000)), ((mkRat (273831) 500000), (mkRat (861921) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox6 bittt_node_rmmppppmmmmpppmppStage0CutData7 = some bittt_node_rmmppppmmmmpppmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox8 : Box := [((mkRat (222427) 500000), (mkRat (415999) 500000)), ((mkRat (220657) 500000), (mkRat (415999) 500000)), ((mkRat (111779) 1000000), (mkRat (105367) 500000)), ((mkRat (111367) 1000000), (mkRat (39007) 100000)), ((mkRat (118123) 1000000), (mkRat (25401) 125000)), ((mkRat (56891) 250000), (mkRat (7493) 12500)), ((mkRat (397863) 1000000), (mkRat (164809) 200000)), ((mkRat (262479) 1000000), (mkRat (323489) 500000)), ((mkRat (742299) 1000000), 1), ((mkRat (94173) 200000), (mkRat (878821) 1000000)), ((mkRat (458161) 1000000), (mkRat (439413) 500000)), ((mkRat (914263) 1000000), 1), ((mkRat (76427) 200000), (mkRat (418693) 500000)), ((mkRat (273831) 500000), (mkRat (861921) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox7 bittt_node_rmmppppmmmmpppmppStage0CutData8 = some bittt_node_rmmppppmmmmpppmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox9 : Box := [((mkRat (222427) 500000), (mkRat (415999) 500000)), ((mkRat (220657) 500000), (mkRat (415999) 500000)), ((mkRat (111779) 1000000), (mkRat (105367) 500000)), ((mkRat (111779) 1000000), (mkRat (39007) 100000)), ((mkRat (118123) 1000000), (mkRat (25401) 125000)), ((mkRat (56891) 250000), (mkRat (7493) 12500)), ((mkRat (397863) 1000000), (mkRat (164809) 200000)), ((mkRat (262479) 1000000), (mkRat (323489) 500000)), ((mkRat (373219) 500000), 1), ((mkRat (94173) 200000), (mkRat (175749) 200000)), ((mkRat (461293) 1000000), (mkRat (219689) 250000)), ((mkRat (914263) 1000000), 1), ((mkRat (76427) 200000), (mkRat (418693) 500000)), ((mkRat (273831) 500000), (mkRat (861921) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox8 bittt_node_rmmppppmmmmpppmppStage0CutData9 = some bittt_node_rmmppppmmmmpppmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox10 : Box := [((mkRat (457659) 1000000), (mkRat (82559) 100000)), ((mkRat (220657) 500000), (mkRat (415999) 500000)), ((mkRat (111779) 1000000), (mkRat (105367) 500000)), ((mkRat (111779) 1000000), (mkRat (39007) 100000)), ((mkRat (118123) 1000000), (mkRat (25401) 125000)), ((mkRat (56891) 250000), (mkRat (298299) 500000)), ((mkRat (397863) 1000000), (mkRat (164809) 200000)), ((mkRat (262479) 1000000), (mkRat (323489) 500000)), ((mkRat (373219) 500000), 1), ((mkRat (471941) 1000000), (mkRat (175749) 200000)), ((mkRat (461293) 1000000), (mkRat (219689) 250000)), ((mkRat (914263) 1000000), 1), ((mkRat (76427) 200000), (mkRat (418693) 500000)), ((mkRat (273831) 500000), (mkRat (858389) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox9 bittt_node_rmmppppmmmmpppmppStage0CutData10 = some bittt_node_rmmppppmmmmpppmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox11 : Box := [((mkRat (457659) 1000000), (mkRat (82559) 100000)), ((mkRat (220657) 500000), (mkRat (415999) 500000)), ((mkRat (111779) 1000000), (mkRat (105367) 500000)), ((mkRat (111779) 1000000), (mkRat (39007) 100000)), ((mkRat (29609) 250000), (mkRat (25401) 125000)), ((mkRat (57263) 250000), (mkRat (298299) 500000)), ((mkRat (397863) 1000000), (mkRat (164809) 200000)), ((mkRat (132819) 500000), (mkRat (323489) 500000)), ((mkRat (373219) 500000), 1), ((mkRat (471941) 1000000), (mkRat (175749) 200000)), ((mkRat (461293) 1000000), (mkRat (219689) 250000)), ((mkRat (914263) 1000000), 1), ((mkRat (76427) 200000), (mkRat (417899) 500000)), ((mkRat (110839) 200000), (mkRat (858389) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox10 bittt_node_rmmppppmmmmpppmppStage0CutData11 = some bittt_node_rmmppppmmmmpppmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox12 : Box := [((mkRat (457659) 1000000), (mkRat (82559) 100000)), ((mkRat (220657) 500000), (mkRat (415999) 500000)), ((mkRat (111779) 1000000), (mkRat (105083) 500000)), ((mkRat (111779) 1000000), (mkRat (39007) 100000)), ((mkRat (29609) 250000), (mkRat (40531) 200000)), ((mkRat (57263) 250000), (mkRat (298299) 500000)), ((mkRat (99581) 250000), (mkRat (164809) 200000)), ((mkRat (132819) 500000), (mkRat (323489) 500000)), ((mkRat (373219) 500000), 1), ((mkRat (471941) 1000000), (mkRat (175749) 200000)), ((mkRat (461293) 1000000), (mkRat (219689) 250000)), ((mkRat (183029) 200000), 1), ((mkRat (383091) 1000000), (mkRat (417899) 500000)), ((mkRat (110839) 200000), (mkRat (858389) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox11 bittt_node_rmmppppmmmmpppmppStage0CutData12 = some bittt_node_rmmppppmmmmpppmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppmppStage0CutBox13 : Box := [((mkRat (457659) 1000000), (mkRat (82559) 100000)), ((mkRat (220657) 500000), (mkRat (82559) 100000)), ((mkRat (111779) 1000000), (mkRat (105083) 500000)), ((mkRat (111779) 1000000), (mkRat (97447) 250000)), ((mkRat (29609) 250000), (mkRat (40531) 200000)), ((mkRat (57263) 250000), (mkRat (298299) 500000)), ((mkRat (99581) 250000), (mkRat (411771) 500000)), ((mkRat (132819) 500000), (mkRat (161693) 250000)), ((mkRat (373219) 500000), 1), ((mkRat (471941) 1000000), (mkRat (175749) 200000)), ((mkRat (461293) 1000000), (mkRat (878743) 1000000)), ((mkRat (183029) 200000), 1), ((mkRat (383091) 1000000), (mkRat (417899) 500000)), ((mkRat (110839) 200000), (mkRat (858389) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0CutBox12 bittt_node_rmmppppmmmmpppmppStage0CutData13 = some bittt_node_rmmppppmmmmpppmppStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmppStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData9 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData10 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData11 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData12 ++ (bittt_node_rmmppppmmmmpppmppStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmppStage0CutBox13 = bittt_node_rmmppppmmmmpppmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0Input updates = some bittt_node_rmmppppmmmmpppmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage0Cut12_checked (bittt_node_rmmppppmmmmpppmppStage0Cut13_checked))))))))))))))

theorem bittt_node_rmmppppmmmmpppmppStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmppStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input bittt_node_rmmppppmmmmpppmppStage0Facts5 bittt_node_rmmppppmmmmpppmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmppStage0Factors_checked bittt_node_rmmppppmmmmpppmppStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmppStage0_checked : bittt_node_rmmppppmmmmpppmppStage0.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmppStage0Signs_checked bittt_node_rmmppppmmmmpppmppStage0Area_checked (bittt_node_rmmppppmmmmpppmppStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmppStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmppStage1Input : Box := [((mkRat (457659) 1000000), (mkRat (82559) 100000)), ((mkRat (220657) 500000), (mkRat (82559) 100000)), ((mkRat (111779) 1000000), (mkRat (105083) 500000)), ((mkRat (111779) 1000000), (mkRat (97447) 250000)), ((mkRat (29609) 250000), (mkRat (40531) 200000)), ((mkRat (57263) 250000), (mkRat (298299) 500000)), ((mkRat (99581) 250000), (mkRat (411771) 500000)), ((mkRat (132819) 500000), (mkRat (161693) 250000)), ((mkRat (373219) 500000), 1), ((mkRat (471941) 1000000), (mkRat (175749) 200000)), ((mkRat (461293) 1000000), (mkRat (878743) 1000000)), ((mkRat (183029) 200000), 1), ((mkRat (383091) 1000000), (mkRat (417899) 500000)), ((mkRat (110839) 200000), (mkRat (858389) 1000000))]

def bittt_node_rmmppppmmmmpppmppStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmppStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage1Facts0
theorem bittt_node_rmmppppmmmmpppmppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts0 bittt_node_rmmppppmmmmpppmppStage1SignData1 = some bittt_node_rmmppppmmmmpppmppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmppStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage1Facts1
theorem bittt_node_rmmppppmmmmpppmppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts1 bittt_node_rmmppppmmmmpppmppStage1SignData2 = some bittt_node_rmmppppmmmmpppmppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmppStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage1Facts2
theorem bittt_node_rmmppppmmmmpppmppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts2 bittt_node_rmmppppmmmmpppmppStage1SignData3 = some bittt_node_rmmppppmmmmpppmppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmppStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage1Facts3
theorem bittt_node_rmmppppmmmmpppmppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts3 bittt_node_rmmppppmmmmpppmppStage1SignData4 = some bittt_node_rmmppppmmmmpppmppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmppStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmppStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppStage1Facts4
theorem bittt_node_rmmppppmmmmpppmppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts4 bittt_node_rmmppppmmmmpppmppStage1SignData5 = some bittt_node_rmmppppmmmmpppmppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts0 bittt_node_rmmppppmmmmpppmppStage1.signs = some bittt_node_rmmppppmmmmpppmppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmppStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmppStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmppStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmppStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppStage1Signs4_checked (bittt_node_rmmppppmmmmpppmppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.area.seeds (64,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Seeds_checked : bittt_node_rmmppppmmmmpppmppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmppStage1Seeds8_checked]

def bittt_node_rmmppppmmmmpppmppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (457659) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (220657) 500000))⟩,
    ⟨27, true, ((mkRat (104137085237) 500000000000))⟩,
    ⟨28, true, ((mkRat (40386630053) 100000000000))⟩,
    ⟨34, true, ((mkRat (114759976899) 125000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (365231549331) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (430259827) 2500000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (111561755879) 500000000000))⟩,
    ⟨235, true, ((mkRat (21916002137) 200000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (6815988481) 10000000000))⟩,
    ⟨13, false, ((mkRat (82559) 100000))⟩,
    ⟨24, false, ((mkRat (82559) 100000))⟩,
    ⟨34, false, ((mkRat (987505455159) 1000000000000))⟩,
    ⟨37, false, ((mkRat (397654453399) 500000000000))⟩,
    ⟨38, false, ((mkRat (948437129753) 1000000000000))⟩,
    ⟨47, false, ((mkRat (947246906961) 1000000000000))⟩,
    ⟨48, false, ((mkRat (155289801409) 200000000000))⟩,
    ⟨78, false, ((mkRat (782296920287) 1000000000000))⟩,
    ⟨134, false, ((mkRat (4232255459) 6250000000))⟩,
    ⟨137, false, ((mkRat (383483) 500000))⟩,
    ⟨138, false, ((mkRat (21157015721) 25000000000))⟩,
    ⟨147, false, ((mkRat (270372286161) 500000000000))⟩,
    ⟨358, false, ((mkRat (768803485483) 1000000000000))⟩,
    ⟨578, false, ((mkRat (596363808799) 1000000000000))⟩,
    ⟨39, false, ((mkRat (381219) 500000))⟩,
    ⟨149, false, ((mkRat (70949) 200000))⟩,
    ⟨17, true, ((mkRat (347909) 1000000))⟩,
    ⟨25, true, ((mkRat (6327) 62500))⟩,
    ⟨35, true, ((mkRat (39491) 200000))⟩,
    ⟨36, true, ((mkRat (188941) 1000000))⟩,
    ⟨134, true, ((mkRat (297801) 1000000))⟩,
    ⟨379, true, ((mkRat (97523) 1000000))⟩,
    ⟨135, true, ((mkRat (135149) 1000000))⟩,
    ⟨158, true, ((mkRat (1689) 10000))⟩,
    ⟨57, true, ((mkRat (7619) 62500))⟩,
    ⟨69, true, ((mkRat (55981) 500000))⟩,
    ⟨146, true, ((mkRat (156659) 1000000))⟩,
    ⟨456, true, ((mkRat (128033) 1000000))⟩,
    ⟨149, true, ((mkRat (99503) 1000000))⟩,
    ⟨458, true, ((mkRat (31479) 200000))⟩,
    ⟨135, true, ((mkRat (34757) 250000))⟩,
    ⟨459, true, ((mkRat (115437) 1000000))⟩,
    ⟨167, true, ((mkRat (83053) 500000))⟩,
    ⟨79, true, ((mkRat (40467) 200000))⟩,
    ⟨12, true, ((mkRat (4488) 15625))⟩,
    ⟨37, true, ((mkRat (374941) 1000000))⟩,
    ⟨39, true, ((mkRat (393903) 1000000))⟩,
    ⟨46, true, ((mkRat (314033) 1000000))⟩,
    ⟨48, true, ((mkRat (68679) 200000))⟩,
    ⟨49, true, ((mkRat (301437) 1000000))⟩,
    ⟨78, true, ((mkRat (77667) 200000))⟩,
    ⟨134, true, ((mkRat (342659) 1000000))⟩,
    ⟨137, true, ((mkRat (176053) 500000))⟩,
    ⟨147, true, ((mkRat (285503) 1000000))⟩,
    ⟨347, true, ((mkRat (283523) 1000000))⟩,
    ⟨356, true, ((mkRat (10609) 100000))⟩,
    ⟨457, true, ((mkRat (2207) 6250))⟩,
    ⟨459, true, ((mkRat (25931) 200000))⟩,
    ⟨146, true, ((mkRat (83963) 500000))⟩,
    ⟨149, true, ((mkRat (2937) 25000))⟩,
    ⟨678, true, ((mkRat (2016) 15625))⟩,
    ⟨567, true, ((mkRat (119593) 1000000))⟩,
    ⟨29, true, ((mkRat (261933) 1000000))⟩,
    ⟨39, true, ((mkRat (482579) 1000000))⟩,
    ⟨49, false, ((mkRat (151357) 250000))⟩,
    ⟨69, true, ((mkRat (163003) 1000000))⟩,
    ⟨379, true, ((mkRat (54659) 500000))⟩,
    ⟨149, true, ((mkRat (77) 625))⟩,
    ⟨49, true, ((mkRat (63131) 200000))⟩,
    ⟨134, true, ((mkRat (176963) 500000))⟩,
    ⟨147, true, ((mkRat (773) 2500))⟩,
    ⟨347, true, ((mkRat (147659) 500000))⟩,
    ⟨27, true, ((mkRat (116459) 500000))⟩,
    ⟨25, true, ((mkRat (54013) 500000))⟩,
    ⟨35, true, ((mkRat (43031) 200000))⟩,
    ⟨249, true, ((mkRat (56441) 500000))⟩,
    ⟨379, true, ((mkRat (111347) 1000000))⟩,
    ⟨158, true, ((mkRat (89531) 500000))⟩,
    ⟨458, true, ((mkRat (2748) 15625))⟩,
    ⟨456, true, ((mkRat (7429) 50000))⟩,
    ⟨459, true, ((mkRat (135987) 1000000))⟩,
    ⟨167, true, ((mkRat (2678) 15625))⟩,
    ⟨579, true, ((mkRat (115103) 1000000))⟩,
    ⟨12, true, ((mkRat (147013) 500000))⟩,
    ⟨48, true, ((mkRat (22617) 62500))⟩,
    ⟨49, true, ((mkRat (321987) 1000000))⟩,
    ⟨137, true, ((mkRat (22337) 62500))⟩,
    ⟨347, true, ((mkRat (297347) 1000000))⟩,
    ⟨459, true, ((mkRat (17881) 125000))⟩,
    ⟨146, true, ((mkRat (87437) 500000))⟩,
    ⟨568, true, ((mkRat (13843) 62500))⟩,
    ⟨345, false, ((mkRat (334919) 500000))⟩,
    ⟨567, true, ((mkRat (121571) 1000000))⟩,
    ⟨29, true, ((mkRat (69817) 250000))⟩,
    ⟨379, true, ((mkRat (22521) 200000))⟩,
    ⟨368, true, ((mkRat (140543) 1000000))⟩,
    ⟨46, true, ((mkRat (367803) 1000000))⟩,
    ⟨149, true, ((mkRat (25343) 200000))⟩,
    ⟨49, true, ((mkRat (41131) 125000))⟩,
    ⟨134, true, ((mkRat (180437) 500000))⟩,
    ⟨147, true, ((mkRat (62543) 200000))⟩,
    ⟨347, true, ((mkRat (59721) 200000))⟩,
    ⟨357, true, ((mkRat (320661) 1000000))⟩,
    ⟨25, true, ((mkRat (3459) 31250))⟩,
    ⟨249, true, ((mkRat (28977) 250000))⟩,
    ⟨379, true, ((mkRat (112821) 1000000))⟩,
    ⟨158, true, ((mkRat (5677) 31250))⟩,
    ⟨458, true, ((mkRat (89883) 500000))⟩,
    ⟨167, true, ((mkRat (86023) 500000))⟩,
    ⟨579, true, ((mkRat (115761) 1000000))⟩,
    ⟨12, true, ((mkRat (18543) 62500))⟩,
    ⟨48, true, ((mkRat (182883) 500000))⟩,
    ⟨137, true, ((mkRat (179023) 500000))⟩,
    ⟨347, true, ((mkRat (298821) 1000000))⟩,
    ⟨459, true, ((mkRat (18343) 125000))⟩,
    ⟨146, true, ((mkRat (176521) 1000000))⟩,
    ⟨29, true, ((mkRat (139863) 500000))⟩,
    ⟨69, true, ((mkRat (172251) 1000000))⟩,
    ⟨379, true, ((mkRat (112971) 1000000))⟩,
    ⟨149, true, ((mkRat (127263) 1000000))⟩,
    ⟨49, true, ((mkRat (41593) 125000))⟩,
    ⟨134, true, ((mkRat (362521) 1000000))⟩,
    ⟨147, true, ((mkRat (313263) 1000000))⟩,
    ⟨347, true, ((mkRat (298971) 1000000))⟩,
    ⟨25, true, ((mkRat (110759) 1000000))⟩,
    ⟨249, true, ((mkRat (116743) 1000000))⟩,
    ⟨379, true, ((mkRat (112997) 1000000))⟩,
    ⟨158, true, ((mkRat (45553) 250000))⟩,
    ⟨458, true, ((mkRat (2822) 15625))⟩,
    ⟨167, true, ((mkRat (172201) 1000000))⟩,
    ⟨579, true, ((mkRat (3621) 31250))⟩,
    ⟨12, true, ((mkRat (296759) 1000000))⟩,
    ⟨48, true, ((mkRat (22913) 62500))⟩,
    ⟨137, true, ((mkRat (358201) 1000000))⟩,
    ⟨347, true, ((mkRat (298997) 1000000))⟩,
    ⟨459, true, ((mkRat (36981) 250000))⟩,
    ⟨146, true, ((mkRat (44211) 250000))⟩,
    ⟨568, true, ((mkRat (114389) 500000))⟩,
    ⟨29, true, ((mkRat (139869) 500000))⟩,
    ⟨379, true, ((mkRat (28257) 250000))⟩,
    ⟨46, true, ((mkRat (9407) 25000))⟩,
    ⟨149, true, ((mkRat (31837) 250000))⟩,
    ⟨49, true, ((mkRat (83481) 250000))⟩,
    ⟨134, true, ((mkRat (90711) 250000))⟩,
    ⟨147, true, ((mkRat (78337) 250000))⟩,
    ⟨347, true, ((mkRat (74757) 250000))⟩,
    ⟨25, true, ((mkRat (110761) 1000000))⟩,
    ⟨249, true, ((mkRat (11701) 100000))⟩,
    ⟨379, true, ((mkRat (113033) 1000000))⟩,
    ⟨158, true, ((mkRat (18233) 100000))⟩,
    ⟨458, true, ((mkRat (90393) 500000))⟩,
    ⟨167, true, ((mkRat (21529) 125000))⟩,
    ⟨579, true, ((mkRat (14487) 125000))⟩,
    ⟨48, true, ((mkRat (183393) 500000))⟩,
    ⟨137, true, ((mkRat (44779) 125000))⟩,
    ⟨347, true, ((mkRat (299033) 1000000))⟩,
    ⟨459, true, ((mkRat (74143) 500000))⟩,
    ⟨146, true, ((mkRat (88451) 500000))⟩,
    ⟨69, true, ((mkRat (173709) 1000000))⟩,
    ⟨379, true, ((mkRat (113039) 1000000))⟩,
    ⟨149, true, ((mkRat (63681) 500000))⟩,
    ⟨49, true, ((mkRat (167143) 500000))⟩,
    ⟨134, true, ((mkRat (181451) 500000))⟩,
    ⟨147, true, ((mkRat (156681) 500000))⟩,
    ⟨347, true, ((mkRat (299039) 1000000))⟩,
    ⟨249, true, ((mkRat (29273) 250000))⟩,
    ⟨379, true, ((mkRat (1413) 12500))⟩,
    ⟨158, true, ((mkRat (36471) 200000))⟩,
    ⟨458, true, ((mkRat (90411) 500000))⟩,
    ⟨579, true, ((mkRat (115901) 1000000))⟩,
    ⟨48, true, ((mkRat (183411) 500000))⟩,
    ⟨347, true, ((mkRat (1869) 6250))⟩,
    ⟨459, true, ((mkRat (29679) 200000))⟩,
    ⟨457, true, ((mkRat (369283) 1000000))⟩,
    ⟨146, true, ((mkRat (11057) 62500))⟩,
    ⟨568, true, ((mkRat (229927) 1000000))⟩,
    ⟨46, true, ((mkRat (377543) 1000000))⟩,
    ⟨149, true, ((mkRat (31841) 250000))⟩,
    ⟨49, true, ((mkRat (66879) 200000))⟩,
    ⟨134, true, ((mkRat (11341) 31250))⟩,
    ⟨147, true, ((mkRat (78341) 250000))⟩,
    ⟨249, true, ((mkRat (29279) 250000))⟩,
    ⟨458, true, ((mkRat (180829) 1000000))⟩,
    ⟨456, true, ((mkRat (152877) 1000000))⟩,
    ⟨48, true, ((mkRat (366829) 1000000))⟩,
    ⟨345, true, ((mkRat (351967) 1000000))⟩,
    ⟨459, true, ((mkRat (148427) 1000000))⟩,
    ⟨35, false, ((mkRat (542539) 1000000))⟩,
    ⟨146, true, ((mkRat (88457) 500000))⟩,
    ⟨69, true, ((mkRat (86963) 500000))⟩,
    ⟨49, true, ((mkRat (334427) 1000000))⟩,
    ⟨134, true, ((mkRat (181457) 500000))⟩,
    ⟨249, true, ((mkRat (29281) 250000))⟩,
    ⟨458, true, ((mkRat (180831) 1000000))⟩,
    ⟨48, true, ((mkRat (366831) 1000000))⟩,
    ⟨459, true, ((mkRat (148437) 1000000))⟩,
    ⟨568, true, ((mkRat (230099) 1000000))⟩,
    ⟨46, true, ((mkRat (377729) 1000000))⟩,
    ⟨49, true, ((mkRat (334437) 1000000))⟩,
    ⟨249, true, ((mkRat (58563) 500000))⟩,
    ⟨459, true, ((mkRat (3711) 25000))⟩,
    ⟨69, true, ((mkRat (86979) 500000))⟩,
    ⟨49, true, ((mkRat (8361) 25000))⟩,
    ⟨568, true, ((mkRat (57531) 250000))⟩,
    ⟨46, true, ((mkRat (75551) 200000))⟩]
theorem bittt_node_rmmppppmmmmpppmppStage1Records_eq : bittt_node_rmmppppmmmmpppmppStage1Records = bittt_node_rmmppppmmmmpppmppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmppStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records (180,1) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Area_checked :
    bittt_node_rmmppppmmmmpppmppStage1.area.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 1)] bittt_node_rmmppppmmmmpppmppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppStage1Area0_checked, bittt_node_rmmppppmmmmpppmppStage1Area1_checked, bittt_node_rmmppppmmmmpppmppStage1Area2_checked, bittt_node_rmmppppmmmmpppmppStage1Area3_checked, bittt_node_rmmppppmmmmpppmppStage1Area4_checked, bittt_node_rmmppppmmmmpppmppStage1Area5_checked, bittt_node_rmmppppmmmmpppmppStage1Area6_checked, bittt_node_rmmppppmmmmpppmppStage1Area7_checked, bittt_node_rmmppppmmmmpppmppStage1Area8_checked, bittt_node_rmmppppmmmmpppmppStage1Area9_checked, bittt_node_rmmppppmmmmpppmppStage1Area10_checked, bittt_node_rmmppppmmmmpppmppStage1Area11_checked, bittt_node_rmmppppmmmmpppmppStage1Area12_checked, bittt_node_rmmppppmmmmpppmppStage1Area13_checked, bittt_node_rmmppppmmmmpppmppStage1Area14_checked, bittt_node_rmmppppmmmmpppmppStage1Area15_checked]

theorem bittt_node_rmmppppmmmmpppmppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Factors_checked : bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppStage1Factors0_checked, bittt_node_rmmppppmmmmpppmppStage1Factors1_checked, bittt_node_rmmppppmmmmpppmppStage1Factors2_checked, bittt_node_rmmppppmmmmpppmppStage1Factors3_checked]

def bittt_node_rmmppppmmmmpppmppStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox1 : Box := [((mkRat (457659) 1000000), (mkRat (82559) 100000)), ((mkRat (442507) 1000000), (mkRat (82559) 100000)), ((mkRat (56323) 500000), (mkRat (105083) 500000)), ((mkRat (56323) 500000), (mkRat (97447) 250000)), ((mkRat (29609) 250000), (mkRat (40531) 200000)), ((mkRat (57263) 250000), (mkRat (298299) 500000)), ((mkRat (99581) 250000), (mkRat (411771) 500000)), ((mkRat (132819) 500000), (mkRat (161693) 250000)), ((mkRat (746753) 1000000), 1), ((mkRat (471941) 1000000), (mkRat (175749) 200000)), ((mkRat (117281) 250000), (mkRat (878743) 1000000)), ((mkRat (183029) 200000), 1), ((mkRat (383091) 1000000), (mkRat (417899) 500000)), ((mkRat (110839) 200000), (mkRat (858389) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1CutData1 = some bittt_node_rmmppppmmmmpppmppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox2 : Box := [((mkRat (458907) 1000000), (mkRat (411889) 500000)), ((mkRat (442507) 1000000), (mkRat (82559) 100000)), ((mkRat (56323) 500000), (mkRat (105083) 500000)), ((mkRat (56323) 500000), (mkRat (97447) 250000)), ((mkRat (29609) 250000), (mkRat (40531) 200000)), ((mkRat (57263) 250000), (mkRat (148239) 250000)), ((mkRat (99581) 250000), (mkRat (411771) 500000)), ((mkRat (132819) 500000), (mkRat (161693) 250000)), ((mkRat (746753) 1000000), 1), ((mkRat (471941) 1000000), (mkRat (109823) 125000)), ((mkRat (117281) 250000), (mkRat (439303) 500000)), ((mkRat (183029) 200000), 1), ((mkRat (383091) 1000000), (mkRat (417899) 500000)), ((mkRat (110839) 200000), (mkRat (858389) 1000000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox1 bittt_node_rmmppppmmmmpppmppStage1CutData2 = some bittt_node_rmmppppmmmmpppmppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox3 : Box := [((mkRat (458907) 1000000), (mkRat (411889) 500000)), ((mkRat (442507) 1000000), (mkRat (82559) 100000)), ((mkRat (56323) 500000), (mkRat (105083) 500000)), ((mkRat (56323) 500000), (mkRat (97447) 250000)), ((mkRat (118801) 1000000), (mkRat (40531) 200000)), ((mkRat (229591) 1000000), (mkRat (148239) 250000)), ((mkRat (99581) 250000), (mkRat (411771) 500000)), ((mkRat (132819) 500000), (mkRat (161693) 250000)), ((mkRat (746753) 1000000), 1), ((mkRat (476387) 1000000), (mkRat (109823) 125000)), ((mkRat (117281) 250000), (mkRat (439303) 500000)), ((mkRat (183029) 200000), 1), ((mkRat (383091) 1000000), (mkRat (834789) 1000000)), ((mkRat (110839) 200000), (mkRat (85819) 100000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox2 bittt_node_rmmppppmmmmpppmppStage1CutData3 = some bittt_node_rmmppppmmmmpppmppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox4 : Box := [((mkRat (458907) 1000000), (mkRat (411889) 500000)), ((mkRat (442507) 1000000), (mkRat (82559) 100000)), ((mkRat (56323) 500000), (mkRat (105083) 500000)), ((mkRat (56323) 500000), (mkRat (97447) 250000)), ((mkRat (118801) 1000000), (mkRat (40531) 200000)), ((mkRat (229591) 1000000), (mkRat (585131) 1000000)), ((mkRat (203901) 500000), (mkRat (411771) 500000)), ((mkRat (133373) 500000), (mkRat (161693) 250000)), ((mkRat (746753) 1000000), 1), ((mkRat (476387) 1000000), (mkRat (109823) 125000)), ((mkRat (117281) 250000), (mkRat (439303) 500000)), ((mkRat (183029) 200000), 1), ((mkRat (99341) 250000), (mkRat (834789) 1000000)), ((mkRat (558603) 1000000), (mkRat (85819) 100000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox3 bittt_node_rmmppppmmmmpppmppStage1CutData4 = some bittt_node_rmmppppmmmmpppmppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox5 : Box := [((mkRat (458907) 1000000), (mkRat (411889) 500000)), ((mkRat (442507) 1000000), (mkRat (82559) 100000)), ((mkRat (56323) 500000), (mkRat (6553) 31250)), ((mkRat (56323) 500000), (mkRat (97447) 250000)), ((mkRat (118801) 1000000), (mkRat (201901) 1000000)), ((mkRat (229591) 1000000), (mkRat (585131) 1000000)), ((mkRat (203901) 500000), (mkRat (164107) 200000)), ((mkRat (133373) 500000), (mkRat (645197) 1000000)), ((mkRat (746753) 1000000), 1), ((mkRat (476387) 1000000), (mkRat (109823) 125000)), ((mkRat (117281) 250000), (mkRat (439303) 500000)), ((mkRat (916319) 1000000), 1), ((mkRat (99341) 250000), (mkRat (834789) 1000000)), ((mkRat (558603) 1000000), (mkRat (85819) 100000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox4 bittt_node_rmmppppmmmmpppmppStage1CutData5 = some bittt_node_rmmppppmmmmpppmppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox6 : Box := [((mkRat (458907) 1000000), (mkRat (411889) 500000)), ((mkRat (443499) 1000000), (mkRat (411889) 500000)), ((mkRat (56447) 500000), (mkRat (6553) 31250)), ((mkRat (56323) 500000), (mkRat (389191) 1000000)), ((mkRat (118801) 1000000), (mkRat (201901) 1000000)), ((mkRat (229591) 1000000), (mkRat (585131) 1000000)), ((mkRat (203901) 500000), (mkRat (164107) 200000)), ((mkRat (133373) 500000), (mkRat (645197) 1000000)), ((mkRat (746753) 1000000), 1), ((mkRat (476387) 1000000), (mkRat (109823) 125000)), ((mkRat (117281) 250000), (mkRat (878581) 1000000)), ((mkRat (916319) 1000000), 1), ((mkRat (99341) 250000), (mkRat (834789) 1000000)), ((mkRat (558603) 1000000), (mkRat (85819) 100000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox5 bittt_node_rmmppppmmmmpppmppStage1CutData6 = some bittt_node_rmmppppmmmmpppmppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox7 : Box := [((mkRat (458907) 1000000), (mkRat (411889) 500000)), ((mkRat (443499) 1000000), (mkRat (411889) 500000)), ((mkRat (56447) 500000), (mkRat (6553) 31250)), ((mkRat (56447) 500000), (mkRat (389191) 1000000)), ((mkRat (118801) 1000000), (mkRat (201901) 1000000)), ((mkRat (229591) 1000000), (mkRat (585131) 1000000)), ((mkRat (203901) 500000), (mkRat (164107) 200000)), ((mkRat (133373) 500000), (mkRat (645197) 1000000)), ((mkRat (747663) 1000000), 1), ((mkRat (476387) 1000000), (mkRat (175707) 200000)), ((mkRat (9401) 20000), (mkRat (878541) 1000000)), ((mkRat (916319) 1000000), 1), ((mkRat (99341) 250000), (mkRat (834789) 1000000)), ((mkRat (558603) 1000000), (mkRat (85819) 100000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox6 bittt_node_rmmppppmmmmpppmppStage1CutData7 = some bittt_node_rmmppppmmmmpppmppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox8 : Box := [((mkRat (460621) 1000000), (mkRat (820601) 1000000)), ((mkRat (443499) 1000000), (mkRat (411889) 500000)), ((mkRat (56447) 500000), (mkRat (6553) 31250)), ((mkRat (56447) 500000), (mkRat (389191) 1000000)), ((mkRat (118801) 1000000), (mkRat (201901) 1000000)), ((mkRat (229591) 1000000), (mkRat (585131) 1000000)), ((mkRat (203901) 500000), (mkRat (164107) 200000)), ((mkRat (133373) 500000), (mkRat (645197) 1000000)), ((mkRat (747663) 1000000), 1), ((mkRat (95357) 200000), (mkRat (175707) 200000)), ((mkRat (9401) 20000), (mkRat (878541) 1000000)), ((mkRat (916319) 1000000), 1), ((mkRat (99341) 250000), (mkRat (834141) 1000000)), ((mkRat (558603) 1000000), (mkRat (171243) 200000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox7 bittt_node_rmmppppmmmmpppmppStage1CutData8 = some bittt_node_rmmppppmmmmpppmppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox9 : Box := [((mkRat (460621) 1000000), (mkRat (820601) 1000000)), ((mkRat (443499) 1000000), (mkRat (411889) 500000)), ((mkRat (56447) 500000), (mkRat (6553) 31250)), ((mkRat (56447) 500000), (mkRat (389191) 1000000)), ((mkRat (118919) 1000000), (mkRat (201901) 1000000)), ((mkRat (229889) 1000000), (mkRat (584877) 1000000)), ((mkRat (203901) 500000), (mkRat (164107) 200000)), ((mkRat (134149) 500000), (mkRat (645197) 1000000)), ((mkRat (747663) 1000000), 1), ((mkRat (95357) 200000), (mkRat (175707) 200000)), ((mkRat (9401) 20000), (mkRat (878541) 1000000)), ((mkRat (916319) 1000000), 1), ((mkRat (99341) 250000), (mkRat (834141) 1000000)), ((mkRat (560043) 1000000), (mkRat (171243) 200000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox8 bittt_node_rmmppppmmmmpppmppStage1CutData9 = some bittt_node_rmmppppmmmmpppmppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox10 : Box := [((mkRat (460621) 1000000), (mkRat (820601) 1000000)), ((mkRat (443499) 1000000), (mkRat (411889) 500000)), ((mkRat (56447) 500000), (mkRat (52381) 250000)), ((mkRat (56447) 500000), (mkRat (389191) 1000000)), ((mkRat (118919) 1000000), (mkRat (201663) 1000000)), ((mkRat (229889) 1000000), (mkRat (584877) 1000000)), ((mkRat (102011) 250000), (mkRat (164107) 200000)), ((mkRat (134149) 500000), (mkRat (645197) 1000000)), ((mkRat (747663) 1000000), 1), ((mkRat (95357) 200000), (mkRat (175707) 200000)), ((mkRat (9401) 20000), (mkRat (878541) 1000000)), ((mkRat (91669) 100000), 1), ((mkRat (79533) 200000), (mkRat (834141) 1000000)), ((mkRat (560043) 1000000), (mkRat (171243) 200000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox9 bittt_node_rmmppppmmmmpppmppStage1CutData10 = some bittt_node_rmmppppmmmmpppmppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox11 : Box := [((mkRat (460621) 1000000), (mkRat (820601) 1000000)), ((mkRat (443863) 1000000), (mkRat (820601) 1000000)), ((mkRat (56447) 500000), (mkRat (52381) 250000)), ((mkRat (56447) 500000), (mkRat (389021) 1000000)), ((mkRat (118919) 1000000), (mkRat (201663) 1000000)), ((mkRat (229889) 1000000), (mkRat (584877) 1000000)), ((mkRat (102011) 250000), (mkRat (164059) 200000)), ((mkRat (134149) 500000), (mkRat (322541) 500000)), ((mkRat (747663) 1000000), 1), ((mkRat (95357) 200000), (mkRat (175707) 200000)), ((mkRat (9401) 20000), (mkRat (878541) 1000000)), ((mkRat (91669) 100000), 1), ((mkRat (79533) 200000), (mkRat (834141) 1000000)), ((mkRat (560043) 1000000), (mkRat (171243) 200000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox10 bittt_node_rmmppppmmmmpppmppStage1CutData11 = some bittt_node_rmmppppmmmmpppmppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox12 : Box := [((mkRat (460621) 1000000), (mkRat (820601) 1000000)), ((mkRat (443863) 1000000), (mkRat (820601) 1000000)), ((mkRat (113331) 1000000), (mkRat (52381) 250000)), ((mkRat (113331) 1000000), (mkRat (389021) 1000000)), ((mkRat (118919) 1000000), (mkRat (201663) 1000000)), ((mkRat (229889) 1000000), (mkRat (584877) 1000000)), ((mkRat (102011) 250000), (mkRat (164059) 200000)), ((mkRat (134149) 500000), (mkRat (322541) 500000)), ((mkRat (373913) 500000), 1), ((mkRat (95357) 200000), (mkRat (175707) 200000)), ((mkRat (470319) 1000000), (mkRat (13726) 15625)), ((mkRat (91669) 100000), 1), ((mkRat (79533) 200000), (mkRat (834141) 1000000)), ((mkRat (560043) 1000000), (mkRat (171243) 200000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox11 bittt_node_rmmppppmmmmpppmppStage1CutData12 = some bittt_node_rmmppppmmmmpppmppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox13 : Box := [((mkRat (92233) 200000), (mkRat (205063) 250000)), ((mkRat (443863) 1000000), (mkRat (820601) 1000000)), ((mkRat (113331) 1000000), (mkRat (52381) 250000)), ((mkRat (113331) 1000000), (mkRat (389021) 1000000)), ((mkRat (118919) 1000000), (mkRat (201663) 1000000)), ((mkRat (229889) 1000000), (mkRat (584877) 1000000)), ((mkRat (102011) 250000), (mkRat (164059) 200000)), ((mkRat (134149) 500000), (mkRat (322541) 500000)), ((mkRat (373913) 500000), 1), ((mkRat (477271) 1000000), (mkRat (878453) 1000000)), ((mkRat (470319) 1000000), (mkRat (13726) 15625)), ((mkRat (91669) 100000), 1), ((mkRat (79533) 200000), (mkRat (834141) 1000000)), ((mkRat (560043) 1000000), (mkRat (107017) 125000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox12 bittt_node_rmmppppmmmmpppmppStage1CutData13 = some bittt_node_rmmppppmmmmpppmppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData14 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox14 : Box := [((mkRat (92233) 200000), (mkRat (205063) 250000)), ((mkRat (443863) 1000000), (mkRat (820601) 1000000)), ((mkRat (113331) 1000000), (mkRat (52381) 250000)), ((mkRat (113331) 1000000), (mkRat (389021) 1000000)), ((mkRat (119053) 1000000), (mkRat (201663) 1000000)), ((mkRat (2301) 10000), (mkRat (584877) 1000000)), ((mkRat (102011) 250000), (mkRat (164059) 200000)), ((mkRat (134419) 500000), (mkRat (322541) 500000)), ((mkRat (373913) 500000), 1), ((mkRat (477271) 1000000), (mkRat (878453) 1000000)), ((mkRat (470319) 1000000), (mkRat (13726) 15625)), ((mkRat (91669) 100000), 1), ((mkRat (79533) 200000), (mkRat (833883) 1000000)), ((mkRat (560569) 1000000), (mkRat (107017) 125000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox13 bittt_node_rmmppppmmmmpppmppStage1CutData14 = some bittt_node_rmmppppmmmmpppmppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData15 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox15 : Box := [((mkRat (92233) 200000), (mkRat (205063) 250000)), ((mkRat (443863) 1000000), (mkRat (820601) 1000000)), ((mkRat (113331) 1000000), (mkRat (209349) 1000000)), ((mkRat (113331) 1000000), (mkRat (389021) 1000000)), ((mkRat (119053) 1000000), (mkRat (20129) 100000)), ((mkRat (2301) 10000), (mkRat (584793) 1000000)), ((mkRat (204111) 500000), (mkRat (164059) 200000)), ((mkRat (134419) 500000), (mkRat (322541) 500000)), ((mkRat (373913) 500000), 1), ((mkRat (477271) 1000000), (mkRat (878453) 1000000)), ((mkRat (470319) 1000000), (mkRat (13726) 15625)), ((mkRat (91669) 100000), 1), ((mkRat (397969) 1000000), (mkRat (833883) 1000000)), ((mkRat (560569) 1000000), (mkRat (107017) 125000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox14 bittt_node_rmmppppmmmmpppmppStage1CutData15 = some bittt_node_rmmppppmmmmpppmppStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData16 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmmpppmppStage1CutBox16 : Box := [((mkRat (92233) 200000), (mkRat (205063) 250000)), ((mkRat (443863) 1000000), (mkRat (205063) 250000)), ((mkRat (113331) 1000000), (mkRat (209349) 1000000)), ((mkRat (113331) 1000000), (mkRat (388719) 1000000)), ((mkRat (119053) 1000000), (mkRat (20129) 100000)), ((mkRat (2301) 10000), (mkRat (584793) 1000000)), ((mkRat (204111) 500000), (mkRat (410089) 500000)), ((mkRat (134419) 500000), (mkRat (128983) 200000)), ((mkRat (373913) 500000), 1), ((mkRat (477271) 1000000), (mkRat (878453) 1000000)), ((mkRat (470319) 1000000), (mkRat (13726) 15625)), ((mkRat (917229) 1000000), 1), ((mkRat (397969) 1000000), (mkRat (833883) 1000000)), ((mkRat (560569) 1000000), (mkRat (107017) 125000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox15 bittt_node_rmmppppmmmmpppmppStage1CutData16 = some bittt_node_rmmppppmmmmpppmppStage1CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppStage1CutData17 : List Cut := (bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates.drop 80).take 1
def bittt_node_rmmppppmmmmpppmppStage1CutBox17 : Box := [((mkRat (92233) 200000), (mkRat (205063) 250000)), ((mkRat (443863) 1000000), (mkRat (205063) 250000)), ((mkRat (113331) 1000000), (mkRat (209349) 1000000)), ((mkRat (113331) 1000000), (mkRat (388719) 1000000)), ((mkRat (119053) 1000000), (mkRat (20129) 100000)), ((mkRat (2301) 10000), (mkRat (584793) 1000000)), ((mkRat (204111) 500000), (mkRat (410089) 500000)), ((mkRat (134419) 500000), (mkRat (128983) 200000)), ((mkRat (373913) 500000), 1), ((mkRat (477271) 1000000), (mkRat (878453) 1000000)), ((mkRat (470319) 1000000), (mkRat (878451) 1000000)), ((mkRat (917229) 1000000), 1), ((mkRat (397969) 1000000), (mkRat (833883) 1000000)), ((mkRat (560569) 1000000), (mkRat (107017) 125000))]
theorem bittt_node_rmmppppmmmmpppmppStage1Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1CutBox16 bittt_node_rmmppppmmmmpppmppStage1CutData17 = some bittt_node_rmmppppmmmmpppmppStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmppStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData5 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData6 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData7 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData8 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData9 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData10 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData11 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData12 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData13 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData14 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData15 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData16 ++ (bittt_node_rmmppppmmmmpppmppStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmppStage1CutBox17 = bittt_node_rmmppppmmmmpppmppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1Input updates = some bittt_node_rmmppppmmmmpppmppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmppStage1Cut16_checked (bittt_node_rmmppppmmmmpppmppStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rmmppppmmmmpppmppStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmppStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input bittt_node_rmmppppmmmmpppmppStage1Facts5 bittt_node_rmmppppmmmmpppmppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmppStage1Factors_checked bittt_node_rmmppppmmmmpppmppStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmppStage1_checked : bittt_node_rmmppppmmmmpppmppStage1.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmppStage1Signs_checked bittt_node_rmmppppmmmmpppmppStage1Area_checked (bittt_node_rmmppppmmmmpppmppStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmppStage1Coordinate_checked)

def bittt_node_rmmppppmmmmpppmppEndInput : Box := [((mkRat (92233) 200000), (mkRat (205063) 250000)), ((mkRat (443863) 1000000), (mkRat (205063) 250000)), ((mkRat (113331) 1000000), (mkRat (209349) 1000000)), ((mkRat (113331) 1000000), (mkRat (388719) 1000000)), ((mkRat (119053) 1000000), (mkRat (20129) 100000)), ((mkRat (2301) 10000), (mkRat (584793) 1000000)), ((mkRat (204111) 500000), (mkRat (410089) 500000)), ((mkRat (134419) 500000), (mkRat (128983) 200000)), ((mkRat (373913) 500000), 1), ((mkRat (477271) 1000000), (mkRat (878453) 1000000)), ((mkRat (470319) 1000000), (mkRat (878451) 1000000)), ((mkRat (917229) 1000000), 1), ((mkRat (397969) 1000000), (mkRat (833883) 1000000)), ((mkRat (560569) 1000000), (mkRat (107017) 125000))]

def bittt_node_rmmppppmmmmpppmppEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmppEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmppEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmppEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppEndFacts0
theorem bittt_node_rmmppppmmmmpppmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts0 bittt_node_rmmppppmmmmpppmppEndSignData1 = some bittt_node_rmmppppmmmmpppmppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmppEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmppEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppEndFacts1
theorem bittt_node_rmmppppmmmmpppmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts1 bittt_node_rmmppppmmmmpppmppEndSignData2 = some bittt_node_rmmppppmmmmpppmppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmppEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmppEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppEndFacts2
theorem bittt_node_rmmppppmmmmpppmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts2 bittt_node_rmmppppmmmmpppmppEndSignData3 = some bittt_node_rmmppppmmmmpppmppEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmppEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmppEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppEndFacts3
theorem bittt_node_rmmppppmmmmpppmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts3 bittt_node_rmmppppmmmmpppmppEndSignData4 = some bittt_node_rmmppppmmmmpppmppEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmppEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmppEnd.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmppEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmppEndFacts4
theorem bittt_node_rmmppppmmmmpppmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts4 bittt_node_rmmppppmmmmpppmppEndSignData5 = some bittt_node_rmmppppmmmmpppmppEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts0 bittt_node_rmmppppmmmmpppmppEnd.signs = some bittt_node_rmmppppmmmmpppmppEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmppEndSignData1 ++ (bittt_node_rmmppppmmmmpppmppEndSignData2 ++ (bittt_node_rmmppppmmmmpppmppEndSignData3 ++ (bittt_node_rmmppppmmmmpppmppEndSignData4 ++ (bittt_node_rmmppppmmmmpppmppEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts0 steps = some bittt_node_rmmppppmmmmpppmppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmppEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmppEndSigns4_checked (bittt_node_rmmppppmmmmpppmppEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmppEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmppEnd.area.seeds (64,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndSeeds_checked : bittt_node_rmmppppmmmmpppmppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppEndSeeds0_checked, bittt_node_rmmppppmmmmpppmppEndSeeds1_checked, bittt_node_rmmppppmmmmpppmppEndSeeds2_checked, bittt_node_rmmppppmmmmpppmppEndSeeds3_checked, bittt_node_rmmppppmmmmpppmppEndSeeds4_checked, bittt_node_rmmppppmmmmpppmppEndSeeds5_checked, bittt_node_rmmppppmmmmpppmppEndSeeds6_checked, bittt_node_rmmppppmmmmpppmppEndSeeds7_checked, bittt_node_rmmppppmmmmpppmppEndSeeds8_checked]

def bittt_node_rmmppppmmmmpppmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (92233) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (443863) 1000000))⟩,
    ⟨27, true, ((mkRat (211842937873) 1000000000000))⟩,
    ⟨28, true, ((mkRat (407124015627) 1000000000000))⟩,
    ⟨34, true, ((mkRat (918622066069) 1000000000000))⟩,
    ⟨36, true, ((mkRat (48567277939) 500000000000))⟩,
    ⟨38, true, ((mkRat (733326161601) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (21981683229) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (228654066423) 1000000000000))⟩,
    ⟨235, true, ((mkRat (55753798611) 500000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (18135041057) 62500000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (42050833969) 62500000000))⟩,
    ⟨13, false, ((mkRat (205063) 250000))⟩,
    ⟨24, false, ((mkRat (205063) 250000))⟩,
    ⟨34, false, ((mkRat (987156084439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (571300604457) 1000000000000))⟩,
    ⟨37, false, ((mkRat (396850565797) 500000000000))⟩,
    ⟨38, false, ((mkRat (946698277411) 1000000000000))⟩,
    ⟨47, false, ((mkRat (945910400299) 1000000000000))⟩,
    ⟨48, false, ((mkRat (774500520201) 1000000000000))⟩,
    ⟨78, false, ((mkRat (775530380551) 1000000000000))⟩,
    ⟨134, false, ((mkRat (337022342323) 500000000000))⟩,
    ⟨137, false, ((mkRat (382561) 500000))⟩,
    ⟨138, false, ((mkRat (422195062567) 500000000000))⟩,
    ⟨147, false, ((mkRat (268504845457) 500000000000))⟩,
    ⟨358, false, ((mkRat (383457620181) 500000000000))⟩,
    ⟨379, false, ((mkRat (230313581391) 500000000000))⟩,
    ⟨578, false, ((mkRat (295709163407) 500000000000))⟩,
    ⟨37, true, ((mkRat (141567) 500000))⟩,
    ⟨39, false, ((mkRat (760699) 1000000))⟩,
    ⟨149, false, ((mkRat (35101) 100000))⟩,
    ⟨17, true, ((mkRat (175443) 500000))⟩,
    ⟨25, true, ((mkRat (12773) 125000))⟩,
    ⟨35, true, ((mkRat (198361) 1000000))⟩,
    ⟨36, true, ((mkRat (190373) 1000000))⟩,
    ⟨134, true, ((mkRat (298381) 1000000))⟩,
    ⟨458, true, ((mkRat (10013) 62500))⟩,
    ⟨379, true, ((mkRat (98561) 1000000))⟩,
    ⟨135, true, ((mkRat (68367) 500000))⟩,
    ⟨158, true, ((mkRat (2647) 15625))⟩,
    ⟨57, true, ((mkRat (123201) 1000000))⟩,
    ⟨69, true, ((mkRat (5637) 50000))⟩,
    ⟨146, true, ((mkRat (78697) 500000))⟩,
    ⟨456, true, ((mkRat (16219) 125000))⟩,
    ⟨149, true, ((mkRat (100371) 1000000))⟩,
    ⟨135, true, ((mkRat (70311) 500000))⟩,
    ⟨459, true, ((mkRat (729) 6250))⟩,
    ⟨167, true, ((mkRat (167211) 1000000))⟩,
    ⟨79, true, ((mkRat (50993) 250000))⟩,
    ⟨579, true, ((mkRat (55849) 500000))⟩,
    ⟨12, true, ((mkRat (36023) 125000))⟩,
    ⟨37, true, ((mkRat (376373) 1000000))⟩,
    ⟨39, true, ((mkRat (396113) 1000000))⟩,
    ⟨46, true, ((mkRat (39469) 125000))⟩,
    ⟨48, true, ((mkRat (10819) 31250))⟩,
    ⟨49, true, ((mkRat (3783) 12500))⟩,
    ⟨49, false, ((mkRat (648939) 1000000))⟩,
    ⟨78, true, ((mkRat (97493) 250000))⟩,
    ⟨134, true, ((mkRat (171697) 500000))⟩,
    ⟨137, true, ((mkRat (353211) 1000000))⟩,
    ⟨147, true, ((mkRat (286371) 1000000))⟩,
    ⟨347, true, ((mkRat (284561) 1000000))⟩,
    ⟨578, true, ((mkRat (148849) 500000))⟩,
    ⟨356, true, ((mkRat (106459) 1000000))⟩,
    ⟨457, true, ((mkRat (355191) 1000000))⟩,
    ⟨459, true, ((mkRat (65361) 500000))⟩,
    ⟨579, true, ((mkRat (22531) 200000))⟩,
    ⟨146, true, ((mkRat (2109) 12500))⟩,
    ⟨568, true, ((mkRat (106259) 500000))⟩,
    ⟨149, true, ((mkRat (117597) 1000000))⟩,
    ⟨678, true, ((mkRat (64653) 500000))⟩,
    ⟨567, true, ((mkRat (119693) 1000000))⟩,
    ⟨345, false, ((mkRat (86361) 125000))⟩,
    ⟨29, true, ((mkRat (53049) 200000))⟩,
    ⟨49, false, ((mkRat (602177) 1000000))⟩,
    ⟨69, true, ((mkRat (40947) 250000))⟩,
    ⟨379, true, ((mkRat (2209) 20000))⟩,
    ⟨368, true, ((mkRat (13641) 100000))⟩,
    ⟨46, true, ((mkRat (71387) 200000))⟩,
    ⟨149, true, ((mkRat (123407) 1000000))⟩,
    ⟨49, true, ((mkRat (158361) 500000))⟩,
    ⟨134, true, ((mkRat (2217) 6250))⟩,
    ⟨147, true, ((mkRat (309407) 1000000))⟩,
    ⟨347, true, ((mkRat (5929) 20000))⟩,
    ⟨27, true, ((mkRat (234613) 1000000))⟩,
    ⟨25, true, ((mkRat (54757) 500000))⟩,
    ⟨249, true, ((mkRat (57589) 500000))⟩,
    ⟨379, true, ((mkRat (112509) 1000000))⟩,
    ⟨158, true, ((mkRat (180081) 1000000))⟩,
    ⟨458, true, ((mkRat (11141) 62500))⟩,
    ⟨456, true, ((mkRat (149941) 1000000))⟩,
    ⟨459, true, ((mkRat (136749) 1000000))⟩,
    ⟨167, true, ((mkRat (86259) 500000))⟩,
    ⟨579, true, ((mkRat (57959) 500000))⟩,
    ⟨12, true, ((mkRat (147757) 500000))⟩,
    ⟨48, true, ((mkRat (11383) 31250))⟩,
    ⟨49, true, ((mkRat (322749) 1000000))⟩,
    ⟨137, true, ((mkRat (179259) 500000))⟩,
    ⟨347, true, ((mkRat (298509) 1000000))⟩,
    ⟨459, true, ((mkRat (145209) 1000000))⟩,
    ⟨367, true, ((mkRat (3721) 40000))⟩,
    ⟨146, true, ((mkRat (43893) 250000))⟩,
    ⟨568, true, ((mkRat (111201) 500000))⟩,
    ⟨345, false, ((mkRat (333941) 500000))⟩,
    ⟨29, true, ((mkRat (140699) 500000))⟩,
    ⟨69, true, ((mkRat (4273) 25000))⟩,
    ⟨379, true, ((mkRat (14223) 125000))⟩,
    ⟨368, true, ((mkRat (35277) 250000))⟩,
    ⟨46, true, ((mkRat (2313) 6250))⟩,
    ⟨149, true, ((mkRat (127029) 1000000))⟩,
    ⟨37, true, ((mkRat (188199) 500000))⟩,
    ⟨49, true, ((mkRat (331209) 1000000))⟩,
    ⟨134, true, ((mkRat (90393) 250000))⟩,
    ⟨137, true, ((mkRat (358543) 1000000))⟩,
    ⟨147, true, ((mkRat (313029) 1000000))⟩,
    ⟨347, true, ((mkRat (37473) 125000))⟩,
    ⟨27, true, ((mkRat (3666) 15625))⟩,
    ⟨25, true, ((mkRat (112009) 1000000))⟩,
    ⟨367, true, ((mkRat (93273) 1000000))⟩,
    ⟨249, true, ((mkRat (118533) 1000000))⟩,
    ⟨379, true, ((mkRat (114009) 1000000))⟩,
    ⟨158, true, ((mkRat (45663) 250000))⟩,
    ⟨458, true, ((mkRat (182127) 1000000))⟩,
    ⟨167, true, ((mkRat (17319) 100000))⟩,
    ⟨579, true, ((mkRat (23317) 200000))⟩,
    ⟨12, true, ((mkRat (298009) 1000000))⟩,
    ⟨37, true, ((mkRat (188323) 500000))⟩,
    ⟨48, true, ((mkRat (368127) 1000000))⟩,
    ⟨137, true, ((mkRat (359463) 1000000))⟩,
    ⟨347, true, ((mkRat (300009) 1000000))⟩,
    ⟨459, true, ((mkRat (4667) 31250))⟩,
    ⟨367, true, ((mkRat (4667) 50000))⟩,
    ⟨146, true, ((mkRat (44311) 250000))⟩,
    ⟨568, true, ((mkRat (228037) 1000000))⟩,
    ⟨29, true, ((mkRat (281837) 1000000))⟩,
    ⟨69, true, ((mkRat (43299) 250000))⟩,
    ⟨379, true, ((mkRat (3569) 31250))⟩,
    ⟨46, true, ((mkRat (94171) 250000))⟩,
    ⟨149, true, ((mkRat (127599) 1000000))⟩,
    ⟨37, true, ((mkRat (376713) 1000000))⟩,
    ⟨49, true, ((mkRat (20959) 62500))⟩,
    ⟨134, true, ((mkRat (90811) 250000))⟩,
    ⟨137, true, ((mkRat (35953) 100000))⟩,
    ⟨147, true, ((mkRat (313599) 1000000))⟩,
    ⟨347, true, ((mkRat (18763) 62500))⟩,
    ⟨27, true, ((mkRat (117383) 500000))⟩,
    ⟨25, true, ((mkRat (28019) 250000))⟩,
    ⟨367, true, ((mkRat (18677) 200000))⟩,
    ⟨249, true, ((mkRat (119491) 1000000))⟩,
    ⟨379, true, ((mkRat (57127) 500000))⟩,
    ⟨158, true, ((mkRat (183203) 1000000))⟩,
    ⟨458, true, ((mkRat (9149) 50000))⟩,
    ⟨167, true, ((mkRat (86679) 500000))⟩,
    ⟨579, true, ((mkRat (116713) 1000000))⟩,
    ⟨12, true, ((mkRat (74519) 250000))⟩,
    ⟨37, true, ((mkRat (188379) 500000))⟩,
    ⟨48, true, ((mkRat (18449) 50000))⟩,
    ⟨137, true, ((mkRat (359743) 1000000))⟩,
    ⟨347, true, ((mkRat (150127) 500000))⟩,
    ⟨459, true, ((mkRat (75339) 500000))⟩,
    ⟨367, true, ((mkRat (46699) 500000))⟩,
    ⟨146, true, ((mkRat (22197) 125000))⟩,
    ⟨568, true, ((mkRat (45967) 200000))⟩,
    ⟨29, true, ((mkRat (281941) 1000000))⟩,
    ⟨379, true, ((mkRat (114299) 1000000))⟩,
    ⟨46, true, ((mkRat (189369) 500000))⟩,
    ⟨149, true, ((mkRat (15961) 125000))⟩,
    ⟨37, true, ((mkRat (376771) 1000000))⟩,
    ⟨49, true, ((mkRat (168339) 500000))⟩,
    ⟨134, true, ((mkRat (45447) 125000))⟩,
    ⟨137, true, ((mkRat (89939) 250000))⟩,
    ⟨147, true, ((mkRat (39211) 125000))⟩,
    ⟨347, true, ((mkRat (300299) 1000000))⟩,
    ⟨27, true, ((mkRat (29349) 125000))⟩,
    ⟨25, true, ((mkRat (28023) 250000))⟩,
    ⟨367, true, ((mkRat (2919) 31250))⟩,
    ⟨249, true, ((mkRat (599) 5000))⟩,
    ⟨379, true, ((mkRat (114309) 1000000))⟩,
    ⟨158, true, ((mkRat (7333) 40000))⟩,
    ⟨458, true, ((mkRat (45791) 250000))⟩,
    ⟨167, true, ((mkRat (173391) 1000000))⟩,
    ⟨579, true, ((mkRat (116741) 1000000))⟩,
    ⟨12, true, ((mkRat (74523) 250000))⟩,
    ⟨37, true, ((mkRat (376781) 1000000))⟩,
    ⟨48, true, ((mkRat (92291) 250000))⟩,
    ⟨137, true, ((mkRat (359799) 1000000))⟩,
    ⟨347, true, ((mkRat (300309) 1000000))⟩,
    ⟨459, true, ((mkRat (37773) 250000))⟩,
    ⟨367, true, ((mkRat (93411) 1000000))⟩,
    ⟨146, true, ((mkRat (177637) 1000000))⟩,
    ⟨29, true, ((mkRat (281961) 1000000))⟩,
    ⟨379, true, ((mkRat (57159) 500000))⟩,
    ⟨149, true, ((mkRat (63851) 500000))⟩,
    ⟨37, true, ((mkRat (23549) 62500))⟩,
    ⟨49, true, ((mkRat (84273) 250000))⟩,
    ⟨134, true, ((mkRat (363637) 1000000))⟩,
    ⟨137, true, ((mkRat (179901) 500000))⟩,
    ⟨147, true, ((mkRat (156851) 500000))⟩,
    ⟨347, true, ((mkRat (150159) 500000))⟩,
    ⟨27, true, ((mkRat (117399) 500000))⟩,
    ⟨25, true, ((mkRat (22419) 200000))⟩,
    ⟨367, true, ((mkRat (93413) 1000000))⟩,
    ⟨249, true, ((mkRat (14987) 125000))⟩,
    ⟨379, true, ((mkRat (1429) 12500))⟩,
    ⟨158, true, ((mkRat (183351) 1000000))⟩,
    ⟨167, true, ((mkRat (173397) 1000000))⟩,
    ⟨579, true, ((mkRat (116747) 1000000))⟩,
    ⟨12, true, ((mkRat (59619) 200000))⟩,
    ⟨137, true, ((mkRat (35981) 100000))⟩,
    ⟨347, true, ((mkRat (1877) 6250))⟩,
    ⟨459, true, ((mkRat (75609) 500000))⟩,
    ⟨29, true, ((mkRat (56393) 200000))⟩,
    ⟨379, true, ((mkRat (57161) 500000))⟩,
    ⟨149, true, ((mkRat (25541) 200000))⟩,
    ⟨49, true, ((mkRat (168609) 500000))⟩,
    ⟨25, true, ((mkRat (3503) 31250))⟩,
    ⟨249, true, ((mkRat (4797) 40000))⟩,
    ⟨459, true, ((mkRat (18907) 125000))⟩,
    ⟨49, true, ((mkRat (42157) 125000))⟩,
    ⟨249, true, ((mkRat (59967) 500000))⟩,
    ⟨459, true, ((mkRat (37817) 250000))⟩,
    ⟨49, true, ((mkRat (84317) 250000))⟩,
    ⟨249, true, ((mkRat (119937) 1000000))⟩,
    ⟨459, true, ((mkRat (151271) 1000000))⟩,
    ⟨49, true, ((mkRat (337271) 1000000))⟩,
    ⟨79, false, ((mkRat (12891) 25000))⟩]
theorem bittt_node_rmmppppmmmmpppmppEndRecords_eq : bittt_node_rmmppppmmmmpppmppEndRecords = bittt_node_rmmppppmmmmpppmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmppEndArea0_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea1_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea2_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea3_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea4_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea5_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea6_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea7_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea8_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea9_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea10_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea11_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea12_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea13_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea14_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea15_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea16_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 bittt_node_rmmppppmmmmpppmppEndRecords (192,6) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmppEndArea_checked :
    bittt_node_rmmppppmmmmpppmppEnd.area.check .bittt bittt_node_rmmppppmmmmpppmppEndInput bittt_node_rmmppppmmmmpppmppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 6)] bittt_node_rmmppppmmmmpppmppEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmppEndArea0_checked, bittt_node_rmmppppmmmmpppmppEndArea1_checked, bittt_node_rmmppppmmmmpppmppEndArea2_checked, bittt_node_rmmppppmmmmpppmppEndArea3_checked, bittt_node_rmmppppmmmmpppmppEndArea4_checked, bittt_node_rmmppppmmmmpppmppEndArea5_checked, bittt_node_rmmppppmmmmpppmppEndArea6_checked, bittt_node_rmmppppmmmmpppmppEndArea7_checked, bittt_node_rmmppppmmmmpppmppEndArea8_checked, bittt_node_rmmppppmmmmpppmppEndArea9_checked, bittt_node_rmmppppmmmmpppmppEndArea10_checked, bittt_node_rmmppppmmmmpppmppEndArea11_checked, bittt_node_rmmppppmmmmpppmppEndArea12_checked, bittt_node_rmmppppmmmmpppmppEndArea13_checked, bittt_node_rmmppppmmmmpppmppEndArea14_checked, bittt_node_rmmppppmmmmpppmppEndArea15_checked, bittt_node_rmmppppmmmmpppmppEndArea16_checked]

theorem bittt_node_rmmppppmmmmpppmppEnd_checked : bittt_node_rmmppppmmmmpppmppEnd.check .bittt bittt_node_rmmppppmmmmpppmppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmmmpppmppEndSigns_checked bittt_node_rmmppppmmmmpppmppEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmppEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmpp : Branch :=
  .refine bittt_node_rmmppppmmmmpppmppStage0 (.refine bittt_node_rmmppppmmmmpppmppStage1 (.weighted bittt_node_rmmppppmmmmpppmppEnd))

theorem bittt_node_rmmppppmmmmpppmpp_checked : bittt_node_rmmppppmmmmpppmpp.check .bittt [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (92149) 200000), (mkRat (880161) 1000000)), ((mkRat (113213) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmppStage0.check .bittt bittt_node_rmmppppmmmmpppmppStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) && (bittt_node_rmmppppmmmmpppmppStage1.check .bittt bittt_node_rmmppppmmmmpppmppStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) && (bittt_node_rmmppppmmmmpppmppEnd.check .bittt bittt_node_rmmppppmmmmpppmppEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmppStage0_checked, bittt_node_rmmppppmmmmpppmppStage1_checked, bittt_node_rmmppppmmmmpppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
