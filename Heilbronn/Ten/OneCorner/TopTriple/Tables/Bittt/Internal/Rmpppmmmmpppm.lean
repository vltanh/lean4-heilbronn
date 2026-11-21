module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmpppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-238577361) 5668750000)),
    .box (0, 4, 9) false ((mkRat (4047950347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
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
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193735511083) 250000000000)))], #[⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [16, 1, 18, 0, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [38, 4, 15, 3, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (53279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [25, 0, 15, 5, 35], ⟨areaIndex (1, 3, 6), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [39, 5, 25, 3, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (28307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 1, 18, 3, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [12, 8, 21, 1, 13, 3, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [42, 10, 3, 20, 1, 25, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [40, 5, 31], ⟨areaIndex (0, 1, 6), false, ((mkRat (162533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [41, 34, 5], ⟨areaIndex (0, 4, 6), false, ((mkRat (785123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [31, 43, 4, 2, 9, 19, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [45, 20, 10, 2, 3, 42, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (19761) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [34, 48, 8, 4, 34], ⟨areaIndex (0, 3, 5), false, ((mkRat (700741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [49, 25, 10, 5, 0, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (13667) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [49, 25, 10, 5, 3, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (2749) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [49, 25, 10, 5, 9, 24, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (12089) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [46, 44, 10, 8, 7, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (29071) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [37, 29, 27, 53, 42, 17, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (96931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [31, 50, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (24927) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [47, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 14, 50], ⟨areaIndex (1, 2, 3), true, ((mkRat (36917) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [57, 8, 21, 1, 13, 3, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (16419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [55, 20, 10, 2, 3, 42, 51], ⟨areaIndex (3, 4, 5), true, ((mkRat (52543) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 20, 10, 2, 56, 54, 52], ⟨areaIndex (4, 5, 9), true, ((mkRat (123767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [34, 59, 8, 4, 34], ⟨areaIndex (0, 3, 5), false, ((mkRat (688179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [61, 25, 10, 5, 0, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (111537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [61, 25, 10, 5, 3, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (17707) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [61, 25, 10, 5, 56, 24, 60], ⟨areaIndex (4, 6, 9), true, ((mkRat (125557) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [31, 62, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (795463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [60, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (309767) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 14, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (297537) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [67, 8, 21, 1, 13, 3, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (131557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [65, 20, 10, 2, 3, 42, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (210897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [65, 20, 10, 2, 66, 54, 64], ⟨areaIndex (4, 5, 9), true, ((mkRat (125161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [34, 69, 8, 4, 34], ⟨areaIndex (0, 3, 5), false, ((mkRat (343727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [71, 25, 10, 5, 0, 68], ⟨areaIndex (1, 3, 6), true, ((mkRat (55841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [71, 25, 10, 5, 3, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (8869) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [71, 25, 10, 5, 66, 24, 70], ⟨areaIndex (4, 6, 9), true, ((mkRat (5067) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [31, 72, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (397659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [70, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (311161) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 14, 72], ⟨areaIndex (1, 2, 3), true, ((mkRat (148841) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [77, 8, 21, 1, 13, 3, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (13157) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [75, 20, 10, 2, 3, 42, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (105471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [75, 20, 10, 2, 76, 54, 74], ⟨areaIndex (4, 5, 9), true, ((mkRat (125459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [34, 79, 8, 4, 34], ⟨areaIndex (0, 3, 5), false, ((mkRat (687409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [81, 25, 10, 5, 0, 78], ⟨areaIndex (1, 3, 6), true, ((mkRat (111691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [81, 25, 10, 5, 3, 79], ⟨areaIndex (3, 4, 6), true, ((mkRat (141919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [81, 25, 10, 5, 76, 24, 80], ⟨areaIndex (4, 6, 9), true, ((mkRat (63453) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [31, 82, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (795309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [80, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (311459) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 14, 82], ⟨areaIndex (1, 2, 3), true, ((mkRat (297691) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [87, 8, 21, 1, 13, 3, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [85, 20, 10, 2, 3, 42, 83], ⟨areaIndex (3, 4, 5), true, ((mkRat (3296) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [85, 20, 10, 2, 86, 54, 84], ⟨areaIndex (4, 5, 9), true, ((mkRat (62761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [34, 89, 8, 4, 34], ⟨areaIndex (0, 3, 5), false, ((mkRat (687407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [91, 25, 10, 5, 0, 88], ⟨areaIndex (1, 3, 6), true, ((mkRat (27923) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [91, 25, 10, 5, 3, 89], ⟨areaIndex (3, 4, 6), true, ((mkRat (887) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [91, 25, 10, 5, 86, 24, 90], ⟨areaIndex (4, 6, 9), true, ((mkRat (25391) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [31, 92, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (198827) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [90, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (155761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [95, 20, 10, 2, 3, 42, 93], ⟨areaIndex (3, 4, 5), true, ((mkRat (42189) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [95, 20, 10, 2, 96, 54, 94], ⟨areaIndex (4, 5, 9), true, ((mkRat (25107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [34, 97, 8, 4, 34], ⟨areaIndex (0, 3, 5), false, ((mkRat (343703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [99, 25, 10, 5, 96, 24, 98], ⟨areaIndex (4, 6, 9), true, ((mkRat (25393) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [98, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (62307) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [95, 20, 10, 2, 101, 54, 100], ⟨areaIndex (4, 5, 9), true, ((mkRat (125537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [99, 25, 10, 5, 101, 24, 102], ⟨areaIndex (4, 6, 9), true, ((mkRat (126967) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [102, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (311537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [95, 20, 10, 2, 104, 54, 103], ⟨areaIndex (4, 5, 9), true, ((mkRat (62769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [99, 25, 10, 5, 104, 24, 105], ⟨areaIndex (4, 6, 9), true, ((mkRat (15871) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [105, 8, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (155769) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [28, 106, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (39121) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 107 (0, 4, 9) false, [((mkRat (-155769) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 108 (4, 6, 7) true, [((mkRat (-39121) 125000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨1, 12, true, ((mkRat (170341) 500000))⟩,
    ⟨2, 7, false, ((mkRat (314317) 500000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (314317) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (170341) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1204931673) 28343750000)),
    .box (0, 4, 9) false ((mkRat (3245935597) 226750000000)),
    .box (1, 5, 8) true ((mkRat (40225253187) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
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
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (302727) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (101768399) 125000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193735511083) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [35, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [3, 9, 4, 6, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (46961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [17, 1, 19, 0, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [41, 6, 16, 5, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (53279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [26, 0, 16, 7, 36], ⟨areaIndex (1, 3, 6), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [42, 7, 26, 5, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (28307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 1, 19, 5, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (127601) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [13, 9, 22, 1, 14, 5, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 40, 5, 14, 1, 22, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (11587) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [45, 11, 5, 21, 1, 26, 32], ⟨areaIndex (4, 5, 6), true, ((mkRat (19691) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [43, 7, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (162533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [44, 35, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (785123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [48, 9, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (56891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 46, 6, 2, 10, 20, 25], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [49, 21, 11, 2, 5, 45, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (197821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 53, 9, 6, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (70053) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [54, 26, 11, 7, 0, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (109369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [54, 26, 11, 7, 5, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (137519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [54, 26, 11, 7, 10, 25, 52], ⟨areaIndex (4, 6, 9), true, ((mkRat (60449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [50, 48, 11, 9, 8, 25, 27], ⟨areaIndex (3, 5, 9), true, ((mkRat (29081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [38, 30, 28, 58, 45, 18, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (1518) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 55, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (797631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [52, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 15, 55], ⟨areaIndex (1, 2, 3), true, ((mkRat (295369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 47, 6, 39], ⟨areaIndex (0, 2, 5), true, ((mkRat (94089) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [62, 9, 22, 1, 14, 5, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (26271) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 63, 5, 14, 1, 22, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (28973) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [60, 21, 11, 2, 5, 45, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (211593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [60, 21, 11, 2, 61, 59, 57], ⟨areaIndex (4, 5, 9), true, ((mkRat (61969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 66, 9, 6, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (343379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [68, 26, 11, 7, 0, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (13971) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [68, 26, 11, 7, 5, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (71071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [68, 26, 11, 7, 61, 25, 67], ⟨areaIndex (4, 6, 9), true, ((mkRat (125647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 69, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (24851) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [67, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (154969) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 15, 69], ⟨areaIndex (1, 2, 3), true, ((mkRat (37221) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 65, 6, 39], ⟨areaIndex (0, 2, 5), true, ((mkRat (94099) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [74, 9, 22, 1, 14, 5, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (65789) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 75, 5, 14, 1, 22, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (115893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [72, 21, 11, 2, 5, 45, 70], ⟨areaIndex (3, 4, 5), true, ((mkRat (212387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [72, 21, 11, 2, 73, 59, 71], ⟨areaIndex (4, 5, 9), true, ((mkRat (125369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 78, 9, 6, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (171491) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [80, 26, 11, 7, 0, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (13991) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [80, 26, 11, 7, 5, 78], ⟨areaIndex (3, 4, 6), true, ((mkRat (71207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [80, 26, 11, 7, 73, 25, 79], ⟨areaIndex (4, 6, 9), true, ((mkRat (126799) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 81, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (12423) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [79, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (311369) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 15, 81], ⟨areaIndex (1, 2, 3), true, ((mkRat (37241) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 77, 6, 39], ⟨areaIndex (0, 2, 5), true, ((mkRat (941) 10000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [86, 9, 22, 1, 14, 5, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (131593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [77, 87, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (302993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [84, 21, 11, 2, 5, 45, 82], ⟨areaIndex (3, 4, 5), true, ((mkRat (53109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [84, 21, 11, 2, 85, 59, 83], ⟨areaIndex (4, 5, 9), true, ((mkRat (31419) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 90, 9, 6, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (137183) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [92, 26, 11, 7, 0, 88], ⟨areaIndex (1, 3, 6), true, ((mkRat (55969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [92, 26, 11, 7, 5, 90], ⟨areaIndex (3, 4, 6), true, ((mkRat (142431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [92, 26, 11, 7, 85, 25, 91], ⟨areaIndex (4, 6, 9), true, ((mkRat (63519) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 93, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (397531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [91, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (77919) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [96, 21, 11, 2, 5, 45, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (212439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [96, 21, 11, 2, 97, 59, 95], ⟨areaIndex (4, 5, 9), true, ((mkRat (125741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [35, 98, 9, 6, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (85739) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [100, 26, 11, 7, 97, 25, 99], ⟨areaIndex (4, 6, 9), true, ((mkRat (7943) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [99, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (311741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [96, 21, 11, 2, 102, 59, 101], ⟨areaIndex (4, 5, 9), true, ((mkRat (62877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [100, 26, 11, 7, 102, 25, 103], ⟨areaIndex (4, 6, 9), true, ((mkRat (127099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [103, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (155877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [96, 21, 11, 2, 105, 59, 104], ⟨areaIndex (4, 5, 9), true, ((mkRat (125757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [100, 26, 11, 7, 105, 25, 106], ⟨areaIndex (4, 6, 9), true, ((mkRat (127101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [106, 9, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (311757) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [29, 107, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (313101) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 89 (0, 2, 4) true, [((mkRat (-302993) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 51 (0, 4, 6) false, [((mkRat (-56891) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 108 (0, 4, 9) false, [((mkRat (-311757) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 109 (4, 6, 7) true, [((mkRat (-313101) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (302993) 1000000))⟩,
    ⟨1, 6, true, ((mkRat (295659) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (340901) 1000000))⟩,
    ⟨3, 7, false, ((mkRat (125693) 200000))⟩,
    ⟨4, 7, true, ((mkRat (7531) 62500))⟩],
    [((mkRat (347) 500), 1), ((mkRat (302993) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295659) 1000000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (340901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (62969) 100000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmpppmStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmpppmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage0Facts0
theorem bittt_node_rmpppmmmmpppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts0 bittt_node_rmpppmmmmpppmStage0SignData1 = some bittt_node_rmpppmmmmpppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage0Facts1
theorem bittt_node_rmpppmmmmpppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts1 bittt_node_rmpppmmmmpppmStage0SignData2 = some bittt_node_rmpppmmmmpppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage0Facts2
theorem bittt_node_rmpppmmmmpppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts2 bittt_node_rmpppmmmmpppmStage0SignData3 = some bittt_node_rmpppmmmmpppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage0Facts3
theorem bittt_node_rmpppmmmmpppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts3 bittt_node_rmpppmmmmpppmStage0SignData4 = some bittt_node_rmpppmmmmpppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage0Facts4
theorem bittt_node_rmpppmmmmpppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts4 bittt_node_rmpppmmmmpppmStage0SignData5 = some bittt_node_rmpppmmmmpppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts0 bittt_node_rmpppmmmmpppmStage0.signs = some bittt_node_rmpppmmmmpppmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmStage0SignData1 ++ (bittt_node_rmpppmmmmpppmStage0SignData2 ++ (bittt_node_rmpppmmmmpppmStage0SignData3 ++ (bittt_node_rmpppmmmmpppmStage0SignData4 ++ (bittt_node_rmpppmmmmpppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts0 steps = some bittt_node_rmpppmmmmpppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmStage0Signs4_checked (bittt_node_rmpppmmmmpppmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage0.area.seeds (32,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Seeds_checked : bittt_node_rmpppmmmmpppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmStage0Seeds0_checked, bittt_node_rmpppmmmmpppmStage0Seeds1_checked, bittt_node_rmpppmmmmpppmStage0Seeds2_checked, bittt_node_rmpppmmmmpppmStage0Seeds3_checked, bittt_node_rmpppmmmmpppmStage0Seeds4_checked]

def bittt_node_rmpppmmmmpppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨358, false, ((mkRat (193735511083) 250000000000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (53279) 500000))⟩,
    ⟨136, true, ((mkRat (18867) 200000))⟩,
    ⟨346, true, ((mkRat (28307) 250000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨16, false, ((mkRat (162533) 200000))⟩,
    ⟨46, false, ((mkRat (785123) 1000000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (19761) 100000))⟩,
    ⟨35, false, ((mkRat (700741) 1000000))⟩,
    ⟨136, true, ((mkRat (13667) 125000))⟩,
    ⟨346, true, ((mkRat (2749) 20000))⟩,
    ⟨469, true, ((mkRat (12089) 100000))⟩,
    ⟨359, true, ((mkRat (29071) 250000))⟩,
    ⟨149, true, ((mkRat (96931) 1000000))⟩,
    ⟨16, false, ((mkRat (24927) 31250))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨123, true, ((mkRat (36917) 125000))⟩,
    ⟨135, true, ((mkRat (16419) 125000))⟩,
    ⟨345, true, ((mkRat (52543) 250000))⟩,
    ⟨459, true, ((mkRat (123767) 1000000))⟩,
    ⟨35, false, ((mkRat (688179) 1000000))⟩,
    ⟨136, true, ((mkRat (111537) 1000000))⟩,
    ⟨346, true, ((mkRat (17707) 125000))⟩,
    ⟨469, true, ((mkRat (125557) 1000000))⟩,
    ⟨16, false, ((mkRat (795463) 1000000))⟩,
    ⟨49, true, ((mkRat (309767) 1000000))⟩,
    ⟨123, true, ((mkRat (297537) 1000000))⟩,
    ⟨135, true, ((mkRat (131557) 1000000))⟩,
    ⟨345, true, ((mkRat (210897) 1000000))⟩,
    ⟨459, true, ((mkRat (125161) 1000000))⟩,
    ⟨35, false, ((mkRat (343727) 500000))⟩,
    ⟨136, true, ((mkRat (55841) 500000))⟩,
    ⟨346, true, ((mkRat (8869) 62500))⟩,
    ⟨469, true, ((mkRat (5067) 40000))⟩,
    ⟨16, false, ((mkRat (397659) 500000))⟩,
    ⟨49, true, ((mkRat (311161) 1000000))⟩,
    ⟨123, true, ((mkRat (148841) 500000))⟩,
    ⟨135, true, ((mkRat (13157) 100000))⟩,
    ⟨345, true, ((mkRat (105471) 500000))⟩,
    ⟨459, true, ((mkRat (125459) 1000000))⟩,
    ⟨35, false, ((mkRat (687409) 1000000))⟩,
    ⟨136, true, ((mkRat (111691) 1000000))⟩,
    ⟨346, true, ((mkRat (141919) 1000000))⟩,
    ⟨469, true, ((mkRat (63453) 500000))⟩,
    ⟨16, false, ((mkRat (795309) 1000000))⟩,
    ⟨49, true, ((mkRat (311459) 1000000))⟩,
    ⟨123, true, ((mkRat (297691) 1000000))⟩,
    ⟨135, true, ((mkRat (131571) 1000000))⟩,
    ⟨345, true, ((mkRat (3296) 15625))⟩,
    ⟨459, true, ((mkRat (62761) 500000))⟩,
    ⟨35, false, ((mkRat (687407) 1000000))⟩,
    ⟨136, true, ((mkRat (27923) 250000))⟩,
    ⟨346, true, ((mkRat (887) 6250))⟩,
    ⟨469, true, ((mkRat (25391) 200000))⟩,
    ⟨16, false, ((mkRat (198827) 250000))⟩,
    ⟨49, true, ((mkRat (155761) 500000))⟩,
    ⟨345, true, ((mkRat (42189) 200000))⟩,
    ⟨459, true, ((mkRat (25107) 200000))⟩,
    ⟨35, false, ((mkRat (343703) 500000))⟩,
    ⟨469, true, ((mkRat (25393) 200000))⟩,
    ⟨49, true, ((mkRat (62307) 200000))⟩,
    ⟨459, true, ((mkRat (125537) 1000000))⟩,
    ⟨469, true, ((mkRat (126967) 1000000))⟩,
    ⟨49, true, ((mkRat (311537) 1000000))⟩,
    ⟨459, true, ((mkRat (62769) 500000))⟩,
    ⟨469, true, ((mkRat (15871) 125000))⟩,
    ⟨49, true, ((mkRat (155769) 500000))⟩,
    ⟨467, true, ((mkRat (39121) 125000))⟩]
theorem bittt_node_rmpppmmmmpppmStage0Records_eq : bittt_node_rmpppmmmmpppmStage0Records = bittt_node_rmpppmmmmpppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmStage0Area0_checked :
    bittt_node_rmpppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Area1_checked :
    bittt_node_rmpppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Area2_checked :
    bittt_node_rmpppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Area3_checked :
    bittt_node_rmpppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Area4_checked :
    bittt_node_rmpppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Area5_checked :
    bittt_node_rmpppmmmmpppmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records (60,11) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Area_checked :
    bittt_node_rmpppmmmmpppmStage0.area.check .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 11)] bittt_node_rmpppmmmmpppmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmStage0Area0_checked, bittt_node_rmpppmmmmpppmStage0Area1_checked, bittt_node_rmpppmmmmpppmStage0Area2_checked, bittt_node_rmpppmmmmpppmStage0Area3_checked, bittt_node_rmpppmmmmpppmStage0Area4_checked, bittt_node_rmpppmmmmpppmStage0Area5_checked]

theorem bittt_node_rmpppmmmmpppmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage0.coordinate.factors (0,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Factors_checked : bittt_node_rmpppmmmmpppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records) = true := by
  apply list_all_of_slices [(0, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmStage0Factors0_checked]

def bittt_node_rmpppmmmmpppmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmStage0.coordinate.updates.drop 0).take 3
def bittt_node_rmpppmmmmpppmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (314317) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (170341) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0CutData1 = some bittt_node_rmpppmmmmpppmStage0CutBox1 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmStage0.coordinate.final := by
  exact bittt_node_rmpppmmmmpppmStage0Cut1_checked

theorem bittt_node_rmpppmmmmpppmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmStage0Input bittt_node_rmpppmmmmpppmStage0Facts5 bittt_node_rmpppmmmmpppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmStage0Factors_checked bittt_node_rmpppmmmmpppmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmStage0_checked : bittt_node_rmpppmmmmpppmStage0.check .bittt bittt_node_rmpppmmmmpppmStage0Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmStage0Signs_checked bittt_node_rmpppmmmmpppmStage0Area_checked (bittt_node_rmpppmmmmpppmStage0Records_eq ▸ bittt_node_rmpppmmmmpppmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (314317) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (170341) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmpppmStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmpppmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage1Facts0
theorem bittt_node_rmpppmmmmpppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts0 bittt_node_rmpppmmmmpppmStage1SignData1 = some bittt_node_rmpppmmmmpppmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage1Facts1
theorem bittt_node_rmpppmmmmpppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts1 bittt_node_rmpppmmmmpppmStage1SignData2 = some bittt_node_rmpppmmmmpppmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage1Facts2
theorem bittt_node_rmpppmmmmpppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts2 bittt_node_rmpppmmmmpppmStage1SignData3 = some bittt_node_rmpppmmmmpppmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage1Facts3
theorem bittt_node_rmpppmmmmpppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts3 bittt_node_rmpppmmmmpppmStage1SignData4 = some bittt_node_rmpppmmmmpppmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmStage1.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmStage1Facts4
theorem bittt_node_rmpppmmmmpppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts4 bittt_node_rmpppmmmmpppmStage1SignData5 = some bittt_node_rmpppmmmmpppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts0 bittt_node_rmpppmmmmpppmStage1.signs = some bittt_node_rmpppmmmmpppmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmStage1SignData1 ++ (bittt_node_rmpppmmmmpppmStage1SignData2 ++ (bittt_node_rmpppmmmmpppmStage1SignData3 ++ (bittt_node_rmpppmmmmpppmStage1SignData4 ++ (bittt_node_rmpppmmmmpppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts0 steps = some bittt_node_rmpppmmmmpppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmStage1Signs4_checked (bittt_node_rmpppmmmmpppmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage1.area.seeds (32,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Seeds_checked : bittt_node_rmpppmmmmpppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmStage1Seeds0_checked, bittt_node_rmpppmmmmpppmStage1Seeds1_checked, bittt_node_rmpppmmmmpppmStage1Seeds2_checked, bittt_node_rmpppmmmmpppmStage1Seeds3_checked, bittt_node_rmpppmmmmpppmStage1Seeds4_checked]

def bittt_node_rmpppmmmmpppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (302727) 1000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨48, false, ((mkRat (101768399) 125000000))⟩,
    ⟨358, false, ((mkRat (193735511083) 250000000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨25, true, ((mkRat (46961) 500000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (53279) 500000))⟩,
    ⟨136, true, ((mkRat (18867) 200000))⟩,
    ⟨346, true, ((mkRat (28307) 250000))⟩,
    ⟨134, true, ((mkRat (127601) 1000000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨245, true, ((mkRat (11587) 100000))⟩,
    ⟨456, true, ((mkRat (19691) 200000))⟩,
    ⟨16, false, ((mkRat (162533) 200000))⟩,
    ⟨46, false, ((mkRat (785123) 1000000))⟩,
    ⟨46, true, ((mkRat (56891) 200000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (197821) 1000000))⟩,
    ⟨35, false, ((mkRat (70053) 100000))⟩,
    ⟨136, true, ((mkRat (109369) 1000000))⟩,
    ⟨346, true, ((mkRat (137519) 1000000))⟩,
    ⟨469, true, ((mkRat (60449) 500000))⟩,
    ⟨359, true, ((mkRat (29081) 250000))⟩,
    ⟨149, true, ((mkRat (1518) 15625))⟩,
    ⟨16, false, ((mkRat (797631) 1000000))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨123, true, ((mkRat (295369) 1000000))⟩,
    ⟨25, true, ((mkRat (94089) 1000000))⟩,
    ⟨135, true, ((mkRat (26271) 200000))⟩,
    ⟨245, true, ((mkRat (28973) 250000))⟩,
    ⟨345, true, ((mkRat (211593) 1000000))⟩,
    ⟨459, true, ((mkRat (61969) 500000))⟩,
    ⟨35, false, ((mkRat (343379) 500000))⟩,
    ⟨136, true, ((mkRat (13971) 125000))⟩,
    ⟨346, true, ((mkRat (71071) 500000))⟩,
    ⟨469, true, ((mkRat (125647) 1000000))⟩,
    ⟨16, false, ((mkRat (24851) 31250))⟩,
    ⟨49, true, ((mkRat (154969) 500000))⟩,
    ⟨123, true, ((mkRat (37221) 125000))⟩,
    ⟨25, true, ((mkRat (94099) 1000000))⟩,
    ⟨135, true, ((mkRat (65789) 500000))⟩,
    ⟨245, true, ((mkRat (115893) 1000000))⟩,
    ⟨345, true, ((mkRat (212387) 1000000))⟩,
    ⟨459, true, ((mkRat (125369) 1000000))⟩,
    ⟨35, false, ((mkRat (171491) 250000))⟩,
    ⟨136, true, ((mkRat (13991) 125000))⟩,
    ⟨346, true, ((mkRat (71207) 500000))⟩,
    ⟨469, true, ((mkRat (126799) 1000000))⟩,
    ⟨16, false, ((mkRat (12423) 15625))⟩,
    ⟨49, true, ((mkRat (311369) 1000000))⟩,
    ⟨123, true, ((mkRat (37241) 125000))⟩,
    ⟨25, true, ((mkRat (941) 10000))⟩,
    ⟨135, true, ((mkRat (131593) 1000000))⟩,
    ⟨24, true, ((mkRat (302993) 1000000))⟩,
    ⟨345, true, ((mkRat (53109) 250000))⟩,
    ⟨459, true, ((mkRat (31419) 250000))⟩,
    ⟨35, false, ((mkRat (137183) 200000))⟩,
    ⟨136, true, ((mkRat (55969) 500000))⟩,
    ⟨346, true, ((mkRat (142431) 1000000))⟩,
    ⟨469, true, ((mkRat (63519) 500000))⟩,
    ⟨16, false, ((mkRat (397531) 500000))⟩,
    ⟨49, true, ((mkRat (77919) 250000))⟩,
    ⟨345, true, ((mkRat (212439) 1000000))⟩,
    ⟨459, true, ((mkRat (125741) 1000000))⟩,
    ⟨35, false, ((mkRat (85739) 125000))⟩,
    ⟨469, true, ((mkRat (7943) 62500))⟩,
    ⟨49, true, ((mkRat (311741) 1000000))⟩,
    ⟨459, true, ((mkRat (62877) 500000))⟩,
    ⟨469, true, ((mkRat (127099) 1000000))⟩,
    ⟨49, true, ((mkRat (155877) 500000))⟩,
    ⟨459, true, ((mkRat (125757) 1000000))⟩,
    ⟨469, true, ((mkRat (127101) 1000000))⟩,
    ⟨49, true, ((mkRat (311757) 1000000))⟩,
    ⟨467, true, ((mkRat (313101) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmStage1Records_eq : bittt_node_rmpppmmmmpppmStage1Records = bittt_node_rmpppmmmmpppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmStage1Area0_checked :
    bittt_node_rmpppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Area1_checked :
    bittt_node_rmpppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Area2_checked :
    bittt_node_rmpppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Area3_checked :
    bittt_node_rmpppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Area4_checked :
    bittt_node_rmpppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Area5_checked :
    bittt_node_rmpppmmmmpppmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records (60,11) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Area_checked :
    bittt_node_rmpppmmmmpppmStage1.area.check .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 11)] bittt_node_rmpppmmmmpppmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmStage1Area0_checked, bittt_node_rmpppmmmmpppmStage1Area1_checked, bittt_node_rmpppmmmmpppmStage1Area2_checked, bittt_node_rmpppmmmmpppmStage1Area3_checked, bittt_node_rmpppmmmmpppmStage1Area4_checked, bittt_node_rmpppmmmmpppmStage1Area5_checked]

theorem bittt_node_rmpppmmmmpppmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmStage1.coordinate.factors (0,5)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Factors_checked : bittt_node_rmpppmmmmpppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records) = true := by
  apply list_all_of_slices [(0, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmStage1Factors0_checked]

def bittt_node_rmpppmmmmpppmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmpppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (302993) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295659) 1000000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (340901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpppmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1CutData1 = some bittt_node_rmpppmmmmpppmStage1CutBox1 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmStage1.coordinate.final := by
  exact bittt_node_rmpppmmmmpppmStage1Cut1_checked

theorem bittt_node_rmpppmmmmpppmStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmStage1Input bittt_node_rmpppmmmmpppmStage1Facts5 bittt_node_rmpppmmmmpppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmStage1Factors_checked bittt_node_rmpppmmmmpppmStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmStage1_checked : bittt_node_rmpppmmmmpppmStage1.check .bittt bittt_node_rmpppmmmmpppmStage1Input (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmStage1Signs_checked bittt_node_rmpppmmmmpppmStage1Area_checked (bittt_node_rmpppmmmmpppmStage1Records_eq ▸ bittt_node_rmpppmmmmpppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
