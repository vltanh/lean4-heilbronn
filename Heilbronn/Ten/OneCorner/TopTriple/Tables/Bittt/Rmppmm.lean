module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(0, 1, 6), [], 3, ((1, 3, 6), false)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 4, 6), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 0, ((0, 6, 7), true)⟩ 0 2 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 1, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 1, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 1, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000)))], #[⟨.relation (.fan (0, 2, 3) 6), [28, 16, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 5, 19, 3, 31], ⟨areaIndex (2, 3, 4), true, ((mkRat (23573) 125000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 1) [5, 6] false), [28], ⟨areaIndex (0, 1, 3), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 0, 4, false⟩, [28, 16, 7, 4, 29, 30], ⟨areaIndex (0, 4, 6), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 3, 4, false⟩, [28, 16, 7, 4, 5, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (237257) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 6), [5, 14, 36, 1, 7, 12, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (70839) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-279) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 34 (0, 1, 3) false, [((mkRat (-170789) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 32 (0, 2, 6) true, [((mkRat (108211) 500000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 2 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 23 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 7 (0, 3, 6) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 37 (1, 3, 5) false, [((mkRat (-70839) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 35 (0, 4, 6) false, [((mkRat (766901) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 10 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 11 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 16 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 18 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 4 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩],
    [⟨0, 1, true, ((mkRat (693303) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (279) 1000))⟩,
    ⟨1, 0, true, ((mkRat (170789) 500000))⟩,
    ⟨2, 9, true, ((mkRat (108539) 250000))⟩,
    ⟨2, 10, false, ((mkRat (845813) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (314101) 500000))⟩,
    ⟨3, 9, true, ((mkRat (586607) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (239981) 500000))⟩,
    ⟨4, 11, true, ((mkRat (28367) 40000))⟩,
    ⟨5, 9, false, ((mkRat (54779) 62500))⟩,
    ⟨6, 4, false, ((mkRat (620373) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (312161) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (279) 1000))⟩,
    ⟨9, 12, false, ((mkRat (445901) 500000))⟩,
    ⟨10, 13, false, ((mkRat (54779) 62500))⟩,
    ⟨11, 12, true, ((mkRat (23587) 62500))⟩,
    ⟨11, 13, true, ((mkRat (93509) 200000))⟩,
    ⟨12, 13, false, ((mkRat (861687) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (207673) 250000))⟩,
    ⟨14, 5, true, ((mkRat (112071) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (118947) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (231101) 500000))⟩,
    ⟨16, 7, false, ((mkRat (67999) 250000))⟩,
    ⟨17, 4, true, ((mkRat (52031) 500000))⟩,
    ⟨18, 5, false, ((mkRat (796137) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (438179) 500000))⟩,
    ⟨20, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (248261) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (185541) 250000))⟩,
    ⟨22, 11, true, ((mkRat (795039) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (844343) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (438111) 500000))⟩,
    ⟨23, 0, false, ((mkRat (185869) 200000))⟩,
    ⟨24, 5, false, ((mkRat (184909) 250000))⟩,
    ⟨6, 4, false, ((mkRat (281849) 500000))⟩,
    ⟨25, 6, true, ((mkRat (555447) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (768899) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (395981) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (516123) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (856117) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (40991) 50000))⟩,
    ⟨14, 5, true, ((mkRat (66769) 500000))⟩,
    ⟨16, 7, false, ((mkRat (108211) 500000))⟩,
    ⟨17, 4, true, ((mkRat (105419) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (18303) 25000))⟩,
    ⟨27, 5, false, ((mkRat (710649) 1000000))⟩,
    ⟨28, 4, false, ((mkRat (511817) 1000000))⟩,
    ⟨20, 1, false, ((mkRat (185869) 200000))⟩,
    ⟨22, 8, true, ((mkRat (185617) 250000))⟩,
    ⟨22, 11, true, ((mkRat (795281) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (300211) 1000000))⟩,
    ⟨29, 3, true, ((mkRat (10007) 100000))⟩,
    ⟨2, 10, false, ((mkRat (167709) 200000))⟩,
    ⟨3, 9, true, ((mkRat (122047) 200000))⟩,
    ⟨4, 10, true, ((mkRat (498761) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (174813) 200000))⟩,
    ⟨23, 0, false, ((mkRat (18571) 20000))⟩,
    ⟨25, 1, false, ((mkRat (92283) 100000))⟩,
    ⟨25, 6, true, ((mkRat (611021) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (733231) 1000000))⟩,
    ⟨30, 7, true, ((mkRat (12597) 125000))⟩,
    ⟨11, 12, true, ((mkRat (418001) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (543661) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (106521) 125000))⟩,
    ⟨13, 12, false, ((mkRat (162187) 200000))⟩,
    ⟨14, 5, true, ((mkRat (35331) 250000))⟩,
    ⟨16, 7, false, ((mkRat (50517) 250000))⟩,
    ⟨17, 4, true, ((mkRat (53571) 500000))⟩,
    ⟨27, 5, false, ((mkRat (695559) 1000000))⟩,
    ⟨28, 4, false, ((mkRat (370503) 1000000))⟩,
    ⟨28, 7, true, ((mkRat (111279) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (397727) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (56369) 250000))⟩,
    ⟨22, 8, true, ((mkRat (770747) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (205433) 250000))⟩],
    [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]⟩⟩

def bittt_node_rmppmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-44226051051) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-35341219727) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-7058049001) 31250000000)),
    .box (0, 6, 7) true ((mkRat (-34159679987) 200000000000)),
    .box (0, 6, 8) true ((mkRat (-1299423427) 3906250000)),
    .box (0, 6, 9) true ((mkRat (-168324274301) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-823692817) 25000000000)),
    .box (1, 3, 6) false ((mkRat (-50751939937) 250000000000)),
    .box (1, 5, 7) true ((mkRat (8258235801) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-5934191199) 500000000000)),
    .box (1, 5, 9) true ((mkRat (28636139643) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-317709869837) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-71004654961) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-21457656123) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (19883000249) 250000000000)),
    .box (2, 4, 5) true ((mkRat (89828552247) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-1624441827) 7812500000)),
    .box (2, 5, 8) false ((mkRat (-64969825311) 500000000000)),
    .box (2, 5, 9) false ((mkRat (3178731579) 62500000000)),
    .box (2, 6, 7) false ((mkRat (6570444111) 250000000000)),
    .box (2, 6, 8) false ((mkRat (9904839107) 125000000000)),
    .box (2, 6, 9) false ((mkRat (2241377211) 25000000000)),
    .box (2, 7, 9) true ((mkRat (61318020619) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-84729550493) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-117624861637) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (8147291097) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-14470151369) 100000000000)),
    .box (3, 6, 9) false ((mkRat (-75922936081) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (42392526401) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-12347032289) 125000000000)),
    .box (4, 5, 9) true ((mkRat (831809163) 31250000000)),
    .box (4, 6, 7) true ((mkRat (-237184051997) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (15617310129) 200000000000)),
    .box (5, 6, 7) true ((mkRat (-7454337013) 100000000000)),
    .box (5, 6, 8) true ((mkRat (-23410261573) 250000000000)),
    .box (5, 6, 9) true ((mkRat (15828911113) 500000000000)),
    .box (6, 7, 9) true ((mkRat (5214309567) 62500000000)),
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (480669049809) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (693303) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (423622692363) 1000000000000))),
    (.cost (0, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (142427315199) 250000000000))),
    (.floor (0, 2, 9) true, ((mkRat (376921802283) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (227580526737) 250000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (97644002557) 200000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (2849129957) 20000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 6, 7) true, ((mkRat (317709869837) 1000000000000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (143261670847) 500000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (3114523839) 4000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (3011974777) 4000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (36703440741) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (96995788523) 100000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (726679501789) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (18907856969) 25000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (560528821631) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (219676189869) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (178155077209) 200000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (172878991329) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (24708113237) 62500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (286927) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (31816116557) 50000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (20339177523) 62500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (542641781391) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (165044240429) 200000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (29539) 40000))),
    (.cap (3, 4, 8) false .box, ((mkRat (20671067271) 40000000000)))], #[⟨.relation (.fan (0, 2, 3) 6), [41, 23, 10], ⟨areaIndex (0, 2, 6), false, ((mkRat (36207) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [45, 23, 16], ⟨areaIndex (1, 3, 6), false, ((mkRat (374529) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [26, 16, 20], ⟨areaIndex (1, 2, 7), true, ((mkRat (503709) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [47, 26, 16], ⟨areaIndex (1, 6, 7), false, ((mkRat (88097) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 3, 6⟩), [23, 0, 16, 5, 57], ⟨areaIndex (1, 2, 3), true, ((mkRat (390251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [27, 0, 16, 6, 57], ⟨areaIndex (1, 2, 8), true, ((mkRat (67449) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 9⟩), [28, 0, 16, 7, 57], ⟨areaIndex (1, 2, 9), true, ((mkRat (88111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [23, 1, 61, 10, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (274553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [32, 11, 35, 8, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (251683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [31, 2, 17, 8, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (36561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 3⟩), [23, 4, 16, 10, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (128283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 3⟩), [58, 57, 16, 10, 23], ⟨areaIndex (0, 1, 6), false, ((mkRat (636063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [23, 13, 25, 10, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (1911) 20000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 62, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (436099) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 65, 28, 1, 63, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (351071) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 7 9), [24, 71, 34, 16, 29, 64, 60], ⟨areaIndex (2, 3, 9), true, ((mkRat (94827) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [14, 35, 17, 72, 62, 32, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (19567) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [61, 37, 24, 18, 59, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (39987) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 68], ⟨areaIndex (0, 1, 2), false, ((mkRat (362049) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 10, 68], ⟨areaIndex (0, 1, 3), false, ((mkRat (114699) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [23, 67, 10], ⟨areaIndex (0, 2, 3), true, ((mkRat (314283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [32, 8, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (138321) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [23, 16, 64], ⟨areaIndex (1, 2, 3), true, ((mkRat (460553) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 70], ⟨areaIndex (1, 2, 8), true, ((mkRat (622099) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 71], ⟨areaIndex (1, 2, 9), true, ((mkRat (537071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [41, 23, 10, 67, 1, 79], ⟨areaIndex (1, 3, 6), true, ((mkRat (146183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 4, 9, true⟩, [41, 23, 10, 67, 78, 74, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (31299) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, false⟩, [45, 23, 82, 16, 0, 77], ⟨areaIndex (0, 2, 6), true, ((mkRat (65947) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 4, true⟩, [45, 23, 82, 16, 49, 53], ⟨areaIndex (3, 4, 6), false, ((mkRat (428169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 7, false⟩, [48, 27, 70, 16, 52, 54, 36], ⟨areaIndex (4, 6, 7), false, ((mkRat (336329) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 2, true⟩, [51, 35, 21, 73, 45, 48], ⟨areaIndex (1, 2, 9), false, ((mkRat (693651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [86, 38, 37, 83, 22, 23, 24], ⟨areaIndex (2, 3, 9), true, ((mkRat (29939) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 6), [23, 84, 10], ⟨areaIndex (0, 2, 3), true, ((mkRat (158947) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 82], ⟨areaIndex (1, 2, 3), true, ((mkRat (239183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 3, 6⟩), [23, 0, 16, 89, 45], ⟨areaIndex (0, 2, 6), true, ((mkRat (132493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [23, 1, 90, 10, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (3711) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [88, 8, 32, 89, 53], ⟨areaIndex (0, 3, 9), true, ((mkRat (255381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 66, 30, 90, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (33877) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 80, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (91401) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 93, 28, 1, 81, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (376463) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 3 7), [90, 38, 24, 96, 94, 28, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (58771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [23, 91, 10], ⟨areaIndex (0, 2, 3), true, ((mkRat (318493) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [23, 16, 92], ⟨areaIndex (1, 2, 3), true, ((mkRat (1509) 3125))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 95], ⟨areaIndex (1, 2, 8), true, ((mkRat (128601) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 96], ⟨areaIndex (1, 2, 9), true, ((mkRat (562463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [41, 23, 10, 91, 1, 99], ⟨areaIndex (1, 3, 6), true, ((mkRat (298023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, false⟩, [45, 23, 102, 16, 0, 98], ⟨areaIndex (0, 2, 6), true, ((mkRat (8287) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 6), [23, 103, 10], ⟨areaIndex (0, 2, 3), true, ((mkRat (4978) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 102], ⟨areaIndex (1, 2, 3), true, ((mkRat (484023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 3, 6⟩), [23, 0, 16, 104, 45], ⟨areaIndex (0, 2, 6), true, ((mkRat (132609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [23, 1, 105, 10, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (298313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 10, 97, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (270103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 66, 30, 105, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (68481) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 100, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (231151) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 108, 28, 1, 101, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (96657) 250000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 3 7), [105, 38, 24, 111, 109, 28, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (119497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [23, 106, 10], ⟨areaIndex (0, 2, 3), true, ((mkRat (318609) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [23, 16, 107], ⟨areaIndex (1, 2, 3), true, ((mkRat (484313) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 110], ⟨areaIndex (1, 2, 8), true, ((mkRat (324151) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 111], ⟨areaIndex (1, 2, 9), true, ((mkRat (143157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [41, 23, 10, 106, 1, 114], ⟨areaIndex (1, 3, 6), true, ((mkRat (149193) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, false⟩, [45, 23, 117, 16, 0, 113], ⟨areaIndex (0, 2, 6), true, ((mkRat (33153) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 1, false⟩, [87, 28, 111, 16, 75, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (158983) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 3) 6), [23, 118, 10], ⟨areaIndex (0, 2, 3), true, ((mkRat (79653) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 117], ⟨areaIndex (1, 2, 3), true, ((mkRat (242193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [121, 8, 49, 41, 76], ⟨areaIndex (2, 3, 4), true, ((mkRat (322417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [23, 1, 121, 10, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (59681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 10, 112, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (13713) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 66, 30, 121, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (274111) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 115, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (92729) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 124, 28, 1, 116, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (390257) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 3 7), [121, 38, 24, 127, 125, 28, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (119933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 119], ⟨areaIndex (0, 1, 2), false, ((mkRat (723967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 10, 119], ⟨areaIndex (0, 1, 3), false, ((mkRat (917461) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [23, 16, 123], ⟨areaIndex (1, 2, 3), true, ((mkRat (96881) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [46, 116, 18], ⟨areaIndex (2, 4, 9), true, ((mkRat (9051) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 126], ⟨areaIndex (1, 2, 8), true, ((mkRat (129929) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 127], ⟨areaIndex (1, 2, 9), true, ((mkRat (576257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 1, 3, true⟩, [41, 23, 10, 118, 1, 131], ⟨areaIndex (1, 3, 6), true, ((mkRat (29841) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 4, 9, true⟩, [41, 23, 10, 118, 78, 132, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (173301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 1, false⟩, [87, 28, 127, 16, 129, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (635707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [86, 38, 37, 136, 122, 23, 24], ⟨areaIndex (2, 3, 9), true, ((mkRat (62359) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 16, 135], ⟨areaIndex (1, 2, 3), true, ((mkRat (48441) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [139, 8, 49, 41, 130], ⟨areaIndex (2, 3, 4), true, ((mkRat (322487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 6⟩), [23, 1, 139, 10, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (298411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 10, 128, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (275187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 66, 30, 139, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (274123) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 133, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (92797) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 142, 28, 1, 134, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (391411) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 3 7), [139, 38, 24, 145, 143, 28, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (60029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 137], ⟨areaIndex (0, 1, 2), false, ((mkRat (361871) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 10, 137], ⟨areaIndex (0, 1, 3), false, ((mkRat (229309) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [23, 16, 141], ⟨areaIndex (1, 2, 3), true, ((mkRat (484411) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 9)), [138, 45, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (70223) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [46, 134, 18], ⟨areaIndex (2, 4, 9), true, ((mkRat (14369) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 144], ⟨areaIndex (1, 2, 8), true, ((mkRat (129997) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 145], ⟨areaIndex (1, 2, 9), true, ((mkRat (577411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 4, 9, true⟩, [41, 23, 10, 118, 78, 151, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (8711) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 1, false⟩, [87, 28, 145, 16, 147, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (158883) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [51, 35, 21, 150, 148, 39], ⟨areaIndex (0, 1, 9), false, ((mkRat (188147) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [86, 38, 37, 154, 140, 23, 24], ⟨areaIndex (2, 3, 9), true, ((mkRat (15591) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [149, 8, 49, 41, 148], ⟨areaIndex (2, 3, 4), true, ((mkRat (322567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 10, 146, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (275453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [24, 66, 30, 149, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (68531) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 152, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (464071) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 159, 28, 1, 153, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (391771) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 3 7), [149, 38, 24, 162, 160, 28, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (24019) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 155], ⟨areaIndex (0, 1, 2), false, ((mkRat (723567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 10, 155], ⟨areaIndex (0, 1, 3), false, ((mkRat (917061) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 9)), [157, 45, 153], ⟨areaIndex (1, 3, 9), true, ((mkRat (14161) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [46, 153, 18], ⟨areaIndex (2, 4, 9), true, ((mkRat (115529) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 161], ⟨areaIndex (1, 2, 8), true, ((mkRat (650071) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 162], ⟨areaIndex (1, 2, 9), true, ((mkRat (577771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 4, 9, true⟩, [41, 23, 10, 118, 78, 167, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (174513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 1, false⟩, [87, 28, 162, 16, 164, 156], ⟨areaIndex (0, 1, 6), false, ((mkRat (19853) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [51, 35, 21, 166, 165, 39], ⟨areaIndex (0, 1, 9), false, ((mkRat (23507) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [86, 38, 37, 170, 158, 23, 24], ⟨areaIndex (2, 3, 9), true, ((mkRat (124739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [149, 8, 49, 41, 165], ⟨areaIndex (2, 3, 4), true, ((mkRat (80657) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 10, 163, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (275531) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 168, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (464093) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 175, 28, 1, 169, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (195941) 500000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 3 7), [149, 38, 24, 177, 160, 28, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (120107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 171], ⟨areaIndex (0, 1, 2), false, ((mkRat (723331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 10, 171], ⟨areaIndex (0, 1, 3), false, ((mkRat (36673) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 9)), [173, 45, 169], ⟨areaIndex (1, 3, 9), true, ((mkRat (141981) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 9)), [46, 169, 18], ⟨areaIndex (2, 4, 9), true, ((mkRat (115709) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 176], ⟨areaIndex (1, 2, 8), true, ((mkRat (650093) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 177], ⟨areaIndex (1, 2, 9), true, ((mkRat (288941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 3), 6, 4, 9, true⟩, [41, 23, 10, 118, 78, 182, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (43651) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 1, false⟩, [87, 28, 177, 16, 179, 172], ⟨areaIndex (0, 1, 6), false, ((mkRat (79381) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [51, 35, 21, 181, 180, 39], ⟨areaIndex (0, 1, 9), false, ((mkRat (375997) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [86, 38, 37, 185, 174, 23, 24], ⟨areaIndex (2, 3, 9), true, ((mkRat (124747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 10, 178, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (275557) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 183, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (232049) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 189, 28, 1, 184, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (97979) 250000))⟩⟩,
    ⟨.relation (.six 6 9 1 2 3 7), [149, 38, 24, 191, 160, 28, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (120111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 186], ⟨areaIndex (0, 1, 2), false, ((mkRat (723083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 10, 186], ⟨areaIndex (0, 1, 3), false, ((mkRat (916577) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 9)), [188, 45, 184], ⟨areaIndex (1, 3, 9), true, ((mkRat (1421) 10000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 190], ⟨areaIndex (1, 2, 8), true, ((mkRat (325049) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [28, 16, 191], ⟨areaIndex (1, 2, 9), true, ((mkRat (144479) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 1, false⟩, [87, 28, 191, 16, 193, 187], ⟨areaIndex (0, 1, 6), false, ((mkRat (634837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [51, 35, 21, 195, 194, 39], ⟨areaIndex (0, 1, 9), false, ((mkRat (187953) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [149, 8, 49, 41, 194], ⟨areaIndex (2, 3, 4), true, ((mkRat (322799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 6⟩), [200, 10, 23, 8, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (6249) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 9⟩), [32, 10, 192, 8, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (55113) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [16, 11, 27, 1, 196, 10, 41], ⟨areaIndex (1, 6, 8), true, ((mkRat (4641) 10000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 9), [16, 202, 28, 1, 197, 10, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (391927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 198], ⟨areaIndex (0, 1, 2), false, ((mkRat (90359) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 16, 203], ⟨areaIndex (1, 2, 8), true, ((mkRat (6501) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [198, 19, 13, 3, 8, 66, 201], ⟨areaIndex (3, 4, 5), true, ((mkRat (11301) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [42, 207, 12, 9, 41, 53], ⟨areaIndex (2, 3, 5), false, ((mkRat (439463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 0, 1, false⟩, [87, 28, 204, 16, 205, 199], ⟨areaIndex (0, 1, 6), false, ((mkRat (634663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 5, true⟩, [208, 69, 25, 23, 208], ⟨areaIndex (3, 5, 6), false, ((mkRat (253463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [210, 57, 25, 10, 23], ⟨areaIndex (0, 5, 6), false, ((mkRat (80079) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [16, 57, 209], ⟨areaIndex (0, 1, 2), false, ((mkRat (361349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 10, 209], ⟨areaIndex (0, 1, 3), false, ((mkRat (28631) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [25, 57, 211], ⟨areaIndex (0, 2, 5), false, ((mkRat (48843) 100000))⟩⟩,
    ⟨.relation (.contact 0), [213], ⟨areaIndex (0, 2, 4), false, ((mkRat (28631) 31250))⟩⟩]⟩,
   ⟨[⟨.endpoint 120 (0, 2, 3) true, [((mkRat (-79653) 250000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 215 (0, 2, 4) true, [((mkRat (28631) 31250), []), (-1, [1])]⟩,
    ⟨.endpoint 212 (0, 1, 2) false, [((mkRat (361349) 500000), []), (-1, [0, 1])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 149 (1, 2, 3) true, [((mkRat (-484411) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 206 (1, 2, 8) true, [((mkRat (-6501) 10000), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 33 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 30 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 31 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 36 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 214 (0, 2, 5) true, [((mkRat (48843) 100000), []), (-1, [1, 5])]⟩,
    ⟨.endpoint 16 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 23 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (400541) 500000))⟩,
    ⟨0, 2, true, ((mkRat (69051) 200000))⟩,
    ⟨1, 1, false, ((mkRat (28631) 31250))⟩,
    ⟨2, 0, false, ((mkRat (902153) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (51543) 500000))⟩,
    ⟨4, 0, true, ((mkRat (26047) 31250))⟩,
    ⟨4, 1, false, ((mkRat (414077) 500000))⟩,
    ⟨4, 2, true, ((mkRat (9517) 25000))⟩,
    ⟨5, 10, true, ((mkRat (153633) 250000))⟩,
    ⟨6, 8, true, ((mkRat (779653) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (124389) 200000))⟩,
    ⟨6, 10, false, ((mkRat (811507) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (345873) 500000))⟩,
    ⟨8, 11, true, ((mkRat (821901) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (868723) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (33657) 50000))⟩,
    ⟨11, 5, false, ((mkRat (609713) 1000000))⟩,
    ⟨12, 1, false, ((mkRat (51287) 62500))⟩,
    ⟨12, 6, true, ((mkRat (718451) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (18669) 100000))⟩],
    [((mkRat (26047) 31250), (mkRat (902153) 1000000)), ((mkRat (400541) 500000), (mkRat (51287) 62500)), ((mkRat (9517) 25000), (mkRat (397727) 1000000)), ((mkRat (51543) 500000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (609713) 1000000)), ((mkRat (718451) 1000000), (mkRat (733231) 1000000)), ((mkRat (18669) 100000), (mkRat (50517) 250000)), ((mkRat (779653) 1000000), 1), ((mkRat (345873) 500000), (mkRat (868723) 1000000)), ((mkRat (153633) 250000), (mkRat (811507) 1000000)), ((mkRat (821901) 1000000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]⟩⟩

def bittt_node_rmppmmEnd : CoordinateLeaf := ⟨bittt_node_rmppmmStage1, 13⟩

def bittt_node_rmppmmStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmppmmStage0Facts0 : List SFact := (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmppmmStage0SignData1 : List SignStep := (bittt_node_rmppmmStage0.signs.drop 0).take 8
def bittt_node_rmppmmStage0Facts1 : List SFact := bittt_node_rmppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage0Facts0
theorem bittt_node_rmppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts0 bittt_node_rmppmmStage0SignData1 = some bittt_node_rmppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmppmmStage0SignData2 : List SignStep := (bittt_node_rmppmmStage0.signs.drop 8).take 8
def bittt_node_rmppmmStage0Facts2 : List SFact := bittt_node_rmppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage0Facts1
theorem bittt_node_rmppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts1 bittt_node_rmppmmStage0SignData2 = some bittt_node_rmppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmppmmStage0SignData3 : List SignStep := (bittt_node_rmppmmStage0.signs.drop 16).take 8
def bittt_node_rmppmmStage0Facts3 : List SFact := bittt_node_rmppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage0Facts2
theorem bittt_node_rmppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts2 bittt_node_rmppmmStage0SignData3 = some bittt_node_rmppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmppmmStage0SignData4 : List SignStep := (bittt_node_rmppmmStage0.signs.drop 24).take 8
def bittt_node_rmppmmStage0Facts4 : List SFact := bittt_node_rmppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage0Facts3
theorem bittt_node_rmppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts3 bittt_node_rmppmmStage0SignData4 = some bittt_node_rmppmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmppmmStage0SignData5 : List SignStep := (bittt_node_rmppmmStage0.signs.drop 32).take 4
def bittt_node_rmppmmStage0Facts5 : List SFact := bittt_node_rmppmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage0Facts4
theorem bittt_node_rmppmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts4 bittt_node_rmppmmStage0SignData5 = some bittt_node_rmppmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts0 bittt_node_rmppmmStage0.signs = some bittt_node_rmppmmStage0Facts5 := by
  let chunks := bittt_node_rmppmmStage0SignData1 ++ (bittt_node_rmppmmStage0SignData2 ++ (bittt_node_rmppmmStage0SignData3 ++ (bittt_node_rmppmmStage0SignData4 ++ (bittt_node_rmppmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts0 steps = some bittt_node_rmppmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmppmmStage0Signs1_checked (replaySigns_compose bittt_node_rmppmmStage0Signs2_checked (replaySigns_compose bittt_node_rmppmmStage0Signs3_checked (replaySigns_compose bittt_node_rmppmmStage0Signs4_checked (bittt_node_rmppmmStage0Signs5_checked)))))

theorem bittt_node_rmppmmStage0Seeds0_checked :
    (listSlice bittt_node_rmppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Seeds1_checked :
    (listSlice bittt_node_rmppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Seeds2_checked :
    (listSlice bittt_node_rmppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Seeds3_checked :
    (listSlice bittt_node_rmppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Seeds_checked : bittt_node_rmppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmmStage0Seeds0_checked, bittt_node_rmppmmStage0Seeds1_checked, bittt_node_rmppmmStage0Seeds2_checked, bittt_node_rmppmmStage0Seeds3_checked]

def bittt_node_rmppmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨26, false, ((mkRat (108211) 500000))⟩,
    ⟨234, true, ((mkRat (23573) 125000))⟩,
    ⟨13, true, ((mkRat (170789) 500000))⟩,
    ⟨46, false, ((mkRat (766901) 1000000))⟩,
    ⟨346, true, ((mkRat (237257) 1000000))⟩,
    ⟨135, true, ((mkRat (70839) 500000))⟩]
theorem bittt_node_rmppmmStage0Records_eq : bittt_node_rmppmmStage0Records = bittt_node_rmppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppmmStage0Area0_checked :
    bittt_node_rmppmmStage0.area.checkSlice .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 bittt_node_rmppmmStage0Records (0,6) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Area_checked :
    bittt_node_rmppmmStage0.area.check .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppmmStage0Records [(0, 6)] bittt_node_rmppmmStage0Records_eq (by decide +kernel) bittt_node_rmppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmmStage0Area0_checked]

theorem bittt_node_rmppmmStage0Factors0_checked :
    (listSlice bittt_node_rmppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 bittt_node_rmppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Factors1_checked :
    (listSlice bittt_node_rmppmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 bittt_node_rmppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Factors2_checked :
    (listSlice bittt_node_rmppmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 bittt_node_rmppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Factors3_checked :
    (listSlice bittt_node_rmppmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 bittt_node_rmppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage0Factors_checked : bittt_node_rmppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 bittt_node_rmppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmmStage0Factors0_checked, bittt_node_rmppmmStage0Factors1_checked, bittt_node_rmppmmStage0Factors2_checked, bittt_node_rmppmmStage0Factors3_checked]

def bittt_node_rmppmmStage0CutData1 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmppmmStage0CutBox1 : Box := [((mkRat (170789) 500000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (108539) 250000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (845813) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppmmStage0Cut1_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0CutData1 = some bittt_node_rmppmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData2 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmppmmStage0CutBox2 : Box := [((mkRat (170789) 500000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppmmStage0Cut2_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox1 bittt_node_rmppmmStage0CutData2 = some bittt_node_rmppmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData3 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmppmmStage0CutBox3 : Box := [((mkRat (170789) 500000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (620373) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (14511) 50000), (mkRat (445901) 500000)), ((mkRat (145119) 500000), (mkRat (54779) 62500))]
theorem bittt_node_rmppmmStage0Cut3_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox2 bittt_node_rmppmmStage0CutData3 = some bittt_node_rmppmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData4 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmppmmStage0CutBox4 : Box := [((mkRat (170789) 500000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (620373) 1000000)), ((mkRat (112071) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (23587) 62500), (mkRat (207673) 250000)), ((mkRat (93509) 200000), (mkRat (861687) 1000000))]
theorem bittt_node_rmppmmStage0Cut4_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox3 bittt_node_rmppmmStage0CutData4 = some bittt_node_rmppmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData5 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmppmmStage0CutBox5 : Box := [((mkRat (170789) 500000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (52031) 500000), (mkRat (620373) 1000000)), ((mkRat (118947) 1000000), (mkRat (796137) 1000000)), ((mkRat (231101) 500000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (314101) 500000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (28367) 40000), 1), ((mkRat (23587) 62500), (mkRat (207673) 250000)), ((mkRat (93509) 200000), (mkRat (861687) 1000000))]
theorem bittt_node_rmppmmStage0Cut5_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox4 bittt_node_rmppmmStage0CutData5 = some bittt_node_rmppmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData6 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmppmmStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (52031) 500000), (mkRat (620373) 1000000)), ((mkRat (118947) 1000000), (mkRat (796137) 1000000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (239981) 500000), (mkRat (845813) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (23587) 62500), (mkRat (207673) 250000)), ((mkRat (93509) 200000), (mkRat (861687) 1000000))]
theorem bittt_node_rmppmmStage0Cut6_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox5 bittt_node_rmppmmStage0CutData6 = some bittt_node_rmppmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData7 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmppmmStage0CutBox7 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (52031) 500000), (mkRat (281849) 500000)), ((mkRat (118947) 1000000), (mkRat (184909) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (23587) 62500), (mkRat (207673) 250000)), ((mkRat (93509) 200000), (mkRat (861687) 1000000))]
theorem bittt_node_rmppmmStage0Cut7_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox6 bittt_node_rmppmmStage0CutData7 = some bittt_node_rmppmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData8 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmppmmStage0CutBox8 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (52031) 500000), (mkRat (281849) 500000)), ((mkRat (118947) 1000000), (mkRat (184909) 250000)), ((mkRat (555447) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (207673) 250000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rmppmmStage0Cut8_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox7 bittt_node_rmppmmStage0CutData8 = some bittt_node_rmppmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData9 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmppmmStage0CutBox9 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), 1), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (105419) 1000000), (mkRat (281849) 500000)), ((mkRat (66769) 500000), (mkRat (18303) 25000)), ((mkRat (555447) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (185541) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795039) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (40991) 50000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rmppmmStage0Cut9_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox8 bittt_node_rmppmmStage0CutData9 = some bittt_node_rmppmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData10 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmppmmStage0CutBox10 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (105419) 1000000), (mkRat (511817) 1000000)), ((mkRat (66769) 500000), (mkRat (710649) 1000000)), ((mkRat (555447) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (185617) 250000), 1), ((mkRat (586607) 1000000), (mkRat (438111) 500000)), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (795281) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (40991) 50000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rmppmmStage0Cut10_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox9 bittt_node_rmppmmStage0CutData10 = some bittt_node_rmppmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData11 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmppmmStage0CutBox11 : Box := [((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (693303) 1000000), (mkRat (185869) 200000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (105419) 1000000), (mkRat (511817) 1000000)), ((mkRat (66769) 500000), (mkRat (710649) 1000000)), ((mkRat (555447) 1000000), (mkRat (768899) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (438111) 500000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (40991) 50000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rmppmmStage0Cut11_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox10 bittt_node_rmppmmStage0CutData11 = some bittt_node_rmppmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData12 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmppmmStage0CutBox12 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (105419) 1000000), (mkRat (511817) 1000000)), ((mkRat (66769) 500000), (mkRat (710649) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (395981) 1000000), (mkRat (40991) 50000)), ((mkRat (516123) 1000000), (mkRat (856117) 1000000))]
theorem bittt_node_rmppmmStage0Cut12_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox11 bittt_node_rmppmmStage0CutData12 = some bittt_node_rmppmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData13 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmppmmStage0CutBox13 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (105419) 1000000), (mkRat (511817) 1000000)), ((mkRat (66769) 500000), (mkRat (710649) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (12597) 125000), (mkRat (108211) 500000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]
theorem bittt_node_rmppmmStage0Cut13_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox12 bittt_node_rmppmmStage0CutData13 = some bittt_node_rmppmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData14 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmppmmStage0CutBox14 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (91249) 226750)), ((mkRat (10007) 100000), (mkRat (248261) 1000000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (12597) 125000), (mkRat (50517) 250000)), ((mkRat (185617) 250000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (795281) 1000000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]
theorem bittt_node_rmppmmStage0Cut14_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox13 bittt_node_rmppmmStage0CutData14 = some bittt_node_rmppmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmppmmStage0CutData15 : List Cut := (bittt_node_rmppmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmppmmStage0CutBox15 : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]
theorem bittt_node_rmppmmStage0Cut15_checked : fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0CutBox14 bittt_node_rmppmmStage0CutData15 = some bittt_node_rmppmmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rmppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0.coordinate.updates = some bittt_node_rmppmmStage0.coordinate.final := by
  let chunks := bittt_node_rmppmmStage0CutData1 ++ (bittt_node_rmppmmStage0CutData2 ++ (bittt_node_rmppmmStage0CutData3 ++ (bittt_node_rmppmmStage0CutData4 ++ (bittt_node_rmppmmStage0CutData5 ++ (bittt_node_rmppmmStage0CutData6 ++ (bittt_node_rmppmmStage0CutData7 ++ (bittt_node_rmppmmStage0CutData8 ++ (bittt_node_rmppmmStage0CutData9 ++ (bittt_node_rmppmmStage0CutData10 ++ (bittt_node_rmppmmStage0CutData11 ++ (bittt_node_rmppmmStage0CutData12 ++ (bittt_node_rmppmmStage0CutData13 ++ (bittt_node_rmppmmStage0CutData14 ++ (bittt_node_rmppmmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmppmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppmmStage0CutBox15 = bittt_node_rmppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0Input updates = some bittt_node_rmppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmppmmStage0Cut14_checked (bittt_node_rmppmmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rmppmmStage0Coordinate_checked :
    bittt_node_rmppmmStage0.coordinate.check .bittt bittt_node_rmppmmStage0Input bittt_node_rmppmmStage0Facts5 bittt_node_rmppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppmmStage0Factors_checked bittt_node_rmppmmStage0Cuts_checked

theorem bittt_node_rmppmmStage0_checked : bittt_node_rmppmmStage0.check .bittt bittt_node_rmppmmStage0Input (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppmmStage0Signs_checked bittt_node_rmppmmStage0Area_checked (bittt_node_rmppmmStage0Records_eq ▸ bittt_node_rmppmmStage0Coordinate_checked)

def bittt_node_rmppmmStage1Input : Box := [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]

def bittt_node_rmppmmStage1Facts0 : List SFact := (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmppmmStage1SignData1 : List SignStep := (bittt_node_rmppmmStage1.signs.drop 0).take 8
def bittt_node_rmppmmStage1Facts1 : List SFact := bittt_node_rmppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage1Facts0
theorem bittt_node_rmppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts0 bittt_node_rmppmmStage1SignData1 = some bittt_node_rmppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmppmmStage1SignData2 : List SignStep := (bittt_node_rmppmmStage1.signs.drop 8).take 8
def bittt_node_rmppmmStage1Facts2 : List SFact := bittt_node_rmppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage1Facts1
theorem bittt_node_rmppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts1 bittt_node_rmppmmStage1SignData2 = some bittt_node_rmppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmppmmStage1SignData3 : List SignStep := (bittt_node_rmppmmStage1.signs.drop 16).take 8
def bittt_node_rmppmmStage1Facts3 : List SFact := bittt_node_rmppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage1Facts2
theorem bittt_node_rmppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts2 bittt_node_rmppmmStage1SignData3 = some bittt_node_rmppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmppmmStage1SignData4 : List SignStep := (bittt_node_rmppmmStage1.signs.drop 24).take 8
def bittt_node_rmppmmStage1Facts4 : List SFact := bittt_node_rmppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage1Facts3
theorem bittt_node_rmppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts3 bittt_node_rmppmmStage1SignData4 = some bittt_node_rmppmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmppmmStage1SignData5 : List SignStep := (bittt_node_rmppmmStage1.signs.drop 32).take 8
def bittt_node_rmppmmStage1Facts5 : List SFact := bittt_node_rmppmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage1Facts4
theorem bittt_node_rmppmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts4 bittt_node_rmppmmStage1SignData5 = some bittt_node_rmppmmStage1Facts5 := by
  decide +kernel

def bittt_node_rmppmmStage1SignData6 : List SignStep := (bittt_node_rmppmmStage1.signs.drop 40).take 2
def bittt_node_rmppmmStage1Facts6 : List SFact := bittt_node_rmppmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppmmStage1Facts5
theorem bittt_node_rmppmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts5 bittt_node_rmppmmStage1SignData6 = some bittt_node_rmppmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts0 bittt_node_rmppmmStage1.signs = some bittt_node_rmppmmStage1Facts6 := by
  let chunks := bittt_node_rmppmmStage1SignData1 ++ (bittt_node_rmppmmStage1SignData2 ++ (bittt_node_rmppmmStage1SignData3 ++ (bittt_node_rmppmmStage1SignData4 ++ (bittt_node_rmppmmStage1SignData5 ++ (bittt_node_rmppmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts0 steps = some bittt_node_rmppmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmppmmStage1Signs1_checked (replaySigns_compose bittt_node_rmppmmStage1Signs2_checked (replaySigns_compose bittt_node_rmppmmStage1Signs3_checked (replaySigns_compose bittt_node_rmppmmStage1Signs4_checked (replaySigns_compose bittt_node_rmppmmStage1Signs5_checked (bittt_node_rmppmmStage1Signs6_checked))))))

theorem bittt_node_rmppmmStage1Seeds0_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds1_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds2_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds3_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds4_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds5_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds6_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds7_checked :
    (listSlice bittt_node_rmppmmStage1.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Seeds_checked : bittt_node_rmppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmmStage1Seeds0_checked, bittt_node_rmppmmStage1Seeds1_checked, bittt_node_rmppmmStage1Seeds2_checked, bittt_node_rmppmmStage1Seeds3_checked, bittt_node_rmppmmStage1Seeds4_checked, bittt_node_rmppmmStage1Seeds5_checked, bittt_node_rmppmmStage1Seeds6_checked, bittt_node_rmppmmStage1Seeds7_checked]

def bittt_node_rmppmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (480669049809) 1000000000000))⟩,
    ⟨13, true, ((mkRat (693303) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (423622692363) 1000000000000))⟩,
    ⟨23, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (142427315199) 250000000000))⟩,
    ⟨29, true, ((mkRat (376921802283) 1000000000000))⟩,
    ⟨34, true, ((mkRat (227580526737) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (97644002557) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (2849129957) 20000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (317709869837) 1000000000000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (143261670847) 500000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (3114523839) 4000000000))⟩,
    ⟨19, false, ((mkRat (3011974777) 4000000000))⟩,
    ⟨23, false, ((mkRat (36703440741) 100000000000))⟩,
    ⟨34, false, ((mkRat (96995788523) 100000000000))⟩,
    ⟨39, false, ((mkRat (726679501789) 1000000000000))⟩,
    ⟨48, false, ((mkRat (18907856969) 25000000000))⟩,
    ⟨123, false, ((mkRat (560528821631) 1000000000000))⟩,
    ⟨124, false, ((mkRat (219676189869) 500000000000))⟩,
    ⟨127, false, ((mkRat (178155077209) 200000000000))⟩,
    ⟨128, false, ((mkRat (172878991329) 200000000000))⟩,
    ⟨134, false, ((mkRat (24708113237) 62500000000))⟩,
    ⟨137, false, ((mkRat (286927) 500000))⟩,
    ⟨138, false, ((mkRat (31816116557) 50000000000))⟩,
    ⟨147, false, ((mkRat (20339177523) 62500000000))⟩,
    ⟨234, false, ((mkRat (542641781391) 1000000000000))⟩,
    ⟨247, false, ((mkRat (165044240429) 200000000000))⟩,
    ⟨248, false, ((mkRat (29539) 40000))⟩,
    ⟨348, false, ((mkRat (20671067271) 40000000000))⟩,
    ⟨26, false, ((mkRat (36207) 200000))⟩,
    ⟨136, false, ((mkRat (374529) 1000000))⟩,
    ⟨127, true, ((mkRat (503709) 1000000))⟩,
    ⟨167, false, ((mkRat (88097) 125000))⟩,
    ⟨123, true, ((mkRat (390251) 1000000))⟩,
    ⟨128, true, ((mkRat (67449) 125000))⟩,
    ⟨129, true, ((mkRat (88111) 200000))⟩,
    ⟨136, true, ((mkRat (274553) 1000000))⟩,
    ⟨39, true, ((mkRat (251683) 1000000))⟩,
    ⟨134, true, ((mkRat (36561) 250000))⟩,
    ⟨26, true, ((mkRat (128283) 1000000))⟩,
    ⟨16, false, ((mkRat (636063) 1000000))⟩,
    ⟨356, true, ((mkRat (1911) 20000))⟩,
    ⟨168, true, ((mkRat (436099) 1000000))⟩,
    ⟨169, true, ((mkRat (351071) 1000000))⟩,
    ⟨239, true, ((mkRat (94827) 1000000))⟩,
    ⟨139, true, ((mkRat (19567) 200000))⟩,
    ⟨249, true, ((mkRat (39987) 250000))⟩,
    ⟨12, false, ((mkRat (362049) 500000))⟩,
    ⟨13, false, ((mkRat (114699) 125000))⟩,
    ⟨23, true, ((mkRat (314283) 1000000))⟩,
    ⟨49, true, ((mkRat (138321) 500000))⟩,
    ⟨123, true, ((mkRat (460553) 1000000))⟩,
    ⟨128, true, ((mkRat (622099) 1000000))⟩,
    ⟨129, true, ((mkRat (537071) 1000000))⟩,
    ⟨136, true, ((mkRat (146183) 500000))⟩,
    ⟨469, true, ((mkRat (31299) 200000))⟩,
    ⟨26, true, ((mkRat (65947) 500000))⟩,
    ⟨346, false, ((mkRat (428169) 1000000))⟩,
    ⟨467, false, ((mkRat (336329) 500000))⟩,
    ⟨129, false, ((mkRat (693651) 1000000))⟩,
    ⟨239, true, ((mkRat (29939) 250000))⟩,
    ⟨23, true, ((mkRat (158947) 500000))⟩,
    ⟨123, true, ((mkRat (239183) 500000))⟩,
    ⟨26, true, ((mkRat (132493) 1000000))⟩,
    ⟨136, true, ((mkRat (3711) 12500))⟩,
    ⟨39, true, ((mkRat (255381) 1000000))⟩,
    ⟨137, true, ((mkRat (33877) 125000))⟩,
    ⟨168, true, ((mkRat (91401) 200000))⟩,
    ⟨169, true, ((mkRat (376463) 1000000))⟩,
    ⟨369, true, ((mkRat (58771) 500000))⟩,
    ⟨23, true, ((mkRat (318493) 1000000))⟩,
    ⟨123, true, ((mkRat (1509) 3125))⟩,
    ⟨128, true, ((mkRat (128601) 200000))⟩,
    ⟨129, true, ((mkRat (562463) 1000000))⟩,
    ⟨136, true, ((mkRat (298023) 1000000))⟩,
    ⟨26, true, ((mkRat (8287) 62500))⟩,
    ⟨23, true, ((mkRat (4978) 15625))⟩,
    ⟨123, true, ((mkRat (484023) 1000000))⟩,
    ⟨26, true, ((mkRat (132609) 1000000))⟩,
    ⟨136, true, ((mkRat (298313) 1000000))⟩,
    ⟨39, true, ((mkRat (270103) 1000000))⟩,
    ⟨137, true, ((mkRat (68481) 250000))⟩,
    ⟨168, true, ((mkRat (231151) 500000))⟩,
    ⟨169, true, ((mkRat (96657) 250000))⟩,
    ⟨369, true, ((mkRat (119497) 1000000))⟩,
    ⟨23, true, ((mkRat (318609) 1000000))⟩,
    ⟨123, true, ((mkRat (484313) 1000000))⟩,
    ⟨128, true, ((mkRat (324151) 500000))⟩,
    ⟨129, true, ((mkRat (143157) 250000))⟩,
    ⟨136, true, ((mkRat (149193) 500000))⟩,
    ⟨26, true, ((mkRat (33153) 250000))⟩,
    ⟨16, false, ((mkRat (158983) 250000))⟩,
    ⟨23, true, ((mkRat (79653) 250000))⟩,
    ⟨123, true, ((mkRat (242193) 500000))⟩,
    ⟨234, true, ((mkRat (322417) 1000000))⟩,
    ⟨136, true, ((mkRat (59681) 200000))⟩,
    ⟨39, true, ((mkRat (13713) 50000))⟩,
    ⟨137, true, ((mkRat (274111) 1000000))⟩,
    ⟨168, true, ((mkRat (92729) 200000))⟩,
    ⟨169, true, ((mkRat (390257) 1000000))⟩,
    ⟨369, true, ((mkRat (119933) 1000000))⟩,
    ⟨12, false, ((mkRat (723967) 1000000))⟩,
    ⟨13, false, ((mkRat (917461) 1000000))⟩,
    ⟨123, true, ((mkRat (96881) 200000))⟩,
    ⟨249, true, ((mkRat (9051) 40000))⟩,
    ⟨128, true, ((mkRat (129929) 200000))⟩,
    ⟨129, true, ((mkRat (576257) 1000000))⟩,
    ⟨136, true, ((mkRat (29841) 100000))⟩,
    ⟨469, true, ((mkRat (173301) 1000000))⟩,
    ⟨16, false, ((mkRat (635707) 1000000))⟩,
    ⟨239, true, ((mkRat (62359) 500000))⟩,
    ⟨123, true, ((mkRat (48441) 100000))⟩,
    ⟨234, true, ((mkRat (322487) 1000000))⟩,
    ⟨136, true, ((mkRat (298411) 1000000))⟩,
    ⟨39, true, ((mkRat (275187) 1000000))⟩,
    ⟨137, true, ((mkRat (274123) 1000000))⟩,
    ⟨168, true, ((mkRat (92797) 200000))⟩,
    ⟨169, true, ((mkRat (391411) 1000000))⟩,
    ⟨369, true, ((mkRat (60029) 500000))⟩,
    ⟨12, false, ((mkRat (361871) 500000))⟩,
    ⟨13, false, ((mkRat (229309) 250000))⟩,
    ⟨123, true, ((mkRat (484411) 1000000))⟩,
    ⟨139, true, ((mkRat (70223) 500000))⟩,
    ⟨249, true, ((mkRat (14369) 62500))⟩,
    ⟨128, true, ((mkRat (129997) 200000))⟩,
    ⟨129, true, ((mkRat (577411) 1000000))⟩,
    ⟨469, true, ((mkRat (8711) 50000))⟩,
    ⟨16, false, ((mkRat (158883) 250000))⟩,
    ⟨19, false, ((mkRat (188147) 250000))⟩,
    ⟨239, true, ((mkRat (15591) 125000))⟩,
    ⟨234, true, ((mkRat (322567) 1000000))⟩,
    ⟨39, true, ((mkRat (275453) 1000000))⟩,
    ⟨137, true, ((mkRat (68531) 250000))⟩,
    ⟨168, true, ((mkRat (464071) 1000000))⟩,
    ⟨169, true, ((mkRat (391771) 1000000))⟩,
    ⟨369, true, ((mkRat (24019) 200000))⟩,
    ⟨12, false, ((mkRat (723567) 1000000))⟩,
    ⟨13, false, ((mkRat (917061) 1000000))⟩,
    ⟨139, true, ((mkRat (14161) 100000))⟩,
    ⟨249, true, ((mkRat (115529) 500000))⟩,
    ⟨128, true, ((mkRat (650071) 1000000))⟩,
    ⟨129, true, ((mkRat (577771) 1000000))⟩,
    ⟨469, true, ((mkRat (174513) 1000000))⟩,
    ⟨16, false, ((mkRat (19853) 31250))⟩,
    ⟨19, false, ((mkRat (23507) 31250))⟩,
    ⟨239, true, ((mkRat (124739) 1000000))⟩,
    ⟨234, true, ((mkRat (80657) 250000))⟩,
    ⟨39, true, ((mkRat (275531) 1000000))⟩,
    ⟨168, true, ((mkRat (464093) 1000000))⟩,
    ⟨169, true, ((mkRat (195941) 500000))⟩,
    ⟨369, true, ((mkRat (120107) 1000000))⟩,
    ⟨12, false, ((mkRat (723331) 1000000))⟩,
    ⟨13, false, ((mkRat (36673) 40000))⟩,
    ⟨139, true, ((mkRat (141981) 1000000))⟩,
    ⟨249, true, ((mkRat (115709) 500000))⟩,
    ⟨128, true, ((mkRat (650093) 1000000))⟩,
    ⟨129, true, ((mkRat (288941) 500000))⟩,
    ⟨469, true, ((mkRat (43651) 250000))⟩,
    ⟨16, false, ((mkRat (79381) 125000))⟩,
    ⟨19, false, ((mkRat (375997) 500000))⟩,
    ⟨239, true, ((mkRat (124747) 1000000))⟩,
    ⟨39, true, ((mkRat (275557) 1000000))⟩,
    ⟨168, true, ((mkRat (232049) 500000))⟩,
    ⟨169, true, ((mkRat (97979) 250000))⟩,
    ⟨369, true, ((mkRat (120111) 1000000))⟩,
    ⟨12, false, ((mkRat (723083) 1000000))⟩,
    ⟨13, false, ((mkRat (916577) 1000000))⟩,
    ⟨139, true, ((mkRat (1421) 10000))⟩,
    ⟨128, true, ((mkRat (325049) 500000))⟩,
    ⟨129, true, ((mkRat (144479) 250000))⟩,
    ⟨16, false, ((mkRat (634837) 1000000))⟩,
    ⟨19, false, ((mkRat (187953) 250000))⟩,
    ⟨234, true, ((mkRat (322799) 1000000))⟩,
    ⟨346, true, ((mkRat (6249) 20000))⟩,
    ⟨39, true, ((mkRat (55113) 200000))⟩,
    ⟨168, true, ((mkRat (4641) 10000))⟩,
    ⟨169, true, ((mkRat (391927) 1000000))⟩,
    ⟨12, false, ((mkRat (90359) 125000))⟩,
    ⟨128, true, ((mkRat (6501) 10000))⟩,
    ⟨345, true, ((mkRat (11301) 40000))⟩,
    ⟨235, false, ((mkRat (439463) 1000000))⟩,
    ⟨16, false, ((mkRat (634663) 1000000))⟩,
    ⟨356, false, ((mkRat (253463) 1000000))⟩,
    ⟨56, false, ((mkRat (80079) 200000))⟩,
    ⟨12, false, ((mkRat (361349) 500000))⟩,
    ⟨13, false, ((mkRat (28631) 31250))⟩,
    ⟨25, false, ((mkRat (48843) 100000))⟩,
    ⟨24, false, ((mkRat (28631) 31250))⟩]
theorem bittt_node_rmppmmStage1Records_eq : bittt_node_rmppmmStage1Records = bittt_node_rmppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppmmStage1Area0_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area1_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area2_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area3_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area4_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area5_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area6_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area7_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area8_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area9_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area10_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area11_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area12_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area13_checked :
    bittt_node_rmppmmStage1.area.checkSlice .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records (156,3) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Area_checked :
    bittt_node_rmppmmStage1.area.check .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 3)] bittt_node_rmppmmStage1Records_eq (by decide +kernel) bittt_node_rmppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmmStage1Area0_checked, bittt_node_rmppmmStage1Area1_checked, bittt_node_rmppmmStage1Area2_checked, bittt_node_rmppmmStage1Area3_checked, bittt_node_rmppmmStage1Area4_checked, bittt_node_rmppmmStage1Area5_checked, bittt_node_rmppmmStage1Area6_checked, bittt_node_rmppmmStage1Area7_checked, bittt_node_rmppmmStage1Area8_checked, bittt_node_rmppmmStage1Area9_checked, bittt_node_rmppmmStage1Area10_checked, bittt_node_rmppmmStage1Area11_checked, bittt_node_rmppmmStage1Area12_checked, bittt_node_rmppmmStage1Area13_checked]

theorem bittt_node_rmppmmStage1Factors0_checked :
    (listSlice bittt_node_rmppmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Factors1_checked :
    (listSlice bittt_node_rmppmmStage1.coordinate.factors (8,6)).all (CoordinateFactor.check .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppmmStage1Factors_checked : bittt_node_rmppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppmmStage1Factors0_checked, bittt_node_rmppmmStage1Factors1_checked]

def bittt_node_rmppmmStage1CutData1 : List Cut := (bittt_node_rmppmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmppmmStage1CutBox1 : Box := [((mkRat (693303) 1000000), (mkRat (902153) 1000000)), ((mkRat (400541) 500000), (mkRat (28631) 31250)), ((mkRat (69051) 200000), (mkRat (397727) 1000000)), ((mkRat (51543) 500000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]
theorem bittt_node_rmppmmStage1Cut1_checked : fastRefineBox (bittt_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1CutData1 = some bittt_node_rmppmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmppmmStage1CutData2 : List Cut := (bittt_node_rmppmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmppmmStage1CutBox2 : Box := [((mkRat (26047) 31250), (mkRat (902153) 1000000)), ((mkRat (400541) 500000), (mkRat (414077) 500000)), ((mkRat (9517) 25000), (mkRat (397727) 1000000)), ((mkRat (51543) 500000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (779653) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (153633) 250000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]
theorem bittt_node_rmppmmStage1Cut2_checked : fastRefineBox (bittt_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage1CutBox1 bittt_node_rmppmmStage1CutData2 = some bittt_node_rmppmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmppmmStage1CutData3 : List Cut := (bittt_node_rmppmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmppmmStage1CutBox3 : Box := [((mkRat (26047) 31250), (mkRat (902153) 1000000)), ((mkRat (400541) 500000), (mkRat (414077) 500000)), ((mkRat (9517) 25000), (mkRat (397727) 1000000)), ((mkRat (51543) 500000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (779653) 1000000), 1), ((mkRat (345873) 500000), (mkRat (868723) 1000000)), ((mkRat (153633) 250000), (mkRat (811507) 1000000)), ((mkRat (821901) 1000000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]
theorem bittt_node_rmppmmStage1Cut3_checked : fastRefineBox (bittt_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage1CutBox2 bittt_node_rmppmmStage1CutData3 = some bittt_node_rmppmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmppmmStage1CutData4 : List Cut := (bittt_node_rmppmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmppmmStage1CutBox4 : Box := [((mkRat (26047) 31250), (mkRat (902153) 1000000)), ((mkRat (400541) 500000), (mkRat (51287) 62500)), ((mkRat (9517) 25000), (mkRat (397727) 1000000)), ((mkRat (51543) 500000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (609713) 1000000)), ((mkRat (718451) 1000000), (mkRat (733231) 1000000)), ((mkRat (18669) 100000), (mkRat (50517) 250000)), ((mkRat (779653) 1000000), 1), ((mkRat (345873) 500000), (mkRat (868723) 1000000)), ((mkRat (153633) 250000), (mkRat (811507) 1000000)), ((mkRat (821901) 1000000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))]
theorem bittt_node_rmppmmStage1Cut4_checked : fastRefineBox (bittt_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage1CutBox3 bittt_node_rmppmmStage1CutData4 = some bittt_node_rmppmmStage1CutBox4 := by
  decide +kernel

theorem bittt_node_rmppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1.coordinate.updates = some bittt_node_rmppmmStage1.coordinate.final := by
  let chunks := bittt_node_rmppmmStage1CutData1 ++ (bittt_node_rmppmmStage1CutData2 ++ (bittt_node_rmppmmStage1CutData3 ++ (bittt_node_rmppmmStage1CutData4)))
  have hUpdates : chunks = bittt_node_rmppmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppmmStage1CutBox4 = bittt_node_rmppmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage1Input updates = some bittt_node_rmppmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmppmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmppmmStage1Cut3_checked (bittt_node_rmppmmStage1Cut4_checked)))))

theorem bittt_node_rmppmmStage1Coordinate_checked :
    bittt_node_rmppmmStage1.coordinate.check .bittt bittt_node_rmppmmStage1Input bittt_node_rmppmmStage1Facts6 bittt_node_rmppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppmmStage1Factors_checked bittt_node_rmppmmStage1Cuts_checked

theorem bittt_node_rmppmmStage1_checked : bittt_node_rmppmmStage1.check .bittt bittt_node_rmppmmStage1Input (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppmmStage1Signs_checked bittt_node_rmppmmStage1Area_checked (bittt_node_rmppmmStage1Records_eq ▸ bittt_node_rmppmmStage1Coordinate_checked)

theorem bittt_node_rmppmmEnd_checked : bittt_node_rmppmmEnd.check .bittt [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))] (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmppmmStage1_checked
  decide +kernel

def bittt_node_rmppmm : Branch :=
  .refine bittt_node_rmppmmStage0 (.coordinateEnd bittt_node_rmppmmEnd)

theorem bittt_node_rmppmm_checked : bittt_node_rmppmm.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  change bittt_node_rmppmmStage0.check .bittt bittt_node_rmppmmStage0Input (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) && (bittt_node_rmppmmEnd.check .bittt [((mkRat (693303) 1000000), (mkRat (18571) 20000)), ((mkRat (693303) 1000000), (mkRat (92283) 100000)), ((mkRat (300211) 1000000), (mkRat (397727) 1000000)), ((mkRat (10007) 100000), (mkRat (56369) 250000)), ((mkRat (53571) 500000), (mkRat (370503) 1000000)), ((mkRat (35331) 250000), (mkRat (695559) 1000000)), ((mkRat (611021) 1000000), (mkRat (733231) 1000000)), ((mkRat (111279) 1000000), (mkRat (50517) 250000)), ((mkRat (770747) 1000000), 1), ((mkRat (122047) 200000), (mkRat (174813) 200000)), ((mkRat (498761) 1000000), (mkRat (167709) 200000)), ((mkRat (205433) 250000), 1), ((mkRat (418001) 1000000), (mkRat (162187) 200000)), ((mkRat (543661) 1000000), (mkRat (106521) 125000))] (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))) = true
  rw [bittt_node_rmppmmStage0_checked, bittt_node_rmppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
