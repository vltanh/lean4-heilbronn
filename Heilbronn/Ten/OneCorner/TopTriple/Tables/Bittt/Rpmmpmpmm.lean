module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 4, ((2, 4, 6), true)⟩ 8 4 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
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
    .support ⟨(4, 6, 7), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 1, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (85989841211) 113375000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (652932303) 1000000000)))], #[⟨.relation (.fan (0, 1, 4) 6), [30, 14, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 10, 5, 6, 34], ⟨areaIndex (0, 3, 5), true, ((mkRat (15289) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 19, 3, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 13, 39, 1, 4, 11, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (57791) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [3, 25, 39, 8, 4, 18, 31], ⟨areaIndex (3, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [35, 4, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (179301) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [20, 4, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5, 6] false), [30], ⟨areaIndex (0, 4, 8), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 0, 3, true⟩, [30, 14, 7, 2, 29, 32], ⟨areaIndex (0, 3, 6), false, ((mkRat (766901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 4, 8, true⟩, [30, 14, 7, 2, 44, 15], ⟨areaIndex (4, 6, 8), true, ((mkRat (100431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 4, 8, true⟩, [45, 41, 8, 38, 44, 20, 46], ⟨areaIndex (4, 5, 8), true, ((mkRat (15299) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [34, 47, 10, 6, 4, 43], ⟨areaIndex (0, 3, 5), true, ((mkRat (31779) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (66) 125), (mkRat (73) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (170789) 500000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (85989841211) 113375000000))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (31329) 15625)⟩, [20, 36], ⟨areaIndex (2, 4, 8), true, ((mkRat (37629) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [20, 1, 44, 40, 43, 13, 32], ⟨areaIndex (1, 5, 8), true, ((mkRat (147899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [50, 1, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (333899) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 42 (0, 1, 3) false, [((mkRat (-179301) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 51 (0, 1, 8) false, [((mkRat (-333899) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 49 (2, 4, 8) false, [((mkRat (-37629) 200000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 37 (0, 1, 6) false, [((mkRat (108211) 500000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 23 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 27 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 48 (0, 3, 5) true, [((mkRat (-31779) 250000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 6 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 7 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 9 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 10 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 45 (0, 3, 6) true, [((mkRat (766901) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 11 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 14 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 16 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 12 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩],
    [⟨0, 0, true, ((mkRat (179301) 500000))⟩,
    ⟨1, 0, true, ((mkRat (47313) 125000))⟩,
    ⟨2, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (279) 1000))⟩,
    ⟨3, 10, true, ((mkRat (93429) 200000))⟩,
    ⟨4, 8, true, ((mkRat (680281) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨5, 10, true, ((mkRat (586607) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (628209) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (306177) 500000))⟩,
    ⟨8, 6, false, ((mkRat (312161) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨10, 13, false, ((mkRat (218787) 250000))⟩,
    ⟨11, 12, true, ((mkRat (30049) 62500))⟩,
    ⟨11, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨12, 13, false, ((mkRat (827861) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (861687) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (68819) 500000))⟩,
    ⟨15, 4, true, ((mkRat (131401) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (67999) 250000))⟩,
    ⟨16, 7, true, ((mkRat (231101) 500000))⟩,
    ⟨17, 5, true, ((mkRat (156067) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (14237) 20000))⟩,
    ⟨18, 5, true, ((mkRat (99499) 500000))⟩,
    ⟨19, 7, false, ((mkRat (438179) 500000))⟩,
    ⟨20, 2, false, ((mkRat (248261) 1000000))⟩,
    ⟨21, 10, true, ((mkRat (594383) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨22, 11, true, ((mkRat (185237) 250000))⟩,
    ⟨23, 1, true, ((mkRat (74921) 200000))⟩,
    ⟨24, 1, false, ((mkRat (929921) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨6, 9, false, ((mkRat (844343) 1000000))⟩,
    ⟨26, 4, false, ((mkRat (651869) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (496809) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (768899) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (259187) 500000))⟩,
    ⟨11, 13, true, ((mkRat (395981) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (409667) 500000))⟩,
    ⟨13, 12, false, ((mkRat (428099) 500000))⟩,
    ⟨28, 4, true, ((mkRat (145021) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (3713) 25000))⟩,
    ⟨16, 6, false, ((mkRat (108211) 500000))⟩,
    ⟨18, 4, false, ((mkRat (462159) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (14479) 62500))⟩,
    ⟨29, 5, false, ((mkRat (425019) 1000000))⟩,
    ⟨29, 6, true, ((mkRat (62887) 500000))⟩,
    ⟨29, 7, true, ((mkRat (253283) 500000))⟩,
    ⟨21, 10, true, ((mkRat (639751) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (795239) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (46401) 62500))⟩,
    ⟨23, 2, true, ((mkRat (12501) 125000))⟩,
    ⟨24, 1, false, ((mkRat (464631) 500000))⟩,
    ⟨25, 10, false, ((mkRat (875057) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (48697) 100000))⟩,
    ⟨6, 9, false, ((mkRat (33759) 40000))⟩,
    ⟨7, 3, true, ((mkRat (11893) 40000))⟩,
    ⟨7, 5, false, ((mkRat (14089) 40000))⟩,
    ⟨30, 7, true, ((mkRat (541019) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (108343) 200000))⟩,
    ⟨11, 13, true, ((mkRat (208271) 500000))⟩,
    ⟨12, 13, false, ((mkRat (101673) 125000))⟩,
    ⟨13, 12, false, ((mkRat (852723) 1000000))⟩,
    ⟨28, 4, true, ((mkRat (158847) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (161879) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (135911) 250000))⟩,
    ⟨18, 4, false, ((mkRat (9059) 31250))⟩,
    ⟨18, 5, true, ((mkRat (12181) 50000))⟩,
    ⟨29, 6, true, ((mkRat (158079) 1000000))⟩,
    ⟨29, 7, true, ((mkRat (56327) 100000))⟩,
    ⟨20, 2, false, ((mkRat (228657) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (49721) 125000))⟩,
    ⟨21, 10, true, ((mkRat (641541) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (408939) 500000))⟩,
    ⟨22, 11, true, ((mkRat (766737) 1000000))⟩],
    [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (228657) 1000000)), ((mkRat (11893) 40000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (641541) 1000000), (mkRat (875057) 1000000)), ((mkRat (766737) 1000000), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]⟩⟩

def bittt_node_rpmmpmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-256891797373) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-221560916989) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-1704506821) 7812500000)),
    .box (0, 6, 7) false ((mkRat (-27803138361) 100000000000)),
    .box (0, 6, 8) false ((mkRat (-14493879907) 100000000000)),
    .box (0, 6, 9) false ((mkRat (-64548808001) 500000000000)),
    .box (1, 2, 9) true ((mkRat (117586999) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-1056805619) 6250000000)),
    .box (1, 5, 6) true ((mkRat (4840632403) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-10957336589) 50000000000)),
    .box (1, 5, 8) true ((mkRat (-57675735921) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-52268688001) 500000000000)),
    .box (1, 6, 8) true ((mkRat (27271217843) 500000000000)),
    .box (1, 8, 9) false ((mkRat (79186909893) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-14374263) 250000000)),
    .box (2, 4, 6) true ((mkRat (-617265533) 6250000000)),
    .box (2, 5, 6) false ((mkRat (89210393) 3125000000)),
    .box (2, 5, 7) false ((mkRat (-596979223) 4000000000)),
    .box (2, 5, 8) false ((mkRat (-129986606749) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-37999763407) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-32686081073) 125000000000)),
    .box (2, 6, 8) false ((mkRat (-271641799591) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (1056701473) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-28806986001) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-21112687703) 62500000000)),
    .box (3, 5, 9) false ((mkRat (-959875403) 12500000000)),
    .box (3, 6, 8) false ((mkRat (-113986521581) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-1155874929) 4000000000)),
    .box (4, 5, 9) true ((mkRat (-22675480401) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-3134558769) 25000000000)),
    .box (4, 6, 9) true ((mkRat (-67108360783) 1000000000000)),
    .box (5, 6, 7) false ((mkRat (-22324757741) 200000000000)),
    .box (5, 6, 8) false ((mkRat (-13179734993) 200000000000)),
    .box (5, 6, 9) false ((mkRat (-55009493283) 1000000000000)),
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(0, 4, 8), [5], 9, ((0, 8, 9), false)⟩ false ((mkRat (25883476859) 40000000000)),
    .capacity ⟨(1, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (33093780683) 50000000000)),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 5, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 6) false, ((mkRat (109596644937) 1000000000000))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (113630945303) 125000000000))),
    (.floor (0, 3, 8) true, ((mkRat (566649091551) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (28806986001) 62500000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.floor (4, 5, 7) true, ((mkRat (1155874929) 4000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (49721) 125000))),
    (.cap (0, 3, 5) true .box, ((mkRat (42004475621) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (3420846579) 4000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (25883476859) 40000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (27339478337) 100000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (13567269139) 25000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (1880398499) 6250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (16248568067) 31250000000)))], #[⟨.relation (.fan (0, 1, 4) 6), [13, 6, 0], ⟨areaIndex (0, 1, 4), true, ((mkRat (73899) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [29, 13, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (26471) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [35, 13, 15], ⟨areaIndex (4, 5, 6), false, ((mkRat (7179) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 8⟩), [5, 1, 37, 8, 32], ⟨areaIndex (0, 1, 5), true, ((mkRat (5689) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 8, 4, 5, 32], ⟨areaIndex (0, 3, 5), true, ((mkRat (26511) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 8, 4, 5, 30], ⟨areaIndex (0, 4, 8), true, ((mkRat (51051) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 8⟩), [15, 1, 16, 40, 38], ⟨areaIndex (1, 5, 8), true, ((mkRat (91809) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 5⟩), [13, 7, 15, 6, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (30119) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 42, 16, 5, 43, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (50773) 250000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [19, 8, 25, 41, 21, 5, 36], ⟨areaIndex (0, 5, 7), true, ((mkRat (104471) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 4 7 8 9), [25, 9, 28, 5, 26, 8, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (47453) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 42, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (3263) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [13, 6, 44], ⟨areaIndex (0, 1, 4), true, ((mkRat (67319) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [24, 5, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (486439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [48, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (1397) 3125))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [18, 34, 12], ⟨areaIndex (1, 3, 5), true, ((mkRat (197221) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 45], ⟨areaIndex (1, 5, 8), true, ((mkRat (97273) 250000))⟩⟩,
    ⟨.support (.relation (.supportQuad (1, 4, 5, 0) [6] false 0)) ⟨areaIndex (0, 1, 4), areaIndex (1, 4, 5), areaIndex (0, 1, 5), (mkRat (2697) 5000)⟩, [49, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (2977) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 49, 14, 50, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (118287) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 51, 16, 5, 53, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (43447) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 51, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (55601) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [34, 3, 49], ⟨areaIndex (0, 1, 3), true, ((mkRat (702951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [57, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (92801) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (80647) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 59, 16, 5, 60, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (56127) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 59, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (17841) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (14733) 31250))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 61], ⟨areaIndex (1, 5, 8), true, ((mkRat (102627) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 63, 16, 5, 64, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (227951) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 63, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (36091) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [66, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (59341) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 65], ⟨areaIndex (1, 5, 8), true, ((mkRat (413951) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 67, 16, 5, 68, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (229521) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 67, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (58033) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [70, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (95233) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 69], ⟨areaIndex (1, 5, 8), true, ((mkRat (415521) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 71, 16, 5, 72, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (14389) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 71, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (72699) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [74, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (119199) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 73], ⟨areaIndex (1, 5, 8), true, ((mkRat (13007) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 75, 16, 5, 76, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (28817) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 75, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (291073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [78, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (477073) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 77], ⟨areaIndex (1, 5, 8), true, ((mkRat (52067) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 79, 16, 5, 80, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (230673) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 79, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (58239) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [82, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (95439) 200000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 81], ⟨areaIndex (1, 5, 8), true, ((mkRat (416673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [36, 47, 22, 20, 52, 12, 84], ⟨areaIndex (1, 5, 9), true, ((mkRat (251099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [85, 54, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (492949) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 8), [15, 83, 16, 5, 84, 6, 29], ⟨areaIndex (5, 6, 8), true, ((mkRat (115367) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 83, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (18203) 62500))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [1, 26, 10, 55, 86, 25, 31], ⟨areaIndex (1, 8, 9), true, ((mkRat (141937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [88, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (7457) 15625))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [15, 16, 87], ⟨areaIndex (1, 5, 8), true, ((mkRat (208367) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 8, 9, true⟩, [35, 23, 15, 13, 89, 47, 27], ⟨areaIndex (6, 8, 9), true, ((mkRat (27179) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [36, 47, 22, 20, 52, 12, 91], ⟨areaIndex (1, 5, 9), true, ((mkRat (25111) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [93, 54, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (3081) 6250))⟩⟩,
    ⟨.relation (.six 1 6 0 4 5 8), [5, 16, 8, 13, 90, 15, 38], ⟨areaIndex (4, 5, 8), true, ((mkRat (291271) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [1, 26, 10, 55, 94, 25, 31], ⟨areaIndex (1, 8, 9), true, ((mkRat (141939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [95, 5, 8], ⟨areaIndex (0, 4, 8), true, ((mkRat (477271) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 58 (0, 1, 3) false, [((mkRat (-702951) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 97 (0, 4, 8) false, [((mkRat (-477271) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 49 (0, 1, 4) false, [((mkRat (-67319) 200000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 19 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 14 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 12 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 11 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 13 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 47 (4, 8, 9) false, [((mkRat (-47453) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 20 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 22 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 7 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 5 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 6 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 8 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 15 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 96 (1, 8, 9) false, [((mkRat (-141939) 1000000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 92 (6, 8, 9) false, [((mkRat (-27179) 250000), []), (-1, [6, 11]), (1, [6, 13]), (1, [7, 10]), (-1, [7, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (203361) 500000))⟩,
    ⟨0, 2, true, ((mkRat (100079) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (702951) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (705241) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (793091) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (846209) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (67319) 200000))⟩,
    ⟨5, 1, false, ((mkRat (916537) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (874983) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (130159) 250000))⟩,
    ⟨8, 9, false, ((mkRat (827263) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (999549) 1000000))⟩,
    ⟨9, 11, false, ((mkRat (193939) 200000))⟩,
    ⟨10, 3, true, ((mkRat (368909) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (9327) 31250))⟩,
    ⟨11, 7, true, ((mkRat (624587) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (76599) 100000))⟩,
    ⟨13, 13, false, ((mkRat (802119) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (30551) 50000))⟩,
    ⟨14, 13, true, ((mkRat (28591) 62500))⟩,
    ⟨15, 13, false, ((mkRat (12287) 15625))⟩,
    ⟨16, 12, false, ((mkRat (10521) 12500))⟩,
    ⟨17, 4, true, ((mkRat (171687) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (182873) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (211687) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (631219) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (54827) 250000))⟩,
    ⟨20, 5, true, ((mkRat (266537) 1000000))⟩,
    ⟨20, 10, true, ((mkRat (156277) 200000))⟩,
    ⟨20, 11, false, ((mkRat (114937) 125000))⟩,
    ⟨21, 6, true, ((mkRat (92571) 500000))⟩,
    ⟨21, 7, true, ((mkRat (659591) 1000000))⟩,
    ⟨22, 13, false, ((mkRat (195357) 250000))⟩,
    ⟨23, 13, false, ((mkRat (190861) 250000))⟩,
    ⟨24, 2, false, ((mkRat (35291) 250000))⟩,
    ⟨24, 3, false, ((mkRat (397721) 1000000))⟩,
    ⟨25, 8, true, ((mkRat (943213) 1000000))⟩,
    ⟨25, 11, true, ((mkRat (845763) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (82351) 125000))⟩,
    ⟨0, 2, true, ((mkRat (25367) 250000))⟩,
    ⟨2, 10, true, ((mkRat (4933) 6250))⟩,
    ⟨4, 0, true, ((mkRat (846309) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (219951) 250000))⟩,
    ⟨6, 9, true, ((mkRat (542811) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (174373) 200000))⟩,
    ⟨7, 9, true, ((mkRat (543559) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (72317) 100000))⟩,
    ⟨9, 0, false, ((mkRat (466617) 500000))⟩,
    ⟨10, 0, true, ((mkRat (46437) 50000))⟩,
    ⟨10, 3, true, ((mkRat (198259) 500000))⟩,
    ⟨10, 4, true, ((mkRat (2073) 10000))⟩,
    ⟨10, 5, false, ((mkRat (268553) 1000000))⟩],
    [((mkRat (46437) 50000), (mkRat (466617) 500000)), ((mkRat (82351) 125000), (mkRat (219951) 250000)), ((mkRat (25367) 250000), (mkRat (35291) 250000)), ((mkRat (198259) 500000), (mkRat (397721) 1000000)), ((mkRat (2073) 10000), (mkRat (54827) 250000)), ((mkRat (266537) 1000000), (mkRat (268553) 1000000)), ((mkRat (92571) 500000), (mkRat (211687) 1000000)), ((mkRat (659591) 1000000), (mkRat (76599) 100000)), ((mkRat (943213) 1000000), 1), ((mkRat (543559) 1000000), (mkRat (72317) 100000)), ((mkRat (4933) 6250), (mkRat (174373) 200000)), ((mkRat (845763) 1000000), (mkRat (114937) 125000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (190861) 250000))]⟩⟩

def bittt_node_rpmmpmpmmEnd : CoordinateLeaf := ⟨bittt_node_rpmmpmpmmStage1, 11⟩

def bittt_node_rpmmpmpmmStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmpmmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmpmmStage0SignData1 : List SignStep := (bittt_node_rpmmpmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmpmmStage0Facts1 : List SFact := bittt_node_rpmmpmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage0Facts0
theorem bittt_node_rpmmpmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts0 bittt_node_rpmmpmpmmStage0SignData1 = some bittt_node_rpmmpmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0SignData2 : List SignStep := (bittt_node_rpmmpmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmpmmStage0Facts2 : List SFact := bittt_node_rpmmpmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage0Facts1
theorem bittt_node_rpmmpmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts1 bittt_node_rpmmpmpmmStage0SignData2 = some bittt_node_rpmmpmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0SignData3 : List SignStep := (bittt_node_rpmmpmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmpmmStage0Facts3 : List SFact := bittt_node_rpmmpmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage0Facts2
theorem bittt_node_rpmmpmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts2 bittt_node_rpmmpmpmmStage0SignData3 = some bittt_node_rpmmpmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0SignData4 : List SignStep := (bittt_node_rpmmpmpmmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmpmmStage0Facts4 : List SFact := bittt_node_rpmmpmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage0Facts3
theorem bittt_node_rpmmpmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts3 bittt_node_rpmmpmpmmStage0SignData4 = some bittt_node_rpmmpmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0SignData5 : List SignStep := (bittt_node_rpmmpmpmmStage0.signs.drop 32).take 3
def bittt_node_rpmmpmpmmStage0Facts5 : List SFact := bittt_node_rpmmpmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage0Facts4
theorem bittt_node_rpmmpmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts4 bittt_node_rpmmpmpmmStage0SignData5 = some bittt_node_rpmmpmpmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts0 bittt_node_rpmmpmpmmStage0.signs = some bittt_node_rpmmpmpmmStage0Facts5 := by
  let chunks := bittt_node_rpmmpmpmmStage0SignData1 ++ (bittt_node_rpmmpmpmmStage0SignData2 ++ (bittt_node_rpmmpmpmmStage0SignData3 ++ (bittt_node_rpmmpmpmmStage0SignData4 ++ (bittt_node_rpmmpmpmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts0 steps = some bittt_node_rpmmpmpmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmpmmStage0Signs4_checked (bittt_node_rpmmpmpmmStage0Signs5_checked)))))

theorem bittt_node_rpmmpmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Seeds_checked : bittt_node_rpmmpmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmmStage0Seeds0_checked, bittt_node_rpmmpmpmmStage0Seeds1_checked, bittt_node_rpmmpmpmmStage0Seeds2_checked, bittt_node_rpmmpmpmmStage0Seeds3_checked, bittt_node_rpmmpmpmmStage0Seeds4_checked]

def bittt_node_rpmmpmpmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (85989841211) 113375000000))⟩,
    ⟨238, false, ((mkRat (652932303) 1000000000))⟩,
    ⟨16, false, ((mkRat (108211) 500000))⟩,
    ⟨35, true, ((mkRat (15289) 125000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨135, true, ((mkRat (57791) 500000))⟩,
    ⟨356, true, ((mkRat (24571) 250000))⟩,
    ⟨13, true, ((mkRat (179301) 500000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨48, true, ((mkRat (170789) 500000))⟩,
    ⟨36, false, ((mkRat (766901) 1000000))⟩,
    ⟨468, true, ((mkRat (100431) 1000000))⟩,
    ⟨458, true, ((mkRat (15299) 100000))⟩,
    ⟨35, true, ((mkRat (31779) 250000))⟩,
    ⟨248, true, ((mkRat (37629) 200000))⟩,
    ⟨158, true, ((mkRat (147899) 1000000))⟩,
    ⟨18, true, ((mkRat (333899) 1000000))⟩]
theorem bittt_node_rpmmpmpmmStage0Records_eq : bittt_node_rpmmpmpmmStage0Records = bittt_node_rpmmpmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpmmStage0Area0_checked :
    bittt_node_rpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Area1_checked :
    bittt_node_rpmmpmpmmStage0.area.checkSlice .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records (12,3) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Area_checked :
    bittt_node_rpmmpmpmmStage0.area.check .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpmmStage0Records [(0, 12), (12, 3)] bittt_node_rpmmpmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmmStage0Area0_checked, bittt_node_rpmmpmpmmStage0Area1_checked]

theorem bittt_node_rpmmpmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmpmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Factors_checked : bittt_node_rpmmpmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmmStage0Factors0_checked, bittt_node_rpmmpmpmmStage0Factors1_checked, bittt_node_rpmmpmpmmStage0Factors2_checked, bittt_node_rpmmpmpmmStage0Factors3_checked]

def bittt_node_rpmmpmpmmStage0CutData1 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmpmmStage0CutBox1 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (93429) 200000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0CutData1 = some bittt_node_rpmmpmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData2 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmpmmStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox1 bittt_node_rpmmpmpmmStage0CutData2 = some bittt_node_rpmmpmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData3 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmpmmStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (306177) 500000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (54779) 62500)), ((mkRat (313381) 1000000), (mkRat (218787) 250000))]
theorem bittt_node_rpmmpmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox2 bittt_node_rpmmpmpmmStage0CutData3 = some bittt_node_rpmmpmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData4 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmpmmStage0CutBox4 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (131401) 1000000), (mkRat (401739) 500000)), ((mkRat (68819) 500000), (mkRat (306177) 500000)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox3 bittt_node_rpmmpmpmmStage0CutData4 = some bittt_node_rpmmpmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData5 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmpmmStage0CutBox5 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (131401) 1000000), (mkRat (14237) 20000)), ((mkRat (99499) 500000), (mkRat (306177) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox4 bittt_node_rpmmpmpmmStage0CutData5 = some bittt_node_rpmmpmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData6 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmpmmStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (131401) 1000000), (mkRat (14237) 20000)), ((mkRat (99499) 500000), (mkRat (306177) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (594383) 1000000), (mkRat (441077) 500000)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox5 bittt_node_rpmmpmpmmStage0CutData6 = some bittt_node_rpmmpmpmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData7 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmpmmStage0CutBox7 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (131401) 1000000), (mkRat (651869) 1000000)), ((mkRat (99499) 500000), (mkRat (306177) 500000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (438179) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (594383) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (30049) 62500), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (827861) 1000000))]
theorem bittt_node_rpmmpmpmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox6 bittt_node_rpmmpmpmmStage0CutData7 = some bittt_node_rpmmpmpmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData8 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmpmmStage0CutBox8 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (131401) 1000000), (mkRat (651869) 1000000)), ((mkRat (99499) 500000), (mkRat (496809) 1000000)), ((mkRat (93) 1000), (mkRat (67999) 250000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (594383) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (861687) 1000000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox7 bittt_node_rpmmpmpmmStage0CutData8 = some bittt_node_rpmmpmpmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData9 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmpmmStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (3713) 25000), (mkRat (462159) 1000000)), ((mkRat (99499) 500000), (mkRat (496809) 1000000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (594383) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox8 bittt_node_rpmmpmpmmStage0CutData9 = some bittt_node_rpmmpmpmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData10 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmpmmStage0CutBox10 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (929921) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (3713) 25000), (mkRat (462159) 1000000)), ((mkRat (14479) 62500), (mkRat (425019) 1000000)), ((mkRat (62887) 500000), (mkRat (108211) 500000)), ((mkRat (253283) 500000), (mkRat (768899) 1000000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (639751) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox9 bittt_node_rpmmpmpmmStage0CutData10 = some bittt_node_rpmmpmpmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData11 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmpmmStage0CutBox11 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (3713) 25000), (mkRat (462159) 1000000)), ((mkRat (14479) 62500), (mkRat (425019) 1000000)), ((mkRat (62887) 500000), (mkRat (108211) 500000)), ((mkRat (253283) 500000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (639751) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox10 bittt_node_rpmmpmpmmStage0CutData11 = some bittt_node_rpmmpmpmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData12 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmpmmStage0CutBox12 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (11893) 40000), (mkRat (91249) 226750)), ((mkRat (3713) 25000), (mkRat (462159) 1000000)), ((mkRat (14479) 62500), (mkRat (14089) 40000)), ((mkRat (62887) 500000), (mkRat (108211) 500000)), ((mkRat (541019) 1000000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (639751) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (259187) 500000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409667) 500000))]
theorem bittt_node_rpmmpmpmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox11 bittt_node_rpmmpmpmmStage0CutData12 = some bittt_node_rpmmpmpmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData13 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmpmmStage0CutBox13 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (11893) 40000), (mkRat (91249) 226750)), ((mkRat (158847) 1000000), (mkRat (462159) 1000000)), ((mkRat (14479) 62500), (mkRat (14089) 40000)), ((mkRat (62887) 500000), (mkRat (108211) 500000)), ((mkRat (541019) 1000000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (639751) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]
theorem bittt_node_rpmmpmpmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox12 bittt_node_rpmmpmpmmStage0CutData13 = some bittt_node_rpmmpmpmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData14 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmpmmStage0CutBox14 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (248261) 1000000)), ((mkRat (11893) 40000), (mkRat (91249) 226750)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (135911) 250000), (mkRat (768899) 1000000)), ((mkRat (795239) 1000000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (639751) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]
theorem bittt_node_rpmmpmpmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox13 bittt_node_rpmmpmpmmStage0CutData14 = some bittt_node_rpmmpmpmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData15 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmpmmStage0CutBox15 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (228657) 1000000)), ((mkRat (11893) 40000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (641541) 1000000), (mkRat (875057) 1000000)), ((mkRat (46401) 62500), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]
theorem bittt_node_rpmmpmpmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox14 bittt_node_rpmmpmpmmStage0CutData15 = some bittt_node_rpmmpmpmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage0CutData16 : List Cut := (bittt_node_rpmmpmpmmStage0.coordinate.updates.drop 75).take 1
def bittt_node_rpmmpmpmmStage0CutBox16 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (228657) 1000000)), ((mkRat (11893) 40000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (641541) 1000000), (mkRat (875057) 1000000)), ((mkRat (766737) 1000000), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]
theorem bittt_node_rpmmpmpmmStage0Cut16_checked : fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0CutBox15 bittt_node_rpmmpmpmmStage0CutData16 = some bittt_node_rpmmpmpmmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0.coordinate.updates = some bittt_node_rpmmpmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmpmmStage0CutData1 ++ (bittt_node_rpmmpmpmmStage0CutData2 ++ (bittt_node_rpmmpmpmmStage0CutData3 ++ (bittt_node_rpmmpmpmmStage0CutData4 ++ (bittt_node_rpmmpmpmmStage0CutData5 ++ (bittt_node_rpmmpmpmmStage0CutData6 ++ (bittt_node_rpmmpmpmmStage0CutData7 ++ (bittt_node_rpmmpmpmmStage0CutData8 ++ (bittt_node_rpmmpmpmmStage0CutData9 ++ (bittt_node_rpmmpmpmmStage0CutData10 ++ (bittt_node_rpmmpmpmmStage0CutData11 ++ (bittt_node_rpmmpmpmmStage0CutData12 ++ (bittt_node_rpmmpmpmmStage0CutData13 ++ (bittt_node_rpmmpmpmmStage0CutData14 ++ (bittt_node_rpmmpmpmmStage0CutData15 ++ (bittt_node_rpmmpmpmmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmpmmStage0CutBox16 = bittt_node_rpmmpmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0Input updates = some bittt_node_rpmmpmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage0Cut15_checked (bittt_node_rpmmpmpmmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rpmmpmpmmStage0Coordinate_checked :
    bittt_node_rpmmpmpmmStage0.coordinate.check .bittt bittt_node_rpmmpmpmmStage0Input bittt_node_rpmmpmpmmStage0Facts5 bittt_node_rpmmpmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmpmmStage0Factors_checked bittt_node_rpmmpmpmmStage0Cuts_checked

theorem bittt_node_rpmmpmpmmStage0_checked : bittt_node_rpmmpmpmmStage0.check .bittt bittt_node_rpmmpmpmmStage0Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmpmmStage0Signs_checked bittt_node_rpmmpmpmmStage0Area_checked (bittt_node_rpmmpmpmmStage0Records_eq ▸ bittt_node_rpmmpmpmmStage0Coordinate_checked)

def bittt_node_rpmmpmpmmStage1Input : Box := [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (228657) 1000000)), ((mkRat (11893) 40000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (641541) 1000000), (mkRat (875057) 1000000)), ((mkRat (766737) 1000000), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]

def bittt_node_rpmmpmpmmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmpmmStage1SignData1 : List SignStep := (bittt_node_rpmmpmpmmStage1.signs.drop 0).take 8
def bittt_node_rpmmpmpmmStage1Facts1 : List SFact := bittt_node_rpmmpmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage1Facts0
theorem bittt_node_rpmmpmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts0 bittt_node_rpmmpmpmmStage1SignData1 = some bittt_node_rpmmpmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1SignData2 : List SignStep := (bittt_node_rpmmpmpmmStage1.signs.drop 8).take 8
def bittt_node_rpmmpmpmmStage1Facts2 : List SFact := bittt_node_rpmmpmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage1Facts1
theorem bittt_node_rpmmpmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts1 bittt_node_rpmmpmpmmStage1SignData2 = some bittt_node_rpmmpmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1SignData3 : List SignStep := (bittt_node_rpmmpmpmmStage1.signs.drop 16).take 8
def bittt_node_rpmmpmpmmStage1Facts3 : List SFact := bittt_node_rpmmpmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage1Facts2
theorem bittt_node_rpmmpmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts2 bittt_node_rpmmpmpmmStage1SignData3 = some bittt_node_rpmmpmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1SignData4 : List SignStep := (bittt_node_rpmmpmpmmStage1.signs.drop 24).take 8
def bittt_node_rpmmpmpmmStage1Facts4 : List SFact := bittt_node_rpmmpmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage1Facts3
theorem bittt_node_rpmmpmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts3 bittt_node_rpmmpmpmmStage1SignData4 = some bittt_node_rpmmpmpmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1SignData5 : List SignStep := (bittt_node_rpmmpmpmmStage1.signs.drop 32).take 8
def bittt_node_rpmmpmpmmStage1Facts5 : List SFact := bittt_node_rpmmpmpmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage1Facts4
theorem bittt_node_rpmmpmpmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts4 bittt_node_rpmmpmpmmStage1SignData5 = some bittt_node_rpmmpmpmmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1SignData6 : List SignStep := (bittt_node_rpmmpmpmmStage1.signs.drop 40).take 1
def bittt_node_rpmmpmpmmStage1Facts6 : List SFact := bittt_node_rpmmpmpmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmpmmStage1Facts5
theorem bittt_node_rpmmpmpmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts5 bittt_node_rpmmpmpmmStage1SignData6 = some bittt_node_rpmmpmpmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts0 bittt_node_rpmmpmpmmStage1.signs = some bittt_node_rpmmpmpmmStage1Facts6 := by
  let chunks := bittt_node_rpmmpmpmmStage1SignData1 ++ (bittt_node_rpmmpmpmmStage1SignData2 ++ (bittt_node_rpmmpmpmmStage1SignData3 ++ (bittt_node_rpmmpmpmmStage1SignData4 ++ (bittt_node_rpmmpmpmmStage1SignData5 ++ (bittt_node_rpmmpmpmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts0 steps = some bittt_node_rpmmpmpmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmpmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmpmmStage1Signs4_checked (replaySigns_compose bittt_node_rpmmpmpmmStage1Signs5_checked (bittt_node_rpmmpmpmmStage1Signs6_checked))))))

theorem bittt_node_rpmmpmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.area.seeds (32,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Seeds_checked : bittt_node_rpmmpmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmmStage1Seeds0_checked, bittt_node_rpmmpmpmmStage1Seeds1_checked, bittt_node_rpmmpmpmmStage1Seeds2_checked, bittt_node_rpmmpmpmmStage1Seeds3_checked, bittt_node_rpmmpmpmmStage1Seeds4_checked]

def bittt_node_rpmmpmpmmStage1Records : Array Endpoint := #[⟨16, true, ((mkRat (109596644937) 1000000000000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (113630945303) 125000000000))⟩,
    ⟨38, true, ((mkRat (566649091551) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (28806986001) 62500000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (1155874929) 4000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (49721) 125000))⟩,
    ⟨35, false, ((mkRat (42004475621) 125000000000))⟩,
    ⟨47, false, ((mkRat (3420846579) 4000000000))⟩,
    ⟨48, false, ((mkRat (25883476859) 40000000000))⟩,
    ⟨57, false, ((mkRat (27339478337) 100000000000))⟩,
    ⟨134, false, ((mkRat (13567269139) 25000000000))⟩,
    ⟨145, false, ((mkRat (1880398499) 6250000000))⟩,
    ⟨348, false, ((mkRat (16248568067) 31250000000))⟩,
    ⟨14, true, ((mkRat (73899) 250000))⟩,
    ⟨16, false, ((mkRat (26471) 125000))⟩,
    ⟨456, false, ((mkRat (7179) 62500))⟩,
    ⟨15, true, ((mkRat (5689) 40000))⟩,
    ⟨35, true, ((mkRat (26511) 125000))⟩,
    ⟨48, true, ((mkRat (51051) 125000))⟩,
    ⟨158, true, ((mkRat (91809) 250000))⟩,
    ⟨16, true, ((mkRat (30119) 200000))⟩,
    ⟨568, true, ((mkRat (50773) 250000))⟩,
    ⟨57, true, ((mkRat (104471) 1000000))⟩,
    ⟨489, true, ((mkRat (47453) 500000))⟩,
    ⟨458, true, ((mkRat (3263) 12500))⟩,
    ⟨14, true, ((mkRat (67319) 200000))⟩,
    ⟨47, true, ((mkRat (486439) 1000000))⟩,
    ⟨48, true, ((mkRat (1397) 3125))⟩,
    ⟨135, true, ((mkRat (197221) 1000000))⟩,
    ⟨158, true, ((mkRat (97273) 250000))⟩,
    ⟨15, true, ((mkRat (2977) 20000))⟩,
    ⟨147, true, ((mkRat (118287) 1000000))⟩,
    ⟨568, true, ((mkRat (43447) 200000))⟩,
    ⟨458, true, ((mkRat (55601) 200000))⟩,
    ⟨13, true, ((mkRat (702951) 1000000))⟩,
    ⟨48, true, ((mkRat (92801) 200000))⟩,
    ⟨158, true, ((mkRat (80647) 200000))⟩,
    ⟨568, true, ((mkRat (56127) 250000))⟩,
    ⟨458, true, ((mkRat (17841) 62500))⟩,
    ⟨48, true, ((mkRat (14733) 31250))⟩,
    ⟨158, true, ((mkRat (102627) 250000))⟩,
    ⟨568, true, ((mkRat (227951) 1000000))⟩,
    ⟨458, true, ((mkRat (36091) 125000))⟩,
    ⟨48, true, ((mkRat (59341) 125000))⟩,
    ⟨158, true, ((mkRat (413951) 1000000))⟩,
    ⟨568, true, ((mkRat (229521) 1000000))⟩,
    ⟨458, true, ((mkRat (58033) 200000))⟩,
    ⟨48, true, ((mkRat (95233) 200000))⟩,
    ⟨158, true, ((mkRat (415521) 1000000))⟩,
    ⟨568, true, ((mkRat (14389) 62500))⟩,
    ⟨458, true, ((mkRat (72699) 250000))⟩,
    ⟨48, true, ((mkRat (119199) 250000))⟩,
    ⟨158, true, ((mkRat (13007) 31250))⟩,
    ⟨568, true, ((mkRat (28817) 125000))⟩,
    ⟨458, true, ((mkRat (291073) 1000000))⟩,
    ⟨48, true, ((mkRat (477073) 1000000))⟩,
    ⟨158, true, ((mkRat (52067) 125000))⟩,
    ⟨568, true, ((mkRat (230673) 1000000))⟩,
    ⟨458, true, ((mkRat (58239) 200000))⟩,
    ⟨48, true, ((mkRat (95439) 200000))⟩,
    ⟨158, true, ((mkRat (416673) 1000000))⟩,
    ⟨159, true, ((mkRat (251099) 1000000))⟩,
    ⟨19, true, ((mkRat (492949) 1000000))⟩,
    ⟨568, true, ((mkRat (115367) 500000))⟩,
    ⟨458, true, ((mkRat (18203) 62500))⟩,
    ⟨189, true, ((mkRat (141937) 1000000))⟩,
    ⟨48, true, ((mkRat (7457) 15625))⟩,
    ⟨158, true, ((mkRat (208367) 500000))⟩,
    ⟨689, true, ((mkRat (27179) 250000))⟩,
    ⟨159, true, ((mkRat (25111) 100000))⟩,
    ⟨19, true, ((mkRat (3081) 6250))⟩,
    ⟨458, true, ((mkRat (291271) 1000000))⟩,
    ⟨189, true, ((mkRat (141939) 1000000))⟩,
    ⟨48, true, ((mkRat (477271) 1000000))⟩]
theorem bittt_node_rpmmpmpmmStage1Records_eq : bittt_node_rpmmpmpmmStage1Records = bittt_node_rpmmpmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmpmmStage1Area0_checked :
    bittt_node_rpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Area1_checked :
    bittt_node_rpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Area2_checked :
    bittt_node_rpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Area3_checked :
    bittt_node_rpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Area4_checked :
    bittt_node_rpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Area5_checked :
    bittt_node_rpmmpmpmmStage1.area.checkSlice .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records (60,1) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Area_checked :
    bittt_node_rpmmpmpmmStage1.area.check .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 1)] bittt_node_rpmmpmpmmStage1Records_eq (by decide +kernel) bittt_node_rpmmpmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmmStage1Area0_checked, bittt_node_rpmmpmpmmStage1Area1_checked, bittt_node_rpmmpmpmmStage1Area2_checked, bittt_node_rpmmpmpmmStage1Area3_checked, bittt_node_rpmmpmpmmStage1Area4_checked, bittt_node_rpmmpmpmmStage1Area5_checked]

theorem bittt_node_rpmmpmpmmStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Factors3_checked :
    (listSlice bittt_node_rpmmpmpmmStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Factors_checked : bittt_node_rpmmpmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmpmmStage1Factors0_checked, bittt_node_rpmmpmpmmStage1Factors1_checked, bittt_node_rpmmpmpmmStage1Factors2_checked, bittt_node_rpmmpmpmmStage1Factors3_checked]

def bittt_node_rpmmpmpmmStage1CutData1 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmpmmStage1CutBox1 : Box := [((mkRat (793091) 1000000), 1), ((mkRat (203361) 500000), (mkRat (464631) 500000)), ((mkRat (100079) 1000000), (mkRat (228657) 1000000)), ((mkRat (11893) 40000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (705241) 1000000), (mkRat (875057) 1000000)), ((mkRat (766737) 1000000), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]
theorem bittt_node_rpmmpmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1CutData1 = some bittt_node_rpmmpmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData2 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmpmmStage1CutBox2 : Box := [((mkRat (846209) 1000000), 1), ((mkRat (203361) 500000), (mkRat (916537) 1000000)), ((mkRat (100079) 1000000), (mkRat (228657) 1000000)), ((mkRat (67319) 200000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (130159) 250000), (mkRat (33759) 40000)), ((mkRat (705241) 1000000), (mkRat (874983) 1000000)), ((mkRat (766737) 1000000), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]
theorem bittt_node_rpmmpmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox1 bittt_node_rpmmpmpmmStage1CutData2 = some bittt_node_rpmmpmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData3 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmpmmStage1CutBox3 : Box := [((mkRat (846209) 1000000), (mkRat (999549) 1000000)), ((mkRat (203361) 500000), (mkRat (916537) 1000000)), ((mkRat (100079) 1000000), (mkRat (228657) 1000000)), ((mkRat (368909) 1000000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (9327) 31250)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (130159) 250000), (mkRat (827263) 1000000)), ((mkRat (705241) 1000000), (mkRat (874983) 1000000)), ((mkRat (766737) 1000000), (mkRat (193939) 200000)), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))]
theorem bittt_node_rpmmpmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox2 bittt_node_rpmmpmpmmStage1CutData3 = some bittt_node_rpmmpmpmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData4 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmpmmStage1CutBox4 : Box := [((mkRat (846209) 1000000), (mkRat (999549) 1000000)), ((mkRat (203361) 500000), (mkRat (916537) 1000000)), ((mkRat (100079) 1000000), (mkRat (228657) 1000000)), ((mkRat (368909) 1000000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (9327) 31250)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (624587) 1000000), (mkRat (76599) 100000)), ((mkRat (408939) 500000), 1), ((mkRat (130159) 250000), (mkRat (827263) 1000000)), ((mkRat (705241) 1000000), (mkRat (874983) 1000000)), ((mkRat (766737) 1000000), (mkRat (193939) 200000)), ((mkRat (30551) 50000), (mkRat (852723) 1000000)), ((mkRat (28591) 62500), (mkRat (802119) 1000000))]
theorem bittt_node_rpmmpmpmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox3 bittt_node_rpmmpmpmmStage1CutData4 = some bittt_node_rpmmpmpmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData5 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmpmmStage1CutBox5 : Box := [((mkRat (846209) 1000000), (mkRat (999549) 1000000)), ((mkRat (203361) 500000), (mkRat (916537) 1000000)), ((mkRat (100079) 1000000), (mkRat (228657) 1000000)), ((mkRat (368909) 1000000), (mkRat (49721) 125000)), ((mkRat (182873) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (9327) 31250)), ((mkRat (158079) 1000000), (mkRat (211687) 1000000)), ((mkRat (624587) 1000000), (mkRat (76599) 100000)), ((mkRat (408939) 500000), 1), ((mkRat (130159) 250000), (mkRat (827263) 1000000)), ((mkRat (705241) 1000000), (mkRat (874983) 1000000)), ((mkRat (766737) 1000000), (mkRat (193939) 200000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (12287) 15625))]
theorem bittt_node_rpmmpmpmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox4 bittt_node_rpmmpmpmmStage1CutData5 = some bittt_node_rpmmpmpmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData6 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmpmmStage1CutBox6 : Box := [((mkRat (846209) 1000000), (mkRat (999549) 1000000)), ((mkRat (203361) 500000), (mkRat (916537) 1000000)), ((mkRat (100079) 1000000), (mkRat (228657) 1000000)), ((mkRat (368909) 1000000), (mkRat (49721) 125000)), ((mkRat (182873) 1000000), (mkRat (54827) 250000)), ((mkRat (266537) 1000000), (mkRat (9327) 31250)), ((mkRat (158079) 1000000), (mkRat (211687) 1000000)), ((mkRat (631219) 1000000), (mkRat (76599) 100000)), ((mkRat (408939) 500000), 1), ((mkRat (130159) 250000), (mkRat (827263) 1000000)), ((mkRat (156277) 200000), (mkRat (874983) 1000000)), ((mkRat (766737) 1000000), (mkRat (114937) 125000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (12287) 15625))]
theorem bittt_node_rpmmpmpmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox5 bittt_node_rpmmpmpmmStage1CutData6 = some bittt_node_rpmmpmpmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData7 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmpmmStage1CutBox7 : Box := [((mkRat (846209) 1000000), (mkRat (999549) 1000000)), ((mkRat (203361) 500000), (mkRat (916537) 1000000)), ((mkRat (100079) 1000000), (mkRat (35291) 250000)), ((mkRat (368909) 1000000), (mkRat (49721) 125000)), ((mkRat (182873) 1000000), (mkRat (54827) 250000)), ((mkRat (266537) 1000000), (mkRat (9327) 31250)), ((mkRat (92571) 500000), (mkRat (211687) 1000000)), ((mkRat (659591) 1000000), (mkRat (76599) 100000)), ((mkRat (408939) 500000), 1), ((mkRat (130159) 250000), (mkRat (827263) 1000000)), ((mkRat (156277) 200000), (mkRat (874983) 1000000)), ((mkRat (766737) 1000000), (mkRat (114937) 125000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (190861) 250000))]
theorem bittt_node_rpmmpmpmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox6 bittt_node_rpmmpmpmmStage1CutData7 = some bittt_node_rpmmpmpmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData8 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmpmmStage1CutBox8 : Box := [((mkRat (846209) 1000000), (mkRat (999549) 1000000)), ((mkRat (82351) 125000), (mkRat (916537) 1000000)), ((mkRat (25367) 250000), (mkRat (35291) 250000)), ((mkRat (368909) 1000000), (mkRat (397721) 1000000)), ((mkRat (182873) 1000000), (mkRat (54827) 250000)), ((mkRat (266537) 1000000), (mkRat (9327) 31250)), ((mkRat (92571) 500000), (mkRat (211687) 1000000)), ((mkRat (659591) 1000000), (mkRat (76599) 100000)), ((mkRat (943213) 1000000), 1), ((mkRat (130159) 250000), (mkRat (827263) 1000000)), ((mkRat (156277) 200000), (mkRat (874983) 1000000)), ((mkRat (845763) 1000000), (mkRat (114937) 125000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (190861) 250000))]
theorem bittt_node_rpmmpmpmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox7 bittt_node_rpmmpmpmmStage1CutData8 = some bittt_node_rpmmpmpmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData9 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmpmmStage1CutBox9 : Box := [((mkRat (846309) 1000000), (mkRat (999549) 1000000)), ((mkRat (82351) 125000), (mkRat (219951) 250000)), ((mkRat (25367) 250000), (mkRat (35291) 250000)), ((mkRat (368909) 1000000), (mkRat (397721) 1000000)), ((mkRat (182873) 1000000), (mkRat (54827) 250000)), ((mkRat (266537) 1000000), (mkRat (9327) 31250)), ((mkRat (92571) 500000), (mkRat (211687) 1000000)), ((mkRat (659591) 1000000), (mkRat (76599) 100000)), ((mkRat (943213) 1000000), 1), ((mkRat (542811) 1000000), (mkRat (827263) 1000000)), ((mkRat (4933) 6250), (mkRat (174373) 200000)), ((mkRat (845763) 1000000), (mkRat (114937) 125000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (190861) 250000))]
theorem bittt_node_rpmmpmpmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox8 bittt_node_rpmmpmpmmStage1CutData9 = some bittt_node_rpmmpmpmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData10 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmpmmStage1CutBox10 : Box := [((mkRat (46437) 50000), (mkRat (466617) 500000)), ((mkRat (82351) 125000), (mkRat (219951) 250000)), ((mkRat (25367) 250000), (mkRat (35291) 250000)), ((mkRat (198259) 500000), (mkRat (397721) 1000000)), ((mkRat (182873) 1000000), (mkRat (54827) 250000)), ((mkRat (266537) 1000000), (mkRat (9327) 31250)), ((mkRat (92571) 500000), (mkRat (211687) 1000000)), ((mkRat (659591) 1000000), (mkRat (76599) 100000)), ((mkRat (943213) 1000000), 1), ((mkRat (543559) 1000000), (mkRat (72317) 100000)), ((mkRat (4933) 6250), (mkRat (174373) 200000)), ((mkRat (845763) 1000000), (mkRat (114937) 125000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (190861) 250000))]
theorem bittt_node_rpmmpmpmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox9 bittt_node_rpmmpmpmmStage1CutData10 = some bittt_node_rpmmpmpmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmpmmStage1CutData11 : List Cut := (bittt_node_rpmmpmpmmStage1.coordinate.updates.drop 50).take 2
def bittt_node_rpmmpmpmmStage1CutBox11 : Box := [((mkRat (46437) 50000), (mkRat (466617) 500000)), ((mkRat (82351) 125000), (mkRat (219951) 250000)), ((mkRat (25367) 250000), (mkRat (35291) 250000)), ((mkRat (198259) 500000), (mkRat (397721) 1000000)), ((mkRat (2073) 10000), (mkRat (54827) 250000)), ((mkRat (266537) 1000000), (mkRat (268553) 1000000)), ((mkRat (92571) 500000), (mkRat (211687) 1000000)), ((mkRat (659591) 1000000), (mkRat (76599) 100000)), ((mkRat (943213) 1000000), 1), ((mkRat (543559) 1000000), (mkRat (72317) 100000)), ((mkRat (4933) 6250), (mkRat (174373) 200000)), ((mkRat (845763) 1000000), (mkRat (114937) 125000)), ((mkRat (30551) 50000), (mkRat (10521) 12500)), ((mkRat (28591) 62500), (mkRat (190861) 250000))]
theorem bittt_node_rpmmpmpmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1CutBox10 bittt_node_rpmmpmpmmStage1CutData11 = some bittt_node_rpmmpmpmmStage1CutBox11 := by
  decide +kernel

theorem bittt_node_rpmmpmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1.coordinate.updates = some bittt_node_rpmmpmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmpmmStage1CutData1 ++ (bittt_node_rpmmpmpmmStage1CutData2 ++ (bittt_node_rpmmpmpmmStage1CutData3 ++ (bittt_node_rpmmpmpmmStage1CutData4 ++ (bittt_node_rpmmpmpmmStage1CutData5 ++ (bittt_node_rpmmpmpmmStage1CutData6 ++ (bittt_node_rpmmpmpmmStage1CutData7 ++ (bittt_node_rpmmpmpmmStage1CutData8 ++ (bittt_node_rpmmpmpmmStage1CutData9 ++ (bittt_node_rpmmpmpmmStage1CutData10 ++ (bittt_node_rpmmpmpmmStage1CutData11))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmpmmStage1CutBox11 = bittt_node_rpmmpmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1Input updates = some bittt_node_rpmmpmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmpmmStage1Cut10_checked (bittt_node_rpmmpmpmmStage1Cut11_checked))))))))))))

theorem bittt_node_rpmmpmpmmStage1Coordinate_checked :
    bittt_node_rpmmpmpmmStage1.coordinate.check .bittt bittt_node_rpmmpmpmmStage1Input bittt_node_rpmmpmpmmStage1Facts6 bittt_node_rpmmpmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmpmmStage1Factors_checked bittt_node_rpmmpmpmmStage1Cuts_checked

theorem bittt_node_rpmmpmpmmStage1_checked : bittt_node_rpmmpmpmmStage1.check .bittt bittt_node_rpmmpmpmmStage1Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmpmmStage1Signs_checked bittt_node_rpmmpmpmmStage1Area_checked (bittt_node_rpmmpmpmmStage1Records_eq ▸ bittt_node_rpmmpmpmmStage1Coordinate_checked)

theorem bittt_node_rpmmpmpmmEnd_checked : bittt_node_rpmmpmpmmEnd.check .bittt [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (228657) 1000000)), ((mkRat (11893) 40000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (641541) 1000000), (mkRat (875057) 1000000)), ((mkRat (766737) 1000000), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))] (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rpmmpmpmmStage1_checked
  decide +kernel

def bittt_node_rpmmpmpmm : Branch :=
  .refine bittt_node_rpmmpmpmmStage0 (.coordinateEnd bittt_node_rpmmpmpmmEnd)

theorem bittt_node_rpmmpmpmm_checked : bittt_node_rpmmpmpmm.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmmpmpmmStage0.check .bittt bittt_node_rpmmpmpmmStage0Input (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmmpmpmmEnd.check .bittt [((mkRat (693303) 1000000), 1), ((mkRat (74921) 200000), (mkRat (464631) 500000)), ((mkRat (12501) 125000), (mkRat (228657) 1000000)), ((mkRat (11893) 40000), (mkRat (49721) 125000)), ((mkRat (161879) 1000000), (mkRat (9059) 31250)), ((mkRat (12181) 50000), (mkRat (14089) 40000)), ((mkRat (158079) 1000000), (mkRat (108211) 500000)), ((mkRat (56327) 100000), (mkRat (768899) 1000000)), ((mkRat (408939) 500000), 1), ((mkRat (48697) 100000), (mkRat (33759) 40000)), ((mkRat (641541) 1000000), (mkRat (875057) 1000000)), ((mkRat (766737) 1000000), 1), ((mkRat (108343) 200000), (mkRat (852723) 1000000)), ((mkRat (208271) 500000), (mkRat (101673) 125000))] (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmmpmpmmStage0_checked, bittt_node_rpmmpmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
