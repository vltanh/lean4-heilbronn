module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmpppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmppppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-132785839443) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-54416118107) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-3418126401) 15625000000)),
    .box (0, 6, 7) false ((mkRat (-73489330877) 250000000000)),
    .box (0, 6, 8) false ((mkRat (-17177491897) 125000000000)),
    .box (0, 6, 9) false ((mkRat (-35677936947) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-55254371) 7812500000)),
    .box (1, 5, 7) true ((mkRat (-4868424863) 50000000000)),
    .box (1, 5, 8) true ((mkRat (-190092072133) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (40952846829) 500000000000)),
    .box (1, 6, 7) true ((mkRat (86173582617) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (28208943879) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (90434280819) 1000000000000)),
    .box (2, 4, 6) true ((mkRat (-10751327461) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-53451927957) 200000000000)),
    .box (2, 6, 8) false ((mkRat (-52517466229) 200000000000)),
    .box (2, 6, 9) false ((mkRat (-1730380981) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-58417723249) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-80597189479) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (4321296949) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-202619568039) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-2401064597) 25000000000)),
    .box (4, 5, 9) true ((mkRat (42954167273) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-1582082451) 12500000000)),
    .box (4, 6, 9) true ((mkRat (-17129433243) 250000000000)),
    .box (5, 6, 7) false ((mkRat (-6152276667) 100000000000)),
    .box (5, 6, 8) false ((mkRat (-550553427) 8000000000)),
    .box (5, 6, 9) false ((mkRat (48857956637) 1000000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (364889) 500000))),
    (.cost (0, 1, 4) false [6], ((mkRat (279) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (3239849431) 20000000000))),
    (.floor (0, 1, 7) false, ((mkRat (296255933323) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (206961) 500000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (28316162697) 31250000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5975912651) 12500000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (55386053937) 250000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 6) true, ((mkRat (10751327461) 100000000000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (49631) 125000))),
    (.cap (0, 3, 6) true .box, ((mkRat (37746238339) 50000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (189679798203) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (653242356841) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (13458406873) 25000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [12, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (43499) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (293513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [8, 3, 0, 11, 31], ⟨areaIndex (0, 1, 5), true, ((mkRat (162079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 11, 8, 10, 31], ⟨areaIndex (0, 4, 5), true, ((mkRat (169667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [13, 1, 15, 34, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (21663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [35, 9, 15, 5, 29], ⟨areaIndex (2, 4, 6), true, ((mkRat (165701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [14, 9, 15, 7, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (26413) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 1, 16, 7, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (248161) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 40, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (7781) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 6, 36], ⟨areaIndex (0, 1, 2), true, ((mkRat (348079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [15, 9, 38], ⟨areaIndex (0, 1, 4), true, ((mkRat (58863) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [42, 6, 37], ⟨areaIndex (0, 2, 4), true, ((mkRat (418287) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (351701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [29, 15, 9, 38, 45, 46], ⟨areaIndex (2, 4, 6), true, ((mkRat (180353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [29, 15, 9, 38, 7, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (67591) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [33, 47, 15, 13, 43, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (1734) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [15, 9, 49], ⟨areaIndex (0, 1, 4), true, ((mkRat (18561) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [47, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (366353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [13, 50, 15, 43, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (27859) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [51, 9, 15, 45, 29], ⟨areaIndex (2, 4, 6), true, ((mkRat (36757) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 50, 16, 7, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (255839) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 48, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (39097) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [15, 9, 52], ⟨areaIndex (0, 1, 4), true, ((mkRat (74359) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [55, 6, 37], ⟨areaIndex (0, 2, 4), true, ((mkRat (83811) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [53, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (73957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [29, 15, 9, 52, 57, 58], ⟨areaIndex (2, 4, 6), true, ((mkRat (2887) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [29, 15, 9, 52, 7, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (272163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [33, 59, 15, 13, 43, 56], ⟨areaIndex (0, 1, 6), true, ((mkRat (22303) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [15, 9, 61], ⟨areaIndex (0, 1, 4), true, ((mkRat (59503) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [59, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (23173) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [13, 62, 15, 43, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (111529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [63, 9, 15, 57, 29], ⟨areaIndex (2, 4, 6), true, ((mkRat (184999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 62, 16, 7, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (256069) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 60, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (15661) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [15, 9, 64], ⟨areaIndex (0, 1, 4), true, ((mkRat (297529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [67, 6, 37], ⟨areaIndex (0, 2, 4), true, ((mkRat (419277) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [65, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (370999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [29, 15, 9, 64, 69, 70], ⟨areaIndex (2, 4, 6), true, ((mkRat (37021) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [29, 15, 9, 64, 7, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (272217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [33, 71, 15, 13, 43, 68], ⟨areaIndex (0, 1, 6), true, ((mkRat (111531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [15, 9, 73], ⟨areaIndex (0, 1, 4), true, ((mkRat (297531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [13, 74, 15, 43, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (27883) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 72, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (156617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [15, 9, 75], ⟨areaIndex (0, 1, 4), true, ((mkRat (74383) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [76, 6, 37], ⟨areaIndex (0, 2, 4), true, ((mkRat (104821) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 78 (0, 2, 4) true, [((mkRat (-104821) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 77 (0, 1, 4) false, [((mkRat (-74383) 250000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 27 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 15 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 75 (0, 1, 6) false, [((mkRat (-27883) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 9 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 17 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 21 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 7, 4) [6, 9] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 9]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩],
    [⟨0, 2, true, ((mkRat (101097) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (104821) 250000))⟩,
    ⟨2, 0, true, ((mkRat (9367) 12500))⟩,
    ⟨2, 3, true, ((mkRat (74383) 250000))⟩,
    ⟨3, 1, false, ((mkRat (459853) 500000))⟩,
    ⟨4, 9, true, ((mkRat (124567) 250000))⟩,
    ⟨5, 10, true, ((mkRat (60791) 100000))⟩,
    ⟨6, 9, false, ((mkRat (26211) 31250))⟩,
    ⟨7, 7, true, ((mkRat (296503) 500000))⟩,
    ⟨8, 7, false, ((mkRat (191443) 250000))⟩,
    ⟨9, 6, true, ((mkRat (27883) 250000))⟩,
    ⟨10, 12, true, ((mkRat (273707) 500000))⟩,
    ⟨10, 13, true, ((mkRat (84559) 200000))⟩,
    ⟨11, 13, false, ((mkRat (810251) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (851549) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (115441) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (211049) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (1781) 8000))⟩,
    ⟨16, 5, false, ((mkRat (362503) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (25759) 200000))⟩,
    ⟨17, 4, false, ((mkRat (69143) 100000))⟩,
    ⟨18, 2, false, ((mkRat (228429) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (171757) 500000))⟩,
    ⟨20, 8, true, ((mkRat (819581) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (769129) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (101119) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (915149) 1000000))⟩,
    ⟨21, 10, false, ((mkRat (436961) 500000))⟩,
    ⟨4, 9, true, ((mkRat (49829) 100000))⟩,
    ⟨6, 9, false, ((mkRat (838651) 1000000))⟩,
    ⟨22, 0, false, ((mkRat (199441) 200000))⟩,
    ⟨7, 7, true, ((mkRat (148493) 250000))⟩,
    ⟨8, 7, false, ((mkRat (764463) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (549281) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (423467) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (404893) 500000))⟩,
    ⟨12, 12, false, ((mkRat (425663) 500000))⟩,
    ⟨13, 5, true, ((mkRat (115511) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (210529) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (6993) 31250))⟩,
    ⟨16, 6, true, ((mkRat (130247) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (687027) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (12407) 31250))⟩,
    ⟨19, 5, false, ((mkRat (342437) 1000000))⟩,
    ⟨20, 8, true, ((mkRat (102459) 125000))⟩,
    ⟨20, 11, true, ((mkRat (192313) 250000))⟩,
    ⟨0, 2, true, ((mkRat (50811) 500000))⟩,
    ⟨2, 0, true, ((mkRat (149881) 200000))⟩,
    ⟨2, 3, true, ((mkRat (59673) 200000))⟩,
    ⟨3, 1, false, ((mkRat (9151) 10000))⟩,
    ⟨21, 10, false, ((mkRat (436909) 500000))⟩,
    ⟨4, 9, true, ((mkRat (7801) 15625))⟩,
    ⟨5, 10, true, ((mkRat (152231) 250000))⟩,
    ⟨6, 9, false, ((mkRat (838389) 1000000))⟩,
    ⟨22, 0, false, ((mkRat (99709) 100000))⟩,
    ⟨7, 7, true, ((mkRat (594923) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (764391) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (275221) 500000))⟩,
    ⟨10, 13, true, ((mkRat (106133) 250000))⟩,
    ⟨11, 13, false, ((mkRat (809391) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (425563) 500000))⟩,
    ⟨13, 5, true, ((mkRat (5787) 50000))⟩,
    ⟨14, 6, false, ((mkRat (105241) 500000))⟩,
    ⟨15, 4, true, ((mkRat (224083) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (130517) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (343373) 500000))⟩,
    ⟨18, 2, false, ((mkRat (227513) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (396687) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (341927) 1000000))⟩,
    ⟨20, 8, true, ((mkRat (820853) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (770619) 1000000))⟩],
    [((mkRat (149881) 200000), (mkRat (99709) 100000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (59673) 200000), (mkRat (396687) 1000000)), ((mkRat (224083) 1000000), (mkRat (343373) 500000)), ((mkRat (5787) 50000), (mkRat (341927) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (594923) 1000000), (mkRat (764391) 1000000)), ((mkRat (820853) 1000000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (436909) 500000)), ((mkRat (770619) 1000000), 1), ((mkRat (275221) 500000), (mkRat (425563) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]⟩⟩

def bittt_node_rpmmpmppppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-273517804367) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-115444885181) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-229367112383) 1000000000000)),
    .box (0, 6, 7) false ((mkRat (-311878535821) 1000000000000)),
    .box (0, 6, 8) false ((mkRat (-37945223213) 250000000000)),
    .box (0, 6, 9) false ((mkRat (-4909636547) 31250000000)),
    .box (1, 2, 9) true ((mkRat (-1244619399) 50000000000)),
    .box (1, 3, 5) false ((mkRat (18692192059) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-40674051887) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-121708210623) 500000000000)),
    .box (1, 5, 9) true ((mkRat (16286342111) 500000000000)),
    .box (1, 6, 7) true ((mkRat (33818088981) 500000000000)),
    .box (1, 6, 8) true ((mkRat (1032624891) 100000000000)),
    .box (1, 6, 9) true ((mkRat (40567446511) 500000000000)),
    .box (1, 8, 9) false ((mkRat (7846093047) 100000000000)),
    .box (2, 4, 6) true ((mkRat (-116372604671) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-11189953703) 40000000000)),
    .box (2, 6, 8) false ((mkRat (-136863993079) 500000000000)),
    .box (2, 6, 9) false ((mkRat (-10195797749) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-112814103337) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-57794234029) 500000000000)),
    .box (3, 5, 9) false ((mkRat (137563721) 20000000000)),
    .box (3, 6, 8) false ((mkRat (-10941593109) 50000000000)),
    .box (3, 6, 9) false ((mkRat (42903876541) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-66944604347) 500000000000)),
    .box (4, 5, 9) true ((mkRat (65737658497) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-130030103349) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-896480133) 12500000000)),
    .box (5, 6, 7) false ((mkRat (-5443124177) 50000000000)),
    .box (5, 6, 8) false ((mkRat (-12899234191) 125000000000)),
    .box (5, 6, 9) false ((mkRat (2280218167) 125000000000)),
    .box (6, 8, 9) false ((mkRat (21408784017) 250000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (149881) 200000))),
    (.floor (0, 1, 5) false, ((mkRat (33585784123) 200000000000))),
    (.floor (0, 1, 6) false, ((mkRat (19562018477) 200000000000))),
    (.floor (0, 1, 7) false, ((mkRat (123030268493) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (104821) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (909748550569) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (488274982757) 1000000000000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (46504968321) 200000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 6) true, ((mkRat (116372604671) 1000000000000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (39553264083) 100000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (375563800713) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (377486138217) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (128778452413) 200000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (105319741147) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [12, 6, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (44241) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [15, 9, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (28381) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (75593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [8, 3, 0, 11, 31], ⟨areaIndex (0, 1, 5), true, ((mkRat (16809) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [7, 11, 8, 10, 31], ⟨areaIndex (0, 4, 5), true, ((mkRat (172213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [13, 35, 15, 34, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (112627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [36, 9, 15, 5, 29], ⟨areaIndex (2, 4, 6), true, ((mkRat (2121) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 6⟩), [14, 9, 15, 7, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (134289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 35, 16, 7, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (127187) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 41, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (157407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [12, 6, 37], ⟨areaIndex (0, 1, 2), true, ((mkRat (35409) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [15, 9, 39], ⟨areaIndex (0, 1, 4), true, ((mkRat (298627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [43, 6, 38], ⟨areaIndex (0, 2, 4), true, ((mkRat (21131) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [40, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (2223) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [29, 15, 9, 39, 46, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (91499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [29, 15, 9, 39, 7, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (54743) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [33, 48, 15, 13, 44, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (115273) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [15, 9, 50], ⟨areaIndex (0, 1, 4), true, ((mkRat (301273) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [48, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (184499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [13, 51, 15, 44, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (5787) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [52, 9, 15, 46, 29], ⟨areaIndex (2, 4, 6), true, ((mkRat (186129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 51, 16, 7, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (13097) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 49, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (158043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [15, 9, 53], ⟨areaIndex (0, 1, 4), true, ((mkRat (15087) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [56, 6, 38], ⟨areaIndex (0, 2, 4), true, ((mkRat (52907) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [54, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (372129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [29, 15, 9, 53, 58, 59], ⟨areaIndex (2, 4, 6), true, ((mkRat (37403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [29, 15, 9, 53, 7, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (137747) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [33, 60, 15, 13, 44, 57], ⟨areaIndex (0, 1, 6), true, ((mkRat (57911) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [15, 9, 62], ⟨areaIndex (0, 1, 4), true, ((mkRat (150911) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [60, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (74603) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 4, 6⟩), [13, 63, 15, 44, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (115837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 6⟩), [64, 9, 15, 58, 29], ⟨areaIndex (2, 4, 6), true, ((mkRat (187223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 63, 16, 7, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (131089) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 61, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (19783) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 6)), [15, 9, 65], ⟨areaIndex (0, 1, 4), true, ((mkRat (301837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [68, 6, 38], ⟨areaIndex (0, 2, 4), true, ((mkRat (423477) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [66, 13, 15], ⟨areaIndex (1, 2, 4), true, ((mkRat (373223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 2, 4, false⟩, [29, 15, 9, 65, 70, 71], ⟨areaIndex (2, 4, 6), true, ((mkRat (46831) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 6, 3, 4, false⟩, [29, 15, 9, 65, 7, 67], ⟨areaIndex (3, 4, 6), true, ((mkRat (5511) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, true⟩, [33, 72, 15, 13, 44, 69], ⟨areaIndex (0, 1, 6), true, ((mkRat (362) 3125))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 6), [15, 9, 74], ⟨areaIndex (0, 1, 4), true, ((mkRat (3773) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 6), [7, 21, 73, 6, 9, 18, 30], ⟨areaIndex (2, 4, 5), true, ((mkRat (158271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [76, 6, 38], ⟨areaIndex (0, 2, 4), true, ((mkRat (105871) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 77 (0, 2, 4) true, [((mkRat (-105871) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 75 (0, 1, 4) false, [((mkRat (-3773) 12500), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 22 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 27 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 13 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 15 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 9 (0, 4, 6) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 17 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 21 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩],
    [⟨0, 1, true, ((mkRat (105871) 250000))⟩,
    ⟨1, 0, true, ((mkRat (380451) 500000))⟩,
    ⟨1, 3, true, ((mkRat (946) 3125))⟩,
    ⟨2, 1, false, ((mkRat (914481) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (873773) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (125437) 250000))⟩,
    ⟨5, 10, true, ((mkRat (613279) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (837143) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (995793) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (602321) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (11931) 15625))⟩,
    ⟨10, 12, true, ((mkRat (554181) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (426807) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (403947) 500000))⟩,
    ⟨12, 12, false, ((mkRat (85079) 100000))⟩,
    ⟨13, 5, true, ((mkRat (115771) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (13119) 62500))⟩,
    ⟨15, 4, true, ((mkRat (22461) 100000))⟩,
    ⟨16, 5, false, ((mkRat (163309) 500000))⟩,
    ⟨16, 6, true, ((mkRat (141301) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (685863) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (222689) 1000000))⟩,
    ⟨19, 8, true, ((mkRat (825391) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (387517) 500000))⟩,
    ⟨20, 2, true, ((mkRat (101697) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (60623) 200000))⟩,
    ⟨2, 1, false, ((mkRat (113991) 125000))⟩,
    ⟨3, 10, false, ((mkRat (873547) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (502049) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (6137) 10000))⟩,
    ⟨6, 9, false, ((mkRat (418483) 500000))⟩,
    ⟨7, 0, false, ((mkRat (496059) 500000))⟩,
    ⟨8, 7, true, ((mkRat (3771) 6250))⟩,
    ⟨9, 7, false, ((mkRat (761847) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (22227) 40000))⟩,
    ⟨10, 13, true, ((mkRat (427483) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (100933) 125000))⟩,
    ⟨12, 12, false, ((mkRat (850611) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (57921) 500000))⟩,
    ⟨14, 3, true, ((mkRat (307543) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (41843) 200000))⟩,
    ⟨15, 4, true, ((mkRat (45071) 200000))⟩,
    ⟨16, 5, false, ((mkRat (159741) 500000))⟩,
    ⟨16, 6, true, ((mkRat (143167) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (341503) 500000))⟩,
    ⟨18, 2, false, ((mkRat (8691) 40000))⟩,
    ⟨18, 3, false, ((mkRat (99159) 250000))⟩,
    ⟨19, 8, true, ((mkRat (207581) 250000))⟩,
    ⟨19, 11, true, ((mkRat (155977) 200000))⟩,
    ⟨20, 1, true, ((mkRat (107007) 250000))⟩,
    ⟨20, 2, true, ((mkRat (101981) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (761) 1000))⟩,
    ⟨2, 1, false, ((mkRat (909417) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (873467) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (252447) 500000))⟩,
    ⟨5, 10, true, ((mkRat (309113) 500000))⟩,
    ⟨6, 9, false, ((mkRat (835667) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (494029) 500000))⟩,
    ⟨8, 7, true, ((mkRat (606307) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (379943) 500000))⟩,
    ⟨10, 12, true, ((mkRat (559567) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (430021) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (402943) 500000))⟩,
    ⟨12, 12, false, ((mkRat (425109) 500000))⟩,
    ⟨13, 5, true, ((mkRat (115981) 1000000))⟩,
    ⟨14, 3, true, ((mkRat (38849) 125000))⟩,
    ⟨14, 6, false, ((mkRat (208399) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (226527) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (31353) 100000))⟩,
    ⟨16, 6, true, ((mkRat (144573) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (136007) 200000))⟩,
    ⟨18, 2, false, ((mkRat (42717) 200000))⟩,
    ⟨18, 3, false, ((mkRat (79289) 200000))⟩,
    ⟨19, 8, true, ((mkRat (52121) 62500))⟩,
    ⟨19, 11, true, ((mkRat (783623) 1000000))⟩],
    [((mkRat (761) 1000), (mkRat (494029) 500000)), ((mkRat (107007) 250000), (mkRat (909417) 1000000)), ((mkRat (101981) 1000000), (mkRat (42717) 200000)), ((mkRat (38849) 125000), (mkRat (79289) 200000)), ((mkRat (226527) 1000000), (mkRat (136007) 200000)), ((mkRat (115981) 1000000), (mkRat (31353) 100000)), ((mkRat (144573) 1000000), (mkRat (208399) 1000000)), ((mkRat (606307) 1000000), (mkRat (379943) 500000)), ((mkRat (52121) 62500), 1), ((mkRat (252447) 500000), (mkRat (835667) 1000000)), ((mkRat (309113) 500000), (mkRat (873467) 1000000)), ((mkRat (783623) 1000000), 1), ((mkRat (559567) 1000000), (mkRat (425109) 500000)), ((mkRat (430021) 1000000), (mkRat (402943) 500000))]⟩⟩

def bittt_node_rpmmpmppppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-112359219917) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-24842718847) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-24007752473) 100000000000)),
    .box (0, 6, 7) false ((mkRat (-331469067219) 1000000000000)),
    .box (0, 6, 8) false ((mkRat (-83217875691) 500000000000)),
    .box (0, 6, 9) false ((mkRat (-34264710511) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-45396316457) 1000000000000)),
    .box (1, 3, 5) false ((mkRat (137197133) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-19900029821) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-277987792103) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (2041081919) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (5244322959) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-3959378743) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (68352334983) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (30595424979) 500000000000)),
    .box (2, 4, 6) true ((mkRat (-16317875613) 125000000000)),
    .box (2, 6, 7) false ((mkRat (-148291413463) 500000000000)),
    .box (2, 6, 8) false ((mkRat (-287424714653) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (-17803172139) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-141533386143) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-34334418651) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-11788157883) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-3791861451) 15625000000)),
    .box (3, 6, 9) false ((mkRat (69278034297) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-15991733623) 100000000000)),
    .box (4, 5, 9) true ((mkRat (4966198527) 100000000000)),
    .box (4, 6, 7) true ((mkRat (-33987469323) 250000000000)),
    .box (4, 6, 9) true ((mkRat (-2364694911) 31250000000)),
    .box (5, 6, 7) false ((mkRat (-135312824581) 1000000000000)),
    .box (5, 6, 8) false ((mkRat (-123202304027) 1000000000000)),
    .box (5, 6, 9) false ((mkRat (-292433667) 250000000000)),
    .box (6, 8, 9) false ((mkRat (35943429761) 500000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩], ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (38847565989) 200000000000))),
    (.cap (0, 4, 6) true .box, ((mkRat (15668000527) 100000000000))),
    (.cap (1, 2, 6) true .box, ((mkRat (2470543997) 15625000000))),
    (.cap (1, 4, 6) false .box, ((mkRat (153831976053) 1000000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (12607972849) 62500000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (70025559741) 250000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (5571675371) 20000000000)))], #[]⟩, .lift ⟨[.rectangle 1 2 false true,
    .rectangle 2 3 true false,
    .rectangle 2 8 false false,
    .rectangle 2 10 true false,
    .rectangle 1 7 true false,
    .rectangle 3 9 false true,
    .rectangle 3 11 false false,
    .rectangle 3 7 false false,
    .rectangle 8 11 false true,
    .rectangle 9 10 false false,
    .rectangle 0 1 true true,
    .rectangle 0 1 false false,
    .rectangle 0 3 true false,
    .rectangle 0 10 false false,
    .rectangle 0 6 false false,
    .relation (.quad (3, 7, 8, 4) [9] true),
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (-1, [.coordinate 2, .coordinate 8]), (-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 8]), (1, [.coordinate 9]), (-1, [.area (3, 4, 7) false])],
    .identity [(-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.coordinate 11]), (-1, [.area (3, 7, 8) true])],
    .identity [(1, [.coordinate 3, .coordinate 9]), (-1, [.coordinate 3, .coordinate 11]), (-1, [.coordinate 8]), (1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (1, [.coordinate 10]), (-1, [.area (4, 7, 8) true])],
    .identity [(-1, [.coordinate 0, .coordinate 1]), (1, [.coordinate 0, .coordinate 6]), (1, [.coordinate 1, .coordinate 7]), (-1, [.area (1, 2, 6) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 10]), (-1, [.area (1, 4, 8) false])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 6]), (-1, [.coordinate 3, .coordinate 7]), (1, [.coordinate 6]), (-1, [.area (1, 4, 6) false])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(1, [.coordinate 3, .coordinate 7]), (-1, [.coordinate 6]), (-1, [.area (0, 4, 6) true])]], [46, 64, 86, 22, 415, 23, 220, 448, 109, 109, 396, 18, 1000, 132, 453, 64, 64, 22, 87, 415, 132, 868, 46, 420], [((mkRat (44228140618661) 1000000000000), []), ((mkRat (174803) 200000), [0]), (-1, [0, 1]), ((mkRat (225693) 250000), [1]), ((mkRat (26371) 62500), [2]), ((mkRat (109355209) 500000), [3]), (1, [3, 11]), ((mkRat (204863) 500000), [6]), ((mkRat (1213) 50000), [7]), ((mkRat (44046597) 1000000), [8]), ((mkRat (-22417) 250000), [9]), ((mkRat (-267777) 1000000), [10]), ((mkRat (-2179) 10000), [11]), (-46, [37]), (-420, [60]), (-415, [140]), (-868, [160]), (-132, [162]), (-22, [392]), (-23, [492])], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩⟩

def bittt_node_rpmmpmppppStage0Input : Box := [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]

def bittt_node_rpmmpmppppStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmppppStage0SignData1 : List SignStep := (bittt_node_rpmmpmppppStage0.signs.drop 0).take 8
def bittt_node_rpmmpmppppStage0Facts1 : List SFact := bittt_node_rpmmpmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage0Facts0
theorem bittt_node_rpmmpmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts0 bittt_node_rpmmpmppppStage0SignData1 = some bittt_node_rpmmpmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0SignData2 : List SignStep := (bittt_node_rpmmpmppppStage0.signs.drop 8).take 8
def bittt_node_rpmmpmppppStage0Facts2 : List SFact := bittt_node_rpmmpmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage0Facts1
theorem bittt_node_rpmmpmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts1 bittt_node_rpmmpmppppStage0SignData2 = some bittt_node_rpmmpmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0SignData3 : List SignStep := (bittt_node_rpmmpmppppStage0.signs.drop 16).take 8
def bittt_node_rpmmpmppppStage0Facts3 : List SFact := bittt_node_rpmmpmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage0Facts2
theorem bittt_node_rpmmpmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts2 bittt_node_rpmmpmppppStage0SignData3 = some bittt_node_rpmmpmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0SignData4 : List SignStep := (bittt_node_rpmmpmppppStage0.signs.drop 24).take 8
def bittt_node_rpmmpmppppStage0Facts4 : List SFact := bittt_node_rpmmpmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage0Facts3
theorem bittt_node_rpmmpmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts3 bittt_node_rpmmpmppppStage0SignData4 = some bittt_node_rpmmpmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0SignData5 : List SignStep := (bittt_node_rpmmpmppppStage0.signs.drop 32).take 8
def bittt_node_rpmmpmppppStage0Facts5 : List SFact := bittt_node_rpmmpmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage0Facts4
theorem bittt_node_rpmmpmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts4 bittt_node_rpmmpmppppStage0SignData5 = some bittt_node_rpmmpmppppStage0Facts5 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0SignData6 : List SignStep := (bittt_node_rpmmpmppppStage0.signs.drop 40).take 1
def bittt_node_rpmmpmppppStage0Facts6 : List SFact := bittt_node_rpmmpmppppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage0Facts5
theorem bittt_node_rpmmpmppppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts5 bittt_node_rpmmpmppppStage0SignData6 = some bittt_node_rpmmpmppppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts0 bittt_node_rpmmpmppppStage0.signs = some bittt_node_rpmmpmppppStage0Facts6 := by
  let chunks := bittt_node_rpmmpmppppStage0SignData1 ++ (bittt_node_rpmmpmppppStage0SignData2 ++ (bittt_node_rpmmpmppppStage0SignData3 ++ (bittt_node_rpmmpmppppStage0SignData4 ++ (bittt_node_rpmmpmppppStage0SignData5 ++ (bittt_node_rpmmpmppppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts0 steps = some bittt_node_rpmmpmppppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmppppStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmppppStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmppppStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmppppStage0Signs4_checked (replaySigns_compose bittt_node_rpmmpmppppStage0Signs5_checked (bittt_node_rpmmpmppppStage0Signs6_checked))))))

theorem bittt_node_rpmmpmppppStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmppppStage0.area.seeds (32,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Seeds_checked : bittt_node_rpmmpmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppppStage0Seeds0_checked, bittt_node_rpmmpmppppStage0Seeds1_checked, bittt_node_rpmmpmppppStage0Seeds2_checked, bittt_node_rpmmpmppppStage0Seeds3_checked, bittt_node_rpmmpmppppStage0Seeds4_checked]

def bittt_node_rpmmpmppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (364889) 500000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (3239849431) 20000000000))⟩,
    ⟨17, true, ((mkRat (296255933323) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (206961) 500000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (28316162697) 31250000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5975912651) 12500000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (55386053937) 250000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (10751327461) 100000000000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (49631) 125000))⟩,
    ⟨36, false, ((mkRat (37746238339) 50000000000))⟩,
    ⟨37, false, ((mkRat (189679798203) 250000000000))⟩,
    ⟨48, false, ((mkRat (653242356841) 1000000000000))⟩,
    ⟨124, false, ((mkRat (13458406873) 25000000000))⟩,
    ⟨12, true, ((mkRat (43499) 125000))⟩,
    ⟨124, true, ((mkRat (293513) 1000000))⟩,
    ⟨15, true, ((mkRat (162079) 1000000))⟩,
    ⟨45, true, ((mkRat (169667) 1000000))⟩,
    ⟨16, true, ((mkRat (21663) 200000))⟩,
    ⟨246, true, ((mkRat (165701) 1000000))⟩,
    ⟨346, true, ((mkRat (26413) 100000))⟩,
    ⟨134, true, ((mkRat (248161) 1000000))⟩,
    ⟨245, true, ((mkRat (7781) 50000))⟩,
    ⟨12, true, ((mkRat (348079) 1000000))⟩,
    ⟨14, true, ((mkRat (58863) 200000))⟩,
    ⟨24, true, ((mkRat (418287) 1000000))⟩,
    ⟨124, true, ((mkRat (351701) 1000000))⟩,
    ⟨246, true, ((mkRat (180353) 1000000))⟩,
    ⟨346, true, ((mkRat (67591) 250000))⟩,
    ⟨16, true, ((mkRat (1734) 15625))⟩,
    ⟨14, true, ((mkRat (18561) 62500))⟩,
    ⟨124, true, ((mkRat (366353) 1000000))⟩,
    ⟨16, true, ((mkRat (27859) 250000))⟩,
    ⟨246, true, ((mkRat (36757) 200000))⟩,
    ⟨134, true, ((mkRat (255839) 1000000))⟩,
    ⟨245, true, ((mkRat (39097) 250000))⟩,
    ⟨14, true, ((mkRat (74359) 250000))⟩,
    ⟨24, true, ((mkRat (83811) 200000))⟩,
    ⟨124, true, ((mkRat (73957) 200000))⟩,
    ⟨246, true, ((mkRat (2887) 15625))⟩,
    ⟨346, true, ((mkRat (272163) 1000000))⟩,
    ⟨16, true, ((mkRat (22303) 200000))⟩,
    ⟨14, true, ((mkRat (59503) 200000))⟩,
    ⟨124, true, ((mkRat (23173) 62500))⟩,
    ⟨16, true, ((mkRat (111529) 1000000))⟩,
    ⟨246, true, ((mkRat (184999) 1000000))⟩,
    ⟨134, true, ((mkRat (256069) 1000000))⟩,
    ⟨245, true, ((mkRat (15661) 100000))⟩,
    ⟨14, true, ((mkRat (297529) 1000000))⟩,
    ⟨24, true, ((mkRat (419277) 1000000))⟩,
    ⟨124, true, ((mkRat (370999) 1000000))⟩,
    ⟨246, true, ((mkRat (37021) 200000))⟩,
    ⟨346, true, ((mkRat (272217) 1000000))⟩,
    ⟨16, true, ((mkRat (111531) 1000000))⟩,
    ⟨14, true, ((mkRat (297531) 1000000))⟩,
    ⟨16, true, ((mkRat (27883) 250000))⟩,
    ⟨245, true, ((mkRat (156617) 1000000))⟩,
    ⟨14, true, ((mkRat (74383) 250000))⟩,
    ⟨24, true, ((mkRat (104821) 250000))⟩]
theorem bittt_node_rpmmpmppppStage0Records_eq : bittt_node_rpmmpmppppStage0Records = bittt_node_rpmmpmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmppppStage0Area0_checked :
    bittt_node_rpmmpmppppStage0.area.checkSlice .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Area1_checked :
    bittt_node_rpmmpmppppStage0.area.checkSlice .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Area2_checked :
    bittt_node_rpmmpmppppStage0.area.checkSlice .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Area3_checked :
    bittt_node_rpmmpmppppStage0.area.checkSlice .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records (36,9) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Area_checked :
    bittt_node_rpmmpmppppStage0.area.check .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 9)] bittt_node_rpmmpmppppStage0Records_eq (by decide +kernel) bittt_node_rpmmpmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppppStage0Area0_checked, bittt_node_rpmmpmppppStage0Area1_checked, bittt_node_rpmmpmppppStage0Area2_checked, bittt_node_rpmmpmppppStage0Area3_checked]

theorem bittt_node_rpmmpmppppStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmppppStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Factors_checked : bittt_node_rpmmpmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppppStage0Factors0_checked, bittt_node_rpmmpmppppStage0Factors1_checked, bittt_node_rpmmpmppppStage0Factors2_checked]

def bittt_node_rpmmpmppppStage0CutData1 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmppppStage0CutBox1 : Box := [((mkRat (9367) 12500), 1), ((mkRat (104821) 250000), (mkRat (459853) 500000)), ((mkRat (101097) 1000000), (mkRat (59113) 250000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmppppStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0CutData1 = some bittt_node_rpmmpmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData2 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmppppStage0CutBox2 : Box := [((mkRat (9367) 12500), 1), ((mkRat (104821) 250000), (mkRat (459853) 500000)), ((mkRat (101097) 1000000), (mkRat (59113) 250000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (296503) 500000), (mkRat (191443) 250000)), ((mkRat (811907) 1000000), 1), ((mkRat (124567) 250000), (mkRat (26211) 31250)), ((mkRat (60791) 100000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))]
theorem bittt_node_rpmmpmppppStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox1 bittt_node_rpmmpmppppStage0CutData2 = some bittt_node_rpmmpmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData3 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmppppStage0CutBox3 : Box := [((mkRat (9367) 12500), 1), ((mkRat (104821) 250000), (mkRat (459853) 500000)), ((mkRat (101097) 1000000), (mkRat (59113) 250000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (27883) 250000), (mkRat (211589) 1000000)), ((mkRat (296503) 500000), (mkRat (191443) 250000)), ((mkRat (811907) 1000000), 1), ((mkRat (124567) 250000), (mkRat (26211) 31250)), ((mkRat (60791) 100000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (273707) 500000), (mkRat (851549) 1000000)), ((mkRat (84559) 200000), (mkRat (810251) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox2 bittt_node_rpmmpmppppStage0CutData3 = some bittt_node_rpmmpmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData4 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmppppStage0CutBox4 : Box := [((mkRat (9367) 12500), 1), ((mkRat (104821) 250000), (mkRat (459853) 500000)), ((mkRat (101097) 1000000), (mkRat (59113) 250000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (1781) 8000), (mkRat (691817) 1000000)), ((mkRat (115441) 1000000), (mkRat (362503) 1000000)), ((mkRat (25759) 200000), (mkRat (211049) 1000000)), ((mkRat (296503) 500000), (mkRat (191443) 250000)), ((mkRat (811907) 1000000), 1), ((mkRat (124567) 250000), (mkRat (26211) 31250)), ((mkRat (60791) 100000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (273707) 500000), (mkRat (851549) 1000000)), ((mkRat (84559) 200000), (mkRat (810251) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox3 bittt_node_rpmmpmppppStage0CutData4 = some bittt_node_rpmmpmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData5 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmppppStage0CutBox5 : Box := [((mkRat (9367) 12500), 1), ((mkRat (104821) 250000), (mkRat (459853) 500000)), ((mkRat (101097) 1000000), (mkRat (228429) 1000000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (1781) 8000), (mkRat (69143) 100000)), ((mkRat (115441) 1000000), (mkRat (171757) 500000)), ((mkRat (25759) 200000), (mkRat (211049) 1000000)), ((mkRat (296503) 500000), (mkRat (191443) 250000)), ((mkRat (819581) 1000000), 1), ((mkRat (124567) 250000), (mkRat (26211) 31250)), ((mkRat (60791) 100000), (mkRat (437141) 500000)), ((mkRat (769129) 1000000), 1), ((mkRat (273707) 500000), (mkRat (851549) 1000000)), ((mkRat (84559) 200000), (mkRat (810251) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox4 bittt_node_rpmmpmppppStage0CutData5 = some bittt_node_rpmmpmppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData6 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmppppStage0CutBox6 : Box := [((mkRat (9367) 12500), 1), ((mkRat (104821) 250000), (mkRat (915149) 1000000)), ((mkRat (101119) 1000000), (mkRat (228429) 1000000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (1781) 8000), (mkRat (69143) 100000)), ((mkRat (115441) 1000000), (mkRat (171757) 500000)), ((mkRat (25759) 200000), (mkRat (211049) 1000000)), ((mkRat (296503) 500000), (mkRat (191443) 250000)), ((mkRat (819581) 1000000), 1), ((mkRat (49829) 100000), (mkRat (838651) 1000000)), ((mkRat (60791) 100000), (mkRat (436961) 500000)), ((mkRat (769129) 1000000), 1), ((mkRat (273707) 500000), (mkRat (851549) 1000000)), ((mkRat (84559) 200000), (mkRat (810251) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox5 bittt_node_rpmmpmppppStage0CutData6 = some bittt_node_rpmmpmppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData7 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmppppStage0CutBox7 : Box := [((mkRat (9367) 12500), (mkRat (199441) 200000)), ((mkRat (104821) 250000), (mkRat (915149) 1000000)), ((mkRat (101119) 1000000), (mkRat (228429) 1000000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (1781) 8000), (mkRat (69143) 100000)), ((mkRat (115441) 1000000), (mkRat (171757) 500000)), ((mkRat (25759) 200000), (mkRat (211049) 1000000)), ((mkRat (148493) 250000), (mkRat (764463) 1000000)), ((mkRat (819581) 1000000), 1), ((mkRat (49829) 100000), (mkRat (838651) 1000000)), ((mkRat (60791) 100000), (mkRat (436961) 500000)), ((mkRat (769129) 1000000), 1), ((mkRat (549281) 1000000), (mkRat (851549) 1000000)), ((mkRat (423467) 1000000), (mkRat (810251) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox6 bittt_node_rpmmpmppppStage0CutData7 = some bittt_node_rpmmpmppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData8 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmppppStage0CutBox8 : Box := [((mkRat (9367) 12500), (mkRat (199441) 200000)), ((mkRat (104821) 250000), (mkRat (915149) 1000000)), ((mkRat (101119) 1000000), (mkRat (228429) 1000000)), ((mkRat (74383) 250000), (mkRat (49631) 125000)), ((mkRat (6993) 31250), (mkRat (69143) 100000)), ((mkRat (115511) 1000000), (mkRat (171757) 500000)), ((mkRat (25759) 200000), (mkRat (210529) 1000000)), ((mkRat (148493) 250000), (mkRat (764463) 1000000)), ((mkRat (819581) 1000000), 1), ((mkRat (49829) 100000), (mkRat (838651) 1000000)), ((mkRat (60791) 100000), (mkRat (436961) 500000)), ((mkRat (769129) 1000000), 1), ((mkRat (549281) 1000000), (mkRat (425663) 500000)), ((mkRat (423467) 1000000), (mkRat (404893) 500000))]
theorem bittt_node_rpmmpmppppStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox7 bittt_node_rpmmpmppppStage0CutData8 = some bittt_node_rpmmpmppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData9 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmppppStage0CutBox9 : Box := [((mkRat (9367) 12500), (mkRat (199441) 200000)), ((mkRat (104821) 250000), (mkRat (915149) 1000000)), ((mkRat (101119) 1000000), (mkRat (228429) 1000000)), ((mkRat (74383) 250000), (mkRat (12407) 31250)), ((mkRat (6993) 31250), (mkRat (687027) 1000000)), ((mkRat (115511) 1000000), (mkRat (342437) 1000000)), ((mkRat (130247) 1000000), (mkRat (210529) 1000000)), ((mkRat (148493) 250000), (mkRat (764463) 1000000)), ((mkRat (102459) 125000), 1), ((mkRat (49829) 100000), (mkRat (838651) 1000000)), ((mkRat (60791) 100000), (mkRat (436961) 500000)), ((mkRat (769129) 1000000), 1), ((mkRat (549281) 1000000), (mkRat (425663) 500000)), ((mkRat (423467) 1000000), (mkRat (404893) 500000))]
theorem bittt_node_rpmmpmppppStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox8 bittt_node_rpmmpmppppStage0CutData9 = some bittt_node_rpmmpmppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData10 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmppppStage0CutBox10 : Box := [((mkRat (149881) 200000), (mkRat (199441) 200000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (228429) 1000000)), ((mkRat (59673) 200000), (mkRat (12407) 31250)), ((mkRat (6993) 31250), (mkRat (687027) 1000000)), ((mkRat (115511) 1000000), (mkRat (342437) 1000000)), ((mkRat (130247) 1000000), (mkRat (210529) 1000000)), ((mkRat (148493) 250000), (mkRat (764463) 1000000)), ((mkRat (102459) 125000), 1), ((mkRat (49829) 100000), (mkRat (838651) 1000000)), ((mkRat (60791) 100000), (mkRat (436961) 500000)), ((mkRat (192313) 250000), 1), ((mkRat (549281) 1000000), (mkRat (425663) 500000)), ((mkRat (423467) 1000000), (mkRat (404893) 500000))]
theorem bittt_node_rpmmpmppppStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox9 bittt_node_rpmmpmppppStage0CutData10 = some bittt_node_rpmmpmppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData11 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmppppStage0CutBox11 : Box := [((mkRat (149881) 200000), (mkRat (99709) 100000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (228429) 1000000)), ((mkRat (59673) 200000), (mkRat (12407) 31250)), ((mkRat (6993) 31250), (mkRat (687027) 1000000)), ((mkRat (115511) 1000000), (mkRat (342437) 1000000)), ((mkRat (130247) 1000000), (mkRat (210529) 1000000)), ((mkRat (148493) 250000), (mkRat (764463) 1000000)), ((mkRat (102459) 125000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (436909) 500000)), ((mkRat (192313) 250000), 1), ((mkRat (549281) 1000000), (mkRat (425663) 500000)), ((mkRat (423467) 1000000), (mkRat (404893) 500000))]
theorem bittt_node_rpmmpmppppStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox10 bittt_node_rpmmpmppppStage0CutData11 = some bittt_node_rpmmpmppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData12 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmppppStage0CutBox12 : Box := [((mkRat (149881) 200000), (mkRat (99709) 100000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (228429) 1000000)), ((mkRat (59673) 200000), (mkRat (12407) 31250)), ((mkRat (6993) 31250), (mkRat (687027) 1000000)), ((mkRat (115511) 1000000), (mkRat (342437) 1000000)), ((mkRat (130247) 1000000), (mkRat (210529) 1000000)), ((mkRat (594923) 1000000), (mkRat (764391) 1000000)), ((mkRat (102459) 125000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (436909) 500000)), ((mkRat (192313) 250000), 1), ((mkRat (275221) 500000), (mkRat (425663) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox11 bittt_node_rpmmpmppppStage0CutData12 = some bittt_node_rpmmpmppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData13 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmppppStage0CutBox13 : Box := [((mkRat (149881) 200000), (mkRat (99709) 100000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (228429) 1000000)), ((mkRat (59673) 200000), (mkRat (12407) 31250)), ((mkRat (224083) 1000000), (mkRat (687027) 1000000)), ((mkRat (5787) 50000), (mkRat (342437) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (594923) 1000000), (mkRat (764391) 1000000)), ((mkRat (102459) 125000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (436909) 500000)), ((mkRat (192313) 250000), 1), ((mkRat (275221) 500000), (mkRat (425563) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox12 bittt_node_rpmmpmppppStage0CutData13 = some bittt_node_rpmmpmppppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData14 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmppppStage0CutBox14 : Box := [((mkRat (149881) 200000), (mkRat (99709) 100000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (59673) 200000), (mkRat (396687) 1000000)), ((mkRat (224083) 1000000), (mkRat (343373) 500000)), ((mkRat (5787) 50000), (mkRat (341927) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (594923) 1000000), (mkRat (764391) 1000000)), ((mkRat (820853) 1000000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (436909) 500000)), ((mkRat (192313) 250000), 1), ((mkRat (275221) 500000), (mkRat (425563) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox13 bittt_node_rpmmpmppppStage0CutData14 = some bittt_node_rpmmpmppppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmppppStage0CutData15 : List Cut := (bittt_node_rpmmpmppppStage0.coordinate.updates.drop 70).take 1
def bittt_node_rpmmpmppppStage0CutBox15 : Box := [((mkRat (149881) 200000), (mkRat (99709) 100000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (59673) 200000), (mkRat (396687) 1000000)), ((mkRat (224083) 1000000), (mkRat (343373) 500000)), ((mkRat (5787) 50000), (mkRat (341927) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (594923) 1000000), (mkRat (764391) 1000000)), ((mkRat (820853) 1000000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (436909) 500000)), ((mkRat (770619) 1000000), 1), ((mkRat (275221) 500000), (mkRat (425563) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]
theorem bittt_node_rpmmpmppppStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0CutBox14 bittt_node_rpmmpmppppStage0CutData15 = some bittt_node_rpmmpmppppStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0.coordinate.updates = some bittt_node_rpmmpmppppStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmppppStage0CutData1 ++ (bittt_node_rpmmpmppppStage0CutData2 ++ (bittt_node_rpmmpmppppStage0CutData3 ++ (bittt_node_rpmmpmppppStage0CutData4 ++ (bittt_node_rpmmpmppppStage0CutData5 ++ (bittt_node_rpmmpmppppStage0CutData6 ++ (bittt_node_rpmmpmppppStage0CutData7 ++ (bittt_node_rpmmpmppppStage0CutData8 ++ (bittt_node_rpmmpmppppStage0CutData9 ++ (bittt_node_rpmmpmppppStage0CutData10 ++ (bittt_node_rpmmpmppppStage0CutData11 ++ (bittt_node_rpmmpmppppStage0CutData12 ++ (bittt_node_rpmmpmppppStage0CutData13 ++ (bittt_node_rpmmpmppppStage0CutData14 ++ (bittt_node_rpmmpmppppStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmppppStage0CutBox15 = bittt_node_rpmmpmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0Input updates = some bittt_node_rpmmpmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage0Cut14_checked (bittt_node_rpmmpmppppStage0Cut15_checked))))))))))))))))

theorem bittt_node_rpmmpmppppStage0Coordinate_checked :
    bittt_node_rpmmpmppppStage0.coordinate.check .bittt bittt_node_rpmmpmppppStage0Input bittt_node_rpmmpmppppStage0Facts6 bittt_node_rpmmpmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmppppStage0Factors_checked bittt_node_rpmmpmppppStage0Cuts_checked

theorem bittt_node_rpmmpmppppStage0_checked : bittt_node_rpmmpmppppStage0.check .bittt bittt_node_rpmmpmppppStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmppppStage0Signs_checked bittt_node_rpmmpmppppStage0Area_checked (bittt_node_rpmmpmppppStage0Records_eq ▸ bittt_node_rpmmpmppppStage0Coordinate_checked)

def bittt_node_rpmmpmppppStage1Input : Box := [((mkRat (149881) 200000), (mkRat (99709) 100000)), ((mkRat (104821) 250000), (mkRat (9151) 10000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (59673) 200000), (mkRat (396687) 1000000)), ((mkRat (224083) 1000000), (mkRat (343373) 500000)), ((mkRat (5787) 50000), (mkRat (341927) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (594923) 1000000), (mkRat (764391) 1000000)), ((mkRat (820853) 1000000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (436909) 500000)), ((mkRat (770619) 1000000), 1), ((mkRat (275221) 500000), (mkRat (425563) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]

def bittt_node_rpmmpmppppStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmppppStage1SignData1 : List SignStep := (bittt_node_rpmmpmppppStage1.signs.drop 0).take 8
def bittt_node_rpmmpmppppStage1Facts1 : List SFact := bittt_node_rpmmpmppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage1Facts0
theorem bittt_node_rpmmpmppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts0 bittt_node_rpmmpmppppStage1SignData1 = some bittt_node_rpmmpmppppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1SignData2 : List SignStep := (bittt_node_rpmmpmppppStage1.signs.drop 8).take 8
def bittt_node_rpmmpmppppStage1Facts2 : List SFact := bittt_node_rpmmpmppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage1Facts1
theorem bittt_node_rpmmpmppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts1 bittt_node_rpmmpmppppStage1SignData2 = some bittt_node_rpmmpmppppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1SignData3 : List SignStep := (bittt_node_rpmmpmppppStage1.signs.drop 16).take 8
def bittt_node_rpmmpmppppStage1Facts3 : List SFact := bittt_node_rpmmpmppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage1Facts2
theorem bittt_node_rpmmpmppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts2 bittt_node_rpmmpmppppStage1SignData3 = some bittt_node_rpmmpmppppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1SignData4 : List SignStep := (bittt_node_rpmmpmppppStage1.signs.drop 24).take 8
def bittt_node_rpmmpmppppStage1Facts4 : List SFact := bittt_node_rpmmpmppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage1Facts3
theorem bittt_node_rpmmpmppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts3 bittt_node_rpmmpmppppStage1SignData4 = some bittt_node_rpmmpmppppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1SignData5 : List SignStep := (bittt_node_rpmmpmppppStage1.signs.drop 32).take 8
def bittt_node_rpmmpmppppStage1Facts5 : List SFact := bittt_node_rpmmpmppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage1Facts4
theorem bittt_node_rpmmpmppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts4 bittt_node_rpmmpmppppStage1SignData5 = some bittt_node_rpmmpmppppStage1Facts5 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1SignData6 : List SignStep := (bittt_node_rpmmpmppppStage1.signs.drop 40).take 3
def bittt_node_rpmmpmppppStage1Facts6 : List SFact := bittt_node_rpmmpmppppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppStage1Facts5
theorem bittt_node_rpmmpmppppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts5 bittt_node_rpmmpmppppStage1SignData6 = some bittt_node_rpmmpmppppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts0 bittt_node_rpmmpmppppStage1.signs = some bittt_node_rpmmpmppppStage1Facts6 := by
  let chunks := bittt_node_rpmmpmppppStage1SignData1 ++ (bittt_node_rpmmpmppppStage1SignData2 ++ (bittt_node_rpmmpmppppStage1SignData3 ++ (bittt_node_rpmmpmppppStage1SignData4 ++ (bittt_node_rpmmpmppppStage1SignData5 ++ (bittt_node_rpmmpmppppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts0 steps = some bittt_node_rpmmpmppppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmppppStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmppppStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmppppStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmppppStage1Signs4_checked (replaySigns_compose bittt_node_rpmmpmppppStage1Signs5_checked (bittt_node_rpmmpmppppStage1Signs6_checked))))))

theorem bittt_node_rpmmpmppppStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Seeds4_checked :
    (listSlice bittt_node_rpmmpmppppStage1.area.seeds (32,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Seeds_checked : bittt_node_rpmmpmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppppStage1Seeds0_checked, bittt_node_rpmmpmppppStage1Seeds1_checked, bittt_node_rpmmpmppppStage1Seeds2_checked, bittt_node_rpmmpmppppStage1Seeds3_checked, bittt_node_rpmmpmppppStage1Seeds4_checked]

def bittt_node_rpmmpmppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (149881) 200000))⟩,
    ⟨15, true, ((mkRat (33585784123) 200000000000))⟩,
    ⟨16, true, ((mkRat (19562018477) 200000000000))⟩,
    ⟨17, true, ((mkRat (123030268493) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (104821) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (909748550569) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (488274982757) 1000000000000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (46504968321) 200000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (116372604671) 1000000000000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (39553264083) 100000000000))⟩,
    ⟨36, false, ((mkRat (375563800713) 500000000000))⟩,
    ⟨37, false, ((mkRat (377486138217) 500000000000))⟩,
    ⟨48, false, ((mkRat (128778452413) 200000000000))⟩,
    ⟨124, false, ((mkRat (105319741147) 200000000000))⟩,
    ⟨12, true, ((mkRat (44241) 125000))⟩,
    ⟨14, true, ((mkRat (28381) 100000))⟩,
    ⟨124, true, ((mkRat (75593) 250000))⟩,
    ⟨15, true, ((mkRat (16809) 100000))⟩,
    ⟨45, true, ((mkRat (172213) 1000000))⟩,
    ⟨16, true, ((mkRat (112627) 1000000))⟩,
    ⟨246, true, ((mkRat (2121) 12500))⟩,
    ⟨346, true, ((mkRat (134289) 500000))⟩,
    ⟨134, true, ((mkRat (127187) 500000))⟩,
    ⟨245, true, ((mkRat (157407) 1000000))⟩,
    ⟨12, true, ((mkRat (35409) 100000))⟩,
    ⟨14, true, ((mkRat (298627) 1000000))⟩,
    ⟨24, true, ((mkRat (21131) 50000))⟩,
    ⟨124, true, ((mkRat (2223) 6250))⟩,
    ⟨246, true, ((mkRat (91499) 500000))⟩,
    ⟨346, true, ((mkRat (54743) 200000))⟩,
    ⟨16, true, ((mkRat (115273) 1000000))⟩,
    ⟨14, true, ((mkRat (301273) 1000000))⟩,
    ⟨124, true, ((mkRat (184499) 500000))⟩,
    ⟨16, true, ((mkRat (5787) 50000))⟩,
    ⟨246, true, ((mkRat (186129) 1000000))⟩,
    ⟨134, true, ((mkRat (13097) 50000))⟩,
    ⟨245, true, ((mkRat (158043) 1000000))⟩,
    ⟨14, true, ((mkRat (15087) 50000))⟩,
    ⟨24, true, ((mkRat (52907) 125000))⟩,
    ⟨124, true, ((mkRat (372129) 1000000))⟩,
    ⟨246, true, ((mkRat (37403) 200000))⟩,
    ⟨346, true, ((mkRat (137747) 500000))⟩,
    ⟨16, true, ((mkRat (57911) 500000))⟩,
    ⟨14, true, ((mkRat (150911) 500000))⟩,
    ⟨124, true, ((mkRat (74603) 200000))⟩,
    ⟨16, true, ((mkRat (115837) 1000000))⟩,
    ⟨246, true, ((mkRat (187223) 1000000))⟩,
    ⟨134, true, ((mkRat (131089) 500000))⟩,
    ⟨245, true, ((mkRat (19783) 125000))⟩,
    ⟨14, true, ((mkRat (301837) 1000000))⟩,
    ⟨24, true, ((mkRat (423477) 1000000))⟩,
    ⟨124, true, ((mkRat (373223) 1000000))⟩,
    ⟨246, true, ((mkRat (46831) 250000))⟩,
    ⟨346, true, ((mkRat (5511) 20000))⟩,
    ⟨16, true, ((mkRat (362) 3125))⟩,
    ⟨14, true, ((mkRat (3773) 12500))⟩,
    ⟨245, true, ((mkRat (158271) 1000000))⟩,
    ⟨24, true, ((mkRat (105871) 250000))⟩]
theorem bittt_node_rpmmpmppppStage1Records_eq : bittt_node_rpmmpmppppStage1Records = bittt_node_rpmmpmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmppppStage1Area0_checked :
    bittt_node_rpmmpmppppStage1.area.checkSlice .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Area1_checked :
    bittt_node_rpmmpmppppStage1.area.checkSlice .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Area2_checked :
    bittt_node_rpmmpmppppStage1.area.checkSlice .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Area3_checked :
    bittt_node_rpmmpmppppStage1.area.checkSlice .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records (36,8) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Area_checked :
    bittt_node_rpmmpmppppStage1.area.check .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 8)] bittt_node_rpmmpmppppStage1Records_eq (by decide +kernel) bittt_node_rpmmpmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppppStage1Area0_checked, bittt_node_rpmmpmppppStage1Area1_checked, bittt_node_rpmmpmppppStage1Area2_checked, bittt_node_rpmmpmppppStage1Area3_checked]

theorem bittt_node_rpmmpmppppStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Factors1_checked :
    (listSlice bittt_node_rpmmpmppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Factors2_checked :
    (listSlice bittt_node_rpmmpmppppStage1.coordinate.factors (16,5)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Factors_checked : bittt_node_rpmmpmppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmppppStage1Factors0_checked, bittt_node_rpmmpmppppStage1Factors1_checked, bittt_node_rpmmpmppppStage1Factors2_checked]

def bittt_node_rpmmpmppppStage1CutData1 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmppppStage1CutBox1 : Box := [((mkRat (380451) 500000), (mkRat (99709) 100000)), ((mkRat (105871) 250000), (mkRat (914481) 1000000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (946) 3125), (mkRat (396687) 1000000)), ((mkRat (224083) 1000000), (mkRat (343373) 500000)), ((mkRat (5787) 50000), (mkRat (341927) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (594923) 1000000), (mkRat (764391) 1000000)), ((mkRat (820853) 1000000), 1), ((mkRat (7801) 15625), (mkRat (838389) 1000000)), ((mkRat (152231) 250000), (mkRat (873773) 1000000)), ((mkRat (770619) 1000000), 1), ((mkRat (275221) 500000), (mkRat (425563) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]
theorem bittt_node_rpmmpmppppStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1CutData1 = some bittt_node_rpmmpmppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData2 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmppppStage1CutBox2 : Box := [((mkRat (380451) 500000), (mkRat (995793) 1000000)), ((mkRat (105871) 250000), (mkRat (914481) 1000000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (946) 3125), (mkRat (396687) 1000000)), ((mkRat (224083) 1000000), (mkRat (343373) 500000)), ((mkRat (5787) 50000), (mkRat (341927) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (602321) 1000000), (mkRat (764391) 1000000)), ((mkRat (820853) 1000000), 1), ((mkRat (125437) 250000), (mkRat (837143) 1000000)), ((mkRat (613279) 1000000), (mkRat (873773) 1000000)), ((mkRat (770619) 1000000), 1), ((mkRat (275221) 500000), (mkRat (425563) 500000)), ((mkRat (106133) 250000), (mkRat (809391) 1000000))]
theorem bittt_node_rpmmpmppppStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox1 bittt_node_rpmmpmppppStage1CutData2 = some bittt_node_rpmmpmppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData3 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmppppStage1CutBox3 : Box := [((mkRat (380451) 500000), (mkRat (995793) 1000000)), ((mkRat (105871) 250000), (mkRat (914481) 1000000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (946) 3125), (mkRat (396687) 1000000)), ((mkRat (224083) 1000000), (mkRat (343373) 500000)), ((mkRat (5787) 50000), (mkRat (341927) 1000000)), ((mkRat (130517) 1000000), (mkRat (105241) 500000)), ((mkRat (602321) 1000000), (mkRat (11931) 15625)), ((mkRat (820853) 1000000), 1), ((mkRat (125437) 250000), (mkRat (837143) 1000000)), ((mkRat (613279) 1000000), (mkRat (873773) 1000000)), ((mkRat (770619) 1000000), 1), ((mkRat (554181) 1000000), (mkRat (85079) 100000)), ((mkRat (426807) 1000000), (mkRat (403947) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut3_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox2 bittt_node_rpmmpmppppStage1CutData3 = some bittt_node_rpmmpmppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData4 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmppppStage1CutBox4 : Box := [((mkRat (380451) 500000), (mkRat (995793) 1000000)), ((mkRat (105871) 250000), (mkRat (914481) 1000000)), ((mkRat (50811) 500000), (mkRat (227513) 1000000)), ((mkRat (946) 3125), (mkRat (396687) 1000000)), ((mkRat (22461) 100000), (mkRat (343373) 500000)), ((mkRat (115771) 1000000), (mkRat (163309) 500000)), ((mkRat (141301) 1000000), (mkRat (13119) 62500)), ((mkRat (602321) 1000000), (mkRat (11931) 15625)), ((mkRat (820853) 1000000), 1), ((mkRat (125437) 250000), (mkRat (837143) 1000000)), ((mkRat (613279) 1000000), (mkRat (873773) 1000000)), ((mkRat (770619) 1000000), 1), ((mkRat (554181) 1000000), (mkRat (85079) 100000)), ((mkRat (426807) 1000000), (mkRat (403947) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut4_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox3 bittt_node_rpmmpmppppStage1CutData4 = some bittt_node_rpmmpmppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData5 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmppppStage1CutBox5 : Box := [((mkRat (380451) 500000), (mkRat (995793) 1000000)), ((mkRat (105871) 250000), (mkRat (914481) 1000000)), ((mkRat (101697) 1000000), (mkRat (222689) 1000000)), ((mkRat (946) 3125), (mkRat (396687) 1000000)), ((mkRat (22461) 100000), (mkRat (685863) 1000000)), ((mkRat (115771) 1000000), (mkRat (163309) 500000)), ((mkRat (141301) 1000000), (mkRat (13119) 62500)), ((mkRat (602321) 1000000), (mkRat (11931) 15625)), ((mkRat (825391) 1000000), 1), ((mkRat (125437) 250000), (mkRat (837143) 1000000)), ((mkRat (613279) 1000000), (mkRat (873773) 1000000)), ((mkRat (387517) 500000), 1), ((mkRat (554181) 1000000), (mkRat (85079) 100000)), ((mkRat (426807) 1000000), (mkRat (403947) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut5_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox4 bittt_node_rpmmpmppppStage1CutData5 = some bittt_node_rpmmpmppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData6 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmppppStage1CutBox6 : Box := [((mkRat (380451) 500000), (mkRat (995793) 1000000)), ((mkRat (105871) 250000), (mkRat (113991) 125000)), ((mkRat (101697) 1000000), (mkRat (222689) 1000000)), ((mkRat (60623) 200000), (mkRat (396687) 1000000)), ((mkRat (22461) 100000), (mkRat (685863) 1000000)), ((mkRat (115771) 1000000), (mkRat (163309) 500000)), ((mkRat (141301) 1000000), (mkRat (13119) 62500)), ((mkRat (602321) 1000000), (mkRat (11931) 15625)), ((mkRat (825391) 1000000), 1), ((mkRat (502049) 1000000), (mkRat (837143) 1000000)), ((mkRat (6137) 10000), (mkRat (873547) 1000000)), ((mkRat (387517) 500000), 1), ((mkRat (554181) 1000000), (mkRat (85079) 100000)), ((mkRat (426807) 1000000), (mkRat (403947) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut6_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox5 bittt_node_rpmmpmppppStage1CutData6 = some bittt_node_rpmmpmppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData7 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmppppStage1CutBox7 : Box := [((mkRat (380451) 500000), (mkRat (496059) 500000)), ((mkRat (105871) 250000), (mkRat (113991) 125000)), ((mkRat (101697) 1000000), (mkRat (222689) 1000000)), ((mkRat (60623) 200000), (mkRat (396687) 1000000)), ((mkRat (22461) 100000), (mkRat (685863) 1000000)), ((mkRat (115771) 1000000), (mkRat (163309) 500000)), ((mkRat (141301) 1000000), (mkRat (13119) 62500)), ((mkRat (3771) 6250), (mkRat (761847) 1000000)), ((mkRat (825391) 1000000), 1), ((mkRat (502049) 1000000), (mkRat (418483) 500000)), ((mkRat (6137) 10000), (mkRat (873547) 1000000)), ((mkRat (387517) 500000), 1), ((mkRat (22227) 40000), (mkRat (85079) 100000)), ((mkRat (426807) 1000000), (mkRat (403947) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut7_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox6 bittt_node_rpmmpmppppStage1CutData7 = some bittt_node_rpmmpmppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData8 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmppppStage1CutBox8 : Box := [((mkRat (380451) 500000), (mkRat (496059) 500000)), ((mkRat (105871) 250000), (mkRat (113991) 125000)), ((mkRat (101697) 1000000), (mkRat (222689) 1000000)), ((mkRat (307543) 1000000), (mkRat (396687) 1000000)), ((mkRat (22461) 100000), (mkRat (685863) 1000000)), ((mkRat (57921) 500000), (mkRat (163309) 500000)), ((mkRat (141301) 1000000), (mkRat (13119) 62500)), ((mkRat (3771) 6250), (mkRat (761847) 1000000)), ((mkRat (825391) 1000000), 1), ((mkRat (502049) 1000000), (mkRat (418483) 500000)), ((mkRat (6137) 10000), (mkRat (873547) 1000000)), ((mkRat (387517) 500000), 1), ((mkRat (22227) 40000), (mkRat (850611) 1000000)), ((mkRat (427483) 1000000), (mkRat (100933) 125000))]
theorem bittt_node_rpmmpmppppStage1Cut8_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox7 bittt_node_rpmmpmppppStage1CutData8 = some bittt_node_rpmmpmppppStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData9 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmppppStage1CutBox9 : Box := [((mkRat (380451) 500000), (mkRat (496059) 500000)), ((mkRat (105871) 250000), (mkRat (113991) 125000)), ((mkRat (101697) 1000000), (mkRat (222689) 1000000)), ((mkRat (307543) 1000000), (mkRat (396687) 1000000)), ((mkRat (45071) 200000), (mkRat (341503) 500000)), ((mkRat (57921) 500000), (mkRat (159741) 500000)), ((mkRat (143167) 1000000), (mkRat (41843) 200000)), ((mkRat (3771) 6250), (mkRat (761847) 1000000)), ((mkRat (825391) 1000000), 1), ((mkRat (502049) 1000000), (mkRat (418483) 500000)), ((mkRat (6137) 10000), (mkRat (873547) 1000000)), ((mkRat (387517) 500000), 1), ((mkRat (22227) 40000), (mkRat (850611) 1000000)), ((mkRat (427483) 1000000), (mkRat (100933) 125000))]
theorem bittt_node_rpmmpmppppStage1Cut9_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox8 bittt_node_rpmmpmppppStage1CutData9 = some bittt_node_rpmmpmppppStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData10 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmppppStage1CutBox10 : Box := [((mkRat (380451) 500000), (mkRat (496059) 500000)), ((mkRat (107007) 250000), (mkRat (113991) 125000)), ((mkRat (101697) 1000000), (mkRat (8691) 40000)), ((mkRat (307543) 1000000), (mkRat (99159) 250000)), ((mkRat (45071) 200000), (mkRat (341503) 500000)), ((mkRat (57921) 500000), (mkRat (159741) 500000)), ((mkRat (143167) 1000000), (mkRat (41843) 200000)), ((mkRat (3771) 6250), (mkRat (761847) 1000000)), ((mkRat (207581) 250000), 1), ((mkRat (502049) 1000000), (mkRat (418483) 500000)), ((mkRat (6137) 10000), (mkRat (873547) 1000000)), ((mkRat (155977) 200000), 1), ((mkRat (22227) 40000), (mkRat (850611) 1000000)), ((mkRat (427483) 1000000), (mkRat (100933) 125000))]
theorem bittt_node_rpmmpmppppStage1Cut10_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox9 bittt_node_rpmmpmppppStage1CutData10 = some bittt_node_rpmmpmppppStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData11 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmppppStage1CutBox11 : Box := [((mkRat (761) 1000), (mkRat (496059) 500000)), ((mkRat (107007) 250000), (mkRat (909417) 1000000)), ((mkRat (101981) 1000000), (mkRat (8691) 40000)), ((mkRat (307543) 1000000), (mkRat (99159) 250000)), ((mkRat (45071) 200000), (mkRat (341503) 500000)), ((mkRat (57921) 500000), (mkRat (159741) 500000)), ((mkRat (143167) 1000000), (mkRat (41843) 200000)), ((mkRat (3771) 6250), (mkRat (761847) 1000000)), ((mkRat (207581) 250000), 1), ((mkRat (252447) 500000), (mkRat (418483) 500000)), ((mkRat (6137) 10000), (mkRat (873467) 1000000)), ((mkRat (155977) 200000), 1), ((mkRat (22227) 40000), (mkRat (850611) 1000000)), ((mkRat (427483) 1000000), (mkRat (100933) 125000))]
theorem bittt_node_rpmmpmppppStage1Cut11_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox10 bittt_node_rpmmpmppppStage1CutData11 = some bittt_node_rpmmpmppppStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData12 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmppppStage1CutBox12 : Box := [((mkRat (761) 1000), (mkRat (494029) 500000)), ((mkRat (107007) 250000), (mkRat (909417) 1000000)), ((mkRat (101981) 1000000), (mkRat (8691) 40000)), ((mkRat (307543) 1000000), (mkRat (99159) 250000)), ((mkRat (45071) 200000), (mkRat (341503) 500000)), ((mkRat (57921) 500000), (mkRat (159741) 500000)), ((mkRat (143167) 1000000), (mkRat (41843) 200000)), ((mkRat (606307) 1000000), (mkRat (379943) 500000)), ((mkRat (207581) 250000), 1), ((mkRat (252447) 500000), (mkRat (835667) 1000000)), ((mkRat (309113) 500000), (mkRat (873467) 1000000)), ((mkRat (155977) 200000), 1), ((mkRat (22227) 40000), (mkRat (850611) 1000000)), ((mkRat (427483) 1000000), (mkRat (100933) 125000))]
theorem bittt_node_rpmmpmppppStage1Cut12_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox11 bittt_node_rpmmpmppppStage1CutData12 = some bittt_node_rpmmpmppppStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData13 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmppppStage1CutBox13 : Box := [((mkRat (761) 1000), (mkRat (494029) 500000)), ((mkRat (107007) 250000), (mkRat (909417) 1000000)), ((mkRat (101981) 1000000), (mkRat (8691) 40000)), ((mkRat (307543) 1000000), (mkRat (99159) 250000)), ((mkRat (45071) 200000), (mkRat (341503) 500000)), ((mkRat (115981) 1000000), (mkRat (159741) 500000)), ((mkRat (143167) 1000000), (mkRat (41843) 200000)), ((mkRat (606307) 1000000), (mkRat (379943) 500000)), ((mkRat (207581) 250000), 1), ((mkRat (252447) 500000), (mkRat (835667) 1000000)), ((mkRat (309113) 500000), (mkRat (873467) 1000000)), ((mkRat (155977) 200000), 1), ((mkRat (559567) 1000000), (mkRat (425109) 500000)), ((mkRat (430021) 1000000), (mkRat (402943) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut13_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox12 bittt_node_rpmmpmppppStage1CutData13 = some bittt_node_rpmmpmppppStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData14 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmppppStage1CutBox14 : Box := [((mkRat (761) 1000), (mkRat (494029) 500000)), ((mkRat (107007) 250000), (mkRat (909417) 1000000)), ((mkRat (101981) 1000000), (mkRat (8691) 40000)), ((mkRat (38849) 125000), (mkRat (99159) 250000)), ((mkRat (226527) 1000000), (mkRat (341503) 500000)), ((mkRat (115981) 1000000), (mkRat (31353) 100000)), ((mkRat (144573) 1000000), (mkRat (208399) 1000000)), ((mkRat (606307) 1000000), (mkRat (379943) 500000)), ((mkRat (207581) 250000), 1), ((mkRat (252447) 500000), (mkRat (835667) 1000000)), ((mkRat (309113) 500000), (mkRat (873467) 1000000)), ((mkRat (155977) 200000), 1), ((mkRat (559567) 1000000), (mkRat (425109) 500000)), ((mkRat (430021) 1000000), (mkRat (402943) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut14_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox13 bittt_node_rpmmpmppppStage1CutData14 = some bittt_node_rpmmpmppppStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmppppStage1CutData15 : List Cut := (bittt_node_rpmmpmppppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmppppStage1CutBox15 : Box := [((mkRat (761) 1000), (mkRat (494029) 500000)), ((mkRat (107007) 250000), (mkRat (909417) 1000000)), ((mkRat (101981) 1000000), (mkRat (42717) 200000)), ((mkRat (38849) 125000), (mkRat (79289) 200000)), ((mkRat (226527) 1000000), (mkRat (136007) 200000)), ((mkRat (115981) 1000000), (mkRat (31353) 100000)), ((mkRat (144573) 1000000), (mkRat (208399) 1000000)), ((mkRat (606307) 1000000), (mkRat (379943) 500000)), ((mkRat (52121) 62500), 1), ((mkRat (252447) 500000), (mkRat (835667) 1000000)), ((mkRat (309113) 500000), (mkRat (873467) 1000000)), ((mkRat (783623) 1000000), 1), ((mkRat (559567) 1000000), (mkRat (425109) 500000)), ((mkRat (430021) 1000000), (mkRat (402943) 500000))]
theorem bittt_node_rpmmpmppppStage1Cut15_checked : fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1CutBox14 bittt_node_rpmmpmppppStage1CutData15 = some bittt_node_rpmmpmppppStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmmpmppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1.coordinate.updates = some bittt_node_rpmmpmppppStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmppppStage1CutData1 ++ (bittt_node_rpmmpmppppStage1CutData2 ++ (bittt_node_rpmmpmppppStage1CutData3 ++ (bittt_node_rpmmpmppppStage1CutData4 ++ (bittt_node_rpmmpmppppStage1CutData5 ++ (bittt_node_rpmmpmppppStage1CutData6 ++ (bittt_node_rpmmpmppppStage1CutData7 ++ (bittt_node_rpmmpmppppStage1CutData8 ++ (bittt_node_rpmmpmppppStage1CutData9 ++ (bittt_node_rpmmpmppppStage1CutData10 ++ (bittt_node_rpmmpmppppStage1CutData11 ++ (bittt_node_rpmmpmppppStage1CutData12 ++ (bittt_node_rpmmpmppppStage1CutData13 ++ (bittt_node_rpmmpmppppStage1CutData14 ++ (bittt_node_rpmmpmppppStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmppppStage1CutBox15 = bittt_node_rpmmpmppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1Input updates = some bittt_node_rpmmpmppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmppppStage1Cut14_checked (bittt_node_rpmmpmppppStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmmpmppppStage1Coordinate_checked :
    bittt_node_rpmmpmppppStage1.coordinate.check .bittt bittt_node_rpmmpmppppStage1Input bittt_node_rpmmpmppppStage1Facts6 bittt_node_rpmmpmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmppppStage1Factors_checked bittt_node_rpmmpmppppStage1Cuts_checked

theorem bittt_node_rpmmpmppppStage1_checked : bittt_node_rpmmpmppppStage1.check .bittt bittt_node_rpmmpmppppStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmppppStage1Signs_checked bittt_node_rpmmpmppppStage1Area_checked (bittt_node_rpmmpmppppStage1Records_eq ▸ bittt_node_rpmmpmppppStage1Coordinate_checked)

def bittt_node_rpmmpmppppEndInput : Box := [((mkRat (761) 1000), (mkRat (494029) 500000)), ((mkRat (107007) 250000), (mkRat (909417) 1000000)), ((mkRat (101981) 1000000), (mkRat (42717) 200000)), ((mkRat (38849) 125000), (mkRat (79289) 200000)), ((mkRat (226527) 1000000), (mkRat (136007) 200000)), ((mkRat (115981) 1000000), (mkRat (31353) 100000)), ((mkRat (144573) 1000000), (mkRat (208399) 1000000)), ((mkRat (606307) 1000000), (mkRat (379943) 500000)), ((mkRat (52121) 62500), 1), ((mkRat (252447) 500000), (mkRat (835667) 1000000)), ((mkRat (309113) 500000), (mkRat (873467) 1000000)), ((mkRat (783623) 1000000), 1), ((mkRat (559567) 1000000), (mkRat (425109) 500000)), ((mkRat (430021) 1000000), (mkRat (402943) 500000))]

def bittt_node_rpmmpmppppEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmppppEndSignData1 : List SignStep := (bittt_node_rpmmpmppppEnd.signs.drop 0).take 8
def bittt_node_rpmmpmppppEndFacts1 : List SFact := bittt_node_rpmmpmppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppEndFacts0
theorem bittt_node_rpmmpmppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts0 bittt_node_rpmmpmppppEndSignData1 = some bittt_node_rpmmpmppppEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmppppEndSignData2 : List SignStep := (bittt_node_rpmmpmppppEnd.signs.drop 8).take 8
def bittt_node_rpmmpmppppEndFacts2 : List SFact := bittt_node_rpmmpmppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppEndFacts1
theorem bittt_node_rpmmpmppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts1 bittt_node_rpmmpmppppEndSignData2 = some bittt_node_rpmmpmppppEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmppppEndSignData3 : List SignStep := (bittt_node_rpmmpmppppEnd.signs.drop 16).take 8
def bittt_node_rpmmpmppppEndFacts3 : List SFact := bittt_node_rpmmpmppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppEndFacts2
theorem bittt_node_rpmmpmppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts2 bittt_node_rpmmpmppppEndSignData3 = some bittt_node_rpmmpmppppEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmppppEndSignData4 : List SignStep := (bittt_node_rpmmpmppppEnd.signs.drop 24).take 8
def bittt_node_rpmmpmppppEndFacts4 : List SFact := bittt_node_rpmmpmppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppEndFacts3
theorem bittt_node_rpmmpmppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts3 bittt_node_rpmmpmppppEndSignData4 = some bittt_node_rpmmpmppppEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmppppEndSignData5 : List SignStep := (bittt_node_rpmmpmppppEnd.signs.drop 32).take 8
def bittt_node_rpmmpmppppEndFacts5 : List SFact := bittt_node_rpmmpmppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppEndFacts4
theorem bittt_node_rpmmpmppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts4 bittt_node_rpmmpmppppEndSignData5 = some bittt_node_rpmmpmppppEndFacts5 := by
  decide +kernel

def bittt_node_rpmmpmppppEndSignData6 : List SignStep := (bittt_node_rpmmpmppppEnd.signs.drop 40).take 3
def bittt_node_rpmmpmppppEndFacts6 : List SFact := bittt_node_rpmmpmppppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmppppEndFacts5
theorem bittt_node_rpmmpmppppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts5 bittt_node_rpmmpmppppEndSignData6 = some bittt_node_rpmmpmppppEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmmpmppppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts0 bittt_node_rpmmpmppppEnd.signs = some bittt_node_rpmmpmppppEndFacts6 := by
  let chunks := bittt_node_rpmmpmppppEndSignData1 ++ (bittt_node_rpmmpmppppEndSignData2 ++ (bittt_node_rpmmpmppppEndSignData3 ++ (bittt_node_rpmmpmppppEndSignData4 ++ (bittt_node_rpmmpmppppEndSignData5 ++ (bittt_node_rpmmpmppppEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts0 steps = some bittt_node_rpmmpmppppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmppppEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmppppEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmppppEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmppppEndSigns4_checked (replaySigns_compose bittt_node_rpmmpmppppEndSigns5_checked (bittt_node_rpmmpmppppEndSigns6_checked))))))

theorem bittt_node_rpmmpmppppEndArea_checked : bittt_node_rpmmpmppppEnd.area.check .bittt bittt_node_rpmmpmppppEndInput bittt_node_rpmmpmppppEndFacts6 = true := by
  decide +kernel

theorem bittt_node_rpmmpmppppEnd_checked : bittt_node_rpmmpmppppEnd.check .bittt bittt_node_rpmmpmppppEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmmpmppppEndSigns_checked bittt_node_rpmmpmppppEndArea_checked
  decide +kernel

def bittt_node_rpmmpmpppp : Branch :=
  .refine bittt_node_rpmmpmppppStage0 (.refine bittt_node_rpmmpmppppStage1 (.weighted bittt_node_rpmmpmppppEnd))

theorem bittt_node_rpmmpmpppp_checked : bittt_node_rpmmpmpppp.check .bittt [((mkRat (364889) 500000), 1), ((mkRat (206961) 500000), (mkRat (229977) 250000)), ((mkRat (25271) 250000), (mkRat (59113) 250000)), ((mkRat (290151) 1000000), (mkRat (49631) 125000)), ((mkRat (8879) 40000), (mkRat (691817) 1000000)), ((mkRat (57699) 500000), (mkRat (81811) 200000)), ((mkRat (22091) 200000), (mkRat (211589) 1000000)), ((mkRat (290587) 500000), (mkRat (76609) 100000)), ((mkRat (811907) 1000000), 1), ((mkRat (3953) 8000), (mkRat (84079) 100000)), ((mkRat (150131) 250000), (mkRat (437141) 500000)), ((mkRat (761809) 1000000), 1), ((mkRat (270707) 500000), (mkRat (852061) 1000000)), ((mkRat (6549) 15625), (mkRat (101579) 125000))] (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmmpmppppStage0.check .bittt bittt_node_rpmmpmppppStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) && (bittt_node_rpmmpmppppStage1.check .bittt bittt_node_rpmmpmppppStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) && (bittt_node_rpmmpmppppEnd.check .bittt bittt_node_rpmmpmppppEndInput (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rpmmpmppppStage0_checked, bittt_node_rpmmpmppppStage1_checked, bittt_node_rpmmpmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
