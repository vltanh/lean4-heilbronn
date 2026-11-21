module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmp in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (78889992371) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (3, 4, 7) 8), [23, 9, 13], ⟨areaIndex (3, 4, 8), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 10, 14], ⟨areaIndex (3, 4, 9), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [7, 11, 8, 9, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [27, 4, 15, 2, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (144013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [7, 2, 18], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [7, 2, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 28, 14], ⟨areaIndex (3, 7, 9), false, ((mkRat (570401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [22, 12, 5, 3, 29, 6], ⟨areaIndex (0, 6, 7), true, ((mkRat (121393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [22, 12, 5, 3, 30, 7, 10], ⟨areaIndex (3, 6, 7), true, ((mkRat (40673) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [31, 16, 11, 9, 7, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (17079) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [0, 29, 1, 30, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [34, 30, 9, 2, 23], ⟨areaIndex (0, 3, 8), true, ((mkRat (232881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [28, 36, 11, 2, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (35393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [37, 4, 15, 2, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (29701) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [23, 13, 9, 37, 2, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (237353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [38, 39, 11, 2, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (143561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [40, 4, 15, 2, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (149151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [23, 13, 9, 40, 2, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (239153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 42, 11, 2, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (36013) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [43, 4, 15, 2, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (14931) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [23, 13, 9, 43, 2, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (239597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [44, 45, 11, 2, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (144173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [46, 4, 15, 2, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (149349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [23, 13, 9, 46, 2, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (239707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [47, 48, 11, 2, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (144203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [49, 4, 15, 2, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (149359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [23, 13, 9, 49, 2, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (119867) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [23, 14, 10, 50, 0, 1, 35], ⟨areaIndex (0, 2, 9), true, ((mkRat (63331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 9⟩), [1, 5, 52, 3, 22], ⟨areaIndex (0, 2, 6), true, ((mkRat (48763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [50, 51, 11, 2, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (144211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [54, 4, 15, 2, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (74681) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [23, 13, 9, 54, 2, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (239741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 56, 11, 2, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (144213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [23, 13, 9, 57, 2, 30], ⟨areaIndex (0, 3, 8), true, ((mkRat (239743) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 53 (0, 2, 6) true, [((mkRat (-48763) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 33 (3, 6, 7) false, [((mkRat (-40673) 100000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 57 (3, 4, 8) false, [((mkRat (-1144213) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 55 (3, 4, 9) false, [((mkRat (-574681) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (0, 6, 7) false, [((mkRat (-121393) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 5 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 3 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.relation (.quad (0, 9, 4, 1) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (306) 625), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 58, (mkRat (239743) 1000000)⟩, ⟨.record 11, (mkRat (93) 1000)⟩, ⟨.record 15, (mkRat (93) 1000)⟩, ⟨.record 2, (mkRat (37926928039) 40000000000)⟩, ⟨.record 19, (mkRat (42987801349) 50000000000)⟩, ⟨.record 4, (mkRat (279) 1000)⟩, ⟨.record 26, (mkRat (217707) 500000)⟩⟩, true, ⟨.record 17, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-259419506799) 200000000000), []), ((mkRat (259419506799) 200000000000), [2, 3]), ((mkRat (-259419506799) 200000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (259419506799) 200000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2641) 5000)), ⟨.record 11, (mkRat (93) 1000)⟩, ⟨.record 15, (mkRat (93) 1000)⟩, ⟨.record 4, (mkRat (279) 1000)⟩, ⟨.record 58, (mkRat (239743) 1000000)⟩, ⟨.record 25, (mkRat (217707) 500000)⟩, ⟨.record 2, (mkRat (37926928039) 40000000000)⟩, ⟨.record 21, (mkRat (42987801349) 50000000000)⟩⟩, false, ⟨.record 17, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-276692234799) 200000000000), []), ((mkRat (276692234799) 200000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-276692234799) 200000000000), [3, 11]), ((mkRat (276692234799) 200000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩],
    [⟨0, 7, true, ((mkRat (106377) 1000000))⟩,
    ⟨1, 6, false, ((mkRat (109471) 200000))⟩,
    ⟨2, 11, true, ((mkRat (14617) 40000))⟩,
    ⟨3, 12, true, ((mkRat (74231) 200000))⟩,
    ⟨3, 13, true, ((mkRat (578157) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (211827) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (221663) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (23097) 200000))⟩,
    ⟨7, 12, true, ((mkRat (92977) 250000))⟩,
    ⟨8, 13, true, ((mkRat (578307) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (610707) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (222301) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (11587) 50000))⟩,
    ⟨6, 6, true, ((mkRat (116507) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (185971) 500000))⟩,
    ⟨5, 7, true, ((mkRat (232597) 1000000))⟩,
    ⟨6, 6, true, ((mkRat (58297) 500000))⟩],
    [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58297) 500000), (mkRat (109471) 200000)), ((mkRat (232597) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (610707) 1000000), (mkRat (448253) 500000)), ((mkRat (14617) 40000), (mkRat (21547) 31250)), ((mkRat (185971) 500000), (mkRat (21547) 31250)), ((mkRat (578307) 1000000), (mkRat (448253) 500000))]⟩⟩

def mmpm_node_rmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-4319555899) 40000000000)),
    .box (0, 3, 8) true ((mkRat (-16133092657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2633362293) 6250000000)),
    .box (0, 4, 6) false ((mkRat (7714086031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2835862293) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-16784792657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-54403294731) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-15336996639) 500000000000)),
    .box (1, 3, 9) true ((mkRat (2567668059) 31250000000)),
    .box (1, 7, 8) false ((mkRat (-3152256597) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (135641193) 2500000000)),
    .box (2, 6, 7) false ((mkRat (30622361213) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (11922523803) 1000000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (214694236851) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (17188760377) 20000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (315420847267) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (141087263149) 250000000000)))], #[⟨.relation (.fan (3, 4, 7) 8), [19, 6, 10], ⟨areaIndex (3, 4, 8), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [19, 7, 11], ⟨areaIndex (3, 4, 9), false, ((mkRat (217707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [4, 8, 5, 6, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (129691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [23, 2, 12, 0, 17], ⟨areaIndex (3, 4, 9), true, ((mkRat (144703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [4, 0, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [18, 9, 3, 1, 25, 4, 7], ⟨areaIndex (3, 6, 7), true, ((mkRat (203393) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [20, 13, 8, 6, 4, 24], ⟨areaIndex (3, 4, 8), true, ((mkRat (138211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [27, 25, 6, 0, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (23431) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 28, 8, 0, 15], ⟨areaIndex (3, 4, 8), true, ((mkRat (71081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [29, 2, 12, 0, 17], ⟨areaIndex (3, 4, 9), true, ((mkRat (9297) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 10, 6, 29, 0, 25], ⟨areaIndex (0, 3, 8), true, ((mkRat (237887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 31, 8, 0, 15], ⟨areaIndex (3, 4, 8), true, ((mkRat (71943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 2, 12, 0, 17], ⟨areaIndex (3, 4, 9), true, ((mkRat (149311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 10, 6, 32, 0, 25], ⟨areaIndex (0, 3, 8), true, ((mkRat (239447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [33, 34, 8, 0, 15], ⟨areaIndex (3, 4, 8), true, ((mkRat (18039) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [35, 2, 12, 0, 17], ⟨areaIndex (3, 4, 9), true, ((mkRat (2989) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 10, 6, 35, 0, 25], ⟨areaIndex (0, 3, 8), true, ((mkRat (239833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 37, 8, 0, 15], ⟨areaIndex (3, 4, 8), true, ((mkRat (72209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [38, 2, 12, 0, 17], ⟨areaIndex (3, 4, 9), true, ((mkRat (37371) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 10, 6, 38, 0, 25], ⟨areaIndex (0, 3, 8), true, ((mkRat (29991) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [39, 40, 8, 0, 15], ⟨areaIndex (3, 4, 8), true, ((mkRat (36111) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [41, 2, 12, 0, 17], ⟨areaIndex (3, 4, 9), true, ((mkRat (149493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 10, 6, 41, 0, 25], ⟨areaIndex (0, 3, 8), true, ((mkRat (14997) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [42, 43, 8, 0, 15], ⟨areaIndex (3, 4, 8), true, ((mkRat (144451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [44, 2, 12, 0, 17], ⟨areaIndex (3, 4, 9), true, ((mkRat (29899) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 10, 6, 44, 0, 25], ⟨areaIndex (0, 3, 8), true, ((mkRat (119979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [45, 46, 8, 0, 15], ⟨areaIndex (3, 4, 8), true, ((mkRat (36113) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 10, 6, 47, 0, 25], ⟨areaIndex (0, 3, 8), true, ((mkRat (239959) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 26 (3, 6, 7) false, [((mkRat (-203393) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 47 (3, 4, 8) false, [((mkRat (-286113) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 3 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (2449) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 48, (mkRat (239959) 1000000)⟩, ⟨.record 8, (mkRat (93) 1000)⟩, ⟨.record 12, (mkRat (93) 1000)⟩, ⟨.record 0, (mkRat (37926928039) 40000000000)⟩, ⟨.record 15, (mkRat (214694236851) 250000000000)⟩, ⟨.record 2, (mkRat (279) 1000)⟩, ⟨.record 22, (mkRat (217707) 500000)⟩⟩, true, ⟨.record 14, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-1298516413571) 1000000000000), []), ((mkRat (1298516413571) 1000000000000), [2, 3]), ((mkRat (-1298516413571) 1000000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (1298516413571) 1000000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2641) 5000)), ⟨.record 8, (mkRat (93) 1000)⟩, ⟨.record 12, (mkRat (93) 1000)⟩, ⟨.record 2, (mkRat (279) 1000)⟩, ⟨.record 48, (mkRat (239959) 1000000)⟩, ⟨.record 21, (mkRat (217707) 500000)⟩, ⟨.record 0, (mkRat (37926928039) 40000000000)⟩, ⟨.record 17, (mkRat (17188760377) 20000000000)⟩⟩, false, ⟨.record 14, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-11070233457) 8000000000), []), ((mkRat (11070233457) 8000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-11070233457) 8000000000), [3, 11]), ((mkRat (11070233457) 8000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩,
    ⟨.endpoint 1 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.relation (.quad (0, 9, 4, 1) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 6, false, ((mkRat (547293) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (365691) 1000000))⟩,
    ⟨2, 7, true, ((mkRat (23267) 100000))⟩,
    ⟨3, 13, true, ((mkRat (289439) 500000))⟩,
    ⟨4, 10, true, ((mkRat (305409) 500000))⟩,
    ⟨2, 7, true, ((mkRat (116383) 500000))⟩,
    ⟨5, 6, true, ((mkRat (116611) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (46509) 125000))⟩,
    ⟨2, 7, true, ((mkRat (232781) 1000000))⟩],
    [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]⟩⟩

def mmpm_node_rmmmmpStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmmmpStage0SignData1 : List SignStep := (mmpm_node_rmmmmpStage0.signs.drop 0).take 8
def mmpm_node_rmmmmpStage0Facts1 : List SFact := mmpm_node_rmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage0Facts0
theorem mmpm_node_rmmmmpStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts0 mmpm_node_rmmmmpStage0SignData1 = some mmpm_node_rmmmmpStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpStage0SignData2 : List SignStep := (mmpm_node_rmmmmpStage0.signs.drop 8).take 8
def mmpm_node_rmmmmpStage0Facts2 : List SFact := mmpm_node_rmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage0Facts1
theorem mmpm_node_rmmmmpStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts1 mmpm_node_rmmmmpStage0SignData2 = some mmpm_node_rmmmmpStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpStage0SignData3 : List SignStep := (mmpm_node_rmmmmpStage0.signs.drop 16).take 8
def mmpm_node_rmmmmpStage0Facts3 : List SFact := mmpm_node_rmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage0Facts2
theorem mmpm_node_rmmmmpStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts2 mmpm_node_rmmmmpStage0SignData3 = some mmpm_node_rmmmmpStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpStage0SignData4 : List SignStep := (mmpm_node_rmmmmpStage0.signs.drop 24).take 2
def mmpm_node_rmmmmpStage0Facts4 : List SFact := mmpm_node_rmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage0Facts3
theorem mmpm_node_rmmmmpStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts3 mmpm_node_rmmmmpStage0SignData4 = some mmpm_node_rmmmmpStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts0 mmpm_node_rmmmmpStage0.signs = some mmpm_node_rmmmmpStage0Facts4 := by
  let chunks := mmpm_node_rmmmmpStage0SignData1 ++ (mmpm_node_rmmmmpStage0SignData2 ++ (mmpm_node_rmmmmpStage0SignData3 ++ (mmpm_node_rmmmmpStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts0 steps = some mmpm_node_rmmmmpStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpStage0Signs1_checked (replaySigns_compose mmpm_node_rmmmmpStage0Signs2_checked (replaySigns_compose mmpm_node_rmmmmpStage0Signs3_checked (mmpm_node_rmmmmpStage0Signs4_checked))))

theorem mmpm_node_rmmmmpStage0Seeds0_checked :
    (listSlice mmpm_node_rmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Seeds1_checked :
    (listSlice mmpm_node_rmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Seeds2_checked :
    (listSlice mmpm_node_rmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Seeds3_checked :
    (listSlice mmpm_node_rmmmmpStage0.area.seeds (24,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Seeds_checked : mmpm_node_rmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpStage0Seeds0_checked, mmpm_node_rmmmmpStage0Seeds1_checked, mmpm_node_rmmmmpStage0Seeds2_checked, mmpm_node_rmmmmpStage0Seeds3_checked]

def mmpm_node_rmmmmpStage0Records : Array Endpoint := #[⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨49, false, ((mkRat (78889992371) 125000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨348, false, ((mkRat (217707) 500000))⟩,
    ⟨349, false, ((mkRat (217707) 500000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨349, true, ((mkRat (144013) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨379, false, ((mkRat (570401) 1000000))⟩,
    ⟨67, true, ((mkRat (121393) 1000000))⟩,
    ⟨367, true, ((mkRat (40673) 100000))⟩,
    ⟨348, true, ((mkRat (17079) 125000))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨38, true, ((mkRat (232881) 1000000))⟩,
    ⟨348, true, ((mkRat (35393) 250000))⟩,
    ⟨349, true, ((mkRat (29701) 200000))⟩,
    ⟨38, true, ((mkRat (237353) 1000000))⟩,
    ⟨348, true, ((mkRat (143561) 1000000))⟩,
    ⟨349, true, ((mkRat (149151) 1000000))⟩,
    ⟨38, true, ((mkRat (239153) 1000000))⟩,
    ⟨348, true, ((mkRat (36013) 250000))⟩,
    ⟨349, true, ((mkRat (14931) 100000))⟩,
    ⟨38, true, ((mkRat (239597) 1000000))⟩,
    ⟨348, true, ((mkRat (144173) 1000000))⟩,
    ⟨349, true, ((mkRat (149349) 1000000))⟩,
    ⟨38, true, ((mkRat (239707) 1000000))⟩,
    ⟨348, true, ((mkRat (144203) 1000000))⟩,
    ⟨349, true, ((mkRat (149359) 1000000))⟩,
    ⟨38, true, ((mkRat (119867) 500000))⟩,
    ⟨29, true, ((mkRat (63331) 250000))⟩,
    ⟨26, true, ((mkRat (48763) 500000))⟩,
    ⟨348, true, ((mkRat (144211) 1000000))⟩,
    ⟨349, true, ((mkRat (74681) 500000))⟩,
    ⟨38, true, ((mkRat (239741) 1000000))⟩,
    ⟨348, true, ((mkRat (144213) 1000000))⟩,
    ⟨38, true, ((mkRat (239743) 1000000))⟩]
theorem mmpm_node_rmmmmpStage0Records_eq : mmpm_node_rmmmmpStage0Records = mmpm_node_rmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpStage0Area0_checked :
    mmpm_node_rmmmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 mmpm_node_rmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Area1_checked :
    mmpm_node_rmmmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 mmpm_node_rmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Area2_checked :
    mmpm_node_rmmmmpStage0.area.checkSlice .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 mmpm_node_rmmmmpStage0Records (24,10) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Area_checked :
    mmpm_node_rmmmmpStage0.area.check .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpStage0Records [(0, 12), (12, 12), (24, 10)] mmpm_node_rmmmmpStage0Records_eq (by decide +kernel) mmpm_node_rmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpStage0Area0_checked, mmpm_node_rmmmmpStage0Area1_checked, mmpm_node_rmmmmpStage0Area2_checked]

theorem mmpm_node_rmmmmpStage0Factors0_checked :
    (listSlice mmpm_node_rmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 mmpm_node_rmmmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Factors1_checked :
    (listSlice mmpm_node_rmmmmpStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 mmpm_node_rmmmmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Factors_checked : mmpm_node_rmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 mmpm_node_rmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpStage0Factors0_checked, mmpm_node_rmmmmpStage0Factors1_checked]

def mmpm_node_rmmmmpStage0CutData1 : List Cut := (mmpm_node_rmmmmpStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (109471) 200000)), ((mkRat (106377) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (14617) 40000), (mkRat (21547) 31250)), ((mkRat (74231) 200000), (mkRat (21547) 31250)), ((mkRat (578157) 1000000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpStage0Cut1_checked : fastRefineBox (mmpm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0CutData1 = some mmpm_node_rmmmmpStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpStage0CutData2 : List Cut := (mmpm_node_rmmmmpStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpStage0CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23097) 200000), (mkRat (109471) 200000)), ((mkRat (221663) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (14617) 40000), (mkRat (21547) 31250)), ((mkRat (92977) 250000), (mkRat (21547) 31250)), ((mkRat (578307) 1000000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpStage0Cut2_checked : fastRefineBox (mmpm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage0CutBox1 mmpm_node_rmmmmpStage0CutData2 = some mmpm_node_rmmmmpStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpStage0CutData3 : List Cut := (mmpm_node_rmmmmpStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpStage0CutBox3 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116507) 1000000), (mkRat (109471) 200000)), ((mkRat (11587) 50000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (610707) 1000000), (mkRat (448253) 500000)), ((mkRat (14617) 40000), (mkRat (21547) 31250)), ((mkRat (185971) 500000), (mkRat (21547) 31250)), ((mkRat (578307) 1000000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpStage0Cut3_checked : fastRefineBox (mmpm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage0CutBox2 mmpm_node_rmmmmpStage0CutData3 = some mmpm_node_rmmmmpStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpStage0CutData4 : List Cut := (mmpm_node_rmmmmpStage0.coordinate.updates.drop 15).take 2
def mmpm_node_rmmmmpStage0CutBox4 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58297) 500000), (mkRat (109471) 200000)), ((mkRat (232597) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (610707) 1000000), (mkRat (448253) 500000)), ((mkRat (14617) 40000), (mkRat (21547) 31250)), ((mkRat (185971) 500000), (mkRat (21547) 31250)), ((mkRat (578307) 1000000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpStage0Cut4_checked : fastRefineBox (mmpm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage0CutBox3 mmpm_node_rmmmmpStage0CutData4 = some mmpm_node_rmmmmpStage0CutBox4 := by
  decide +kernel

theorem mmpm_node_rmmmmpStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0.coordinate.updates = some mmpm_node_rmmmmpStage0.coordinate.final := by
  let chunks := mmpm_node_rmmmmpStage0CutData1 ++ (mmpm_node_rmmmmpStage0CutData2 ++ (mmpm_node_rmmmmpStage0CutData3 ++ (mmpm_node_rmmmmpStage0CutData4)))
  have hUpdates : chunks = mmpm_node_rmmmmpStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpStage0CutBox4 = mmpm_node_rmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage0Input updates = some mmpm_node_rmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpStage0Cut3_checked (mmpm_node_rmmmmpStage0Cut4_checked)))))

theorem mmpm_node_rmmmmpStage0Coordinate_checked :
    mmpm_node_rmmmmpStage0.coordinate.check .mmpm mmpm_node_rmmmmpStage0Input mmpm_node_rmmmmpStage0Facts4 mmpm_node_rmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpStage0Factors_checked mmpm_node_rmmmmpStage0Cuts_checked

theorem mmpm_node_rmmmmpStage0_checked : mmpm_node_rmmmmpStage0.check .mmpm mmpm_node_rmmmmpStage0Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpStage0Signs_checked mmpm_node_rmmmmpStage0Area_checked (mmpm_node_rmmmmpStage0Records_eq ▸ mmpm_node_rmmmmpStage0Coordinate_checked)

def mmpm_node_rmmmmpStage1Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58297) 500000), (mkRat (109471) 200000)), ((mkRat (232597) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (610707) 1000000), (mkRat (448253) 500000)), ((mkRat (14617) 40000), (mkRat (21547) 31250)), ((mkRat (185971) 500000), (mkRat (21547) 31250)), ((mkRat (578307) 1000000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmmmpStage1SignData1 : List SignStep := (mmpm_node_rmmmmpStage1.signs.drop 0).take 8
def mmpm_node_rmmmmpStage1Facts1 : List SFact := mmpm_node_rmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage1Facts0
theorem mmpm_node_rmmmmpStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts0 mmpm_node_rmmmmpStage1SignData1 = some mmpm_node_rmmmmpStage1Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpStage1SignData2 : List SignStep := (mmpm_node_rmmmmpStage1.signs.drop 8).take 8
def mmpm_node_rmmmmpStage1Facts2 : List SFact := mmpm_node_rmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage1Facts1
theorem mmpm_node_rmmmmpStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts1 mmpm_node_rmmmmpStage1SignData2 = some mmpm_node_rmmmmpStage1Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpStage1SignData3 : List SignStep := (mmpm_node_rmmmmpStage1.signs.drop 16).take 8
def mmpm_node_rmmmmpStage1Facts3 : List SFact := mmpm_node_rmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage1Facts2
theorem mmpm_node_rmmmmpStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts2 mmpm_node_rmmmmpStage1SignData3 = some mmpm_node_rmmmmpStage1Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpStage1SignData4 : List SignStep := (mmpm_node_rmmmmpStage1.signs.drop 24).take 2
def mmpm_node_rmmmmpStage1Facts4 : List SFact := mmpm_node_rmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpStage1Facts3
theorem mmpm_node_rmmmmpStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts3 mmpm_node_rmmmmpStage1SignData4 = some mmpm_node_rmmmmpStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts0 mmpm_node_rmmmmpStage1.signs = some mmpm_node_rmmmmpStage1Facts4 := by
  let chunks := mmpm_node_rmmmmpStage1SignData1 ++ (mmpm_node_rmmmmpStage1SignData2 ++ (mmpm_node_rmmmmpStage1SignData3 ++ (mmpm_node_rmmmmpStage1SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts0 steps = some mmpm_node_rmmmmpStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpStage1Signs1_checked (replaySigns_compose mmpm_node_rmmmmpStage1Signs2_checked (replaySigns_compose mmpm_node_rmmmmpStage1Signs3_checked (mmpm_node_rmmmmpStage1Signs4_checked))))

theorem mmpm_node_rmmmmpStage1Seeds0_checked :
    (listSlice mmpm_node_rmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Seeds1_checked :
    (listSlice mmpm_node_rmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Seeds2_checked :
    (listSlice mmpm_node_rmmmmpStage1.area.seeds (16,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Seeds_checked : mmpm_node_rmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpStage1Seeds0_checked, mmpm_node_rmmmmpStage1Seeds1_checked, mmpm_node_rmmmmpStage1Seeds2_checked]

def mmpm_node_rmmmmpStage1Records : Array Endpoint := #[⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨39, false, ((mkRat (214694236851) 250000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (17188760377) 20000000000))⟩,
    ⟨49, false, ((mkRat (315420847267) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (141087263149) 250000000000))⟩,
    ⟨348, false, ((mkRat (217707) 500000))⟩,
    ⟨349, false, ((mkRat (217707) 500000))⟩,
    ⟨348, true, ((mkRat (129691) 1000000))⟩,
    ⟨349, true, ((mkRat (144703) 1000000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨367, true, ((mkRat (203393) 500000))⟩,
    ⟨348, true, ((mkRat (138211) 1000000))⟩,
    ⟨38, true, ((mkRat (23431) 100000))⟩,
    ⟨348, true, ((mkRat (71081) 500000))⟩,
    ⟨349, true, ((mkRat (9297) 62500))⟩,
    ⟨38, true, ((mkRat (237887) 1000000))⟩,
    ⟨348, true, ((mkRat (71943) 500000))⟩,
    ⟨349, true, ((mkRat (149311) 1000000))⟩,
    ⟨38, true, ((mkRat (239447) 1000000))⟩,
    ⟨348, true, ((mkRat (18039) 125000))⟩,
    ⟨349, true, ((mkRat (2989) 20000))⟩,
    ⟨38, true, ((mkRat (239833) 1000000))⟩,
    ⟨348, true, ((mkRat (72209) 500000))⟩,
    ⟨349, true, ((mkRat (37371) 250000))⟩,
    ⟨38, true, ((mkRat (29991) 125000))⟩,
    ⟨348, true, ((mkRat (36111) 250000))⟩,
    ⟨349, true, ((mkRat (149493) 1000000))⟩,
    ⟨38, true, ((mkRat (14997) 62500))⟩,
    ⟨348, true, ((mkRat (144451) 1000000))⟩,
    ⟨349, true, ((mkRat (29899) 200000))⟩,
    ⟨38, true, ((mkRat (119979) 500000))⟩,
    ⟨348, true, ((mkRat (36113) 250000))⟩,
    ⟨38, true, ((mkRat (239959) 1000000))⟩]
theorem mmpm_node_rmmmmpStage1Records_eq : mmpm_node_rmmmmpStage1Records = mmpm_node_rmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpStage1Area0_checked :
    mmpm_node_rmmmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 mmpm_node_rmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Area1_checked :
    mmpm_node_rmmmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 mmpm_node_rmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Area2_checked :
    mmpm_node_rmmmmpStage1.area.checkSlice .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 mmpm_node_rmmmmpStage1Records (24,4) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Area_checked :
    mmpm_node_rmmmmpStage1.area.check .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpStage1Records [(0, 12), (12, 12), (24, 4)] mmpm_node_rmmmmpStage1Records_eq (by decide +kernel) mmpm_node_rmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpStage1Area0_checked, mmpm_node_rmmmmpStage1Area1_checked, mmpm_node_rmmmmpStage1Area2_checked]

theorem mmpm_node_rmmmmpStage1Factors0_checked :
    (listSlice mmpm_node_rmmmmpStage1.coordinate.factors (0,7)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 mmpm_node_rmmmmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Factors_checked : mmpm_node_rmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 mmpm_node_rmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpStage1Factors0_checked]

def mmpm_node_rmmmmpStage1CutData1 : List Cut := (mmpm_node_rmmmmpStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpStage1CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58297) 500000), (mkRat (547293) 1000000)), ((mkRat (23267) 100000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (185971) 500000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpStage1Cut1_checked : fastRefineBox (mmpm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1CutData1 = some mmpm_node_rmmmmpStage1CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpStage1CutData2 : List Cut := (mmpm_node_rmmmmpStage1.coordinate.updates.drop 5).take 4
def mmpm_node_rmmmmpStage1CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpStage1Cut2_checked : fastRefineBox (mmpm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage1CutBox1 mmpm_node_rmmmmpStage1CutData2 = some mmpm_node_rmmmmpStage1CutBox2 := by
  decide +kernel

theorem mmpm_node_rmmmmpStage1Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1.coordinate.updates = some mmpm_node_rmmmmpStage1.coordinate.final := by
  let chunks := mmpm_node_rmmmmpStage1CutData1 ++ (mmpm_node_rmmmmpStage1CutData2)
  have hUpdates : chunks = mmpm_node_rmmmmpStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpStage1CutBox2 = mmpm_node_rmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage1Input updates = some mmpm_node_rmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpStage1Cut1_checked (mmpm_node_rmmmmpStage1Cut2_checked)))

theorem mmpm_node_rmmmmpStage1Coordinate_checked :
    mmpm_node_rmmmmpStage1.coordinate.check .mmpm mmpm_node_rmmmmpStage1Input mmpm_node_rmmmmpStage1Facts4 mmpm_node_rmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpStage1Factors_checked mmpm_node_rmmmmpStage1Cuts_checked

theorem mmpm_node_rmmmmpStage1_checked : mmpm_node_rmmmmpStage1.check .mmpm mmpm_node_rmmmmpStage1Input (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpStage1Signs_checked mmpm_node_rmmmmpStage1Area_checked (mmpm_node_rmmmmpStage1Records_eq ▸ mmpm_node_rmmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
