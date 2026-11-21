module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-240337535281) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-35006087203) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-23502101289) 50000000000)),
    .box (0, 5, 7) false ((mkRat (-278067620901) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-164027799189) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-239102145981) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (-7356488373) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-76740174249) 250000000000)),
    .box (1, 3, 5) false ((mkRat (4991219313) 250000000000)),
    .box (1, 3, 9) true ((mkRat (56541111) 125000000000)),
    .box (1, 5, 6) true ((mkRat (57887232213) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-54958943859) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-69447520917) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-3871097397) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-5956235761) 40000000000)),
    .box (1, 6, 8) true ((mkRat (-40326573991) 200000000000)),
    .box (1, 6, 9) true ((mkRat (-17614023) 20000000000)),
    .box (1, 7, 9) false ((mkRat (25168943309) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-77153726291) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-34362638887) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-172013703) 1250000000)),
    .box (2, 5, 7) false ((mkRat (-366011568963) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-79677312231) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-232817971431) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (1845175673) 100000000000)),
    .box (2, 6, 9) false ((mkRat (2653283829) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-57220455857) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-63070253999) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-16775541411) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-150847700253) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-4047177881) 500000000000)),
    .box (4, 5, 6) true ((mkRat (-33175428227) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-170661730659) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-32163291161) 200000000000)),
    .box (4, 6, 7) true ((mkRat (-79740326747) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-45978853919) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-529479199) 100000000000)),
    .box (5, 6, 8) true ((mkRat (-17862144537) 500000000000)),
    .box (5, 6, 9) true ((mkRat (193736949) 5000000000)),
    .box (5, 7, 9) false ((mkRat (13003779669) 200000000000)),
    .box (5, 8, 9) false ((mkRat (-55830467583) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (8268047373) 250000000000)),
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 3, ((1, 3, 6), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .capacity ⟨(0, 5, 7), [6], 9, ((0, 7, 9), false)⟩ false ((mkRat (65430224941) 100000000000)),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (818857) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (177149066809) 250000000000))),
    (.floor (0, 1, 8) false, ((mkRat (567653781539) 1000000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (389751) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (193241274057) 1000000000000))),
    (.floor (0, 2, 7) true, ((mkRat (120788122161) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (227257573777) 250000000000))),
    (.floor (0, 3, 5) true, ((mkRat (452915286873) 1000000000000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (240337535281) 1000000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (27256822637) 50000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (244008234037) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (380441781) 1250000000))),
    (.floor (2, 3, 6) true, ((mkRat (97823135331) 1000000000000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (120659) 125000))),
    (.cap (0, 1, 4) false .box, ((mkRat (11495303589) 31250000000))),
    (.cap (0, 1, 6) false .box, ((mkRat (14045793531) 25000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (120659) 125000))),
    (.cap (0, 1, 9) false .box, ((mkRat (102157510917) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (44178853623) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (185071) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (964205184433) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (140409260639) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (183182267347) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (913853373937) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (410732305827) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (319782696951) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (719219238779) 1000000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (65430224941) 100000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (280952956191) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (682094903191) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (557688207) 1250000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (916550396743) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (108217670889) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (27864960837) 62500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178999) 250000))),
    (.cap (1, 3, 8) true .box, ((mkRat (39280583997) 50000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (505769207209) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (145553) 250000))),
    (.cap (3, 4, 8) false .box, ((mkRat (127465274243) 250000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [22, 9, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (379241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [46, 15, 2], ⟨areaIndex (1, 4, 5), false, ((mkRat (3637) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [40, 14, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (426337) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [62, 32, 23], ⟨areaIndex (1, 4, 6), false, ((mkRat (260151) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [30, 33, 37], ⟨areaIndex (2, 3, 5), true, ((mkRat (283823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [6, 17, 3, 20, 48], ⟨areaIndex (0, 6, 9), true, ((mkRat (5859) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [25, 2, 28, 0, 47], ⟨areaIndex (1, 3, 5), true, ((mkRat (150939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [32, 71, 23, 8, 62], ⟨areaIndex (0, 2, 6), true, ((mkRat (20037) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [35, 0, 24, 13, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (41257) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 13, 41, 11, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (73099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [35, 1, 27, 11, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (63473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [35, 1, 27, 11, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (364213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [42, 1, 27, 16, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (59919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [42, 5, 27, 19, 57], ⟨areaIndex (1, 7, 8), true, ((mkRat (15389) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [32, 0, 23, 11, 74, 50, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (128567) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [75, 17, 37, 10, 33, 73, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (33819) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [35, 20, 41, 16, 36, 19, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (140013) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [81, 20, 34, 6, 83, 80, 58], ⟨areaIndex (1, 3, 7), true, ((mkRat (175383) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [77, 76, 37, 6, 28, 80, 60], ⟨areaIndex (1, 3, 6), true, ((mkRat (94219) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [12, 23, 37, 71, 85, 22, 61], ⟨areaIndex (0, 5, 6), true, ((mkRat (74259) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [17, 79, 19, 89, 18, 88, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (128009) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 26, 29, 2, 11, 22, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (164117) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [4, 41, 20, 79, 6, 39, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (184723) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 41, 27, 80, 5, 36, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (16563) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [81, 90, 11, 28, 1, 37, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (76763) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [94, 90, 80, 28, 6, 37, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (120519) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [35, 90, 82, 37, 13, 95, 52], ⟨areaIndex (5, 6, 8), true, ((mkRat (94303) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 5), [0, 96, 92, 76, 2, 38, 53], ⟨areaIndex (1, 6, 9), true, ((mkRat (34961) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [84, 76, 19, 98, 5, 43, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (29293) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 44, 35, 20, 82, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (78983) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 87, 81, 21, 1, 41, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (109641) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [89, 85, 45], ⟨areaIndex (0, 1, 6), false, ((mkRat (5197) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 90], ⟨areaIndex (0, 1, 6), true, ((mkRat (167259) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [40, 80, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (119599) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 91], ⟨areaIndex (0, 7, 8), true, ((mkRat (314009) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [86, 23, 89], ⟨areaIndex (1, 2, 3), true, ((mkRat (208357) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 94, 93], ⟨areaIndex (1, 3, 7), true, ((mkRat (443353) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [41, 94, 101], ⟨areaIndex (1, 3, 8), true, ((mkRat (59739) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [32, 33, 95], ⟨areaIndex (2, 4, 5), true, ((mkRat (169763) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 40, 100], ⟨areaIndex (3, 4, 7), true, ((mkRat (171983) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 41, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (326013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [41, 38, 99], ⟨areaIndex (3, 6, 8), true, ((mkRat (75793) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [103, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (26779) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [45, 89, 85, 103, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (110579) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [45, 89, 85, 103, 4, 107], ⟨areaIndex (1, 6, 7), true, ((mkRat (11679) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [45, 89, 85, 103, 6, 94], ⟨areaIndex (1, 6, 9), true, ((mkRat (2411) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [45, 89, 85, 103, 11, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (245091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 7, true⟩, [45, 89, 85, 103, 54, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (474343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [45, 89, 85, 103, 16, 83, 110], ⟨areaIndex (4, 6, 7), true, ((mkRat (56107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [45, 89, 85, 103, 82, 27, 111], ⟨areaIndex (4, 6, 8), true, ((mkRat (28337) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 8, false⟩, [45, 89, 85, 103, 105, 84, 39], ⟨areaIndex (6, 7, 8), true, ((mkRat (72083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [46, 26, 15, 2, 104, 107, 110], ⟨areaIndex (3, 5, 7), true, ((mkRat (403079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [46, 26, 15, 2, 13, 108, 111], ⟨areaIndex (3, 5, 8), true, ((mkRat (9149) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [46, 26, 15, 2, 80, 94, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (161773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [102, 28, 90, 2, 45, 114], ⟨areaIndex (0, 3, 5), false, ((mkRat (139791) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 3, true⟩, [102, 28, 90, 2, 0, 89], ⟨areaIndex (1, 3, 5), true, ((mkRat (90127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [102, 28, 90, 2, 4, 115], ⟨areaIndex (1, 5, 7), true, ((mkRat (179051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [102, 28, 90, 2, 6, 116], ⟨areaIndex (1, 5, 9), true, ((mkRat (79353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [102, 28, 90, 2, 11, 81, 117], ⟨areaIndex (3, 4, 5), true, ((mkRat (366417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [102, 28, 90, 2, 16, 83, 119], ⟨areaIndex (4, 5, 7), true, ((mkRat (224701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [102, 28, 90, 2, 105, 84, 121], ⟨areaIndex (5, 7, 8), true, ((mkRat (2013) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 9, false⟩, [48, 115, 17, 103, 6, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (99093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [51, 32, 113, 78, 80, 31, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (118049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [125, 37, 90, 85, 4, 107, 127], ⟨areaIndex (1, 6, 7), true, ((mkRat (30567) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [125, 37, 90, 85, 6, 94, 128], ⟨areaIndex (1, 6, 9), true, ((mkRat (231401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [125, 37, 90, 85, 16, 110, 130], ⟨areaIndex (4, 6, 7), true, ((mkRat (146339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [55, 112, 18, 85, 1, 81, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (171079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 7, 8, false⟩, [60, 96, 132, 90, 105, 131, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (152401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [62, 32, 137, 23, 1, 51], ⟨areaIndex (0, 4, 6), false, ((mkRat (373503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, false⟩, [62, 32, 137, 23, 61, 81], ⟨areaIndex (1, 3, 6), false, ((mkRat (344807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 32, 137, 23, 63, 83], ⟨areaIndex (1, 6, 7), false, ((mkRat (509461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 8, false⟩, [62, 32, 137, 23, 64, 27], ⟨areaIndex (1, 6, 8), false, ((mkRat (485429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [62, 32, 137, 23, 106, 29], ⟨areaIndex (2, 3, 6), true, ((mkRat (75153) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [68, 37, 33, 143, 7, 125], ⟨areaIndex (0, 3, 6), false, ((mkRat (424809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [118, 43, 40, 133, 111, 120, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (164897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [118, 43, 40, 133, 123, 97, 131], ⟨areaIndex (5, 8, 9), true, ((mkRat (112279) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [45, 126, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (346009) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [134, 103, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (183297) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [49, 135, 132], ⟨areaIndex (0, 1, 6), false, ((mkRat (486767) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [136, 113, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (59991) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 18, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (338401) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [18, 132, 99], ⟨areaIndex (0, 8, 9), true, ((mkRat (61853) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [143, 23, 89], ⟨areaIndex (1, 2, 3), true, ((mkRat (6746) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 41, 145], ⟨areaIndex (3, 4, 8), true, ((mkRat (350897) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [41, 124, 146], ⟨areaIndex (3, 5, 8), true, ((mkRat (479331) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [40, 133, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (304049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [89, 2, 28, 0, 149], ⟨areaIndex (1, 3, 5), true, ((mkRat (3849) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [153, 11, 65, 50, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (324967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [129, 85, 37, 11, 147], ⟨areaIndex (3, 4, 6), true, ((mkRat (129157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [154, 1, 27, 11, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (35657) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [154, 1, 27, 11, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (81841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [42, 1, 27, 150, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (127803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 4⟩), [109, 2, 22, 15, 72], ⟨areaIndex (0, 2, 5), true, ((mkRat (110599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [32, 103, 23, 113, 74], ⟨areaIndex (0, 2, 6), true, ((mkRat (196169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [37, 103, 28, 85, 140], ⟨areaIndex (0, 5, 6), true, ((mkRat (79789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [135, 17, 103, 43, 141], ⟨areaIndex (0, 6, 9), true, ((mkRat (51653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [32, 89, 159, 23, 74], ⟨areaIndex (2, 3, 6), true, ((mkRat (159707) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 8), [162, 18, 42, 103, 27, 17, 139], ⟨areaIndex (1, 7, 8), true, ((mkRat (138271) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [157, 17, 37, 148, 28, 104, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (199563) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [160, 152, 154, 6, 27, 80, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (249531) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 7), [156, 2, 17, 157, 104, 28, 144], ⟨areaIndex (1, 5, 7), true, ((mkRat (8537) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [110, 103, 150, 169, 104, 137, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (16419) 50000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 155, 151, 37, 18, 122, 147], ⟨areaIndex (6, 7, 8), true, ((mkRat (5127) 31250))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [148, 41, 20, 170, 6, 39, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (49007) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [160, 165, 11, 28, 1, 37, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (8081) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [154, 165, 161, 37, 13, 175, 52], ⟨areaIndex (5, 6, 8), true, ((mkRat (213871) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [168, 166, 151, 135, 5, 43, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (37653) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 44, 154, 20, 161, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (84931) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 145, 160, 152, 1, 41, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (64611) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 163, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (203599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 165], ⟨areaIndex (0, 1, 6), true, ((mkRat (172789) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [172, 181, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (383479) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [135, 49, 166], ⟨areaIndex (0, 1, 6), false, ((mkRat (241277) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [32, 164, 113], ⟨areaIndex (0, 2, 4), true, ((mkRat (503401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [37, 85, 165], ⟨areaIndex (0, 3, 5), true, ((mkRat (31857) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [41, 80, 152], ⟨areaIndex (0, 3, 8), true, ((mkRat (694661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 173], ⟨areaIndex (0, 7, 8), true, ((mkRat (21879) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 166, 177], ⟨areaIndex (0, 8, 9), true, ((mkRat (173459) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [167, 23, 169], ⟨areaIndex (1, 2, 3), true, ((mkRat (45227) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 94, 174], ⟨areaIndex (1, 3, 7), true, ((mkRat (227329) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [41, 94, 179], ⟨areaIndex (1, 3, 8), true, ((mkRat (258537) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 40, 178], ⟨areaIndex (3, 4, 7), true, ((mkRat (177931) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [41, 133, 177], ⟨areaIndex (3, 6, 8), true, ((mkRat (361661) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [181, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (44263) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 7, true⟩, [45, 157, 185, 2, 48, 104], ⟨areaIndex (0, 5, 7), false, ((mkRat (633731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [45, 169, 85, 181, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (420131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [45, 169, 85, 181, 11, 160], ⟨areaIndex (3, 4, 6), true, ((mkRat (263923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 7, true⟩, [45, 169, 85, 181, 54, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (465947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [45, 169, 85, 181, 150, 162, 192], ⟨areaIndex (4, 6, 7), true, ((mkRat (61411) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [45, 169, 85, 181, 161, 27, 154], ⟨areaIndex (4, 6, 8), true, ((mkRat (250703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [46, 26, 15, 2, 180, 184], ⟨areaIndex (0, 2, 5), true, ((mkRat (115109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [46, 26, 15, 2, 104, 190, 192], ⟨areaIndex (3, 5, 7), true, ((mkRat (205909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [46, 26, 15, 2, 186, 191, 154], ⟨areaIndex (3, 5, 8), true, ((mkRat (23991) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [183, 28, 165, 2, 45, 196], ⟨areaIndex (0, 3, 5), false, ((mkRat (674179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [183, 28, 165, 2, 6, 135], ⟨areaIndex (1, 5, 9), true, ((mkRat (178347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [183, 28, 165, 2, 11, 160, 197], ⟨areaIndex (3, 4, 5), true, ((mkRat (79061) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [183, 28, 165, 2, 80, 94, 133], ⟨areaIndex (3, 5, 9), true, ((mkRat (20923) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [183, 28, 165, 2, 150, 162, 199], ⟨areaIndex (4, 5, 7), true, ((mkRat (50667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [183, 28, 165, 2, 161, 27, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (184333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [183, 28, 165, 2, 17, 141], ⟨areaIndex (5, 6, 7), false, ((mkRat (295167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [183, 28, 165, 2, 187, 168, 173], ⟨areaIndex (5, 7, 8), true, ((mkRat (184059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 3, 4, true⟩, [48, 172, 17, 181, 52, 65, 192], ⟨areaIndex (3, 4, 6), false, ((mkRat (88333) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [49, 135, 166, 181, 187, 168, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (42877) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [204, 37, 165, 85, 182, 190, 171], ⟨areaIndex (1, 6, 7), true, ((mkRat (173441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [204, 37, 165, 85, 6, 94, 205], ⟨areaIndex (1, 6, 9), true, ((mkRat (121683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [204, 37, 165, 85, 150, 192, 208], ⟨areaIndex (4, 6, 7), true, ((mkRat (325411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [204, 37, 165, 85, 161, 154, 209], ⟨areaIndex (4, 6, 8), true, ((mkRat (127389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [55, 193, 18, 85, 1, 160, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (7447) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 41, 188, 80, 161, 154], ⟨areaIndex (4, 8, 9), true, ((mkRat (174851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, false⟩, [62, 32, 218, 23, 61, 160], ⟨areaIndex (1, 3, 6), false, ((mkRat (338269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 32, 218, 23, 63, 162], ⟨areaIndex (1, 6, 7), false, ((mkRat (507801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [62, 32, 218, 23, 189, 158], ⟨areaIndex (2, 3, 6), true, ((mkRat (81007) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 219, 41, 36, 11, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (292517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [70, 219, 41, 36, 37, 175, 176], ⟨areaIndex (5, 6, 9), true, ((mkRat (127563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [198, 43, 40, 133, 154, 217, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (44191) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [198, 43, 40, 133, 203, 176, 211], ⟨areaIndex (5, 8, 9), true, ((mkRat (249041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 201, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (208109) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [214, 181, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (39273) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [49, 215, 166], ⟨areaIndex (0, 1, 6), false, ((mkRat (470589) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [40, 223, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (478517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [41, 223, 188], ⟨areaIndex (0, 3, 8), true, ((mkRat (146487) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [216, 194, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (319863) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 18, 213], ⟨areaIndex (0, 7, 8), true, ((mkRat (89377) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [222, 23, 169], ⟨areaIndex (1, 2, 3), true, ((mkRat (454577) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 23, 218], ⟨areaIndex (1, 2, 4), true, ((mkRat (14887) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 41, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (90691) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [41, 207, 226], ⟨areaIndex (3, 5, 8), true, ((mkRat (20377) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [169, 2, 28, 0, 229], ⟨areaIndex (1, 3, 5), true, ((mkRat (12579) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [234, 11, 65, 50, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (346469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [234, 231, 67, 50, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (100551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [236, 0, 160, 231, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (524767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 231, 41, 11, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (299407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 8, 9⟩), [239, 41, 240, 36, 70], ⟨areaIndex (2, 3, 9), true, ((mkRat (49939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [236, 1, 27, 11, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (290433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [236, 1, 27, 11, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (52079) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [42, 1, 27, 232, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (133593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [32, 181, 23, 194, 74], ⟨areaIndex (0, 2, 6), true, ((mkRat (40531) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [37, 181, 28, 85, 220], ⟨areaIndex (0, 5, 6), true, ((mkRat (165703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [215, 17, 181, 43, 221], ⟨areaIndex (0, 6, 9), true, ((mkRat (5393) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [32, 214, 216, 23, 74], ⟨areaIndex (2, 6, 7), true, ((mkRat (120167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 7⟩), [33, 156, 250, 37, 210], ⟨areaIndex (2, 3, 6), true, ((mkRat (171521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 228, 246, 233, 56], ⟨areaIndex (1, 7, 8), true, ((mkRat (18383) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [236, 188, 41, 245, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (11257) 62500))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 8), [236, 2, 27, 185, 241, 15, 65], ⟨areaIndex (0, 5, 8), true, ((mkRat (145729) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [244, 18, 236, 181, 27, 85, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (112197) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [238, 17, 37, 228, 28, 230, 195], ⟨areaIndex (1, 3, 6), true, ((mkRat (13439) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [244, 188, 236, 6, 27, 242, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (10577) 20000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [236, 227, 245, 234, 231, 235, 52], ⟨areaIndex (1, 2, 8), true, ((mkRat (63573) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [236, 2, 245, 238, 231, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (963) 5000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [192, 181, 232, 256, 230, 218, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (362601) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [236, 181, 245, 256, 231, 218, 52], ⟨areaIndex (1, 6, 8), true, ((mkRat (5693) 15625))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [236, 23, 27, 251, 257, 32, 65], ⟨areaIndex (2, 6, 8), true, ((mkRat (55441) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [17, 237, 233, 37, 18, 202, 204], ⟨areaIndex (6, 7, 8), true, ((mkRat (88199) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [228, 41, 20, 257, 6, 39, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (204379) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [235, 41, 27, 243, 258, 36, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (22119) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [244, 248, 11, 28, 1, 37, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (82159) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [252, 249, 233, 215, 5, 43, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (161259) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 44, 236, 20, 245, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (6873) 40000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 6), [206, 43, 266, 40, 37, 268, 212], ⟨areaIndex (5, 7, 9), true, ((mkRat (77009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 248], ⟨areaIndex (0, 1, 6), true, ((mkRat (351703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [259, 2, 254], ⟨areaIndex (0, 1, 8), true, ((mkRat (288529) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [260, 270, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (100913) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [215, 49, 249], ⟨areaIndex (0, 1, 6), false, ((mkRat (93207) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [215, 270, 249], ⟨areaIndex (0, 1, 9), true, ((mkRat (702929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [41, 242, 188], ⟨areaIndex (0, 3, 8), true, ((mkRat (29573) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [216, 255, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (128561) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [248, 249, 224], ⟨areaIndex (0, 5, 9), true, ((mkRat (200563) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [17, 18, 263], ⟨areaIndex (0, 7, 8), true, ((mkRat (181199) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 249, 267], ⟨areaIndex (0, 8, 9), true, ((mkRat (362119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [251, 23, 256], ⟨areaIndex (1, 2, 3), true, ((mkRat (95909) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [262, 23, 261], ⟨areaIndex (1, 2, 8), true, ((mkRat (169779) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 265, 264], ⟨areaIndex (1, 3, 7), true, ((mkRat (474331) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 40, 268], ⟨areaIndex (3, 4, 7), true, ((mkRat (14313) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 41, 253], ⟨areaIndex (3, 4, 8), true, ((mkRat (11441) 31250))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [41, 133, 267], ⟨areaIndex (3, 6, 8), true, ((mkRat (93077) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [270, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (225237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [45, 256, 85, 270, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (79709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [45, 256, 85, 270, 11, 244], ⟨areaIndex (3, 4, 6), true, ((mkRat (139931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [45, 256, 85, 270, 276, 246, 283], ⟨areaIndex (4, 6, 7), true, ((mkRat (13149) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [273, 28, 248, 2, 45, 287], ⟨areaIndex (0, 3, 5), false, ((mkRat (659553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [273, 28, 248, 2, 272, 260], ⟨areaIndex (1, 5, 7), true, ((mkRat (233461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [273, 28, 248, 2, 274, 215], ⟨areaIndex (1, 5, 9), true, ((mkRat (94419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [273, 28, 248, 2, 11, 244, 288], ⟨areaIndex (3, 4, 5), true, ((mkRat (204587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [273, 28, 248, 2, 242, 265, 133], ⟨areaIndex (3, 5, 9), true, ((mkRat (175183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [273, 28, 248, 2, 276, 246, 289], ⟨areaIndex (4, 5, 7), true, ((mkRat (68537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [273, 28, 248, 2, 17, 221], ⟨areaIndex (5, 6, 7), false, ((mkRat (143287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 3, 4, true⟩, [48, 260, 17, 270, 52, 65, 283], ⟨areaIndex (3, 4, 6), false, ((mkRat (432573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, true⟩, [49, 292, 277, 2, 48, 20], ⟨areaIndex (0, 5, 7), false, ((mkRat (621809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [49, 215, 249, 270, 278, 252, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (180357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [51, 32, 286, 247, 242, 243, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (121023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [290, 37, 248, 85, 272, 282, 291], ⟨areaIndex (1, 6, 7), true, ((mkRat (37489) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [290, 37, 248, 85, 274, 265, 292], ⟨areaIndex (1, 6, 9), true, ((mkRat (255751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [290, 37, 248, 85, 276, 283, 295], ⟨areaIndex (4, 6, 7), true, ((mkRat (21697) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [55, 285, 18, 85, 1, 244, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (188869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 41, 279, 242, 245, 284], ⟨areaIndex (4, 8, 9), true, ((mkRat (187473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, false⟩, [62, 32, 304, 23, 61, 244], ⟨areaIndex (1, 3, 6), false, ((mkRat (33719) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 32, 304, 23, 63, 246], ⟨areaIndex (1, 6, 7), false, ((mkRat (253297) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [62, 32, 304, 23, 280, 239], ⟨areaIndex (2, 3, 6), true, ((mkRat (86091) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 305, 41, 36, 11, 275], ⟨areaIndex (0, 3, 9), true, ((mkRat (37583) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [256, 85, 270], ⟨areaIndex (0, 1, 3), true, ((mkRat (823861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [301, 270, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (819593) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [302, 270, 249], ⟨areaIndex (0, 1, 9), true, ((mkRat (357657) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [49, 302, 249], ⟨areaIndex (0, 1, 6), false, ((mkRat (9073) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [40, 309, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (60833) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [41, 309, 279], ⟨areaIndex (0, 3, 8), true, ((mkRat (755783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [303, 286, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (665389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [17, 18, 299], ⟨areaIndex (0, 7, 8), true, ((mkRat (366357) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [308, 23, 256], ⟨areaIndex (1, 2, 3), true, ((mkRat (240103) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 23, 304], ⟨areaIndex (1, 2, 4), true, ((mkRat (374869) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [250, 23, 301], ⟨areaIndex (1, 2, 7), true, ((mkRat (11066) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 41, 305], ⟨areaIndex (3, 4, 8), true, ((mkRat (373473) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [40, 294, 269], ⟨areaIndex (3, 5, 7), true, ((mkRat (422201) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [40, 300, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (307023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [304, 2, 28, 1, 313], ⟨areaIndex (1, 4, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [28, 311, 301, 2, 313], ⟨areaIndex (1, 5, 7), true, ((mkRat (244873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [319, 252, 320, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (69879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [318, 11, 65, 50, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (74121) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [318, 315, 67, 50, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (58041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 315, 41, 11, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (151833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 8, 9⟩), [327, 41, 328, 36, 70], ⟨areaIndex (2, 3, 9), true, ((mkRat (54973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [321, 1, 27, 11, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (423333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [327, 27, 321, 319, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (149833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [322, 28, 37, 325, 296], ⟨areaIndex (1, 3, 5), true, ((mkRat (216481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [32, 270, 23, 286, 74], ⟨areaIndex (0, 2, 6), true, ((mkRat (206247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [37, 270, 28, 85, 306], ⟨areaIndex (0, 5, 6), true, ((mkRat (83961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [302, 17, 270, 43, 307], ⟨areaIndex (0, 6, 9), true, ((mkRat (22303) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [32, 301, 303, 23, 74], ⟨areaIndex (2, 6, 7), true, ((mkRat (129059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 7⟩), [33, 323, 337, 37, 296], ⟨areaIndex (2, 3, 6), true, ((mkRat (183401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 311, 326, 317, 56], ⟨areaIndex (1, 7, 8), true, ((mkRat (155117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [321, 279, 41, 331, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (191071) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [32, 310, 23, 11, 74, 50, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (258177) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [332, 18, 321, 270, 27, 341, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (233233) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [333, 17, 37, 311, 28, 314, 298], ⟨areaIndex (1, 3, 6), true, ((mkRat (113873) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [332, 279, 321, 312, 27, 329, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (561589) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [283, 270, 316, 343, 314, 304, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (383013) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [321, 270, 331, 343, 315, 304, 52], ⟨areaIndex (1, 6, 8), true, ((mkRat (192131) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [321, 334, 331, 338, 315, 32, 52], ⟨areaIndex (2, 6, 8), true, ((mkRat (116653) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [311, 41, 20, 344, 312, 39, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (213353) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [319, 41, 27, 330, 281, 36, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (185921) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [332, 335, 11, 28, 1, 37, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (2603) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [349, 335, 329, 28, 312, 37, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (130517) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [339, 336, 317, 302, 271, 43, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (21323) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 44, 321, 20, 331, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (173597) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 6), [293, 43, 350, 40, 37, 353, 297], ⟨areaIndex (5, 7, 9), true, ((mkRat (161107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [343, 341, 270], ⟨areaIndex (0, 1, 3), true, ((mkRat (418813) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [324, 15, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (140957) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 335], ⟨areaIndex (0, 1, 6), true, ((mkRat (176961) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [345, 357, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (165987) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [302, 49, 336], ⟨areaIndex (0, 1, 6), false, ((mkRat (89999) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [302, 357, 336], ⟨areaIndex (0, 1, 9), true, ((mkRat (180297) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [32, 334, 342], ⟨areaIndex (0, 2, 4), true, ((mkRat (1664) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [37, 341, 335], ⟨areaIndex (0, 3, 5), true, ((mkRat (519099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [40, 329, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (244833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [41, 329, 279], ⟨areaIndex (0, 3, 8), true, ((mkRat (151757) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [303, 342, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (134677) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [335, 336, 351], ⟨areaIndex (0, 5, 9), true, ((mkRat (204977) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 336, 352], ⟨areaIndex (0, 8, 9), true, ((mkRat (375099) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [338, 23, 343], ⟨areaIndex (1, 2, 3), true, ((mkRat (504147) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [347, 23, 346], ⟨areaIndex (1, 2, 8), true, ((mkRat (88821) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 349, 348], ⟨areaIndex (1, 3, 7), true, ((mkRat (246137) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 40, 353], ⟨areaIndex (3, 4, 7), true, ((mkRat (359597) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 41, 340], ⟨areaIndex (3, 4, 8), true, ((mkRat (377071) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [41, 300, 352], ⟨areaIndex (3, 6, 8), true, ((mkRat (384607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, true⟩, [45, 333, 362, 2, 46, 11], ⟨areaIndex (0, 4, 5), false, ((mkRat (162331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [45, 343, 341, 357, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (95901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [45, 343, 341, 357, 11, 332], ⟨areaIndex (3, 4, 6), true, ((mkRat (147313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [45, 343, 341, 357, 329, 349], ⟨areaIndex (3, 6, 9), true, ((mkRat (60687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [359, 28, 335, 2, 45, 375], ⟨areaIndex (0, 3, 5), false, ((mkRat (10087) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, true⟩, [359, 28, 335, 2, 356, 304], ⟨areaIndex (1, 4, 5), true, ((mkRat (6081) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [359, 28, 335, 2, 358, 345], ⟨areaIndex (1, 5, 7), true, ((mkRat (125339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [359, 28, 335, 2, 360, 302], ⟨areaIndex (1, 5, 9), true, ((mkRat (100951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [359, 28, 335, 2, 11, 332, 376], ⟨areaIndex (3, 4, 5), true, ((mkRat (84697) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [359, 28, 335, 2, 329, 349, 377], ⟨areaIndex (3, 5, 9), true, ((mkRat (91567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [359, 28, 335, 2, 365, 326, 303], ⟨areaIndex (4, 5, 7), true, ((mkRat (36613) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [359, 28, 335, 2, 17, 307], ⟨areaIndex (5, 6, 7), false, ((mkRat (13899) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [48, 345, 17, 357, 355, 363], ⟨areaIndex (0, 3, 6), true, ((mkRat (3253) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 3, 4, true⟩, [48, 345, 17, 357, 52, 65, 371], ⟨areaIndex (3, 4, 6), false, ((mkRat (107221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 3, 8, true⟩, [48, 345, 17, 357, 55, 67, 39], ⟨areaIndex (3, 6, 8), false, ((mkRat (53233) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 7, true⟩, [49, 381, 366, 2, 48, 20], ⟨areaIndex (0, 5, 7), false, ((mkRat (606379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 3, false⟩, [49, 302, 336, 357, 45, 349], ⟨areaIndex (1, 3, 6), false, ((mkRat (335027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [378, 37, 335, 386, 358, 370, 380], ⟨areaIndex (1, 6, 7), true, ((mkRat (49621) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [378, 37, 335, 386, 360, 349, 381], ⟨areaIndex (1, 6, 9), true, ((mkRat (269473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [378, 37, 335, 386, 11, 382], ⟨areaIndex (3, 4, 6), true, ((mkRat (75417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [378, 37, 335, 386, 365, 371, 384], ⟨areaIndex (4, 6, 7), true, ((mkRat (365063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [55, 373, 18, 386, 356, 332, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (96769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 41, 367, 329, 331, 372], ⟨areaIndex (4, 8, 9), true, ((mkRat (197853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [62, 32, 395, 23, 355, 50, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (261047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 32, 395, 23, 63, 326], ⟨areaIndex (1, 6, 7), false, ((mkRat (505309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 396, 41, 36, 11, 364], ⟨areaIndex (0, 3, 9), true, ((mkRat (304213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [70, 396, 41, 36, 393, 373], ⟨areaIndex (3, 6, 9), true, ((mkRat (62589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [343, 397, 357], ⟨areaIndex (0, 1, 3), true, ((mkRat (168543) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [379, 15, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (8853) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [391, 357, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (84389) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [392, 357, 336], ⟨areaIndex (0, 1, 9), true, ((mkRat (73491) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [49, 392, 336], ⟨areaIndex (0, 1, 6), false, ((mkRat (436273) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [37, 397, 335], ⟨areaIndex (0, 3, 5), true, ((mkRat (521969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [40, 399, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (490213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [41, 399, 367], ⟨areaIndex (0, 3, 8), true, ((mkRat (96539) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [394, 342, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (21603) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 23, 395], ⟨areaIndex (1, 2, 4), true, ((mkRat (189769) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [337, 23, 391], ⟨areaIndex (1, 2, 7), true, ((mkRat (374043) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 41, 396], ⟨areaIndex (3, 4, 8), true, ((mkRat (383853) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [40, 383, 354], ⟨areaIndex (3, 5, 7), true, ((mkRat (437241) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [40, 400, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (155589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [361, 406, 50, 374, 52], ⟨areaIndex (0, 2, 5), true, ((mkRat (32313) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [395, 2, 28, 402, 405], ⟨areaIndex (1, 4, 5), true, ((mkRat (50823) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [28, 403, 391, 2, 405], ⟨areaIndex (1, 5, 7), true, ((mkRat (4133) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [410, 339, 411, 27, 64], ⟨areaIndex (1, 4, 7), true, ((mkRat (148363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [368, 11, 65, 50, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (393151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [368, 408, 67, 50, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (129771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 408, 41, 11, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (306681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 8, 9⟩), [420, 349, 41, 368, 67], ⟨areaIndex (2, 3, 9), true, ((mkRat (121103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [412, 402, 27, 11, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (433527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [419, 27, 412, 410, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (31303) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [413, 28, 37, 417, 385], ⟨areaIndex (1, 3, 5), true, ((mkRat (9391) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [37, 357, 28, 397, 390], ⟨areaIndex (0, 5, 6), true, ((mkRat (42677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [392, 17, 357, 43, 398], ⟨areaIndex (0, 6, 9), true, ((mkRat (114733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [32, 391, 394, 23, 74], ⟨areaIndex (2, 6, 7), true, ((mkRat (136207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 5, 7⟩), [33, 414, 428, 37, 385], ⟨areaIndex (2, 3, 6), true, ((mkRat (48811) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [412, 367, 41, 423, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (100837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 6⟩), [349, 427, 392, 421, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (63611) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [32, 401, 23, 11, 74, 50, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (262107) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [424, 18, 412, 357, 27, 432, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (241011) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [425, 17, 37, 403, 28, 407, 389], ⟨areaIndex (1, 3, 6), true, ((mkRat (240617) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [424, 367, 412, 404, 27, 421, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (595139) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [18, 349, 367, 434, 427, 435, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (182153) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [371, 357, 409, 434, 407, 395, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (402903) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 1 6 7 9), [437, 41, 43, 435, 392, 39, 388], ⟨areaIndex (1, 7, 9), true, ((mkRat (221439) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [410, 41, 27, 422, 369, 36, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (193473) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [424, 426, 11, 28, 402, 37, 45], ⟨areaIndex (4, 5, 6), true, ((mkRat (85117) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 44, 412, 20, 423, 40, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (175691) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 6), [382, 43, 440, 40, 37, 441, 387], ⟨areaIndex (5, 7, 9), true, ((mkRat (4171) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [401, 430, 424, 367, 402, 41, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (325363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [22, 415, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (55563) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [434, 432, 357], ⟨areaIndex (0, 1, 3), true, ((mkRat (428323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [416, 15, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (143823) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 426], ⟨areaIndex (0, 1, 6), true, ((mkRat (89177) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [437, 447, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (852611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [142, 405, 18], ⟨areaIndex (0, 1, 8), false, ((mkRat (414351) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [392, 49, 427], ⟨areaIndex (0, 1, 6), false, ((mkRat (86611) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [392, 447, 427], ⟨areaIndex (0, 1, 9), true, ((mkRat (370457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [40, 421, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (492681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [41, 421, 367], ⟨areaIndex (0, 3, 8), true, ((mkRat (38739) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [394, 433, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (349537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 427, 436], ⟨areaIndex (0, 8, 9), true, ((mkRat (194943) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [429, 23, 434], ⟨areaIndex (1, 2, 3), true, ((mkRat (528861) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [388, 434, 142], ⟨areaIndex (1, 3, 8), false, ((mkRat (388571) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 439, 438], ⟨areaIndex (1, 3, 7), true, ((mkRat (63489) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [41, 439, 443], ⟨areaIndex (1, 3, 8), true, ((mkRat (152959) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 40, 441], ⟨areaIndex (3, 4, 7), true, ((mkRat (361691) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 41, 430], ⟨areaIndex (3, 4, 8), true, ((mkRat (193837) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [41, 431, 436], ⟨areaIndex (3, 6, 8), true, ((mkRat (3219) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [45, 434, 432, 447, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (367947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [45, 434, 432, 447, 11, 424], ⟨areaIndex (3, 4, 6), true, ((mkRat (77899) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [45, 434, 432, 447, 421, 439], ⟨areaIndex (3, 6, 9), true, ((mkRat (64491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [450, 28, 426, 2, 45, 463], ⟨areaIndex (0, 3, 5), false, ((mkRat (6297) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 8, true⟩, [450, 28, 426, 2, 449, 18], ⟨areaIndex (0, 5, 8), false, ((mkRat (452797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, true⟩, [450, 28, 426, 2, 446, 395], ⟨areaIndex (1, 4, 5), true, ((mkRat (20667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [450, 28, 426, 2, 448, 437], ⟨areaIndex (1, 5, 7), true, ((mkRat (2157) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [450, 28, 426, 2, 451, 392], ⟨areaIndex (1, 5, 9), true, ((mkRat (216983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [450, 28, 426, 2, 11, 424, 464], ⟨areaIndex (3, 4, 5), true, ((mkRat (220231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [450, 28, 426, 2, 421, 439, 465], ⟨areaIndex (3, 5, 9), true, ((mkRat (38513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [450, 28, 426, 2, 454, 418, 394], ⟨areaIndex (4, 5, 7), true, ((mkRat (313167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [450, 28, 426, 2, 17, 398], ⟨areaIndex (5, 6, 7), false, ((mkRat (16769) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [48, 437, 17, 447, 445, 452], ⟨areaIndex (0, 3, 6), true, ((mkRat (1323) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 3, 8, true⟩, [48, 437, 17, 447, 55, 457, 39], ⟨areaIndex (3, 6, 8), false, ((mkRat (16519) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 3, false⟩, [49, 392, 427, 447, 45, 439], ⟨areaIndex (1, 3, 6), false, ((mkRat (64801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 3, true⟩, [466, 37, 426, 475, 466], ⟨areaIndex (0, 3, 6), false, ((mkRat (45749) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [466, 37, 426, 475, 448, 458, 469], ⟨areaIndex (1, 6, 7), true, ((mkRat (105081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [466, 37, 426, 475, 451, 439, 470], ⟨areaIndex (1, 6, 9), true, ((mkRat (284203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [466, 37, 426, 475, 11, 471], ⟨areaIndex (3, 4, 6), true, ((mkRat (39917) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [466, 37, 426, 475, 454, 460, 473], ⟨areaIndex (4, 6, 7), true, ((mkRat (76663) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [55, 462, 18, 475, 446, 424, 27], ⟨areaIndex (1, 4, 6), true, ((mkRat (40219) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [55, 41, 455, 421, 423, 461], ⟨areaIndex (4, 8, 9), true, ((mkRat (41903) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 3, false⟩, [62, 32, 483, 23, 445, 50, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (66253) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [62, 32, 483, 23, 63, 418], ⟨areaIndex (1, 6, 7), false, ((mkRat (100703) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [457, 41, 443, 439, 45, 449], ⟨areaIndex (0, 1, 9), false, ((mkRat (815759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 5, false⟩, [457, 41, 443, 439, 2, 466, 467], ⟨areaIndex (0, 5, 9), false, ((mkRat (19967) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 484, 41, 36, 11, 453], ⟨areaIndex (0, 3, 9), true, ((mkRat (307131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [70, 484, 41, 36, 481, 462], ⟨areaIndex (3, 6, 9), true, ((mkRat (131641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [434, 485, 447], ⟨areaIndex (0, 1, 3), true, ((mkRat (862337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [468, 15, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (57867) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [479, 447, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (54377) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [480, 447, 427], ⟨areaIndex (0, 1, 9), true, ((mkRat (188911) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [487, 480, 427], ⟨areaIndex (0, 1, 6), false, ((mkRat (416823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [37, 485, 426], ⟨areaIndex (0, 3, 5), true, ((mkRat (6609) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [40, 489, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (493131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [41, 489, 455], ⟨areaIndex (0, 3, 8), true, ((mkRat (790017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [482, 433, 17], ⟨areaIndex (0, 4, 7), true, ((mkRat (358663) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 23, 483], ⟨areaIndex (1, 2, 4), true, ((mkRat (77419) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 41, 484], ⟨areaIndex (3, 4, 8), true, ((mkRat (79103) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [40, 472, 442], ⟨areaIndex (3, 5, 7), true, ((mkRat (90481) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [40, 490, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (317641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [497, 447, 491, 17, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (132657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 5, 6⟩), [483, 2, 28, 492, 495], ⟨areaIndex (1, 4, 5), true, ((mkRat (54711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 7⟩), [28, 493, 479, 2, 495], ⟨areaIndex (1, 5, 7), true, ((mkRat (287899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [456, 27, 500, 459, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (165189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [456, 498, 457, 50, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (290567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [501, 491, 507, 498, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (312211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 498, 41, 11, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (30991) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 8, 9⟩), [508, 439, 41, 456, 457], ⟨areaIndex (2, 3, 9), true, ((mkRat (67813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [501, 492, 27, 11, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (89259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 7⟩), [502, 28, 37, 506, 474], ⟨areaIndex (1, 3, 5), true, ((mkRat (51321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [37, 447, 28, 504, 477], ⟨areaIndex (0, 5, 6), true, ((mkRat (8927) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [503, 447, 434, 17, 486], ⟨areaIndex (0, 3, 6), true, ((mkRat (26947) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 9⟩), [480, 17, 447, 43, 486], ⟨areaIndex (0, 6, 9), true, ((mkRat (118377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 6⟩), [439, 516, 480, 510, 487], ⟨areaIndex (3, 6, 9), true, ((mkRat (27209) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 8), [501, 2, 27, 496, 509, 15, 65], ⟨areaIndex (0, 5, 8), true, ((mkRat (161521) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 8), [507, 18, 501, 447, 27, 515, 457], ⟨areaIndex (0, 4, 6), true, ((mkRat (63331) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [501, 516, 41, 519, 36, 18, 478], ⟨areaIndex (4, 8, 9), true, ((mkRat (26991) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [507, 455, 501, 494, 27, 510, 58], ⟨areaIndex (1, 3, 8), true, ((mkRat (126943) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [513, 516, 37, 494, 28, 510, 488], ⟨areaIndex (1, 3, 6), true, ((mkRat (259373) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [501, 444, 512, 456, 498, 500, 52], ⟨areaIndex (1, 2, 8), true, ((mkRat (744289) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [18, 439, 455, 522, 516, 521, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (201243) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [501, 2, 512, 513, 498, 505, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (9863) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [460, 447, 499, 522, 497, 483, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (429617) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 1 6 7 9), [526, 41, 43, 521, 480, 39, 476], ⟨areaIndex (1, 7, 9), true, ((mkRat (59313) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [500, 41, 27, 511, 523, 36, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (101193) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [528, 514, 510, 28, 494, 37, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (28019) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [491, 520, 507, 455, 492, 41, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (354613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [522, 515, 447], ⟨areaIndex (0, 1, 3), true, ((mkRat (885551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [28, 2, 514], ⟨areaIndex (0, 1, 6), true, ((mkRat (18227) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [525, 2, 518], ⟨areaIndex (0, 1, 8), true, ((mkRat (662617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [526, 532, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (887157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [142, 495, 18], ⟨areaIndex (0, 1, 8), false, ((mkRat (202313) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [480, 487, 516], ⟨areaIndex (0, 1, 6), false, ((mkRat (413179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [480, 532, 516], ⟨areaIndex (0, 1, 9), true, ((mkRat (9589) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [40, 510, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (49591) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [41, 510, 455], ⟨areaIndex (0, 3, 8), true, ((mkRat (198199) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [514, 516, 529], ⟨areaIndex (0, 5, 9), true, ((mkRat (109253) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 516, 524], ⟨areaIndex (0, 8, 9), true, ((mkRat (20631) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [476, 522, 142], ⟨areaIndex (1, 3, 8), false, ((mkRat (94333) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 528, 527], ⟨areaIndex (1, 3, 7), true, ((mkRat (266319) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [41, 528, 530], ⟨areaIndex (1, 3, 8), true, ((mkRat (649999) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [41, 517, 524], ⟨areaIndex (3, 6, 8), true, ((mkRat (26893) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [45, 522, 515, 532, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (341359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [45, 522, 515, 532, 534, 543], ⟨areaIndex (1, 6, 7), true, ((mkRat (27471) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [536, 28, 514, 2, 45, 546], ⟨areaIndex (0, 3, 5), false, ((mkRat (151893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 8, true⟩, [536, 28, 514, 2, 535, 18], ⟨areaIndex (0, 5, 8), false, ((mkRat (21201) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [536, 28, 514, 2, 537, 480], ⟨areaIndex (1, 5, 9), true, ((mkRat (59159) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 7, true⟩, [536, 28, 514, 2, 17, 486], ⟨areaIndex (5, 6, 7), false, ((mkRat (63979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [48, 547, 17, 532, 531, 538], ⟨areaIndex (0, 3, 6), true, ((mkRat (136301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 3, false⟩, [487, 480, 516, 532, 45, 528], ⟨areaIndex (1, 3, 6), false, ((mkRat (60681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [548, 37, 514, 552, 537, 528, 550], ⟨areaIndex (1, 6, 9), true, ((mkRat (60839) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [55, 41, 541, 510, 532, 553, 142], ⟨areaIndex (1, 6, 9), false, ((mkRat (39593) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [55, 41, 541, 510, 533, 544], ⟨areaIndex (1, 8, 9), true, ((mkRat (360917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [542, 41, 556, 528, 45, 535], ⟨areaIndex (0, 1, 9), false, ((mkRat (804477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, false⟩, [542, 41, 556, 528, 531, 539], ⟨areaIndex (0, 3, 9), true, ((mkRat (321741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 5, false⟩, [542, 41, 556, 528, 2, 548, 549], ⟨areaIndex (0, 5, 9), false, ((mkRat (472013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 6, true⟩, [542, 41, 556, 528, 522, 545], ⟨areaIndex (3, 6, 9), true, ((mkRat (73679) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [522, 552, 532], ⟨areaIndex (0, 1, 3), true, ((mkRat (179303) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [557, 2, 540], ⟨areaIndex (1, 5, 9), false, ((mkRat (54893) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [554, 532, 516], ⟨areaIndex (0, 1, 9), true, ((mkRat (98389) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [40, 558, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (507741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [559, 516, 529], ⟨areaIndex (0, 5, 6), false, ((mkRat (213541) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [40, 560, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (166679) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [564, 532, 561, 17, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (139063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [555, 45, 528, 532, 563], ⟨areaIndex (1, 3, 6), false, ((mkRat (147353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 9⟩), [28, 563, 554, 2, 562], ⟨areaIndex (0, 1, 6), true, ((mkRat (369779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [37, 569, 28, 567, 565], ⟨areaIndex (1, 3, 6), true, ((mkRat (282171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [568, 565, 37, 569, 28], ⟨areaIndex (0, 3, 6), false, ((mkRat (76727) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [566, 569, 570, 17, 571], ⟨areaIndex (1, 6, 7), true, ((mkRat (487151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [37, 572, 566, 28, 551], ⟨areaIndex (1, 3, 6), true, ((mkRat (298173) 1000000))⟩⟩]⟩, .interval 573 568⟩

def bittt_node_rmppppmpmpEndInput : Box := [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (238713) 1000000)), ((mkRat (288043) 1000000), (mkRat (95271) 250000)), ((mkRat (19269) 200000), (mkRat (179679) 1000000)), ((mkRat (495807) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (116409) 200000)), ((mkRat (15047) 50000), (mkRat (512907) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (846663) 1000000)), ((mkRat (442447) 1000000), (mkRat (130641) 200000))]

def bittt_node_rmppppmpmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmppppmpmpEndSignData1 : List SignStep := (bittt_node_rmppppmpmpEnd.signs.drop 0).take 8
def bittt_node_rmppppmpmpEndFacts1 : List SFact := bittt_node_rmppppmpmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmpEndFacts0
theorem bittt_node_rmppppmpmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts0 bittt_node_rmppppmpmpEndSignData1 = some bittt_node_rmppppmpmpEndFacts1 := by
  decide +kernel

def bittt_node_rmppppmpmpEndSignData2 : List SignStep := (bittt_node_rmppppmpmpEnd.signs.drop 8).take 8
def bittt_node_rmppppmpmpEndFacts2 : List SFact := bittt_node_rmppppmpmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmpEndFacts1
theorem bittt_node_rmppppmpmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts1 bittt_node_rmppppmpmpEndSignData2 = some bittt_node_rmppppmpmpEndFacts2 := by
  decide +kernel

def bittt_node_rmppppmpmpEndSignData3 : List SignStep := (bittt_node_rmppppmpmpEnd.signs.drop 16).take 8
def bittt_node_rmppppmpmpEndFacts3 : List SFact := bittt_node_rmppppmpmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmpEndFacts2
theorem bittt_node_rmppppmpmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts2 bittt_node_rmppppmpmpEndSignData3 = some bittt_node_rmppppmpmpEndFacts3 := by
  decide +kernel

def bittt_node_rmppppmpmpEndSignData4 : List SignStep := (bittt_node_rmppppmpmpEnd.signs.drop 24).take 8
def bittt_node_rmppppmpmpEndFacts4 : List SFact := bittt_node_rmppppmpmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmpEndFacts3
theorem bittt_node_rmppppmpmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts3 bittt_node_rmppppmpmpEndSignData4 = some bittt_node_rmppppmpmpEndFacts4 := by
  decide +kernel

def bittt_node_rmppppmpmpEndSignData5 : List SignStep := (bittt_node_rmppppmpmpEnd.signs.drop 32).take 8
def bittt_node_rmppppmpmpEndFacts5 : List SFact := bittt_node_rmppppmpmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmpEndFacts4
theorem bittt_node_rmppppmpmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts4 bittt_node_rmppppmpmpEndSignData5 = some bittt_node_rmppppmpmpEndFacts5 := by
  decide +kernel

def bittt_node_rmppppmpmpEndSignData6 : List SignStep := (bittt_node_rmppppmpmpEnd.signs.drop 40).take 7
def bittt_node_rmppppmpmpEndFacts6 : List SFact := bittt_node_rmppppmpmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmpmpEndFacts5
theorem bittt_node_rmppppmpmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts5 bittt_node_rmppppmpmpEndSignData6 = some bittt_node_rmppppmpmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts0 bittt_node_rmppppmpmpEnd.signs = some bittt_node_rmppppmpmpEndFacts6 := by
  let chunks := bittt_node_rmppppmpmpEndSignData1 ++ (bittt_node_rmppppmpmpEndSignData2 ++ (bittt_node_rmppppmpmpEndSignData3 ++ (bittt_node_rmppppmpmpEndSignData4 ++ (bittt_node_rmppppmpmpEndSignData5 ++ (bittt_node_rmppppmpmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmppppmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts0 steps = some bittt_node_rmppppmpmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmppppmpmpEndSigns1_checked (replaySigns_compose bittt_node_rmppppmpmpEndSigns2_checked (replaySigns_compose bittt_node_rmppppmpmpEndSigns3_checked (replaySigns_compose bittt_node_rmppppmpmpEndSigns4_checked (replaySigns_compose bittt_node_rmppppmpmpEndSigns5_checked (bittt_node_rmppppmpmpEndSigns6_checked))))))

theorem bittt_node_rmppppmpmpEndSeeds0_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds1_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds2_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds3_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds4_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds5_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds6_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds7_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds8_checked :
    (listSlice bittt_node_rmppppmpmpEnd.area.seeds (64,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndSeeds_checked : bittt_node_rmppppmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmpEndSeeds0_checked, bittt_node_rmppppmpmpEndSeeds1_checked, bittt_node_rmppppmpmpEndSeeds2_checked, bittt_node_rmppppmpmpEndSeeds3_checked, bittt_node_rmppppmpmpEndSeeds4_checked, bittt_node_rmppppmpmpEndSeeds5_checked, bittt_node_rmppppmpmpEndSeeds6_checked, bittt_node_rmppppmpmpEndSeeds7_checked, bittt_node_rmppppmpmpEndSeeds8_checked]

def bittt_node_rmppppmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (818857) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (177149066809) 250000000000))⟩,
    ⟨18, true, ((mkRat (567653781539) 1000000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (389751) 1000000))⟩,
    ⟨25, true, ((mkRat (193241274057) 1000000000000))⟩,
    ⟨27, true, ((mkRat (120788122161) 500000000000))⟩,
    ⟨34, true, ((mkRat (227257573777) 250000000000))⟩,
    ⟨35, true, ((mkRat (452915286873) 1000000000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (240337535281) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (27256822637) 50000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (244008234037) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (380441781) 1250000000))⟩,
    ⟨236, true, ((mkRat (97823135331) 1000000000000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (120659) 125000))⟩,
    ⟨14, false, ((mkRat (11495303589) 31250000000))⟩,
    ⟨16, false, ((mkRat (14045793531) 25000000000))⟩,
    ⟨17, false, ((mkRat (120659) 125000))⟩,
    ⟨19, false, ((mkRat (102157510917) 125000000000))⟩,
    ⟨23, false, ((mkRat (44178853623) 250000000000))⟩,
    ⟨24, false, ((mkRat (185071) 250000))⟩,
    ⟨34, false, ((mkRat (964205184433) 1000000000000))⟩,
    ⟨35, false, ((mkRat (140409260639) 200000000000))⟩,
    ⟨37, false, ((mkRat (183182267347) 250000000000))⟩,
    ⟨38, false, ((mkRat (913853373937) 1000000000000))⟩,
    ⟨47, false, ((mkRat (410732305827) 500000000000))⟩,
    ⟨48, false, ((mkRat (319782696951) 500000000000))⟩,
    ⟨49, false, ((mkRat (719219238779) 1000000000000))⟩,
    ⟨57, false, ((mkRat (65430224941) 100000000000))⟩,
    ⟨59, false, ((mkRat (280952956191) 500000000000))⟩,
    ⟨123, false, ((mkRat (682094903191) 1000000000000))⟩,
    ⟨124, false, ((mkRat (557688207) 1250000000))⟩,
    ⟨127, false, ((mkRat (916550396743) 1000000000000))⟩,
    ⟨128, false, ((mkRat (108217670889) 125000000000))⟩,
    ⟨134, false, ((mkRat (27864960837) 62500000000))⟩,
    ⟨137, false, ((mkRat (178999) 250000))⟩,
    ⟨138, false, ((mkRat (39280583997) 50000000000))⟩,
    ⟨235, false, ((mkRat (505769207209) 1000000000000))⟩,
    ⟨248, false, ((mkRat (145553) 250000))⟩,
    ⟨348, false, ((mkRat (127465274243) 250000000000))⟩,
    ⟨12, true, ((mkRat (379241) 1000000))⟩,
    ⟨145, false, ((mkRat (3637) 20000))⟩,
    ⟨37, true, ((mkRat (426337) 1000000))⟩,
    ⟨146, false, ((mkRat (260151) 1000000))⟩,
    ⟨235, true, ((mkRat (283823) 1000000))⟩,
    ⟨69, true, ((mkRat (5859) 62500))⟩,
    ⟨135, true, ((mkRat (150939) 1000000))⟩,
    ⟨26, true, ((mkRat (20037) 125000))⟩,
    ⟨138, true, ((mkRat (41257) 100000))⟩,
    ⟨39, true, ((mkRat (73099) 250000))⟩,
    ⟨134, true, ((mkRat (63473) 250000))⟩,
    ⟨48, true, ((mkRat (364213) 1000000))⟩,
    ⟨147, true, ((mkRat (59919) 500000))⟩,
    ⟨178, true, ((mkRat (15389) 125000))⟩,
    ⟨36, true, ((mkRat (128567) 500000))⟩,
    ⟨236, true, ((mkRat (33819) 250000))⟩,
    ⟨489, true, ((mkRat (140013) 1000000))⟩,
    ⟨137, true, ((mkRat (175383) 500000))⟩,
    ⟨136, true, ((mkRat (94219) 500000))⟩,
    ⟨56, true, ((mkRat (74259) 500000))⟩,
    ⟨678, true, ((mkRat (128009) 1000000))⟩,
    ⟨135, true, ((mkRat (164117) 1000000))⟩,
    ⟨179, true, ((mkRat (184723) 1000000))⟩,
    ⟨139, true, ((mkRat (16563) 100000))⟩,
    ⟨456, true, ((mkRat (76763) 500000))⟩,
    ⟨569, true, ((mkRat (120519) 1000000))⟩,
    ⟨568, true, ((mkRat (94303) 500000))⟩,
    ⟨169, true, ((mkRat (34961) 200000))⟩,
    ⟨689, true, ((mkRat (29293) 250000))⟩,
    ⟨479, true, ((mkRat (78983) 500000))⟩,
    ⟨189, true, ((mkRat (109641) 500000))⟩,
    ⟨16, false, ((mkRat (5197) 10000))⟩,
    ⟨16, true, ((mkRat (167259) 500000))⟩,
    ⟨37, true, ((mkRat (119599) 250000))⟩,
    ⟨78, true, ((mkRat (314009) 1000000))⟩,
    ⟨123, true, ((mkRat (208357) 500000))⟩,
    ⟨137, true, ((mkRat (443353) 1000000))⟩,
    ⟨138, true, ((mkRat (59739) 125000))⟩,
    ⟨245, true, ((mkRat (169763) 500000))⟩,
    ⟨347, true, ((mkRat (171983) 500000))⟩,
    ⟨348, true, ((mkRat (326013) 1000000))⟩,
    ⟨368, true, ((mkRat (75793) 250000))⟩,
    ⟨46, true, ((mkRat (26779) 125000))⟩,
    ⟨36, false, ((mkRat (110579) 250000))⟩,
    ⟨167, true, ((mkRat (11679) 40000))⟩,
    ⟨169, true, ((mkRat (2411) 12500))⟩,
    ⟨346, true, ((mkRat (245091) 1000000))⟩,
    ⟨367, false, ((mkRat (474343) 1000000))⟩,
    ⟨467, true, ((mkRat (56107) 200000))⟩,
    ⟨468, true, ((mkRat (28337) 125000))⟩,
    ⟨678, true, ((mkRat (72083) 500000))⟩,
    ⟨357, true, ((mkRat (403079) 1000000))⟩,
    ⟨358, true, ((mkRat (9149) 20000))⟩,
    ⟨359, true, ((mkRat (161773) 1000000))⟩,
    ⟨35, false, ((mkRat (139791) 200000))⟩,
    ⟨135, true, ((mkRat (90127) 500000))⟩,
    ⟨157, true, ((mkRat (179051) 1000000))⟩,
    ⟨159, true, ((mkRat (79353) 500000))⟩,
    ⟨345, true, ((mkRat (366417) 1000000))⟩,
    ⟨457, true, ((mkRat (224701) 1000000))⟩,
    ⟨578, true, ((mkRat (2013) 12500))⟩,
    ⟨69, true, ((mkRat (99093) 1000000))⟩,
    ⟨369, true, ((mkRat (118049) 1000000))⟩,
    ⟨167, true, ((mkRat (30567) 100000))⟩,
    ⟨169, true, ((mkRat (231401) 1000000))⟩,
    ⟨467, true, ((mkRat (146339) 500000))⟩,
    ⟨146, true, ((mkRat (171079) 1000000))⟩,
    ⟨678, true, ((mkRat (152401) 1000000))⟩,
    ⟨46, false, ((mkRat (373503) 1000000))⟩,
    ⟨136, false, ((mkRat (344807) 1000000))⟩,
    ⟨167, false, ((mkRat (509461) 1000000))⟩,
    ⟨168, false, ((mkRat (485429) 1000000))⟩,
    ⟨236, true, ((mkRat (75153) 500000))⟩,
    ⟨36, false, ((mkRat (424809) 1000000))⟩,
    ⟨489, true, ((mkRat (164897) 1000000))⟩,
    ⟨589, true, ((mkRat (112279) 500000))⟩,
    ⟨35, false, ((mkRat (346009) 500000))⟩,
    ⟨17, true, ((mkRat (183297) 250000))⟩,
    ⟨16, false, ((mkRat (486767) 1000000))⟩,
    ⟨47, true, ((mkRat (59991) 100000))⟩,
    ⟨78, true, ((mkRat (338401) 1000000))⟩,
    ⟨89, true, ((mkRat (61853) 200000))⟩,
    ⟨123, true, ((mkRat (6746) 15625))⟩,
    ⟨348, true, ((mkRat (350897) 1000000))⟩,
    ⟨358, true, ((mkRat (479331) 1000000))⟩,
    ⟨367, true, ((mkRat (304049) 1000000))⟩,
    ⟨135, true, ((mkRat (3849) 20000))⟩,
    ⟨234, true, ((mkRat (324967) 1000000))⟩,
    ⟨346, true, ((mkRat (129157) 500000))⟩,
    ⟨134, true, ((mkRat (35657) 125000))⟩,
    ⟨48, true, ((mkRat (81841) 200000))⟩,
    ⟨147, true, ((mkRat (127803) 1000000))⟩,
    ⟨25, true, ((mkRat (110599) 500000))⟩,
    ⟨26, true, ((mkRat (196169) 1000000))⟩,
    ⟨56, true, ((mkRat (79789) 500000))⟩,
    ⟨69, true, ((mkRat (51653) 500000))⟩,
    ⟨236, true, ((mkRat (159707) 1000000))⟩,
    ⟨178, true, ((mkRat (138271) 1000000))⟩,
    ⟨136, true, ((mkRat (199563) 1000000))⟩,
    ⟨138, true, ((mkRat (249531) 500000))⟩,
    ⟨157, true, ((mkRat (8537) 40000))⟩,
    ⟨167, true, ((mkRat (16419) 50000))⟩,
    ⟨678, true, ((mkRat (5127) 31250))⟩,
    ⟨179, true, ((mkRat (49007) 250000))⟩,
    ⟨456, true, ((mkRat (8081) 50000))⟩,
    ⟨568, true, ((mkRat (213871) 1000000))⟩,
    ⟨689, true, ((mkRat (37653) 250000))⟩,
    ⟨479, true, ((mkRat (84931) 500000))⟩,
    ⟨189, true, ((mkRat (64611) 250000))⟩,
    ⟨12, true, ((mkRat (203599) 500000))⟩,
    ⟨16, true, ((mkRat (172789) 500000))⟩,
    ⟨17, true, ((mkRat (383479) 500000))⟩,
    ⟨16, false, ((mkRat (241277) 500000))⟩,
    ⟨24, true, ((mkRat (503401) 1000000))⟩,
    ⟨35, true, ((mkRat (31857) 62500))⟩,
    ⟨38, true, ((mkRat (694661) 1000000))⟩,
    ⟨78, true, ((mkRat (21879) 62500))⟩,
    ⟨89, true, ((mkRat (173459) 500000))⟩,
    ⟨123, true, ((mkRat (45227) 100000))⟩,
    ⟨137, true, ((mkRat (227329) 500000))⟩,
    ⟨138, true, ((mkRat (258537) 500000))⟩,
    ⟨347, true, ((mkRat (177931) 500000))⟩,
    ⟨368, true, ((mkRat (361661) 1000000))⟩,
    ⟨46, true, ((mkRat (44263) 200000))⟩,
    ⟨57, false, ((mkRat (633731) 1000000))⟩,
    ⟨36, false, ((mkRat (420131) 1000000))⟩,
    ⟨346, true, ((mkRat (263923) 1000000))⟩,
    ⟨367, false, ((mkRat (465947) 1000000))⟩,
    ⟨467, true, ((mkRat (61411) 200000))⟩,
    ⟨468, true, ((mkRat (250703) 1000000))⟩,
    ⟨25, true, ((mkRat (115109) 500000))⟩,
    ⟨357, true, ((mkRat (205909) 500000))⟩,
    ⟨358, true, ((mkRat (23991) 50000))⟩,
    ⟨35, false, ((mkRat (674179) 1000000))⟩,
    ⟨159, true, ((mkRat (178347) 1000000))⟩,
    ⟨345, true, ((mkRat (79061) 200000))⟩,
    ⟨359, true, ((mkRat (20923) 125000))⟩,
    ⟨457, true, ((mkRat (50667) 200000))⟩,
    ⟨458, true, ((mkRat (184333) 1000000))⟩,
    ⟨567, false, ((mkRat (295167) 1000000))⟩,
    ⟨578, true, ((mkRat (184059) 1000000))⟩,
    ⟨346, false, ((mkRat (88333) 200000))⟩,
    ⟨678, true, ((mkRat (42877) 250000))⟩,
    ⟨167, true, ((mkRat (173441) 500000))⟩,
    ⟨169, true, ((mkRat (121683) 500000))⟩,
    ⟨467, true, ((mkRat (325411) 1000000))⟩,
    ⟨468, true, ((mkRat (127389) 500000))⟩,
    ⟨146, true, ((mkRat (7447) 40000))⟩,
    ⟨489, true, ((mkRat (174851) 1000000))⟩,
    ⟨136, false, ((mkRat (338269) 1000000))⟩,
    ⟨167, false, ((mkRat (507801) 1000000))⟩,
    ⟨236, true, ((mkRat (81007) 500000))⟩,
    ⟨39, true, ((mkRat (292517) 1000000))⟩,
    ⟨569, true, ((mkRat (127563) 1000000))⟩,
    ⟨489, true, ((mkRat (44191) 250000))⟩,
    ⟨589, true, ((mkRat (249041) 1000000))⟩,
    ⟨12, true, ((mkRat (208109) 500000))⟩,
    ⟨17, true, ((mkRat (39273) 50000))⟩,
    ⟨16, false, ((mkRat (470589) 1000000))⟩,
    ⟨37, true, ((mkRat (478517) 1000000))⟩,
    ⟨38, true, ((mkRat (146487) 200000))⟩,
    ⟨47, true, ((mkRat (319863) 500000))⟩,
    ⟨78, true, ((mkRat (89377) 250000))⟩,
    ⟨123, true, ((mkRat (454577) 1000000))⟩,
    ⟨124, true, ((mkRat (14887) 40000))⟩,
    ⟨348, true, ((mkRat (90691) 250000))⟩,
    ⟨358, true, ((mkRat (20377) 40000))⟩,
    ⟨135, true, ((mkRat (12579) 62500))⟩,
    ⟨234, true, ((mkRat (346469) 1000000))⟩,
    ⟨238, true, ((mkRat (100551) 500000))⟩,
    ⟨138, true, ((mkRat (524767) 1000000))⟩,
    ⟨39, true, ((mkRat (299407) 1000000))⟩,
    ⟨239, true, ((mkRat (49939) 500000))⟩,
    ⟨134, true, ((mkRat (290433) 1000000))⟩,
    ⟨48, true, ((mkRat (52079) 125000))⟩,
    ⟨147, true, ((mkRat (133593) 1000000))⟩,
    ⟨26, true, ((mkRat (40531) 200000))⟩,
    ⟨56, true, ((mkRat (165703) 1000000))⟩,
    ⟨69, true, ((mkRat (5393) 50000))⟩,
    ⟨267, true, ((mkRat (120167) 500000))⟩,
    ⟨236, true, ((mkRat (171521) 1000000))⟩,
    ⟨178, true, ((mkRat (18383) 125000))⟩,
    ⟨489, true, ((mkRat (11257) 62500))⟩,
    ⟨58, true, ((mkRat (145729) 500000))⟩,
    ⟨46, true, ((mkRat (112197) 500000))⟩,
    ⟨136, true, ((mkRat (13439) 62500))⟩,
    ⟨138, true, ((mkRat (10577) 20000))⟩,
    ⟨128, true, ((mkRat (63573) 100000))⟩,
    ⟨158, true, ((mkRat (963) 5000))⟩,
    ⟨167, true, ((mkRat (362601) 1000000))⟩,
    ⟨168, true, ((mkRat (5693) 15625))⟩,
    ⟨268, true, ((mkRat (55441) 250000))⟩,
    ⟨678, true, ((mkRat (88199) 500000))⟩,
    ⟨179, true, ((mkRat (204379) 1000000))⟩,
    ⟨139, true, ((mkRat (22119) 125000))⟩,
    ⟨456, true, ((mkRat (82159) 500000))⟩,
    ⟨689, true, ((mkRat (161259) 1000000))⟩,
    ⟨479, true, ((mkRat (6873) 40000))⟩,
    ⟨579, true, ((mkRat (77009) 500000))⟩,
    ⟨16, true, ((mkRat (351703) 1000000))⟩,
    ⟨18, true, ((mkRat (288529) 500000))⟩,
    ⟨17, true, ((mkRat (100913) 125000))⟩,
    ⟨16, false, ((mkRat (93207) 200000))⟩,
    ⟨19, true, ((mkRat (702929) 1000000))⟩,
    ⟨38, true, ((mkRat (29573) 40000))⟩,
    ⟨47, true, ((mkRat (128561) 200000))⟩,
    ⟨59, true, ((mkRat (200563) 500000))⟩,
    ⟨78, true, ((mkRat (181199) 500000))⟩,
    ⟨89, true, ((mkRat (362119) 1000000))⟩,
    ⟨123, true, ((mkRat (95909) 200000))⟩,
    ⟨128, true, ((mkRat (169779) 250000))⟩,
    ⟨137, true, ((mkRat (474331) 1000000))⟩,
    ⟨347, true, ((mkRat (14313) 40000))⟩,
    ⟨348, true, ((mkRat (11441) 31250))⟩,
    ⟨368, true, ((mkRat (93077) 250000))⟩,
    ⟨46, true, ((mkRat (225237) 1000000))⟩,
    ⟨36, false, ((mkRat (79709) 200000))⟩,
    ⟨346, true, ((mkRat (139931) 500000))⟩,
    ⟨467, true, ((mkRat (13149) 40000))⟩,
    ⟨35, false, ((mkRat (659553) 1000000))⟩,
    ⟨157, true, ((mkRat (233461) 1000000))⟩,
    ⟨159, true, ((mkRat (94419) 500000))⟩,
    ⟨345, true, ((mkRat (204587) 500000))⟩,
    ⟨359, true, ((mkRat (175183) 1000000))⟩,
    ⟨457, true, ((mkRat (68537) 250000))⟩,
    ⟨567, false, ((mkRat (143287) 500000))⟩,
    ⟨346, false, ((mkRat (432573) 1000000))⟩,
    ⟨57, false, ((mkRat (621809) 1000000))⟩,
    ⟨678, true, ((mkRat (180357) 1000000))⟩,
    ⟨369, true, ((mkRat (121023) 1000000))⟩,
    ⟨167, true, ((mkRat (37489) 100000))⟩,
    ⟨169, true, ((mkRat (255751) 1000000))⟩,
    ⟨467, true, ((mkRat (21697) 62500))⟩,
    ⟨146, true, ((mkRat (188869) 1000000))⟩,
    ⟨489, true, ((mkRat (187473) 1000000))⟩,
    ⟨136, false, ((mkRat (33719) 100000))⟩,
    ⟨167, false, ((mkRat (253297) 500000))⟩,
    ⟨236, true, ((mkRat (86091) 500000))⟩,
    ⟨39, true, ((mkRat (37583) 125000))⟩,
    ⟨13, true, ((mkRat (823861) 1000000))⟩,
    ⟨17, true, ((mkRat (819593) 1000000))⟩,
    ⟨19, true, ((mkRat (357657) 500000))⟩,
    ⟨16, false, ((mkRat (9073) 20000))⟩,
    ⟨37, true, ((mkRat (60833) 125000))⟩,
    ⟨38, true, ((mkRat (755783) 1000000))⟩,
    ⟨47, true, ((mkRat (665389) 1000000))⟩,
    ⟨78, true, ((mkRat (366357) 1000000))⟩,
    ⟨123, true, ((mkRat (240103) 500000))⟩,
    ⟨124, true, ((mkRat (374869) 1000000))⟩,
    ⟨127, true, ((mkRat (11066) 15625))⟩,
    ⟨348, true, ((mkRat (373473) 1000000))⟩,
    ⟨357, true, ((mkRat (422201) 1000000))⟩,
    ⟨367, true, ((mkRat (307023) 1000000))⟩,
    ⟨145, true, ((mkRat (47957) 500000))⟩,
    ⟨157, true, ((mkRat (244873) 1000000))⟩,
    ⟨147, true, ((mkRat (69879) 500000))⟩,
    ⟨234, true, ((mkRat (74121) 200000))⟩,
    ⟨238, true, ((mkRat (58041) 250000))⟩,
    ⟨39, true, ((mkRat (151833) 500000))⟩,
    ⟨239, true, ((mkRat (54973) 500000))⟩,
    ⟨48, true, ((mkRat (423333) 1000000))⟩,
    ⟨134, true, ((mkRat (149833) 500000))⟩,
    ⟨135, true, ((mkRat (216481) 1000000))⟩,
    ⟨26, true, ((mkRat (206247) 1000000))⟩,
    ⟨56, true, ((mkRat (83961) 500000))⟩,
    ⟨69, true, ((mkRat (22303) 200000))⟩,
    ⟨267, true, ((mkRat (129059) 500000))⟩,
    ⟨236, true, ((mkRat (183401) 1000000))⟩,
    ⟨178, true, ((mkRat (155117) 1000000))⟩,
    ⟨489, true, ((mkRat (191071) 1000000))⟩,
    ⟨36, true, ((mkRat (258177) 1000000))⟩,
    ⟨46, true, ((mkRat (233233) 1000000))⟩,
    ⟨136, true, ((mkRat (113873) 500000))⟩,
    ⟨138, true, ((mkRat (561589) 1000000))⟩,
    ⟨167, true, ((mkRat (383013) 1000000))⟩,
    ⟨168, true, ((mkRat (192131) 500000))⟩,
    ⟨268, true, ((mkRat (116653) 500000))⟩,
    ⟨179, true, ((mkRat (213353) 1000000))⟩,
    ⟨139, true, ((mkRat (185921) 1000000))⟩,
    ⟨456, true, ((mkRat (2603) 15625))⟩,
    ⟨569, true, ((mkRat (130517) 1000000))⟩,
    ⟨689, true, ((mkRat (21323) 125000))⟩,
    ⟨479, true, ((mkRat (173597) 1000000))⟩,
    ⟨579, true, ((mkRat (161107) 1000000))⟩,
    ⟨13, true, ((mkRat (418813) 500000))⟩,
    ⟨14, true, ((mkRat (140957) 500000))⟩,
    ⟨16, true, ((mkRat (176961) 500000))⟩,
    ⟨17, true, ((mkRat (165987) 200000))⟩,
    ⟨16, false, ((mkRat (89999) 200000))⟩,
    ⟨19, true, ((mkRat (180297) 250000))⟩,
    ⟨24, true, ((mkRat (1664) 3125))⟩,
    ⟨35, true, ((mkRat (519099) 1000000))⟩,
    ⟨37, true, ((mkRat (244833) 500000))⟩,
    ⟨38, true, ((mkRat (151757) 200000))⟩,
    ⟨47, true, ((mkRat (134677) 200000))⟩,
    ⟨59, true, ((mkRat (204977) 500000))⟩,
    ⟨89, true, ((mkRat (375099) 1000000))⟩,
    ⟨123, true, ((mkRat (504147) 1000000))⟩,
    ⟨128, true, ((mkRat (88821) 125000))⟩,
    ⟨137, true, ((mkRat (246137) 500000))⟩,
    ⟨347, true, ((mkRat (359597) 1000000))⟩,
    ⟨348, true, ((mkRat (377071) 1000000))⟩,
    ⟨368, true, ((mkRat (384607) 1000000))⟩,
    ⟨45, false, ((mkRat (162331) 1000000))⟩,
    ⟨36, false, ((mkRat (95901) 250000))⟩,
    ⟨346, true, ((mkRat (147313) 500000))⟩,
    ⟨369, true, ((mkRat (60687) 500000))⟩,
    ⟨35, false, ((mkRat (10087) 15625))⟩,
    ⟨145, true, ((mkRat (6081) 62500))⟩,
    ⟨157, true, ((mkRat (125339) 500000))⟩,
    ⟨159, true, ((mkRat (100951) 500000))⟩,
    ⟨345, true, ((mkRat (84697) 200000))⟩,
    ⟨359, true, ((mkRat (91567) 500000))⟩,
    ⟨457, true, ((mkRat (36613) 125000))⟩,
    ⟨567, false, ((mkRat (13899) 50000))⟩,
    ⟨36, true, ((mkRat (3253) 12500))⟩,
    ⟨346, false, ((mkRat (107221) 250000))⟩,
    ⟨368, false, ((mkRat (53233) 100000))⟩,
    ⟨57, false, ((mkRat (606379) 1000000))⟩,
    ⟨136, false, ((mkRat (335027) 1000000))⟩,
    ⟨167, true, ((mkRat (49621) 125000))⟩,
    ⟨169, true, ((mkRat (269473) 1000000))⟩,
    ⟨346, true, ((mkRat (75417) 250000))⟩,
    ⟨467, true, ((mkRat (365063) 1000000))⟩,
    ⟨146, true, ((mkRat (96769) 500000))⟩,
    ⟨489, true, ((mkRat (197853) 1000000))⟩,
    ⟨36, true, ((mkRat (261047) 1000000))⟩,
    ⟨167, false, ((mkRat (505309) 1000000))⟩,
    ⟨39, true, ((mkRat (304213) 1000000))⟩,
    ⟨369, true, ((mkRat (62589) 500000))⟩,
    ⟨13, true, ((mkRat (168543) 200000))⟩,
    ⟨14, true, ((mkRat (8853) 31250))⟩,
    ⟨17, true, ((mkRat (84389) 100000))⟩,
    ⟨19, true, ((mkRat (73491) 100000))⟩,
    ⟨16, false, ((mkRat (436273) 1000000))⟩,
    ⟨35, true, ((mkRat (521969) 1000000))⟩,
    ⟨37, true, ((mkRat (490213) 1000000))⟩,
    ⟨38, true, ((mkRat (96539) 125000))⟩,
    ⟨47, true, ((mkRat (21603) 31250))⟩,
    ⟨124, true, ((mkRat (189769) 500000))⟩,
    ⟨127, true, ((mkRat (374043) 500000))⟩,
    ⟨348, true, ((mkRat (383853) 1000000))⟩,
    ⟨357, true, ((mkRat (437241) 1000000))⟩,
    ⟨367, true, ((mkRat (155589) 500000))⟩,
    ⟨25, true, ((mkRat (32313) 125000))⟩,
    ⟨145, true, ((mkRat (50823) 500000))⟩,
    ⟨157, true, ((mkRat (4133) 15625))⟩,
    ⟨147, true, ((mkRat (148363) 1000000))⟩,
    ⟨234, true, ((mkRat (393151) 1000000))⟩,
    ⟨238, true, ((mkRat (129771) 500000))⟩,
    ⟨39, true, ((mkRat (306681) 1000000))⟩,
    ⟨239, true, ((mkRat (121103) 1000000))⟩,
    ⟨48, true, ((mkRat (433527) 1000000))⟩,
    ⟨134, true, ((mkRat (31303) 100000))⟩,
    ⟨135, true, ((mkRat (9391) 40000))⟩,
    ⟨56, true, ((mkRat (42677) 250000))⟩,
    ⟨69, true, ((mkRat (114733) 1000000))⟩,
    ⟨267, true, ((mkRat (136207) 500000))⟩,
    ⟨236, true, ((mkRat (48811) 250000))⟩,
    ⟨489, true, ((mkRat (100837) 500000))⟩,
    ⟨369, true, ((mkRat (63611) 500000))⟩,
    ⟨36, true, ((mkRat (262107) 1000000))⟩,
    ⟨46, true, ((mkRat (241011) 1000000))⟩,
    ⟨136, true, ((mkRat (240617) 1000000))⟩,
    ⟨138, true, ((mkRat (595139) 1000000))⟩,
    ⟨689, true, ((mkRat (182153) 1000000))⟩,
    ⟨167, true, ((mkRat (402903) 1000000))⟩,
    ⟨179, true, ((mkRat (221439) 1000000))⟩,
    ⟨139, true, ((mkRat (193473) 1000000))⟩,
    ⟨456, true, ((mkRat (85117) 500000))⟩,
    ⟨479, true, ((mkRat (175691) 1000000))⟩,
    ⟨579, true, ((mkRat (4171) 25000))⟩,
    ⟨189, true, ((mkRat (325363) 1000000))⟩,
    ⟨12, true, ((mkRat (55563) 125000))⟩,
    ⟨13, true, ((mkRat (428323) 500000))⟩,
    ⟨14, true, ((mkRat (143823) 500000))⟩,
    ⟨16, true, ((mkRat (89177) 250000))⟩,
    ⟨17, true, ((mkRat (852611) 1000000))⟩,
    ⟨18, false, ((mkRat (414351) 500000))⟩,
    ⟨16, false, ((mkRat (86611) 200000))⟩,
    ⟨19, true, ((mkRat (370457) 500000))⟩,
    ⟨37, true, ((mkRat (492681) 1000000))⟩,
    ⟨38, true, ((mkRat (38739) 50000))⟩,
    ⟨47, true, ((mkRat (349537) 500000))⟩,
    ⟨89, true, ((mkRat (194943) 500000))⟩,
    ⟨123, true, ((mkRat (528861) 1000000))⟩,
    ⟨138, false, ((mkRat (388571) 500000))⟩,
    ⟨137, true, ((mkRat (63489) 125000))⟩,
    ⟨138, true, ((mkRat (152959) 250000))⟩,
    ⟨347, true, ((mkRat (361691) 1000000))⟩,
    ⟨348, true, ((mkRat (193837) 500000))⟩,
    ⟨368, true, ((mkRat (3219) 8000))⟩,
    ⟨36, false, ((mkRat (367947) 1000000))⟩,
    ⟨346, true, ((mkRat (77899) 250000))⟩,
    ⟨369, true, ((mkRat (64491) 500000))⟩,
    ⟨35, false, ((mkRat (6297) 10000))⟩,
    ⟨58, false, ((mkRat (452797) 1000000))⟩,
    ⟨145, true, ((mkRat (20667) 200000))⟩,
    ⟨157, true, ((mkRat (2157) 8000))⟩,
    ⟨159, true, ((mkRat (216983) 1000000))⟩,
    ⟨345, true, ((mkRat (220231) 500000))⟩,
    ⟨359, true, ((mkRat (38513) 200000))⟩,
    ⟨457, true, ((mkRat (313167) 1000000))⟩,
    ⟨567, false, ((mkRat (16769) 62500))⟩,
    ⟨36, true, ((mkRat (1323) 5000))⟩,
    ⟨368, false, ((mkRat (16519) 31250))⟩,
    ⟨136, false, ((mkRat (64801) 200000))⟩,
    ⟨36, false, ((mkRat (45749) 125000))⟩,
    ⟨167, true, ((mkRat (105081) 250000))⟩,
    ⟨169, true, ((mkRat (284203) 1000000))⟩,
    ⟨346, true, ((mkRat (39917) 125000))⟩,
    ⟨467, true, ((mkRat (76663) 200000))⟩,
    ⟨146, true, ((mkRat (40219) 200000))⟩,
    ⟨489, true, ((mkRat (41903) 200000))⟩,
    ⟨36, true, ((mkRat (66253) 250000))⟩,
    ⟨167, false, ((mkRat (100703) 200000))⟩,
    ⟨19, false, ((mkRat (815759) 1000000))⟩,
    ⟨59, false, ((mkRat (19967) 40000))⟩,
    ⟨39, true, ((mkRat (307131) 1000000))⟩,
    ⟨369, true, ((mkRat (131641) 1000000))⟩,
    ⟨13, true, ((mkRat (862337) 1000000))⟩,
    ⟨14, true, ((mkRat (57867) 200000))⟩,
    ⟨17, true, ((mkRat (54377) 62500))⟩,
    ⟨19, true, ((mkRat (188911) 250000))⟩,
    ⟨16, false, ((mkRat (416823) 1000000))⟩,
    ⟨35, true, ((mkRat (6609) 12500))⟩,
    ⟨37, true, ((mkRat (493131) 1000000))⟩,
    ⟨38, true, ((mkRat (790017) 1000000))⟩,
    ⟨47, true, ((mkRat (358663) 500000))⟩,
    ⟨124, true, ((mkRat (77419) 200000))⟩,
    ⟨348, true, ((mkRat (79103) 200000))⟩,
    ⟨357, true, ((mkRat (90481) 200000))⟩,
    ⟨367, true, ((mkRat (317641) 1000000))⟩,
    ⟨36, true, ((mkRat (132657) 500000))⟩,
    ⟨145, true, ((mkRat (54711) 500000))⟩,
    ⟨157, true, ((mkRat (287899) 1000000))⟩,
    ⟨134, true, ((mkRat (165189) 500000))⟩,
    ⟨238, true, ((mkRat (290567) 1000000))⟩,
    ⟨138, true, ((mkRat (312211) 500000))⟩,
    ⟨39, true, ((mkRat (30991) 100000))⟩,
    ⟨239, true, ((mkRat (67813) 500000))⟩,
    ⟨48, true, ((mkRat (89259) 200000))⟩,
    ⟨135, true, ((mkRat (51321) 200000))⟩,
    ⟨56, true, ((mkRat (8927) 50000))⟩,
    ⟨36, true, ((mkRat (26947) 100000))⟩,
    ⟨69, true, ((mkRat (118377) 1000000))⟩,
    ⟨369, true, ((mkRat (27209) 200000))⟩,
    ⟨58, true, ((mkRat (161521) 500000))⟩,
    ⟨46, true, ((mkRat (63331) 250000))⟩,
    ⟨489, true, ((mkRat (26991) 125000))⟩,
    ⟨138, true, ((mkRat (126943) 200000))⟩,
    ⟨136, true, ((mkRat (259373) 1000000))⟩,
    ⟨128, true, ((mkRat (744289) 1000000))⟩,
    ⟨689, true, ((mkRat (201243) 1000000))⟩,
    ⟨158, true, ((mkRat (9863) 40000))⟩,
    ⟨167, true, ((mkRat (429617) 1000000))⟩,
    ⟨179, true, ((mkRat (59313) 250000))⟩,
    ⟨139, true, ((mkRat (101193) 500000))⟩,
    ⟨569, true, ((mkRat (28019) 200000))⟩,
    ⟨189, true, ((mkRat (354613) 1000000))⟩,
    ⟨13, true, ((mkRat (885551) 1000000))⟩,
    ⟨16, true, ((mkRat (18227) 50000))⟩,
    ⟨18, true, ((mkRat (662617) 1000000))⟩,
    ⟨17, true, ((mkRat (887157) 1000000))⟩,
    ⟨18, false, ((mkRat (202313) 250000))⟩,
    ⟨16, false, ((mkRat (413179) 1000000))⟩,
    ⟨19, true, ((mkRat (9589) 12500))⟩,
    ⟨37, true, ((mkRat (49591) 100000))⟩,
    ⟨38, true, ((mkRat (198199) 250000))⟩,
    ⟨59, true, ((mkRat (109253) 250000))⟩,
    ⟨89, true, ((mkRat (20631) 50000))⟩,
    ⟨138, false, ((mkRat (94333) 125000))⟩,
    ⟨137, true, ((mkRat (266319) 500000))⟩,
    ⟨138, true, ((mkRat (649999) 1000000))⟩,
    ⟨368, true, ((mkRat (26893) 62500))⟩,
    ⟨36, false, ((mkRat (341359) 1000000))⟩,
    ⟨167, true, ((mkRat (27471) 62500))⟩,
    ⟨35, false, ((mkRat (151893) 250000))⟩,
    ⟨58, false, ((mkRat (21201) 50000))⟩,
    ⟨159, true, ((mkRat (59159) 250000))⟩,
    ⟨567, false, ((mkRat (63979) 250000))⟩,
    ⟨36, true, ((mkRat (136301) 500000))⟩,
    ⟨136, false, ((mkRat (60681) 200000))⟩,
    ⟨169, true, ((mkRat (60839) 200000))⟩,
    ⟨169, false, ((mkRat (39593) 125000))⟩,
    ⟨189, true, ((mkRat (360917) 1000000))⟩,
    ⟨19, false, ((mkRat (804477) 1000000))⟩,
    ⟨39, true, ((mkRat (321741) 1000000))⟩,
    ⟨59, false, ((mkRat (472013) 1000000))⟩,
    ⟨369, true, ((mkRat (73679) 500000))⟩,
    ⟨13, true, ((mkRat (179303) 200000))⟩,
    ⟨159, false, ((mkRat (54893) 200000))⟩,
    ⟨19, true, ((mkRat (98389) 125000))⟩,
    ⟨37, true, ((mkRat (507741) 1000000))⟩,
    ⟨56, false, ((mkRat (213541) 1000000))⟩,
    ⟨367, true, ((mkRat (166679) 500000))⟩,
    ⟨36, true, ((mkRat (139063) 500000))⟩,
    ⟨136, false, ((mkRat (147353) 500000))⟩,
    ⟨16, true, ((mkRat (369779) 1000000))⟩,
    ⟨136, true, ((mkRat (282171) 1000000))⟩,
    ⟨36, false, ((mkRat (76727) 250000))⟩,
    ⟨167, true, ((mkRat (487151) 1000000))⟩,
    ⟨136, true, ((mkRat (298173) 1000000))⟩]
theorem bittt_node_rmppppmpmpEndRecords_eq : bittt_node_rmppppmpmpEndRecords = bittt_node_rmppppmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppmpmpEndArea0_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea1_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea2_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea3_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea4_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea5_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea6_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea7_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea8_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea9_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea10_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea11_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea12_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea13_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea14_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea15_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea16_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea17_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea18_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea19_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea20_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea21_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea22_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea23_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea24_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea25_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea26_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea27_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea28_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea29_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea30_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea31_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea32_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea33_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea34_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea35_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea36_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea37_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea38_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea39_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea40_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea41_checked :
    bittt_node_rmppppmpmpEnd.area.checkSlice .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 bittt_node_rmppppmpmpEndRecords (492,11) = true := by
  decide +kernel

theorem bittt_node_rmppppmpmpEndArea_checked :
    bittt_node_rmppppmpmpEnd.area.check .bittt bittt_node_rmppppmpmpEndInput bittt_node_rmppppmpmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 11)] bittt_node_rmppppmpmpEndRecords_eq (by decide +kernel) bittt_node_rmppppmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmpmpEndArea0_checked, bittt_node_rmppppmpmpEndArea1_checked, bittt_node_rmppppmpmpEndArea2_checked, bittt_node_rmppppmpmpEndArea3_checked, bittt_node_rmppppmpmpEndArea4_checked, bittt_node_rmppppmpmpEndArea5_checked, bittt_node_rmppppmpmpEndArea6_checked, bittt_node_rmppppmpmpEndArea7_checked, bittt_node_rmppppmpmpEndArea8_checked, bittt_node_rmppppmpmpEndArea9_checked, bittt_node_rmppppmpmpEndArea10_checked, bittt_node_rmppppmpmpEndArea11_checked, bittt_node_rmppppmpmpEndArea12_checked, bittt_node_rmppppmpmpEndArea13_checked, bittt_node_rmppppmpmpEndArea14_checked, bittt_node_rmppppmpmpEndArea15_checked, bittt_node_rmppppmpmpEndArea16_checked, bittt_node_rmppppmpmpEndArea17_checked, bittt_node_rmppppmpmpEndArea18_checked, bittt_node_rmppppmpmpEndArea19_checked, bittt_node_rmppppmpmpEndArea20_checked, bittt_node_rmppppmpmpEndArea21_checked, bittt_node_rmppppmpmpEndArea22_checked, bittt_node_rmppppmpmpEndArea23_checked, bittt_node_rmppppmpmpEndArea24_checked, bittt_node_rmppppmpmpEndArea25_checked, bittt_node_rmppppmpmpEndArea26_checked, bittt_node_rmppppmpmpEndArea27_checked, bittt_node_rmppppmpmpEndArea28_checked, bittt_node_rmppppmpmpEndArea29_checked, bittt_node_rmppppmpmpEndArea30_checked, bittt_node_rmppppmpmpEndArea31_checked, bittt_node_rmppppmpmpEndArea32_checked, bittt_node_rmppppmpmpEndArea33_checked, bittt_node_rmppppmpmpEndArea34_checked, bittt_node_rmppppmpmpEndArea35_checked, bittt_node_rmppppmpmpEndArea36_checked, bittt_node_rmppppmpmpEndArea37_checked, bittt_node_rmppppmpmpEndArea38_checked, bittt_node_rmppppmpmpEndArea39_checked, bittt_node_rmppppmpmpEndArea40_checked, bittt_node_rmppppmpmpEndArea41_checked]

theorem bittt_node_rmppppmpmpEnd_checked : bittt_node_rmppppmpmpEnd.check .bittt bittt_node_rmppppmpmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmppppmpmpEndSigns_checked bittt_node_rmppppmpmpEndArea_checked
  rw [← bittt_node_rmppppmpmpEndRecords_eq]
  decide +kernel

def bittt_node_rmppppmpmp : Branch :=
  .area bittt_node_rmppppmpmpEnd

theorem bittt_node_rmppppmpmp_checked : bittt_node_rmppppmpmp.check .bittt [((mkRat (818857) 1000000), (mkRat (120659) 125000)), ((mkRat (389751) 1000000), (mkRat (185071) 250000)), ((mkRat (124269) 1000000), (mkRat (238713) 1000000)), ((mkRat (288043) 1000000), (mkRat (95271) 250000)), ((mkRat (19269) 200000), (mkRat (179679) 1000000)), ((mkRat (495807) 1000000), (mkRat (714019) 1000000)), ((mkRat (67097) 200000), (mkRat (116409) 200000)), ((mkRat (15047) 50000), (mkRat (512907) 1000000)), ((mkRat (216337) 250000), 1), ((mkRat (309911) 500000), (mkRat (168053) 200000)), ((mkRat (693227) 1000000), (mkRat (174051) 200000)), ((mkRat (400443) 500000), 1), ((mkRat (89871) 125000), (mkRat (846663) 1000000)), ((mkRat (442447) 1000000), (mkRat (130641) 200000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmppppmpmpEnd.check .bittt bittt_node_rmppppmpmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmppppmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
