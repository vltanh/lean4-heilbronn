module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmmm in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 2, 7) 6), [31, 20, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (361039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 25, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [8, 3, 1, 13, 33], ⟨areaIndex (0, 1, 6), true, ((mkRat (127439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [7, 14, 11, 12, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (84581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [21, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [21, 2, 16, 7, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (75817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [47, 12, 26, 7, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (159199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [47, 46, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (30241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [50, 12, 28, 7, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (185007) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [29, 7, 28, 9, 27, 10, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (346411) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [9, 28, 23, 51, 10, 27, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (125041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [53, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (38603) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [30, 15, 8, 45, 2, 32], ⟨areaIndex (0, 4, 6), false, ((mkRat (790353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 8, 45, 7, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (10581) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 3, true⟩, [31, 20, 13, 5, 4, 33], ⟨areaIndex (0, 3, 6), false, ((mkRat (41927) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [34, 25, 14, 52, 7, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (426663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 56, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (74001) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 4, 8, false⟩, [38, 56, 19, 17, 39, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (305487) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [42, 29, 28, 27, 7, 9, 10], ⟨areaIndex (0, 3, 9), true, ((mkRat (94881) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (509) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 8) false), ((mkRat (259889) 1000000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1798281) 1000000)⟩, [7, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (666827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [7, 13, 8, 62, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (70511) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [49, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (186357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [49, 2, 16, 7, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (78253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 54, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (149739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [66, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (166761) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [66, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (335739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 8, 59, 7, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (106279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 69, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (148051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [68, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (95727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [68, 2, 16, 7, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (3173) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [71, 67, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (156219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [73, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (170001) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [73, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (342219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 8, 70, 7, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (53243) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 76, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (148073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [75, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (96679) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [75, 2, 16, 7, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (39863) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [78, 74, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (1977) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [80, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (341943) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [80, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (2151) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 8, 77, 7, 79], ⟨areaIndex (3, 4, 6), true, ((mkRat (106563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 83, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (148081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [82, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (193929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [82, 2, 16, 7, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (39923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [85, 81, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (158747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [87, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (34253) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [87, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (344747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 8, 84, 7, 86], ⟨areaIndex (3, 4, 6), true, ((mkRat (53293) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 90, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (37021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [89, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (194101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [92, 88, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (39731) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [93, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (342707) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [93, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (86231) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [95, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (194153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [96, 94, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (79489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [97, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (342761) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [97, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (172489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [99, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (194169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [99, 2, 16, 7, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (159793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [100, 98, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (31799) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [99, 7, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (342761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [102, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (171389) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [102, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (68999) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 8, 91, 7, 101], ⟨areaIndex (3, 4, 6), true, ((mkRat (26649) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 106, 19, 17, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (29617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [105, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (97087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [108, 104, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (159) 1000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 29, 103, 24, 10, 27, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (142797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [109, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (342783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [110, 14, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (235797) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [109, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (69) 200))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [32, 106, 63, 8, 112, 23, 26], ⟨areaIndex (6, 7, 8), true, ((mkRat (75619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [113, 9, 23, 7, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (7767) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [115, 111, 27, 7, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (159001) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [113, 7, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (342783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [116, 7, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (5356) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [116, 25, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (345001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 8, false⟩, [32, 106, 63, 8, 34, 117], ⟨areaIndex (0, 6, 8), false, ((mkRat (29029) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [33, 22, 13, 8, 117, 119, 26], ⟨areaIndex (4, 6, 8), true, ((mkRat (3771) 12500))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 6 (0, 2, 7) true, [((mkRat (-279) 1000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 43 (0, 2, 6) true, [((mkRat (361039) 1000000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 22 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 121 (4, 6, 8) true, [((mkRat (-3771) 12500), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 107 (0, 1, 6) false, [((mkRat (-29617) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 24 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 116 (3, 4, 9) false, [((mkRat (-1159001) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 13 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 19 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 57 (0, 3, 6) true, [((mkRat (41927) 125000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 61 (0, 3, 9) true, [((mkRat (-94881) 200000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (2927) 5000)), ⟨.record 23, (mkRat (93) 1000)⟩, ⟨.record 26, (mkRat (279) 1000)⟩, ⟨.record 117, (mkRat (342783) 1000000)⟩, ⟨.record 9, (mkRat (279) 1000)⟩, ⟨.record 40, (mkRat (11500019431) 25000000000)⟩, ⟨.record 7, (mkRat (189421607373) 200000000000)⟩, ⟨.record 35, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 32, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-8048569) 4000000), []), ((mkRat (8048569) 4000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-8048569) 4000000), [3, 9]), ((mkRat (8048569) 4000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (2641) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 9, (mkRat (279) 1000)⟩, ⟨.record 24, (mkRat (93) 1000)⟩, ⟨.record 27, (mkRat (93) 1000)⟩, ⟨.record 7, (mkRat (189421607373) 200000000000)⟩, ⟨.record 44, (mkRat (30533) 40000)⟩, ⟨.record 118, (mkRat (5356) 15625)⟩, ⟨.record 58, (mkRat (426663) 1000000)⟩⟩, true, ⟨.record 32, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-295765407373) 200000000000), []), ((mkRat (295765407373) 200000000000), [2, 3]), ((mkRat (-295765407373) 200000000000), [2, 12]), ((mkRat (-15468474559) 15625000000), [3, 13]), ((mkRat (15468474559) 15625000000), [12]), ((mkRat (295765407373) 200000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (3049) 10000), (mkRat (243) 625), (mkRat (2641) 5000)), ⟨.record 13, (mkRat (93) 1000)⟩, ⟨.record 114, (mkRat (75619) 500000)⟩, ⟨.record 26, (mkRat (279) 1000)⟩, ⟨.record 63, (mkRat (70511) 250000)⟩, ⟨.record 120, (mkRat (29029) 40000)⟩, ⟨.record 117, (mkRat (342783) 1000000)⟩, ⟨.record 60, (mkRat (305487) 500000)⟩⟩, true, ⟨.record 55, (mkRat (790353) 1000000)⟩⟩, [((mkRat (149303961) 100000000), [3, 7]), ((mkRat (-790353) 1000000), [3, 11]), ((mkRat (-149303961) 100000000), [6]), ((mkRat (149303961) 100000000), [6, 11]), ((mkRat (-149303961) 100000000), [7, 10]), ((mkRat (790353) 1000000), [10])]⟩,
    ⟨.endpoint 29 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 27 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 25 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 14 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (227527) 500000))⟩,
    ⟨1, 9, true, ((mkRat (312699) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (44999) 125000))⟩,
    ⟨3, 11, true, ((mkRat (372353) 500000))⟩,
    ⟨4, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (96301) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨7, 9, false, ((mkRat (38313) 62500))⟩,
    ⟨7, 10, true, ((mkRat (532233) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (235121) 250000))⟩,
    ⟨9, 7, true, ((mkRat (104243) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (793399) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (415439) 500000))⟩,
    ⟨12, 7, false, ((mkRat (11631) 20000))⟩,
    ⟨13, 6, true, ((mkRat (9841) 62500))⟩,
    ⟨14, 12, false, ((mkRat (102151) 125000))⟩,
    ⟨15, 13, false, ((mkRat (871003) 1000000))⟩,
    ⟨16, 12, true, ((mkRat (201971) 500000))⟩,
    ⟨16, 13, true, ((mkRat (92273) 200000))⟩,
    ⟨17, 6, true, ((mkRat (141923) 500000))⟩,
    ⟨17, 7, false, ((mkRat (535803) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (355833) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (130089) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (529369) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (516509) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (116659) 500000))⟩,
    ⟨22, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨23, 9, true, ((mkRat (211071) 500000))⟩,
    ⟨24, 8, true, ((mkRat (787793) 1000000))⟩,
    ⟨25, 13, true, ((mkRat (282231) 500000))⟩,
    ⟨26, 7, false, ((mkRat (529359) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (113783) 250000))⟩,
    ⟨3, 11, true, ((mkRat (749481) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (19777) 200000))⟩,
    ⟨5, 1, false, ((mkRat (110683) 125000))⟩,
    ⟨6, 10, false, ((mkRat (163441) 200000))⟩,
    ⟨7, 9, false, ((mkRat (305797) 500000))⟩,
    ⟨7, 10, true, ((mkRat (290851) 500000))⟩,
    ⟨7, 11, true, ((mkRat (802459) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (114789) 125000))⟩,
    ⟨11, 6, false, ((mkRat (163339) 200000))⟩,
    ⟨14, 12, false, ((mkRat (163339) 200000))⟩,
    ⟨27, 12, false, ((mkRat (20283) 25000))⟩,
    ⟨15, 13, false, ((mkRat (217633) 250000))⟩,
    ⟨16, 12, true, ((mkRat (50829) 125000))⟩,
    ⟨28, 12, true, ((mkRat (103543) 250000))⟩,
    ⟨29, 12, false, ((mkRat (401131) 500000))⟩,
    ⟨17, 7, false, ((mkRat (515981) 1000000))⟩,
    ⟨30, 12, true, ((mkRat (105337) 250000))⟩,
    ⟨18, 6, true, ((mkRat (72863) 200000))⟩,
    ⟨19, 7, true, ((mkRat (130977) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (2889) 12500))⟩,
    ⟨23, 9, true, ((mkRat (213213) 500000))⟩,
    ⟨24, 8, true, ((mkRat (98721) 125000))⟩,
    ⟨25, 13, true, ((mkRat (574273) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (105029) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (57023) 125000))⟩,
    ⟨4, 3, true, ((mkRat (12659) 125000))⟩,
    ⟨5, 1, false, ((mkRat (35331) 40000))⟩,
    ⟨6, 8, true, ((mkRat (829523) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (816411) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (609867) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (117539) 200000))⟩,
    ⟨7, 11, true, ((mkRat (409931) 500000))⟩,
    ⟨8, 0, false, ((mkRat (911519) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (815783) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (799237) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (217489) 250000))⟩,
    ⟨28, 12, true, ((mkRat (214263) 500000))⟩,
    ⟨28, 13, true, ((mkRat (288991) 500000))⟩,
    ⟨29, 12, false, ((mkRat (199767) 250000))⟩,
    ⟨17, 7, false, ((mkRat (487653) 1000000))⟩,
    ⟨30, 12, true, ((mkRat (432677) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (37611) 100000))⟩,
    ⟨19, 7, true, ((mkRat (66251) 500000))⟩,
    ⟨22, 2, false, ((mkRat (114539) 500000))⟩,
    ⟨22, 3, false, ((mkRat (225841) 1000000))⟩,
    ⟨23, 9, true, ((mkRat (218343) 500000))⟩],
    [((mkRat (410543) 1000000), (mkRat (911519) 1000000)), ((mkRat (57023) 125000), (mkRat (35331) 40000)), ((mkRat (105029) 1000000), (mkRat (114539) 500000)), ((mkRat (12659) 125000), (mkRat (225841) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37611) 100000), (mkRat (815783) 1000000)), ((mkRat (66251) 500000), (mkRat (487653) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (218343) 500000), (mkRat (609867) 1000000)), ((mkRat (117539) 200000), (mkRat (816411) 1000000)), ((mkRat (409931) 500000), 1), ((mkRat (432677) 1000000), (mkRat (199767) 250000)), ((mkRat (288991) 500000), (mkRat (217489) 250000))]⟩⟩

def ppmp_node_rpmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (27187969037) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-49366637587) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-265977958827) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-59051316751) 250000000000)),
    .box (0, 6, 8) true ((mkRat (89766976563) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (787584137) 100000000000)),
    .box (1, 2, 9) true ((mkRat (-6236775793) 62500000000)),
    .box (1, 3, 9) true ((mkRat (38260475443) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (6727735627) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-1137443961) 12500000000)),
    .box (1, 6, 9) true ((mkRat (88696745189) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (17653245453) 250000000000)),
    .box (2, 7, 9) true ((mkRat (998985691) 100000000000)),
    .box (3, 6, 8) false ((mkRat (26073397559) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (29376834357) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (9142321521) 500000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 2 (0, 2, 7) true, [((mkRat (-279) 1000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 7 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 11 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 6 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 9 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 14 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 13 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 12 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 4 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 5 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 8 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 3 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩],
    [⟨0, 2, true, ((mkRat (105289) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (114369) 250000))⟩,
    ⟨2, 0, true, ((mkRat (205897) 500000))⟩,
    ⟨2, 3, true, ((mkRat (102027) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (107291) 125000))⟩,
    ⟨4, 8, true, ((mkRat (26219) 31250))⟩,
    ⟨4, 10, false, ((mkRat (101961) 125000))⟩,
    ⟨5, 9, false, ((mkRat (609059) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (59731) 100000))⟩,
    ⟨5, 11, true, ((mkRat (416541) 500000))⟩,
    ⟨6, 0, false, ((mkRat (453121) 500000))⟩,
    ⟨7, 6, false, ((mkRat (25481) 31250))⟩,
    ⟨8, 12, false, ((mkRat (198531) 250000))⟩,
    ⟨9, 13, false, ((mkRat (869687) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (437609) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (597183) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (481071) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (449703) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (379479) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (66477) 500000))⟩,
    ⟨15, 2, false, ((mkRat (228429) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (14101) 62500))⟩,
    ⟨16, 9, true, ((mkRat (222293) 500000))⟩,
    ⟨0, 2, true, ((mkRat (2167) 20000))⟩,
    ⟨1, 1, true, ((mkRat (458083) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (103051) 250000))⟩,
    ⟨2, 3, true, ((mkRat (102621) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (426143) 500000))⟩,
    ⟨4, 8, true, ((mkRat (850109) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (101783) 125000))⟩,
    ⟨5, 9, false, ((mkRat (12159) 20000))⟩,
    ⟨5, 10, true, ((mkRat (151237) 250000))⟩,
    ⟨5, 11, true, ((mkRat (84447) 100000))⟩,
    ⟨6, 0, false, ((mkRat (901623) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (203463) 250000))⟩,
    ⟨8, 12, false, ((mkRat (97691) 125000))⟩,
    ⟨9, 13, false, ((mkRat (869317) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (619961) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (29539) 62500))⟩,
    ⟨12, 12, true, ((mkRat (117011) 250000))⟩,
    ⟨13, 6, true, ((mkRat (383083) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (134507) 1000000))⟩,
    ⟨15, 2, false, ((mkRat (227919) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (111479) 500000))⟩,
    ⟨16, 9, true, ((mkRat (448503) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (54559) 500000))⟩,
    ⟨1, 1, true, ((mkRat (458919) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (208559) 500000))⟩,
    ⟨2, 3, true, ((mkRat (103147) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (846353) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (858483) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (162713) 200000))⟩,
    ⟨5, 9, false, ((mkRat (303637) 500000))⟩,
    ⟨5, 10, true, ((mkRat (304521) 500000))⟩,
    ⟨5, 11, true, ((mkRat (850671) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (224727) 250000))⟩,
    ⟨7, 6, false, ((mkRat (12708) 15625))⟩,
    ⟨8, 12, false, ((mkRat (773407) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (217273) 250000))⟩,
    ⟨10, 13, true, ((mkRat (633743) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (466991) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (7484) 15625))⟩,
    ⟨13, 6, true, ((mkRat (24111) 62500))⟩,
    ⟨14, 7, true, ((mkRat (27019) 200000))⟩,
    ⟨15, 2, false, ((mkRat (113733) 500000))⟩,
    ⟨15, 3, false, ((mkRat (13893) 62500))⟩,
    ⟨16, 9, true, ((mkRat (450323) 1000000))⟩],
    [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]⟩⟩

def ppmp_node_rpmmmmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmmmmStage0SignData1 : List SignStep := (ppmp_node_rpmmmmStage0.signs.drop 0).take 8
def ppmp_node_rpmmmmStage0Facts1 : List SFact := ppmp_node_rpmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmStage0Facts0
theorem ppmp_node_rpmmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts0 ppmp_node_rpmmmmStage0SignData1 = some ppmp_node_rpmmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rpmmmmStage0SignData2 : List SignStep := (ppmp_node_rpmmmmStage0.signs.drop 8).take 8
def ppmp_node_rpmmmmStage0Facts2 : List SFact := ppmp_node_rpmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmStage0Facts1
theorem ppmp_node_rpmmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts1 ppmp_node_rpmmmmStage0SignData2 = some ppmp_node_rpmmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rpmmmmStage0SignData3 : List SignStep := (ppmp_node_rpmmmmStage0.signs.drop 16).take 5
def ppmp_node_rpmmmmStage0Facts3 : List SFact := ppmp_node_rpmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmStage0Facts2
theorem ppmp_node_rpmmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts2 ppmp_node_rpmmmmStage0SignData3 = some ppmp_node_rpmmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts0 ppmp_node_rpmmmmStage0.signs = some ppmp_node_rpmmmmStage0Facts3 := by
  let chunks := ppmp_node_rpmmmmStage0SignData1 ++ (ppmp_node_rpmmmmStage0SignData2 ++ (ppmp_node_rpmmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rpmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts0 steps = some ppmp_node_rpmmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rpmmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rpmmmmStage0Signs2_checked (ppmp_node_rpmmmmStage0Signs3_checked)))

theorem ppmp_node_rpmmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rpmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rpmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rpmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rpmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rpmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Seeds5_checked :
    (listSlice ppmp_node_rpmmmmStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Seeds_checked : ppmp_node_rpmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmStage0Seeds0_checked, ppmp_node_rpmmmmStage0Seeds1_checked, ppmp_node_rpmmmmStage0Seeds2_checked, ppmp_node_rpmmmmStage0Seeds3_checked, ppmp_node_rpmmmmStage0Seeds4_checked, ppmp_node_rpmmmmStage0Seeds5_checked]

def ppmp_node_rpmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨26, false, ((mkRat (361039) 1000000))⟩,
    ⟨39, false, ((mkRat (30533) 40000))⟩,
    ⟨16, true, ((mkRat (127439) 1000000))⟩,
    ⟨49, true, ((mkRat (84581) 500000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨134, true, ((mkRat (75817) 500000))⟩,
    ⟨348, true, ((mkRat (159199) 500000))⟩,
    ⟨349, true, ((mkRat (30241) 250000))⟩,
    ⟨49, true, ((mkRat (185007) 1000000))⟩,
    ⟨39, true, ((mkRat (346411) 1000000))⟩,
    ⟨349, true, ((mkRat (125041) 1000000))⟩,
    ⟨49, true, ((mkRat (38603) 125000))⟩,
    ⟨46, false, ((mkRat (790353) 1000000))⟩,
    ⟨346, true, ((mkRat (10581) 100000))⟩,
    ⟨36, false, ((mkRat (41927) 125000))⟩,
    ⟨349, false, ((mkRat (426663) 1000000))⟩,
    ⟨16, true, ((mkRat (74001) 500000))⟩,
    ⟨468, false, ((mkRat (305487) 500000))⟩,
    ⟨39, true, ((mkRat (94881) 200000))⟩,
    ⟨47, true, ((mkRat (666827) 1000000))⟩,
    ⟨46, true, ((mkRat (70511) 250000))⟩,
    ⟨347, true, ((mkRat (186357) 1000000))⟩,
    ⟨134, true, ((mkRat (78253) 500000))⟩,
    ⟨349, true, ((mkRat (149739) 1000000))⟩,
    ⟨49, true, ((mkRat (166761) 500000))⟩,
    ⟨348, true, ((mkRat (335739) 1000000))⟩,
    ⟨346, true, ((mkRat (106279) 1000000))⟩,
    ⟨16, true, ((mkRat (148051) 1000000))⟩,
    ⟨347, true, ((mkRat (95727) 500000))⟩,
    ⟨134, true, ((mkRat (3173) 20000))⟩,
    ⟨349, true, ((mkRat (156219) 1000000))⟩,
    ⟨49, true, ((mkRat (170001) 500000))⟩,
    ⟨348, true, ((mkRat (342219) 1000000))⟩,
    ⟨346, true, ((mkRat (53243) 500000))⟩,
    ⟨16, true, ((mkRat (148073) 1000000))⟩,
    ⟨347, true, ((mkRat (96679) 500000))⟩,
    ⟨134, true, ((mkRat (39863) 250000))⟩,
    ⟨349, true, ((mkRat (1977) 12500))⟩,
    ⟨49, true, ((mkRat (341943) 1000000))⟩,
    ⟨348, true, ((mkRat (2151) 6250))⟩,
    ⟨346, true, ((mkRat (106563) 1000000))⟩,
    ⟨16, true, ((mkRat (148081) 1000000))⟩,
    ⟨347, true, ((mkRat (193929) 1000000))⟩,
    ⟨134, true, ((mkRat (39923) 250000))⟩,
    ⟨349, true, ((mkRat (158747) 1000000))⟩,
    ⟨49, true, ((mkRat (34253) 100000))⟩,
    ⟨348, true, ((mkRat (344747) 1000000))⟩,
    ⟨346, true, ((mkRat (53293) 500000))⟩,
    ⟨16, true, ((mkRat (37021) 250000))⟩,
    ⟨347, true, ((mkRat (194101) 1000000))⟩,
    ⟨349, true, ((mkRat (39731) 250000))⟩,
    ⟨49, true, ((mkRat (342707) 1000000))⟩,
    ⟨348, true, ((mkRat (86231) 250000))⟩,
    ⟨347, true, ((mkRat (194153) 1000000))⟩,
    ⟨349, true, ((mkRat (79489) 500000))⟩,
    ⟨49, true, ((mkRat (342761) 1000000))⟩,
    ⟨348, true, ((mkRat (172489) 500000))⟩,
    ⟨347, true, ((mkRat (194169) 1000000))⟩,
    ⟨134, true, ((mkRat (159793) 1000000))⟩,
    ⟨349, true, ((mkRat (31799) 200000))⟩,
    ⟨48, true, ((mkRat (342761) 1000000))⟩,
    ⟨49, true, ((mkRat (171389) 500000))⟩,
    ⟨348, true, ((mkRat (68999) 200000))⟩,
    ⟨346, true, ((mkRat (26649) 250000))⟩,
    ⟨16, true, ((mkRat (29617) 200000))⟩,
    ⟨347, true, ((mkRat (97087) 500000))⟩,
    ⟨349, true, ((mkRat (159) 1000))⟩,
    ⟨79, true, ((mkRat (142797) 500000))⟩,
    ⟨49, true, ((mkRat (342783) 1000000))⟩,
    ⟨78, true, ((mkRat (235797) 500000))⟩,
    ⟨348, true, ((mkRat (69) 200))⟩,
    ⟨678, true, ((mkRat (75619) 500000))⟩,
    ⟨347, true, ((mkRat (7767) 40000))⟩,
    ⟨349, true, ((mkRat (159001) 1000000))⟩,
    ⟨48, true, ((mkRat (342783) 1000000))⟩,
    ⟨49, true, ((mkRat (5356) 15625))⟩,
    ⟨348, true, ((mkRat (345001) 1000000))⟩,
    ⟨68, false, ((mkRat (29029) 40000))⟩,
    ⟨468, true, ((mkRat (3771) 12500))⟩]
theorem ppmp_node_rpmmmmStage0Records_eq : ppmp_node_rpmmmmStage0Records = ppmp_node_rpmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmmmStage0Area0_checked :
    ppmp_node_rpmmmmStage0.area.checkSlice .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Area1_checked :
    ppmp_node_rpmmmmStage0.area.checkSlice .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Area2_checked :
    ppmp_node_rpmmmmStage0.area.checkSlice .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Area3_checked :
    ppmp_node_rpmmmmStage0.area.checkSlice .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Area4_checked :
    ppmp_node_rpmmmmStage0.area.checkSlice .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Area5_checked :
    ppmp_node_rpmmmmStage0.area.checkSlice .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Area6_checked :
    ppmp_node_rpmmmmStage0.area.checkSlice .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records (72,7) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Area_checked :
    ppmp_node_rpmmmmStage0.area.check .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 7)] ppmp_node_rpmmmmStage0Records_eq (by decide +kernel) ppmp_node_rpmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmStage0Area0_checked, ppmp_node_rpmmmmStage0Area1_checked, ppmp_node_rpmmmmStage0Area2_checked, ppmp_node_rpmmmmStage0Area3_checked, ppmp_node_rpmmmmStage0Area4_checked, ppmp_node_rpmmmmStage0Area5_checked, ppmp_node_rpmmmmStage0Area6_checked]

theorem ppmp_node_rpmmmmStage0Factors0_checked :
    (listSlice ppmp_node_rpmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Factors1_checked :
    (listSlice ppmp_node_rpmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Factors2_checked :
    (listSlice ppmp_node_rpmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Factors3_checked :
    (listSlice ppmp_node_rpmmmmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Factors_checked : ppmp_node_rpmmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmStage0Factors0_checked, ppmp_node_rpmmmmStage0Factors1_checked, ppmp_node_rpmmmmStage0Factors2_checked, ppmp_node_rpmmmmStage0Factors3_checked]

def ppmp_node_rpmmmmStage0CutData1 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rpmmmmStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (227527) 500000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0CutData1 = some ppmp_node_rpmmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData2 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rpmmmmStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (241429) 250000)), ((mkRat (227527) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (408623) 500000)), ((mkRat (372353) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox1 ppmp_node_rpmmmmStage0CutData2 = some ppmp_node_rpmmmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData3 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rpmmmmStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (235121) 250000)), ((mkRat (227527) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104243) 1000000), (mkRat (793399) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (372353) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmmmmStage0Cut3_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox2 ppmp_node_rpmmmmStage0CutData3 = some ppmp_node_rpmmmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData4 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rpmmmmStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (235121) 250000)), ((mkRat (227527) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (9841) 62500), (mkRat (415439) 500000)), ((mkRat (104243) 1000000), (mkRat (11631) 20000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (372353) 500000), 1), ((mkRat (365717) 1000000), (mkRat (102151) 125000)), ((mkRat (211741) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rpmmmmStage0Cut4_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox3 ppmp_node_rpmmmmStage0CutData4 = some ppmp_node_rpmmmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData5 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rpmmmmStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (235121) 250000)), ((mkRat (227527) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355833) 1000000), (mkRat (415439) 500000)), ((mkRat (104243) 1000000), (mkRat (535803) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (372353) 500000), 1), ((mkRat (201971) 500000), (mkRat (102151) 125000)), ((mkRat (92273) 200000), (mkRat (871003) 1000000))]
theorem ppmp_node_rpmmmmStage0Cut5_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox4 ppmp_node_rpmmmmStage0CutData5 = some ppmp_node_rpmmmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData6 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rpmmmmStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (235121) 250000)), ((mkRat (227527) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355833) 1000000), (mkRat (415439) 500000)), ((mkRat (130089) 1000000), (mkRat (529369) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (372353) 500000), 1), ((mkRat (201971) 500000), (mkRat (102151) 125000)), ((mkRat (516509) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rpmmmmStage0Cut6_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox5 ppmp_node_rpmmmmStage0CutData6 = some ppmp_node_rpmmmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData7 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rpmmmmStage0CutBox7 : Box := [((mkRat (410441) 1000000), (mkRat (235121) 250000)), ((mkRat (227527) 500000), (mkRat (892141) 1000000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355833) 1000000), (mkRat (415439) 500000)), ((mkRat (130089) 1000000), (mkRat (529359) 1000000)), ((mkRat (787793) 1000000), 1), ((mkRat (211071) 500000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (372353) 500000), 1), ((mkRat (201971) 500000), (mkRat (102151) 125000)), ((mkRat (282231) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rpmmmmStage0Cut7_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox6 ppmp_node_rpmmmmStage0CutData7 = some ppmp_node_rpmmmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData8 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rpmmmmStage0CutBox8 : Box := [((mkRat (410543) 1000000), (mkRat (235121) 250000)), ((mkRat (113783) 250000), (mkRat (110683) 125000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (19777) 200000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355833) 1000000), (mkRat (415439) 500000)), ((mkRat (130089) 1000000), (mkRat (529359) 1000000)), ((mkRat (787793) 1000000), 1), ((mkRat (211071) 500000), (mkRat (38313) 62500)), ((mkRat (532233) 1000000), (mkRat (408623) 500000)), ((mkRat (749481) 1000000), 1), ((mkRat (201971) 500000), (mkRat (102151) 125000)), ((mkRat (282231) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rpmmmmStage0Cut8_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox7 ppmp_node_rpmmmmStage0CutData8 = some ppmp_node_rpmmmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData9 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rpmmmmStage0CutBox9 : Box := [((mkRat (410543) 1000000), (mkRat (114789) 125000)), ((mkRat (113783) 250000), (mkRat (110683) 125000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (19777) 200000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355833) 1000000), (mkRat (415439) 500000)), ((mkRat (130089) 1000000), (mkRat (529359) 1000000)), ((mkRat (787793) 1000000), 1), ((mkRat (211071) 500000), (mkRat (305797) 500000)), ((mkRat (290851) 500000), (mkRat (163441) 200000)), ((mkRat (802459) 1000000), 1), ((mkRat (201971) 500000), (mkRat (102151) 125000)), ((mkRat (282231) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rpmmmmStage0Cut9_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox8 ppmp_node_rpmmmmStage0CutData9 = some ppmp_node_rpmmmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData10 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rpmmmmStage0CutBox10 : Box := [((mkRat (410543) 1000000), (mkRat (114789) 125000)), ((mkRat (113783) 250000), (mkRat (110683) 125000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (19777) 200000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (355833) 1000000), (mkRat (163339) 200000)), ((mkRat (130089) 1000000), (mkRat (529359) 1000000)), ((mkRat (787793) 1000000), 1), ((mkRat (211071) 500000), (mkRat (305797) 500000)), ((mkRat (290851) 500000), (mkRat (163441) 200000)), ((mkRat (802459) 1000000), 1), ((mkRat (50829) 125000), (mkRat (20283) 25000)), ((mkRat (282231) 500000), (mkRat (217633) 250000))]
theorem ppmp_node_rpmmmmStage0Cut10_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox9 ppmp_node_rpmmmmStage0CutData10 = some ppmp_node_rpmmmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData11 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rpmmmmStage0CutBox11 : Box := [((mkRat (410543) 1000000), (mkRat (114789) 125000)), ((mkRat (113783) 250000), (mkRat (110683) 125000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (19777) 200000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72863) 200000), (mkRat (163339) 200000)), ((mkRat (130089) 1000000), (mkRat (515981) 1000000)), ((mkRat (787793) 1000000), 1), ((mkRat (211071) 500000), (mkRat (305797) 500000)), ((mkRat (290851) 500000), (mkRat (163441) 200000)), ((mkRat (802459) 1000000), 1), ((mkRat (105337) 250000), (mkRat (401131) 500000)), ((mkRat (282231) 500000), (mkRat (217633) 250000))]
theorem ppmp_node_rpmmmmStage0Cut11_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox10 ppmp_node_rpmmmmStage0CutData11 = some ppmp_node_rpmmmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData12 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rpmmmmStage0CutBox12 : Box := [((mkRat (410543) 1000000), (mkRat (114789) 125000)), ((mkRat (113783) 250000), (mkRat (110683) 125000)), ((mkRat (104243) 1000000), (mkRat (2889) 12500)), ((mkRat (19777) 200000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72863) 200000), (mkRat (163339) 200000)), ((mkRat (130977) 1000000), (mkRat (515981) 1000000)), ((mkRat (98721) 125000), 1), ((mkRat (213213) 500000), (mkRat (305797) 500000)), ((mkRat (290851) 500000), (mkRat (163441) 200000)), ((mkRat (802459) 1000000), 1), ((mkRat (105337) 250000), (mkRat (401131) 500000)), ((mkRat (574273) 1000000), (mkRat (217633) 250000))]
theorem ppmp_node_rpmmmmStage0Cut12_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox11 ppmp_node_rpmmmmStage0CutData12 = some ppmp_node_rpmmmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData13 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rpmmmmStage0CutBox13 : Box := [((mkRat (410543) 1000000), (mkRat (114789) 125000)), ((mkRat (57023) 125000), (mkRat (35331) 40000)), ((mkRat (105029) 1000000), (mkRat (2889) 12500)), ((mkRat (12659) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72863) 200000), (mkRat (163339) 200000)), ((mkRat (130977) 1000000), (mkRat (515981) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (213213) 500000), (mkRat (305797) 500000)), ((mkRat (290851) 500000), (mkRat (163441) 200000)), ((mkRat (802459) 1000000), 1), ((mkRat (105337) 250000), (mkRat (401131) 500000)), ((mkRat (574273) 1000000), (mkRat (217633) 250000))]
theorem ppmp_node_rpmmmmStage0Cut13_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox12 ppmp_node_rpmmmmStage0CutData13 = some ppmp_node_rpmmmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData14 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rpmmmmStage0CutBox14 : Box := [((mkRat (410543) 1000000), (mkRat (911519) 1000000)), ((mkRat (57023) 125000), (mkRat (35331) 40000)), ((mkRat (105029) 1000000), (mkRat (2889) 12500)), ((mkRat (12659) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72863) 200000), (mkRat (163339) 200000)), ((mkRat (130977) 1000000), (mkRat (515981) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (213213) 500000), (mkRat (609867) 1000000)), ((mkRat (117539) 200000), (mkRat (816411) 1000000)), ((mkRat (409931) 500000), 1), ((mkRat (105337) 250000), (mkRat (401131) 500000)), ((mkRat (574273) 1000000), (mkRat (217633) 250000))]
theorem ppmp_node_rpmmmmStage0Cut14_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox13 ppmp_node_rpmmmmStage0CutData14 = some ppmp_node_rpmmmmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData15 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rpmmmmStage0CutBox15 : Box := [((mkRat (410543) 1000000), (mkRat (911519) 1000000)), ((mkRat (57023) 125000), (mkRat (35331) 40000)), ((mkRat (105029) 1000000), (mkRat (2889) 12500)), ((mkRat (12659) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72863) 200000), (mkRat (815783) 1000000)), ((mkRat (130977) 1000000), (mkRat (515981) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (213213) 500000), (mkRat (609867) 1000000)), ((mkRat (117539) 200000), (mkRat (816411) 1000000)), ((mkRat (409931) 500000), 1), ((mkRat (214263) 500000), (mkRat (799237) 1000000)), ((mkRat (288991) 500000), (mkRat (217489) 250000))]
theorem ppmp_node_rpmmmmStage0Cut15_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox14 ppmp_node_rpmmmmStage0CutData15 = some ppmp_node_rpmmmmStage0CutBox15 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData16 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rpmmmmStage0CutBox16 : Box := [((mkRat (410543) 1000000), (mkRat (911519) 1000000)), ((mkRat (57023) 125000), (mkRat (35331) 40000)), ((mkRat (105029) 1000000), (mkRat (2889) 12500)), ((mkRat (12659) 125000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37611) 100000), (mkRat (815783) 1000000)), ((mkRat (66251) 500000), (mkRat (487653) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (213213) 500000), (mkRat (609867) 1000000)), ((mkRat (117539) 200000), (mkRat (816411) 1000000)), ((mkRat (409931) 500000), 1), ((mkRat (432677) 1000000), (mkRat (199767) 250000)), ((mkRat (288991) 500000), (mkRat (217489) 250000))]
theorem ppmp_node_rpmmmmStage0Cut16_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox15 ppmp_node_rpmmmmStage0CutData16 = some ppmp_node_rpmmmmStage0CutBox16 := by
  decide +kernel

def ppmp_node_rpmmmmStage0CutData17 : List Cut := (ppmp_node_rpmmmmStage0.coordinate.updates.drop 80).take 3
def ppmp_node_rpmmmmStage0CutBox17 : Box := [((mkRat (410543) 1000000), (mkRat (911519) 1000000)), ((mkRat (57023) 125000), (mkRat (35331) 40000)), ((mkRat (105029) 1000000), (mkRat (114539) 500000)), ((mkRat (12659) 125000), (mkRat (225841) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37611) 100000), (mkRat (815783) 1000000)), ((mkRat (66251) 500000), (mkRat (487653) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (218343) 500000), (mkRat (609867) 1000000)), ((mkRat (117539) 200000), (mkRat (816411) 1000000)), ((mkRat (409931) 500000), 1), ((mkRat (432677) 1000000), (mkRat (199767) 250000)), ((mkRat (288991) 500000), (mkRat (217489) 250000))]
theorem ppmp_node_rpmmmmStage0Cut17_checked : fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0CutBox16 ppmp_node_rpmmmmStage0CutData17 = some ppmp_node_rpmmmmStage0CutBox17 := by
  decide +kernel

theorem ppmp_node_rpmmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0.coordinate.updates = some ppmp_node_rpmmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rpmmmmStage0CutData1 ++ (ppmp_node_rpmmmmStage0CutData2 ++ (ppmp_node_rpmmmmStage0CutData3 ++ (ppmp_node_rpmmmmStage0CutData4 ++ (ppmp_node_rpmmmmStage0CutData5 ++ (ppmp_node_rpmmmmStage0CutData6 ++ (ppmp_node_rpmmmmStage0CutData7 ++ (ppmp_node_rpmmmmStage0CutData8 ++ (ppmp_node_rpmmmmStage0CutData9 ++ (ppmp_node_rpmmmmStage0CutData10 ++ (ppmp_node_rpmmmmStage0CutData11 ++ (ppmp_node_rpmmmmStage0CutData12 ++ (ppmp_node_rpmmmmStage0CutData13 ++ (ppmp_node_rpmmmmStage0CutData14 ++ (ppmp_node_rpmmmmStage0CutData15 ++ (ppmp_node_rpmmmmStage0CutData16 ++ (ppmp_node_rpmmmmStage0CutData17))))))))))))))))
  have hUpdates : chunks = ppmp_node_rpmmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rpmmmmStage0CutBox17 = ppmp_node_rpmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0Input updates = some ppmp_node_rpmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut14_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut15_checked (fastRefineBox_compose ppmp_node_rpmmmmStage0Cut16_checked (ppmp_node_rpmmmmStage0Cut17_checked))))))))))))))))))

theorem ppmp_node_rpmmmmStage0Coordinate_checked :
    ppmp_node_rpmmmmStage0.coordinate.check .ppmp ppmp_node_rpmmmmStage0Input ppmp_node_rpmmmmStage0Facts3 ppmp_node_rpmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rpmmmmStage0Factors_checked ppmp_node_rpmmmmStage0Cuts_checked

theorem ppmp_node_rpmmmmStage0_checked : ppmp_node_rpmmmmStage0.check .ppmp ppmp_node_rpmmmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rpmmmmStage0Signs_checked ppmp_node_rpmmmmStage0Area_checked (ppmp_node_rpmmmmStage0Records_eq ▸ ppmp_node_rpmmmmStage0Coordinate_checked)

def ppmp_node_rpmmmmStage1Input : Box := [((mkRat (410543) 1000000), (mkRat (911519) 1000000)), ((mkRat (57023) 125000), (mkRat (35331) 40000)), ((mkRat (105029) 1000000), (mkRat (114539) 500000)), ((mkRat (12659) 125000), (mkRat (225841) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37611) 100000), (mkRat (815783) 1000000)), ((mkRat (66251) 500000), (mkRat (487653) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (218343) 500000), (mkRat (609867) 1000000)), ((mkRat (117539) 200000), (mkRat (816411) 1000000)), ((mkRat (409931) 500000), 1), ((mkRat (432677) 1000000), (mkRat (199767) 250000)), ((mkRat (288991) 500000), (mkRat (217489) 250000))]

def ppmp_node_rpmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmmmmStage1SignData1 : List SignStep := (ppmp_node_rpmmmmStage1.signs.drop 0).take 8
def ppmp_node_rpmmmmStage1Facts1 : List SFact := ppmp_node_rpmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmStage1Facts0
theorem ppmp_node_rpmmmmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts0 ppmp_node_rpmmmmStage1SignData1 = some ppmp_node_rpmmmmStage1Facts1 := by
  decide +kernel

def ppmp_node_rpmmmmStage1SignData2 : List SignStep := (ppmp_node_rpmmmmStage1.signs.drop 8).take 8
def ppmp_node_rpmmmmStage1Facts2 : List SFact := ppmp_node_rpmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmStage1Facts1
theorem ppmp_node_rpmmmmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts1 ppmp_node_rpmmmmStage1SignData2 = some ppmp_node_rpmmmmStage1Facts2 := by
  decide +kernel

def ppmp_node_rpmmmmStage1SignData3 : List SignStep := (ppmp_node_rpmmmmStage1.signs.drop 16).take 5
def ppmp_node_rpmmmmStage1Facts3 : List SFact := ppmp_node_rpmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmStage1Facts2
theorem ppmp_node_rpmmmmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts2 ppmp_node_rpmmmmStage1SignData3 = some ppmp_node_rpmmmmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rpmmmmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts0 ppmp_node_rpmmmmStage1.signs = some ppmp_node_rpmmmmStage1Facts3 := by
  let chunks := ppmp_node_rpmmmmStage1SignData1 ++ (ppmp_node_rpmmmmStage1SignData2 ++ (ppmp_node_rpmmmmStage1SignData3))
  have hSteps : chunks = ppmp_node_rpmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts0 steps = some ppmp_node_rpmmmmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rpmmmmStage1Signs1_checked (replaySigns_compose ppmp_node_rpmmmmStage1Signs2_checked (ppmp_node_rpmmmmStage1Signs3_checked)))

theorem ppmp_node_rpmmmmStage1Area_checked : ppmp_node_rpmmmmStage1.area.check .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts3 = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage1Factors0_checked :
    (listSlice ppmp_node_rpmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts3 ppmp_node_rpmmmmStage1.area.records) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage1Factors1_checked :
    (listSlice ppmp_node_rpmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts3 ppmp_node_rpmmmmStage1.area.records) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage1Factors2_checked :
    (listSlice ppmp_node_rpmmmmStage1.coordinate.factors (16,1)).all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts3 ppmp_node_rpmmmmStage1.area.records) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmStage1Factors_checked : ppmp_node_rpmmmmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts3 ppmp_node_rpmmmmStage1.area.records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmStage1Factors0_checked, ppmp_node_rpmmmmStage1Factors1_checked, ppmp_node_rpmmmmStage1Factors2_checked]

def ppmp_node_rpmmmmStage1CutData1 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rpmmmmStage1CutBox1 : Box := [((mkRat (205897) 500000), (mkRat (911519) 1000000)), ((mkRat (114369) 250000), (mkRat (107291) 125000)), ((mkRat (105289) 1000000), (mkRat (114539) 500000)), ((mkRat (102027) 1000000), (mkRat (225841) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37611) 100000), (mkRat (815783) 1000000)), ((mkRat (66251) 500000), (mkRat (487653) 1000000)), ((mkRat (829523) 1000000), 1), ((mkRat (218343) 500000), (mkRat (609867) 1000000)), ((mkRat (117539) 200000), (mkRat (816411) 1000000)), ((mkRat (409931) 500000), 1), ((mkRat (432677) 1000000), (mkRat (199767) 250000)), ((mkRat (288991) 500000), (mkRat (217489) 250000))]
theorem ppmp_node_rpmmmmStage1Cut1_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1CutData1 = some ppmp_node_rpmmmmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData2 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rpmmmmStage1CutBox2 : Box := [((mkRat (205897) 500000), (mkRat (911519) 1000000)), ((mkRat (114369) 250000), (mkRat (107291) 125000)), ((mkRat (105289) 1000000), (mkRat (114539) 500000)), ((mkRat (102027) 1000000), (mkRat (225841) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37611) 100000), (mkRat (815783) 1000000)), ((mkRat (66251) 500000), (mkRat (487653) 1000000)), ((mkRat (26219) 31250), 1), ((mkRat (218343) 500000), (mkRat (609059) 1000000)), ((mkRat (59731) 100000), (mkRat (101961) 125000)), ((mkRat (416541) 500000), 1), ((mkRat (432677) 1000000), (mkRat (199767) 250000)), ((mkRat (288991) 500000), (mkRat (217489) 250000))]
theorem ppmp_node_rpmmmmStage1Cut2_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox1 ppmp_node_rpmmmmStage1CutData2 = some ppmp_node_rpmmmmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData3 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rpmmmmStage1CutBox3 : Box := [((mkRat (205897) 500000), (mkRat (453121) 500000)), ((mkRat (114369) 250000), (mkRat (107291) 125000)), ((mkRat (105289) 1000000), (mkRat (114539) 500000)), ((mkRat (102027) 1000000), (mkRat (225841) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (37611) 100000), (mkRat (25481) 31250)), ((mkRat (66251) 500000), (mkRat (487653) 1000000)), ((mkRat (26219) 31250), 1), ((mkRat (218343) 500000), (mkRat (609059) 1000000)), ((mkRat (59731) 100000), (mkRat (101961) 125000)), ((mkRat (416541) 500000), 1), ((mkRat (437609) 1000000), (mkRat (198531) 250000)), ((mkRat (288991) 500000), (mkRat (869687) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut3_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox2 ppmp_node_rpmmmmStage1CutData3 = some ppmp_node_rpmmmmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData4 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rpmmmmStage1CutBox4 : Box := [((mkRat (205897) 500000), (mkRat (453121) 500000)), ((mkRat (114369) 250000), (mkRat (107291) 125000)), ((mkRat (105289) 1000000), (mkRat (114539) 500000)), ((mkRat (102027) 1000000), (mkRat (225841) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (379479) 1000000), (mkRat (25481) 31250)), ((mkRat (66477) 500000), (mkRat (481071) 1000000)), ((mkRat (26219) 31250), 1), ((mkRat (218343) 500000), (mkRat (609059) 1000000)), ((mkRat (59731) 100000), (mkRat (101961) 125000)), ((mkRat (416541) 500000), 1), ((mkRat (449703) 1000000), (mkRat (198531) 250000)), ((mkRat (597183) 1000000), (mkRat (869687) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut4_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox3 ppmp_node_rpmmmmStage1CutData4 = some ppmp_node_rpmmmmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData5 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rpmmmmStage1CutBox5 : Box := [((mkRat (205897) 500000), (mkRat (453121) 500000)), ((mkRat (458083) 1000000), (mkRat (107291) 125000)), ((mkRat (2167) 20000), (mkRat (228429) 1000000)), ((mkRat (102027) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (379479) 1000000), (mkRat (25481) 31250)), ((mkRat (66477) 500000), (mkRat (481071) 1000000)), ((mkRat (26219) 31250), 1), ((mkRat (222293) 500000), (mkRat (609059) 1000000)), ((mkRat (59731) 100000), (mkRat (101961) 125000)), ((mkRat (416541) 500000), 1), ((mkRat (449703) 1000000), (mkRat (198531) 250000)), ((mkRat (597183) 1000000), (mkRat (869687) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut5_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox4 ppmp_node_rpmmmmStage1CutData5 = some ppmp_node_rpmmmmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData6 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rpmmmmStage1CutBox6 : Box := [((mkRat (103051) 250000), (mkRat (453121) 500000)), ((mkRat (458083) 1000000), (mkRat (426143) 500000)), ((mkRat (2167) 20000), (mkRat (228429) 1000000)), ((mkRat (102621) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (379479) 1000000), (mkRat (25481) 31250)), ((mkRat (66477) 500000), (mkRat (481071) 1000000)), ((mkRat (850109) 1000000), 1), ((mkRat (222293) 500000), (mkRat (609059) 1000000)), ((mkRat (59731) 100000), (mkRat (101783) 125000)), ((mkRat (416541) 500000), 1), ((mkRat (449703) 1000000), (mkRat (198531) 250000)), ((mkRat (597183) 1000000), (mkRat (869687) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut6_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox5 ppmp_node_rpmmmmStage1CutData6 = some ppmp_node_rpmmmmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData7 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rpmmmmStage1CutBox7 : Box := [((mkRat (103051) 250000), (mkRat (901623) 1000000)), ((mkRat (458083) 1000000), (mkRat (426143) 500000)), ((mkRat (2167) 20000), (mkRat (228429) 1000000)), ((mkRat (102621) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (379479) 1000000), (mkRat (203463) 250000)), ((mkRat (66477) 500000), (mkRat (481071) 1000000)), ((mkRat (850109) 1000000), 1), ((mkRat (222293) 500000), (mkRat (12159) 20000)), ((mkRat (151237) 250000), (mkRat (101783) 125000)), ((mkRat (84447) 100000), 1), ((mkRat (449703) 1000000), (mkRat (198531) 250000)), ((mkRat (597183) 1000000), (mkRat (869687) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut7_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox6 ppmp_node_rpmmmmStage1CutData7 = some ppmp_node_rpmmmmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData8 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rpmmmmStage1CutBox8 : Box := [((mkRat (103051) 250000), (mkRat (901623) 1000000)), ((mkRat (458083) 1000000), (mkRat (426143) 500000)), ((mkRat (2167) 20000), (mkRat (228429) 1000000)), ((mkRat (102621) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (379479) 1000000), (mkRat (203463) 250000)), ((mkRat (66477) 500000), (mkRat (29539) 62500)), ((mkRat (850109) 1000000), 1), ((mkRat (222293) 500000), (mkRat (12159) 20000)), ((mkRat (151237) 250000), (mkRat (101783) 125000)), ((mkRat (84447) 100000), 1), ((mkRat (117011) 250000), (mkRat (97691) 125000)), ((mkRat (619961) 1000000), (mkRat (869317) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut8_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox7 ppmp_node_rpmmmmStage1CutData8 = some ppmp_node_rpmmmmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData9 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rpmmmmStage1CutBox9 : Box := [((mkRat (103051) 250000), (mkRat (901623) 1000000)), ((mkRat (458083) 1000000), (mkRat (426143) 500000)), ((mkRat (2167) 20000), (mkRat (227919) 1000000)), ((mkRat (102621) 1000000), (mkRat (111479) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (383083) 1000000), (mkRat (203463) 250000)), ((mkRat (134507) 1000000), (mkRat (29539) 62500)), ((mkRat (850109) 1000000), 1), ((mkRat (448503) 1000000), (mkRat (12159) 20000)), ((mkRat (151237) 250000), (mkRat (101783) 125000)), ((mkRat (84447) 100000), 1), ((mkRat (117011) 250000), (mkRat (97691) 125000)), ((mkRat (619961) 1000000), (mkRat (869317) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut9_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox8 ppmp_node_rpmmmmStage1CutData9 = some ppmp_node_rpmmmmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData10 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rpmmmmStage1CutBox10 : Box := [((mkRat (208559) 500000), (mkRat (901623) 1000000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (227919) 1000000)), ((mkRat (103147) 1000000), (mkRat (111479) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (383083) 1000000), (mkRat (203463) 250000)), ((mkRat (134507) 1000000), (mkRat (29539) 62500)), ((mkRat (850109) 1000000), 1), ((mkRat (448503) 1000000), (mkRat (12159) 20000)), ((mkRat (151237) 250000), (mkRat (101783) 125000)), ((mkRat (84447) 100000), 1), ((mkRat (117011) 250000), (mkRat (97691) 125000)), ((mkRat (619961) 1000000), (mkRat (869317) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut10_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox9 ppmp_node_rpmmmmStage1CutData10 = some ppmp_node_rpmmmmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData11 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rpmmmmStage1CutBox11 : Box := [((mkRat (208559) 500000), (mkRat (901623) 1000000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (227919) 1000000)), ((mkRat (103147) 1000000), (mkRat (111479) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (383083) 1000000), (mkRat (203463) 250000)), ((mkRat (134507) 1000000), (mkRat (29539) 62500)), ((mkRat (858483) 1000000), 1), ((mkRat (448503) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (117011) 250000), (mkRat (97691) 125000)), ((mkRat (619961) 1000000), (mkRat (869317) 1000000))]
theorem ppmp_node_rpmmmmStage1Cut11_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox10 ppmp_node_rpmmmmStage1CutData11 = some ppmp_node_rpmmmmStage1CutBox11 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData12 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rpmmmmStage1CutBox12 : Box := [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (227919) 1000000)), ((mkRat (103147) 1000000), (mkRat (111479) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (383083) 1000000), (mkRat (12708) 15625)), ((mkRat (134507) 1000000), (mkRat (29539) 62500)), ((mkRat (858483) 1000000), 1), ((mkRat (448503) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (117011) 250000), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]
theorem ppmp_node_rpmmmmStage1Cut12_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox11 ppmp_node_rpmmmmStage1CutData12 = some ppmp_node_rpmmmmStage1CutBox12 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData13 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rpmmmmStage1CutBox13 : Box := [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (111479) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (448503) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]
theorem ppmp_node_rpmmmmStage1Cut13_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox12 ppmp_node_rpmmmmStage1CutData13 = some ppmp_node_rpmmmmStage1CutBox13 := by
  decide +kernel

def ppmp_node_rpmmmmStage1CutData14 : List Cut := (ppmp_node_rpmmmmStage1.coordinate.updates.drop 65).take 2
def ppmp_node_rpmmmmStage1CutBox14 : Box := [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]
theorem ppmp_node_rpmmmmStage1Cut14_checked : fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1CutBox13 ppmp_node_rpmmmmStage1CutData14 = some ppmp_node_rpmmmmStage1CutBox14 := by
  decide +kernel

theorem ppmp_node_rpmmmmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1.coordinate.updates = some ppmp_node_rpmmmmStage1.coordinate.final := by
  let chunks := ppmp_node_rpmmmmStage1CutData1 ++ (ppmp_node_rpmmmmStage1CutData2 ++ (ppmp_node_rpmmmmStage1CutData3 ++ (ppmp_node_rpmmmmStage1CutData4 ++ (ppmp_node_rpmmmmStage1CutData5 ++ (ppmp_node_rpmmmmStage1CutData6 ++ (ppmp_node_rpmmmmStage1CutData7 ++ (ppmp_node_rpmmmmStage1CutData8 ++ (ppmp_node_rpmmmmStage1CutData9 ++ (ppmp_node_rpmmmmStage1CutData10 ++ (ppmp_node_rpmmmmStage1CutData11 ++ (ppmp_node_rpmmmmStage1CutData12 ++ (ppmp_node_rpmmmmStage1CutData13 ++ (ppmp_node_rpmmmmStage1CutData14)))))))))))))
  have hUpdates : chunks = ppmp_node_rpmmmmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rpmmmmStage1CutBox14 = ppmp_node_rpmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1Input updates = some ppmp_node_rpmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut10_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut11_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut12_checked (fastRefineBox_compose ppmp_node_rpmmmmStage1Cut13_checked (ppmp_node_rpmmmmStage1Cut14_checked)))))))))))))))

theorem ppmp_node_rpmmmmStage1Coordinate_checked :
    ppmp_node_rpmmmmStage1.coordinate.check .ppmp ppmp_node_rpmmmmStage1Input ppmp_node_rpmmmmStage1Facts3 ppmp_node_rpmmmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rpmmmmStage1Factors_checked ppmp_node_rpmmmmStage1Cuts_checked

theorem ppmp_node_rpmmmmStage1_checked : ppmp_node_rpmmmmStage1.check .ppmp ppmp_node_rpmmmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rpmmmmStage1Signs_checked ppmp_node_rpmmmmStage1Area_checked (ppmp_node_rpmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
