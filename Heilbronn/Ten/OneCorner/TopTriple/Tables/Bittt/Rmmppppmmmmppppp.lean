module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmppppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (130971171) 12500000000)),
    .box (0, 3, 9) true ((mkRat (-2053718397) 12500000000)),
    .box (0, 4, 6) false ((mkRat (-22332642113) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3054094193) 25000000000)),
    .box (1, 6, 8) true ((mkRat (17673617143) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-61625359779) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (26640798447) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-3425682897) 500000000000)),
    .support ⟨(0, 1, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (689701331139) 1000000000000)),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (103513) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (45598822169) 125000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (6987561283) 7812500000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (22213337953) 62500000000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (159992713449) 1000000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (441120293089) 500000000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (16035505829) 62500000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (905953) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990199939961) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (395560305167) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (827994360071) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (952948999069) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (162594185549) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (83499198463) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (778909) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (578430269977) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (704539547589) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (176134521879) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (689701331139) 1000000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [55, 44, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (626971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 10, 11, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (87027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [12, 16, 11, 19, 62], ⟨areaIndex (0, 5, 7), true, ((mkRat (116737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [13, 16, 11, 20, 62], ⟨areaIndex (0, 5, 8), true, ((mkRat (116737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [12, 20, 14, 18, 55], ⟨areaIndex (0, 7, 9), true, ((mkRat (55653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [32, 1, 23, 7, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (182167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 14, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (23739) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 13, 42, 9, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (34631) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [22, 17, 32, 4, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (157263) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [31, 17, 35, 12, 32, 64, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (128103) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [17, 24, 46, 1, 66, 23, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (48019) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (23557) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [69, 34, 47, 7, 20, 33, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (21647) 125000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [68, 8, 20, 33, 14, 39, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (4821) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 33, 20, 8, 68, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (28463) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [22, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (967769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [37, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (368167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [68, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (125003) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (343263) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 35, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (314103) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 75, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (14121) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 76, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (330271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 21, 6, 3, 67, 23, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (102399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [77, 73, 63, 3, 14, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (115637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [51, 81, 11, 63, 13, 83], ⟨areaIndex (4, 5, 8), true, ((mkRat (62791) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 37, 17, 67, 16, 36, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (22973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 38, 72, 67, 69, 39, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (98113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [55, 86, 65, 11, 54, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (696461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 68, 20, 14, 78, 82, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (18351) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 68, 20, 14, 17, 40, 88], ⟨areaIndex (6, 7, 9), true, ((mkRat (1813) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [79, 85, 16, 11, 12, 74], ⟨areaIndex (0, 5, 7), true, ((mkRat (16129) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [79, 85, 16, 11, 13, 20], ⟨areaIndex (0, 5, 8), true, ((mkRat (58551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [79, 85, 16, 11, 17, 40, 91], ⟨areaIndex (5, 6, 7), true, ((mkRat (124103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [56, 32, 70, 23, 2, 51], ⟨areaIndex (0, 4, 6), false, ((mkRat (21923) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 7, false⟩, [56, 32, 70, 23, 58, 59], ⟨areaIndex (4, 6, 7), false, ((mkRat (117779) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [61, 94, 37, 84, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (10201) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [89, 45, 43, 85, 97, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (12417) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 67, 98], ⟨areaIndex (0, 3, 9), true, ((mkRat (399337) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [85, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (301637) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [32, 84, 71], ⟨areaIndex (3, 4, 5), true, ((mkRat (161751) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 90, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (41601) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [84, 38, 87], ⟨areaIndex (3, 5, 9), true, ((mkRat (38783) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (18877) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 99, 11, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (24063) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 69, 78, 13, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (398137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [102, 67, 32, 78, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (19161) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 100, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (19433) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 13, 42, 106, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (144163) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [80, 17, 32, 4, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (82409) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [101, 17, 84, 12, 32, 92, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (5721) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [102, 3, 12, 73, 78, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (148387) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [109, 34, 47, 7, 20, 102, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (181023) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 102, 20, 78, 108, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (31461) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [80, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (451753) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [83, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (411707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [107, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (92743) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [111, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (13161) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [108, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (311403) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (175409) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 84, 111], ⟨areaIndex (3, 4, 5), true, ((mkRat (42303) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 114, 108], ⟨areaIndex (3, 4, 8), true, ((mkRat (34747) 100000))⟩⟩,
    ⟨.relation (.contact 0), [115], ⟨areaIndex (0, 2, 4), false, ((mkRat (451753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [115, 73, 105, 3, 100, 26, 34], ⟨areaIndex (4, 5, 9), true, ((mkRat (60099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [51, 121, 11, 105, 13, 122], ⟨areaIndex (4, 5, 8), true, ((mkRat (10793) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 32, 118, 67, 117, 102], ⟨areaIndex (3, 6, 7), true, ((mkRat (24017) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 126, 17, 67, 16, 103, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (5927) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 38, 98, 67, 109, 39, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (49373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [55, 125, 93, 11, 54, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (696033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 108, 20, 100, 117, 102, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (30731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 108, 20, 100, 17, 104, 128], ⟨areaIndex (6, 7, 9), true, ((mkRat (29761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [119, 124, 16, 11, 12, 113], ⟨areaIndex (0, 5, 7), true, ((mkRat (65331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [119, 124, 16, 11, 13, 20], ⟨areaIndex (0, 5, 8), true, ((mkRat (58759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [119, 124, 16, 11, 17, 104, 131], ⟨areaIndex (5, 6, 7), true, ((mkRat (64051) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [56, 32, 110, 23, 115, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (687649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [61, 134, 126, 84, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (331079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [129, 45, 43, 124, 136, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (12481) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [112, 3, 132], ⟨areaIndex (0, 1, 7), true, ((mkRat (372049) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [126, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (74247) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 67, 137], ⟨areaIndex (0, 3, 9), true, ((mkRat (399977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [124, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (153099) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 130, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (67931) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [84, 38, 127], ⟨areaIndex (3, 5, 9), true, ((mkRat (313939) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (76261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 140, 11, 119], ⟨areaIndex (0, 3, 5), true, ((mkRat (96641) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [142, 67, 32, 139, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (12169) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 141, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (97611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 13, 42, 116, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (72977) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [120, 17, 32, 138, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (166559) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [121, 17, 84, 12, 32, 132, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (144971) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 123], ⟨areaIndex (1, 3, 5), true, ((mkRat (14763) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [142, 3, 12, 151, 139, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (74771) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [148, 34, 47, 7, 20, 142, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (45541) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 142, 20, 139, 147, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (7923) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [120, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (895951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [122, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (214453) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [146, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (372519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [147, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (15559) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 149], ⟨areaIndex (1, 3, 4), true, ((mkRat (352559) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 84, 150], ⟨areaIndex (3, 4, 5), true, ((mkRat (34037) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 154, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (349071) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [155], ⟨areaIndex (0, 2, 4), false, ((mkRat (895951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [135, 27, 15, 3, 141, 26, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (121833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [51, 160, 11, 145, 13, 161], ⟨areaIndex (4, 5, 8), true, ((mkRat (271339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 32, 136, 67, 157, 142], ⟨areaIndex (3, 6, 7), true, ((mkRat (97473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 165, 17, 67, 16, 143, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (29743) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 38, 137, 67, 148, 39, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (98947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [55, 164, 133, 11, 54, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (347773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 147, 20, 141, 157, 142, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (154777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 147, 20, 141, 17, 144, 167], ⟨areaIndex (6, 7, 9), true, ((mkRat (14937) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [158, 163, 16, 11, 12, 153], ⟨areaIndex (0, 5, 7), true, ((mkRat (65463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [158, 163, 16, 11, 13, 20], ⟨areaIndex (0, 5, 8), true, ((mkRat (58801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [158, 163, 16, 11, 17, 144, 170], ⟨areaIndex (5, 6, 7), true, ((mkRat (25729) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [56, 32, 149, 23, 155, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (341099) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [61, 173, 165, 84, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (33171) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [168, 45, 43, 163, 175, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (124917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [152, 3, 171], ⟨areaIndex (0, 1, 7), true, ((mkRat (93367) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [165, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (2329) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 67, 176], ⟨areaIndex (0, 3, 9), true, ((mkRat (100021) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [163, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (307833) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 169, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (340777) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [84, 38, 166], ⟨areaIndex (3, 5, 9), true, ((mkRat (314371) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 170], ⟨areaIndex (4, 6, 7), true, ((mkRat (38187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 179, 11, 158], ⟨areaIndex (0, 3, 5), true, ((mkRat (193437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [181, 67, 32, 178, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (97691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 180, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (9777) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 13, 42, 156, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (5929) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [159, 17, 32, 177, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (16693) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [160, 17, 84, 12, 32, 171, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (145231) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 162], ⟨areaIndex (1, 3, 5), true, ((mkRat (1191) 10000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [181, 3, 12, 190, 178, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (150477) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [187, 34, 47, 7, 20, 181, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (45653) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 181, 20, 178, 186, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (6351) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [159, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (89421) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [161, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (430507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [185, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (186429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [186, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (622201) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 188], ⟨areaIndex (1, 3, 4), true, ((mkRat (35293) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 84, 189], ⟨areaIndex (3, 4, 5), true, ((mkRat (34063) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 193, 186], ⟨areaIndex (3, 4, 8), true, ((mkRat (69909) 200000))⟩⟩,
    ⟨.relation (.contact 0), [194], ⟨areaIndex (0, 2, 4), false, ((mkRat (89421) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [174, 27, 15, 3, 180, 26, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (61143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [51, 199, 11, 184, 13, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (135783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 32, 175, 67, 196, 181], ⟨areaIndex (3, 6, 7), true, ((mkRat (97711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 204, 17, 67, 16, 182, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (119023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 38, 176, 67, 187, 39, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (49601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [55, 203, 172, 11, 54, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (695447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 186, 20, 180, 196, 181, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (31) 200))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 186, 20, 180, 17, 183, 206], ⟨areaIndex (6, 7, 9), true, ((mkRat (14957) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [197, 202, 16, 11, 12, 192], ⟨areaIndex (0, 5, 7), true, ((mkRat (65513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [197, 202, 16, 11, 13, 20], ⟨areaIndex (0, 5, 8), true, ((mkRat (1838) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [197, 202, 16, 11, 17, 183, 209], ⟨areaIndex (5, 6, 7), true, ((mkRat (25749) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [56, 32, 188, 23, 194, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (340471) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [61, 212, 204, 84, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (165913) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [207, 45, 43, 202, 214, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (124937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [191, 3, 210], ⟨areaIndex (0, 1, 7), true, ((mkRat (374503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [204, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (186439) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 67, 215], ⟨areaIndex (0, 3, 9), true, ((mkRat (50013) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [202, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (154143) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 208, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (341) 1000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [84, 38, 205], ⟨areaIndex (3, 5, 9), true, ((mkRat (157211) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 209], ⟨areaIndex (4, 6, 7), true, ((mkRat (38207) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 218, 11, 197], ⟨areaIndex (0, 3, 5), true, ((mkRat (193489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [220, 67, 32, 217, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (48877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 219, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (48907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 13, 42, 195, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (37109) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [198, 17, 32, 216, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (20887) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [199, 17, 84, 12, 32, 210, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (145273) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 201], ⟨areaIndex (1, 3, 5), true, ((mkRat (29833) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [220, 3, 12, 229, 217, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (150683) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [226, 34, 47, 7, 20, 220, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (182669) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 220, 20, 217, 225, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (158839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [198, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (893839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [200, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (430981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [224, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (372921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [225, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (622157) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 227], ⟨areaIndex (1, 3, 4), true, ((mkRat (44137) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 84, 228], ⟨areaIndex (3, 4, 5), true, ((mkRat (5323) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 232, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (349653) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [233], ⟨areaIndex (0, 2, 4), false, ((mkRat (893839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [213, 27, 15, 3, 219, 26, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (61201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [51, 238, 11, 223, 13, 239], ⟨areaIndex (4, 5, 8), true, ((mkRat (54321) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 32, 214, 67, 235, 220], ⟨areaIndex (3, 6, 7), true, ((mkRat (48879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 243, 17, 67, 16, 221, 45], ⟨areaIndex (5, 6, 9), true, ((mkRat (119029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 38, 215, 67, 226, 39, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (49613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [55, 242, 211, 11, 54, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (173853) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 225, 20, 219, 235, 220, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (155049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 225, 20, 219, 17, 222, 245], ⟨areaIndex (6, 7, 9), true, ((mkRat (119687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [236, 241, 16, 11, 12, 231], ⟨areaIndex (0, 5, 7), true, ((mkRat (32761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [236, 241, 16, 11, 13, 20], ⟨areaIndex (0, 5, 8), true, ((mkRat (2941) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [236, 241, 16, 11, 17, 222, 248], ⟨areaIndex (5, 6, 7), true, ((mkRat (16097) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [56, 32, 227, 23, 233, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (340337) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [61, 251, 243, 84, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (165931) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [246, 45, 43, 241, 253, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (124943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [96, 248, 43, 41, 28, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (21323) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [230, 3, 249], ⟨areaIndex (0, 1, 7), true, ((mkRat (374727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [243, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (14917) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 67, 254], ⟨areaIndex (0, 3, 9), true, ((mkRat (40011) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [241, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (154201) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 247, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (341049) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [84, 38, 244], ⟨areaIndex (3, 5, 9), true, ((mkRat (78607) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 248], ⟨areaIndex (4, 6, 7), true, ((mkRat (305687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 258, 11, 236], ⟨areaIndex (0, 3, 5), true, ((mkRat (6047) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [260, 67, 32, 257, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (12221) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 259, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (48913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 13, 42, 234, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (148499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [237, 17, 32, 256, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (83571) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [238, 17, 84, 12, 32, 249, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (454) 3125))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 240], ⟨areaIndex (1, 3, 5), true, ((mkRat (119381) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [260, 3, 12, 269, 257, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (150727) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [266, 34, 47, 7, 20, 260, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (45671) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 260, 20, 257, 265, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (158853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [237, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (893673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [239, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (431089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [264, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (74587) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [265, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (124429) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 267], ⟨areaIndex (1, 3, 4), true, ((mkRat (176571) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 84, 268], ⟨areaIndex (3, 4, 5), true, ((mkRat (340679) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 272, 265], ⟨areaIndex (3, 4, 8), true, ((mkRat (349679) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [273], ⟨areaIndex (0, 2, 4), false, ((mkRat (893673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [252, 27, 15, 3, 259, 26, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (12243) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [51, 278, 11, 263, 13, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (271613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [52, 264, 17, 67, 20, 272, 47], ⟨areaIndex (6, 8, 9), true, ((mkRat (100741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 38, 254, 67, 266, 39, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (99233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [55, 282, 250, 11, 54, 42], ⟨areaIndex (4, 5, 7), false, ((mkRat (695403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 265, 20, 259, 275, 260, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (7753) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 265, 20, 259, 17, 262, 284], ⟨areaIndex (6, 7, 9), true, ((mkRat (59847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [276, 281, 16, 11, 12, 271], ⟨areaIndex (0, 5, 7), true, ((mkRat (131049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [276, 281, 16, 11, 5, 28, 255], ⟨areaIndex (2, 3, 5), true, ((mkRat (105049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [276, 281, 16, 11, 17, 262, 287], ⟨areaIndex (5, 6, 7), true, ((mkRat (128783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [56, 32, 267, 23, 273, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (340277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [61, 290, 264, 84, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (33187) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [285, 45, 43, 281, 292, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (24989) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [270, 3, 288], ⟨areaIndex (0, 1, 7), true, ((mkRat (46847) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [281, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (30843) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 286, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (17053) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 287], ⟨areaIndex (4, 6, 7), true, ((mkRat (152847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [296, 67, 32, 275, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (9777) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 295, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (24457) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [39, 13, 42, 274, 60], ⟨areaIndex (0, 7, 8), true, ((mkRat (148513) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [277, 17, 32, 294, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (167153) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 280], ⟨areaIndex (1, 3, 5), true, ((mkRat (29851) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [296, 3, 12, 302, 275, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (30149) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [300, 34, 47, 7, 20, 296, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (182687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [277, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (893627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [298, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (372937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [299, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (622143) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 301], ⟨areaIndex (1, 3, 4), true, ((mkRat (353153) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [305], ⟨areaIndex (0, 2, 4), false, ((mkRat (893627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [291, 27, 15, 3, 295, 26, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (122439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 32, 292, 67, 306, 296], ⟨areaIndex (3, 6, 7), true, ((mkRat (97771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 38, 293, 67, 300, 39, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (19847) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 299, 20, 295, 306, 296, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (77531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 299, 20, 295, 17, 297, 312], ⟨areaIndex (6, 7, 9), true, ((mkRat (7481) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [307, 310, 16, 11, 12, 304], ⟨areaIndex (0, 5, 7), true, ((mkRat (2621) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [307, 310, 16, 11, 13, 20], ⟨areaIndex (0, 5, 8), true, ((mkRat (117643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [56, 32, 301, 23, 305, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (680521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [303, 3, 315], ⟨areaIndex (0, 1, 7), true, ((mkRat (74959) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [311, 67, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (186469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [310, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (308439) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 313, 43], ⟨areaIndex (3, 4, 7), true, ((mkRat (170531) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 41, 314], ⟨areaIndex (4, 6, 7), true, ((mkRat (9553) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 320, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (97829) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [308, 17, 32, 318, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (41789) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 309], ⟨areaIndex (1, 3, 5), true, ((mkRat (11941) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [321, 3, 12, 325, 319, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (150749) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 47, 321, 20, 319, 323, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (158857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [308, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (55851) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [326, 3, 315], ⟨areaIndex (0, 1, 7), true, ((mkRat (374799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [323, 55, 20], ⟨areaIndex (0, 4, 9), false, ((mkRat (311071) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 324], ⟨areaIndex (1, 3, 4), true, ((mkRat (88289) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 327, 323], ⟨areaIndex (3, 4, 8), true, ((mkRat (174843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [317, 27, 15, 3, 320, 26, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (122441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [330, 333, 16, 11, 17, 322, 314], ⟨areaIndex (5, 6, 7), true, ((mkRat (25757) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, false⟩, [56, 32, 324, 23, 328, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (680513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [61, 334, 311, 84, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (331873) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [333, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (308441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [42, 337, 43, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (9783) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [331, 17, 32, 329, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (167157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [331, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (893613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [332, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (215561) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [32, 23, 339], ⟨areaIndex (1, 3, 4), true, ((mkRat (353157) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 327, 338], ⟨areaIndex (3, 4, 8), true, ((mkRat (349687) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [338, 41, 283], ⟨areaIndex (4, 6, 8), true, ((mkRat (291571) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [340], ⟨areaIndex (0, 2, 4), false, ((mkRat (893613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [335, 27, 15, 3, 337, 26, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (61221) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [346, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (154221) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 345], ⟨areaIndex (1, 3, 5), true, ((mkRat (29853) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [343, 3, 13, 348, 341, 25, 51], ⟨areaIndex (1, 5, 8), true, ((mkRat (78513) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [342, 6, 7, 21, 2, 289, 340], ⟨areaIndex (2, 4, 5), true, ((mkRat (140769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [342, 51, 49], ⟨areaIndex (0, 1, 3), false, ((mkRat (223403) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [349, 3, 316], ⟨areaIndex (0, 1, 8), true, ((mkRat (367669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [350, 6, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (326769) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [351], ⟨areaIndex (0, 2, 4), false, ((mkRat (223403) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 353 (0, 2, 4) true, [((mkRat (-326769) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 354 (0, 2, 4) true, [((mkRat (223403) 250000), []), (-1, [1])]⟩,
    ⟨.endpoint 351 (0, 1, 3) false, [((mkRat (223403) 250000), []), (-1, [0])]⟩,
    ⟨.endpoint 13 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 352 (0, 1, 8) false, [((mkRat (-367669) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 342 (1, 3, 4) true, [((mkRat (646843) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 311 (3, 6, 7) false, [((mkRat (-97771) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 344 (4, 6, 8) true, [((mkRat (-291571) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 43 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 327 (3, 8, 9) true, [((mkRat (-158857) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 84 (3, 5, 6) false, [((mkRat (-102399) 1000000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 316 (0, 5, 8) false, [((mkRat (-117643) 1000000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 336 (0, 4, 6) false, [((mkRat (-331873) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 95 (0, 4, 6) false, [((mkRat (21923) 31250), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 347 (0, 4, 9) false, [((mkRat (-154221) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 261 (3, 5, 9) false, [((mkRat (-78607) 250000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 0 (0, 1, 2) false, [((mkRat (-279) 1000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 23 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 2, true, ((mkRat (51327) 500000))⟩,
    ⟨1, 1, true, ((mkRat (326769) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (223403) 250000))⟩,
    ⟨3, 0, false, ((mkRat (223403) 250000))⟩,
    ⟨4, 3, false, ((mkRat (65859) 250000))⟩,
    ⟨5, 0, true, ((mkRat (417519) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (13009) 125000))⟩,
    ⟨7, 9, true, ((mkRat (246401) 500000))⟩,
    ⟨8, 0, false, ((mkRat (210369) 250000))⟩,
    ⟨9, 9, false, ((mkRat (880237) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (67947) 125000))⟩,
    ⟨10, 5, false, ((mkRat (629557) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (874263) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (312261) 500000))⟩,
    ⟨13, 13, false, ((mkRat (431677) 500000))⟩,
    ⟨14, 12, false, ((mkRat (773241) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (235747) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (14559) 125000))⟩,
    ⟨17, 5, true, ((mkRat (113641) 500000))⟩,
    ⟨18, 6, true, ((mkRat (356407) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (433029) 500000))⟩,
    ⟨20, 12, true, ((mkRat (179011) 500000))⟩,
    ⟨21, 13, true, ((mkRat (490517) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (210369) 250000))⟩,
    ⟨23, 2, false, ((mkRat (395037) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (88123) 100000))⟩,
    ⟨24, 10, false, ((mkRat (880399) 1000000))⟩,
    ⟨25, 9, false, ((mkRat (440103) 500000))⟩,
    ⟨26, 11, true, ((mkRat (710719) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (2763) 25000))⟩,
    ⟨27, 1, true, ((mkRat (8289) 25000))⟩,
    ⟨4, 3, false, ((mkRat (262269) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (153593) 200000))⟩,
    ⟨5, 0, true, ((mkRat (26101) 62500))⟩,
    ⟨6, 3, true, ((mkRat (2763) 25000))⟩,
    ⟨7, 9, true, ((mkRat (511321) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (219793) 250000))⟩,
    ⟨8, 0, false, ((mkRat (83751) 100000))⟩,
    ⟨9, 9, false, ((mkRat (879009) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (20083) 40000))⟩,
    ⟨10, 5, false, ((mkRat (611067) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (620673) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (861779) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (384893) 500000))⟩,
    ⟨15, 7, true, ((mkRat (122059) 500000))⟩,
    ⟨16, 4, true, ((mkRat (118119) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (114649) 500000))⟩,
    ⟨28, 7, true, ((mkRat (244653) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (5608) 15625))⟩,
    ⟨19, 6, false, ((mkRat (2701) 3125))⟩,
    ⟨20, 12, true, ((mkRat (362653) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (498069) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (83751) 100000))⟩,
    ⟨23, 2, false, ((mkRat (390651) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (888981) 1000000))⟩,
    ⟨24, 10, false, ((mkRat (109873) 125000))⟩,
    ⟨25, 9, false, ((mkRat (43949) 50000))⟩,
    ⟨26, 11, true, ((mkRat (143449) 200000))⟩,
    ⟨0, 2, true, ((mkRat (111043) 1000000))⟩,
    ⟨27, 1, true, ((mkRat (33313) 100000))⟩,
    ⟨4, 3, false, ((mkRat (25791) 100000))⟩,
    ⟨4, 10, true, ((mkRat (773269) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (26143) 62500))⟩,
    ⟨6, 3, true, ((mkRat (111043) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (26061) 50000))⟩,
    ⟨7, 10, false, ((mkRat (878897) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (416529) 500000))⟩,
    ⟨9, 9, false, ((mkRat (219721) 250000))⟩,
    ⟨10, 4, false, ((mkRat (9907) 20000))⟩,
    ⟨10, 5, false, ((mkRat (151131) 250000))⟩,
    ⟨12, 7, false, ((mkRat (620279) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (861103) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (30743) 40000))⟩,
    ⟨15, 7, true, ((mkRat (245351) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (118461) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (9221) 40000))⟩,
    ⟨28, 7, true, ((mkRat (24573) 100000))⟩,
    ⟨18, 6, true, ((mkRat (359159) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (861513) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (363749) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (49909) 100000))⟩,
    ⟨22, 1, false, ((mkRat (416529) 500000))⟩,
    ⟨23, 2, false, ((mkRat (390293) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (894387) 1000000))⟩,
    ⟨24, 10, false, ((mkRat (439441) 500000))⟩,
    ⟨26, 11, true, ((mkRat (358853) 500000))⟩],
    [((mkRat (26143) 62500), (mkRat (416529) 500000)), ((mkRat (33313) 100000), (mkRat (416529) 500000)), ((mkRat (111043) 1000000), (mkRat (390293) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (9221) 40000), (mkRat (151131) 250000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (620279) 1000000)), ((mkRat (894387) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (773269) 1000000), (mkRat (439441) 500000)), ((mkRat (358853) 500000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (49909) 100000), (mkRat (861103) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppppStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-743867249) 20000000000)),
    .box (0, 3, 6) true ((mkRat (90512493309) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-7964822301) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-19918284311) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-14166192527) 100000000000)),
    .box (1, 2, 9) true ((mkRat (-12404650149) 500000000000)),
    .box (1, 6, 8) true ((mkRat (349937923) 5000000000)),
    .box (2, 5, 7) false ((mkRat (2637758511) 200000000000)),
    .box (2, 5, 8) false ((mkRat (2430278281) 40000000000)),
    .box (3, 4, 5) true ((mkRat (-9928760733) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-116656161589) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (6288929727) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-31448811571) 250000000000)),
    .box (4, 5, 9) true ((mkRat (46282030657) 500000000000)),
    .box (4, 6, 7) true ((mkRat (7732232447) 125000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (676881787299) 1000000000000)),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (26143) 62500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (23381959341) 62500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (89933953237) 100000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (187342253787) 500000000000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (16233509479) 100000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (57702039841) 250000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (173496407841) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (416529) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (416529) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (987669452151) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (779568584359) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (820711219793) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (47106108377) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (399592886321) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (13219071159) 20000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (767841) 1000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (142570530481) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (682577631837) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (682575853923) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (676881787299) 1000000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [51, 40, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (306593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 9, 10, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (35743) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [12, 15, 10, 17, 58], ⟨areaIndex (0, 5, 8), true, ((mkRat (119361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [29, 0, 21, 6, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (185397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 13, 39, 12, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (6003) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 8, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (72803) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [18, 10, 26, 1, 19, 6, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (16113) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [20, 16, 29, 3, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (80353) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 7 8), [30, 17, 38, 9, 35, 13, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (2851) 25000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [10, 22, 15, 20, 13, 64, 45], ⟨areaIndex (4, 5, 9), true, ((mkRat (13183) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [16, 22, 42, 0, 66, 21, 53], ⟨areaIndex (0, 6, 9), true, ((mkRat (98267) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 23, 25, 2, 6, 19, 46], ⟨areaIndex (1, 3, 5), true, ((mkRat (34137) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [30, 2, 11, 69, 7, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (148489) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [63, 31, 43, 6, 17, 30, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (36077) 200000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [62, 7, 17, 30, 13, 35, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (3077) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 30, 17, 7, 62, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (144761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [31, 6, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (379153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [33, 61, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (371397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [67, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (36433) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (173353) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 72, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (17779) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 73, 62], ⟨areaIndex (3, 4, 8), true, ((mkRat (333809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [44, 19, 5, 2, 6, 77, 25], ⟨areaIndex (3, 4, 5), true, ((mkRat (41991) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [44, 19, 5, 2, 61, 21, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (105381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 69, 59, 2, 76, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (12553) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 80, 10, 59, 12, 79], ⟨areaIndex (4, 5, 8), true, ((mkRat (66869) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [48, 33, 16, 61, 15, 32, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (115189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [49, 34, 68, 61, 63, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (98961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 8, true⟩, [50, 39, 71, 76, 12, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (48639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [51, 83, 60, 10, 50, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (340479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [51, 86, 17, 76, 51], ⟨areaIndex (0, 4, 9), false, ((mkRat (152227) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 86, 17, 76, 75, 78, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (149167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 86, 17, 76, 16, 36, 85], ⟨areaIndex (6, 7, 9), true, ((mkRat (58409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [88, 82, 15, 10, 6, 74], ⟨areaIndex (0, 3, 5), true, ((mkRat (195267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [88, 82, 15, 10, 11, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (66773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [88, 82, 15, 10, 12, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (601) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [88, 82, 15, 10, 16, 36, 90], ⟨areaIndex (5, 6, 7), true, ((mkRat (62523) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [52, 29, 65, 21, 1, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (696643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 7, false⟩, [52, 29, 65, 21, 54, 55], ⟨areaIndex (4, 6, 7), false, ((mkRat (114147) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [57, 94, 33, 81, 6, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (335529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 41, 39, 82, 97, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (63061) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [69, 91, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (84963) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [70, 2, 92], ⟨areaIndex (0, 1, 7), true, ((mkRat (75007) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 61, 98], ⟨areaIndex (0, 3, 9), true, ((mkRat (404519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [82, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (31153) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 89, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (335167) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [81, 34, 84], ⟨areaIndex (3, 5, 9), true, ((mkRat (31357) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 90], ⟨areaIndex (4, 6, 7), true, ((mkRat (151409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 101, 10, 88], ⟨areaIndex (0, 3, 5), true, ((mkRat (199141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 63, 75, 12, 50], ⟨areaIndex (0, 3, 8), true, ((mkRat (412577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [29, 99, 21, 6, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (46579) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [103, 108, 29, 75, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (98197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [103, 12, 38, 6, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (41959) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 102, 39, 12, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (99259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 107, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (150769) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [77, 16, 29, 100, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (168893) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [80, 16, 81, 11, 29, 92, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (7491) 50000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [103, 2, 11, 69, 75, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (81239) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [112, 31, 43, 6, 17, 103, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (188741) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 103, 17, 75, 111, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (160991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [69, 106, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (428689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [110, 6, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (17433) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [109, 108, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (377513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 108, 98], ⟨areaIndex (0, 3, 9), true, ((mkRat (202719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [114, 10, 14], ⟨areaIndex (0, 4, 6), true, ((mkRat (16791) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [111, 51, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (606927) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 113], ⟨areaIndex (1, 3, 4), true, ((mkRat (354893) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 81, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (348201) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 117, 111], ⟨areaIndex (3, 4, 8), true, ((mkRat (1413) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [44, 19, 5, 2, 108, 21, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (21101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 69, 106, 2, 102, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (128819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 125, 10, 106, 12, 126], ⟨areaIndex (4, 5, 8), true, ((mkRat (27793) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 29, 122, 108, 120, 103], ⟨areaIndex (3, 6, 7), true, ((mkRat (98773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [48, 130, 16, 108, 15, 104, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (119313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [49, 34, 98, 108, 112, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (49773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [51, 129, 93, 10, 50, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (679969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 111, 17, 102, 120, 103, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (156517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 111, 17, 102, 16, 105, 132], ⟨areaIndex (6, 7, 9), true, ((mkRat (119967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [123, 128, 15, 10, 6, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (49983) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [123, 128, 15, 10, 11, 116], ⟨areaIndex (0, 5, 7), true, ((mkRat (135263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [123, 128, 15, 10, 12, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (7537) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [123, 128, 15, 10, 16, 105, 135], ⟨areaIndex (5, 6, 7), true, ((mkRat (64641) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [52, 29, 113, 21, 118, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (186861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [57, 139, 130, 127, 6, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (68137) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [133, 41, 39, 128, 141, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (31719) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [69, 136, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (10737) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [115, 2, 137], ⟨areaIndex (0, 1, 7), true, ((mkRat (390741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [130, 140, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (189317) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 140, 142], ⟨areaIndex (0, 3, 9), true, ((mkRat (406737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [128, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (314819) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 134, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (342517) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [127, 34, 131], ⟨areaIndex (3, 5, 9), true, ((mkRat (158909) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [39, 128, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (314819) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 135], ⟨areaIndex (4, 6, 7), true, ((mkRat (305967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 146, 10, 123], ⟨areaIndex (0, 3, 5), true, ((mkRat (200131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [29, 143, 21, 6, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (46743) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [148, 153, 29, 145, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (100493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 147, 39, 12, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (99583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 119, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (153937) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [124, 16, 29, 144, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (171743) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [139, 124, 151, 69, 150, 21, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (30459) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [148, 2, 11, 69, 145, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (163851) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [156, 31, 43, 6, 17, 148, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (95087) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 148, 17, 145, 155, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (162609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [69, 152, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (429679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [126, 6, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (453403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [154, 153, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (76093) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 153, 142], ⟨areaIndex (0, 3, 9), true, ((mkRat (6357) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [155, 51, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (606603) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 157], ⟨areaIndex (1, 3, 4), true, ((mkRat (357743) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 127, 158], ⟨areaIndex (3, 4, 5), true, ((mkRat (877) 2500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 161, 155], ⟨areaIndex (3, 4, 8), true, ((mkRat (44399) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [44, 19, 5, 2, 153, 21, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (105593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 69, 152, 2, 147, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (64679) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 168, 10, 152, 12, 169], ⟨areaIndex (4, 5, 8), true, ((mkRat (279939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 29, 141, 153, 164, 148], ⟨areaIndex (3, 6, 7), true, ((mkRat (20133) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [48, 173, 16, 153, 15, 149, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (5991) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [49, 34, 142, 153, 156, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (19981) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [50, 39, 160, 147, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (164127) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [51, 172, 138, 10, 50, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (679507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 155, 17, 147, 164, 148, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (31571) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 155, 17, 147, 16, 151, 175], ⟨areaIndex (6, 7, 9), true, ((mkRat (60251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [166, 171, 15, 10, 6, 165], ⟨areaIndex (0, 3, 5), true, ((mkRat (40051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [166, 171, 15, 10, 11, 160], ⟨areaIndex (0, 5, 7), true, ((mkRat (27111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [166, 171, 15, 10, 12, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (120657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [166, 171, 15, 10, 16, 151, 179], ⟨areaIndex (5, 6, 7), true, ((mkRat (64933) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [52, 29, 157, 21, 162, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (187) 1000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [57, 183, 173, 170, 6, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (341459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [177, 41, 39, 171, 185, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (25401) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [69, 180, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (429803) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [159, 2, 181], ⟨areaIndex (0, 1, 7), true, ((mkRat (196203) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [173, 184, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (76133) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 184, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (81401) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [171, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (157679) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 178, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (68771) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [170, 34, 174], ⟨areaIndex (3, 5, 9), true, ((mkRat (318413) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [39, 171, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (157679) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 179], ⟨areaIndex (4, 6, 7), true, ((mkRat (153251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 190, 10, 166], ⟨areaIndex (0, 3, 5), true, ((mkRat (200279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [29, 187, 21, 6, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (93509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [192, 197, 29, 189, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (100953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 191, 39, 12, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (99637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 163, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (39083) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [167, 16, 29, 188, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (86141) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [183, 167, 195, 69, 194, 21, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (153207) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [192, 2, 11, 69, 189, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (20521) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [200, 31, 43, 6, 17, 192, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (190683) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 192, 17, 189, 199, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (81489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [69, 196, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (429827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [169, 6, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (91069) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [198, 197, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (380971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 197, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (407023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [199, 51, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (606549) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 201], ⟨areaIndex (1, 3, 4), true, ((mkRat (179141) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 170, 202], ⟨areaIndex (3, 4, 5), true, ((mkRat (1759) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 205, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (71123) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [44, 19, 5, 2, 197, 21, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (105599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 69, 196, 2, 191, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (129447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 212, 10, 196, 12, 213], ⟨areaIndex (4, 5, 8), true, ((mkRat (140341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 29, 185, 197, 208, 192], ⟨areaIndex (3, 6, 7), true, ((mkRat (50491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [48, 217, 16, 197, 15, 193, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (119891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [176, 34, 186, 197, 200, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (100177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [50, 39, 204, 191, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (205129) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [51, 216, 182, 10, 50, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (67943) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 199, 17, 191, 208, 192, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (158093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 199, 17, 191, 16, 195, 219], ⟨areaIndex (6, 7, 9), true, ((mkRat (30169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [210, 215, 15, 10, 6, 209], ⟨areaIndex (0, 3, 5), true, ((mkRat (200299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [210, 215, 15, 10, 11, 204], ⟨areaIndex (0, 5, 7), true, ((mkRat (27129) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [210, 215, 15, 10, 12, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (120667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [210, 215, 15, 10, 16, 195, 223], ⟨areaIndex (5, 6, 7), true, ((mkRat (64989) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [52, 29, 201, 21, 206, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (187021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [57, 227, 217, 214, 6, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (341597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [221, 41, 39, 215, 229, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (127027) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [69, 224, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (429847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [203, 2, 225], ⟨areaIndex (0, 1, 7), true, ((mkRat (392813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [217, 228, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (381003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 228, 230], ⟨areaIndex (0, 3, 9), true, ((mkRat (50881) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [215, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (315447) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 222, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (344093) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [214, 34, 218], ⟨areaIndex (3, 5, 9), true, ((mkRat (31849) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [39, 215, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (315447) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 223], ⟨areaIndex (4, 6, 7), true, ((mkRat (76669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 234, 10, 210], ⟨areaIndex (0, 3, 5), true, ((mkRat (200303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [29, 231, 21, 6, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (11689) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [236, 241, 29, 233, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (12629) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 235, 39, 12, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (19929) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 207, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (39149) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [211, 16, 29, 232, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (34479) 200000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [227, 211, 239, 69, 238, 21, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (9587) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [236, 2, 11, 69, 233, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (164223) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [244, 31, 43, 6, 17, 236, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (190751) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 236, 17, 233, 243, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (1019) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [213, 6, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (56971) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [242, 241, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (5954) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 241, 230], ⟨areaIndex (0, 3, 9), true, ((mkRat (407051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [243, 51, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (606541) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 245], ⟨areaIndex (1, 3, 4), true, ((mkRat (71679) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 214, 246], ⟨areaIndex (3, 4, 5), true, ((mkRat (351991) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 249, 243], ⟨areaIndex (3, 4, 8), true, ((mkRat (71137) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [44, 19, 5, 2, 241, 21, 27], ⟨areaIndex (3, 5, 6), true, ((mkRat (66) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 69, 240, 2, 235, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (129461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 255, 10, 240, 12, 256], ⟨areaIndex (4, 5, 8), true, ((mkRat (280823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 29, 229, 241, 251, 236], ⟨areaIndex (3, 6, 7), true, ((mkRat (101037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [48, 260, 16, 241, 15, 237, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (1199) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [220, 34, 230, 241, 244, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (6263) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [50, 39, 248, 235, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (51281) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [51, 259, 226, 10, 50, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (679419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 243, 17, 235, 251, 236, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (31627) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 243, 17, 235, 16, 239, 262], ⟨areaIndex (6, 7, 9), true, ((mkRat (12071) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [253, 258, 15, 10, 6, 252], ⟨areaIndex (0, 3, 5), true, ((mkRat (100153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [253, 258, 15, 10, 11, 248], ⟨areaIndex (0, 5, 7), true, ((mkRat (135657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [253, 258, 15, 10, 12, 17], ⟨areaIndex (0, 5, 8), true, ((mkRat (120669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [253, 258, 15, 10, 16, 239, 266], ⟨areaIndex (5, 6, 7), true, ((mkRat (130011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [57, 270, 260, 257, 6, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (170819) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [264, 41, 39, 258, 271, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (127033) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [69, 267, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (214927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [247, 2, 268], ⟨areaIndex (0, 1, 7), true, ((mkRat (4911) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [260, 241, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (381061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [34, 241, 272], ⟨areaIndex (0, 3, 9), true, ((mkRat (407057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [258, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (315461) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 265, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (68827) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [257, 34, 261], ⟨areaIndex (3, 5, 9), true, ((mkRat (637) 2000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [39, 258, 41], ⟨areaIndex (4, 5, 7), true, ((mkRat (315461) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 266], ⟨areaIndex (4, 6, 7), true, ((mkRat (30671) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 15, 276, 10, 253], ⟨areaIndex (0, 3, 5), true, ((mkRat (200307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [29, 273, 21, 6, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (7481) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [278, 283, 29, 275, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (50523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [38, 277, 39, 12, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (99647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 250, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (78327) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [254, 16, 29, 274, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (2694) 15625))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [270, 254, 281, 69, 280, 21, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (30687) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [278, 2, 11, 69, 275, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (20529) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [286, 31, 43, 6, 17, 278, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (38153) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 278, 17, 275, 285, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (163051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [256, 6, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (227919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [284, 283, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (381071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [34, 283, 272], ⟨areaIndex (0, 3, 9), true, ((mkRat (203529) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [285, 51, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (606539) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 287], ⟨areaIndex (1, 3, 4), true, ((mkRat (22401) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 257, 288], ⟨areaIndex (3, 4, 5), true, ((mkRat (70407) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 291, 285], ⟨areaIndex (3, 4, 8), true, ((mkRat (177849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 69, 282, 2, 277, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (129463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [47, 297, 10, 282, 12, 298], ⟨areaIndex (4, 5, 8), true, ((mkRat (56171) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [47, 29, 271, 283, 293, 278], ⟨areaIndex (3, 6, 7), true, ((mkRat (101047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [48, 301, 16, 283, 15, 279, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (119901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [263, 34, 272, 283, 286, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (50107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 3, true⟩, [50, 39, 290, 277, 47, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (820493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [51, 300, 269, 10, 50, 38], ⟨areaIndex (4, 5, 7), false, ((mkRat (84927) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 285, 17, 277, 293, 278, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (79071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 285, 17, 277, 16, 281, 303], ⟨areaIndex (6, 7, 9), true, ((mkRat (30179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [295, 299, 15, 10, 6, 294], ⟨areaIndex (0, 3, 5), true, ((mkRat (50077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [295, 299, 15, 10, 11, 290], ⟨areaIndex (0, 5, 7), true, ((mkRat (6783) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [295, 299, 15, 10, 16, 281, 307], ⟨areaIndex (5, 6, 7), true, ((mkRat (130017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [57, 310, 301, 257, 6, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (68329) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [305, 41, 39, 299, 311, 14, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (25407) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 3, false⟩, [96, 307, 39, 37, 25, 27, 28], ⟨areaIndex (2, 3, 9), true, ((mkRat (122147) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [69, 308, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (13433) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [289, 2, 309], ⟨areaIndex (0, 1, 7), true, ((mkRat (98223) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [301, 283, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (23817) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [299, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (315463) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 306, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (172071) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [257, 34, 302], ⟨areaIndex (3, 5, 9), true, ((mkRat (318501) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 307], ⟨areaIndex (4, 6, 7), true, ((mkRat (76679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [318, 283, 29, 316, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (12631) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 292, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (156663) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [296, 16, 29, 315, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (8621) 50000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [318, 2, 11, 69, 316, 23, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (82117) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 43, 318, 17, 316, 285, 50], ⟨areaIndex (3, 8, 9), true, ((mkRat (163053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [324, 2, 309], ⟨areaIndex (0, 1, 7), true, ((mkRat (196447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [298, 6, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (455851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [321, 283, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (381073) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 323], ⟨areaIndex (1, 3, 4), true, ((mkRat (17921) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [31, 325, 285], ⟨areaIndex (3, 4, 8), true, ((mkRat (3557) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [45, 69, 308, 2, 317, 24, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (16183) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [48, 321, 16, 283, 17, 325, 43], ⟨areaIndex (6, 8, 9), true, ((mkRat (101357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [304, 34, 312, 283, 322, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (20043) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [51, 285, 17, 317, 328, 318, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (158143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 285, 17, 317, 16, 320, 333], ⟨areaIndex (6, 7, 9), true, ((mkRat (120717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [295, 331, 15, 10, 4, 25, 313], ⟨areaIndex (2, 3, 5), true, ((mkRat (118599) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [331, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (39433) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 334, 39], ⟨areaIndex (3, 4, 7), true, ((mkRat (344143) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 335], ⟨areaIndex (4, 6, 7), true, ((mkRat (306717) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [285, 37, 332], ⟨areaIndex (4, 6, 8), true, ((mkRat (73501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [338, 283, 29, 328, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (101049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [35, 12, 38, 327, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (31333) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [329, 16, 29, 326, 21, 11, 48], ⟨areaIndex (1, 4, 6), true, ((mkRat (172421) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [329, 5, 6, 19, 1, 336, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (38413) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [344, 5, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (84913) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [330, 6, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (455853) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [29, 21, 343], ⟨areaIndex (1, 3, 4), true, ((mkRat (358421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [304, 34, 312, 283, 342, 35, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (12527) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [51, 285, 17, 337, 16, 339, 348], ⟨areaIndex (6, 7, 9), true, ((mkRat (60359) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [39, 37, 349], ⟨areaIndex (4, 6, 7), true, ((mkRat (153359) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [330, 2, 12, 69, 346, 23, 47], ⟨areaIndex (1, 5, 8), true, ((mkRat (43091) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [351, 2, 269], ⟨areaIndex (0, 1, 8), true, ((mkRat (386033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [295, 331, 15, 10, 16, 350, 349], ⟨areaIndex (5, 6, 7), true, ((mkRat (130019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [57, 353, 341, 257, 6, 10, 11], ⟨areaIndex (0, 4, 6), true, ((mkRat (341647) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 345 (0, 2, 4) true, [((mkRat (-84913) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 314 (0, 1, 3) false, [((mkRat (-13433) 31250), []), (1, [0])]⟩,
    ⟨.endpoint 12 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 352 (0, 1, 8) false, [((mkRat (-386033) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 347 (1, 3, 4) true, [((mkRat (641579) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 38 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 340 (4, 6, 8) true, [((mkRat (-73501) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 325 (3, 8, 9) true, [((mkRat (-163053) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 257 (3, 5, 6) false, [((mkRat (-66) 625), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 269 (0, 5, 8) false, [((mkRat (-120669) 1000000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 16 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 354 (0, 4, 6) false, [((mkRat (-341647) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 95 (0, 4, 6) false, [((mkRat (696643) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 337 (0, 4, 9) false, [((mkRat (-39433) 125000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 319 (3, 5, 9) false, [((mkRat (-318501) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 21 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 2, true, ((mkRat (27909) 250000))⟩,
    ⟨1, 1, true, ((mkRat (84913) 250000))⟩,
    ⟨2, 0, true, ((mkRat (13433) 31250))⟩,
    ⟨3, 3, false, ((mkRat (128801) 500000))⟩,
    ⟨3, 10, true, ((mkRat (12089) 15625))⟩,
    ⟨4, 0, true, ((mkRat (439231) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (27909) 250000))⟩,
    ⟨6, 9, true, ((mkRat (522587) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (219697) 250000))⟩,
    ⟨7, 0, false, ((mkRat (825463) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (878773) 1000000))⟩,
    ⟨9, 4, false, ((mkRat (121937) 250000))⟩,
    ⟨9, 5, false, ((mkRat (298223) 500000))⟩,
    ⟨10, 7, false, ((mkRat (15419) 25000))⟩,
    ⟨11, 13, false, ((mkRat (86091) 100000))⟩,
    ⟨12, 12, false, ((mkRat (95449) 125000))⟩,
    ⟨13, 7, true, ((mkRat (250103) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (59367) 500000))⟩,
    ⟨15, 5, true, ((mkRat (234283) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (45047) 125000))⟩,
    ⟨17, 6, true, ((mkRat (369567) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (427761) 500000))⟩,
    ⟨19, 12, true, ((mkRat (18559) 50000))⟩,
    ⟨20, 13, true, ((mkRat (10119) 20000))⟩,
    ⟨21, 1, false, ((mkRat (825463) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (194943) 500000))⟩,
    ⟨23, 8, true, ((mkRat (35797) 40000))⟩,
    ⟨23, 10, false, ((mkRat (878771) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (718229) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (14083) 125000))⟩,
    ⟨3, 3, false, ((mkRat (12863) 50000))⟩,
    ⟨3, 10, true, ((mkRat (38709) 50000))⟩,
    ⟨4, 0, true, ((mkRat (439287) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (14083) 125000))⟩,
    ⟨6, 9, true, ((mkRat (32781) 62500))⟩,
    ⟨6, 10, false, ((mkRat (54913) 62500))⟩,
    ⟨7, 0, false, ((mkRat (412389) 500000))⟩,
    ⟨8, 9, false, ((mkRat (439291) 500000))⟩,
    ⟨9, 4, false, ((mkRat (119557) 250000))⟩,
    ⟨9, 5, false, ((mkRat (593479) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (123231) 200000))⟩,
    ⟨11, 13, false, ((mkRat (859819) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (762441) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (25243) 100000))⟩,
    ⟨14, 4, true, ((mkRat (23879) 200000))⟩,
    ⟨15, 5, true, ((mkRat (117471) 500000))⟩,
    ⟨25, 7, true, ((mkRat (252853) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (185067) 500000))⟩,
    ⟨18, 6, false, ((mkRat (213789) 250000))⟩,
    ⟨19, 12, true, ((mkRat (186233) 500000))⟩,
    ⟨20, 13, true, ((mkRat (253667) 500000))⟩,
    ⟨21, 1, false, ((mkRat (412389) 500000))⟩,
    ⟨22, 2, false, ((mkRat (389179) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (447801) 500000))⟩,
    ⟨23, 10, false, ((mkRat (439289) 500000))⟩,
    ⟨24, 11, true, ((mkRat (719137) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (112757) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (128333) 500000))⟩,
    ⟨3, 10, true, ((mkRat (38751) 50000))⟩,
    ⟨4, 0, true, ((mkRat (439383) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (112757) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (526127) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (878563) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (824177) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (5491) 6250))⟩,
    ⟨9, 4, false, ((mkRat (19073) 40000))⟩,
    ⟨9, 5, false, ((mkRat (37007) 62500))⟩,
    ⟨10, 7, false, ((mkRat (308043) 500000))⟩,
    ⟨11, 13, false, ((mkRat (429817) 500000))⟩,
    ⟨12, 12, false, ((mkRat (38111) 50000))⟩,
    ⟨14, 4, true, ((mkRat (119491) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (58789) 250000))⟩,
    ⟨25, 7, true, ((mkRat (126533) 500000))⟩,
    ⟨17, 6, true, ((mkRat (370181) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (213693) 250000))⟩,
    ⟨19, 12, true, ((mkRat (372669) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (253767) 500000))⟩,
    ⟨21, 1, false, ((mkRat (824177) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (77823) 200000))⟩,
    ⟨23, 8, true, ((mkRat (896461) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (35961) 50000))⟩],
    [((mkRat (439383) 1000000), (mkRat (824177) 1000000)), ((mkRat (84913) 250000), (mkRat (824177) 1000000)), ((mkRat (112757) 1000000), (mkRat (77823) 200000)), ((mkRat (112757) 1000000), (mkRat (128333) 500000)), ((mkRat (119491) 1000000), (mkRat (19073) 40000)), ((mkRat (58789) 250000), (mkRat (37007) 62500)), ((mkRat (370181) 1000000), (mkRat (213693) 250000)), ((mkRat (126533) 500000), (mkRat (308043) 500000)), ((mkRat (896461) 1000000), 1), ((mkRat (526127) 1000000), (mkRat (5491) 6250)), ((mkRat (38751) 50000), (mkRat (878563) 1000000)), ((mkRat (35961) 50000), 1), ((mkRat (372669) 1000000), (mkRat (38111) 50000)), ((mkRat (253767) 500000), (mkRat (429817) 500000))]⟩⟩

def bittt_node_rmmppppmmmmpppppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-396929921) 8000000000)),
    .box (0, 3, 6) true ((mkRat (3976930339) 50000000000)),
    .box (0, 3, 9) true ((mkRat (-2109427647) 10000000000)),
    .box (0, 4, 6) false ((mkRat (-53013167681) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-38007544939) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-23087670301) 500000000000)),
    .box (1, 6, 8) true ((mkRat (12913594323) 250000000000)),
    .box (2, 5, 7) false ((mkRat (-2605566581) 250000000000)),
    .box (2, 5, 8) false ((mkRat (1087300081) 31250000000)),
    .box (2, 7, 9) true ((mkRat (44325921537) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-1943949413) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-25406483663) 200000000000)),
    .box (3, 6, 8) false ((mkRat (786360933) 31250000000)),
    .box (4, 5, 7) true ((mkRat (-36785365447) 250000000000)),
    .box (4, 5, 9) true ((mkRat (9159515729) 125000000000)),
    .box (4, 6, 7) true ((mkRat (50745936639) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (674296433727) 1000000000000)),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)], ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (439383) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (393889723563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (90012740941) 100000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (75471591651) 200000000000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (85092681599) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (239813837827) 1000000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (679267727329) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (824177) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (105769106941) 500000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (724091417651) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (824177) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (987285858951) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (777477747023) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (817612961567) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (940675497861) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (39873295523) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (161112697229) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (765803) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (339728006429) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (674296433727) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (169446177033) 250000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [55, 42, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (305733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 10, 11, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (179337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [12, 19, 14, 18, 55], ⟨areaIndex (0, 7, 9), true, ((mkRat (11347) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [31, 1, 23, 7, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (193303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 14, 41, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (19239) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 9, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (146641) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 11, 29, 2, 21, 7, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (32817) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [22, 17, 31, 4, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (10219) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [23, 63, 36, 4, 24, 17, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (47031) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 7 8), [32, 19, 40, 10, 37, 14, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (114563) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [11, 24, 16, 22, 14, 67, 47], ⟨areaIndex (4, 5, 9), true, ((mkRat (107401) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [17, 24, 44, 1, 70, 23, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (101153) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 25, 28, 3, 7, 21, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (34781) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [66, 33, 45, 7, 19, 32, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (181463) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [65, 8, 19, 32, 14, 37, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (12341) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [35, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (379303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [71, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (293401) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (5461) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [36, 23, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (140031) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 75, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (35591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [46, 21, 6, 3, 7, 78, 28], ⟨areaIndex (3, 4, 5), true, ((mkRat (86309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [46, 21, 6, 3, 64, 23, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (26683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 73, 62, 3, 77, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (31707) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 35, 17, 64, 16, 34, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (7203) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 36, 72, 64, 66, 37, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (99101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 4, 8, true⟩, [54, 41, 74, 77, 13, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (97619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [55, 86, 19, 77, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (606847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 86, 19, 77, 76, 80, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (30081) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 86, 19, 77, 17, 38, 85], ⟨areaIndex (6, 7, 9), true, ((mkRat (23387) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [87, 83, 16, 11, 12, 74], ⟨areaIndex (0, 5, 7), true, ((mkRat (26833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [87, 83, 16, 11, 17, 38, 89], ⟨areaIndex (5, 6, 7), true, ((mkRat (31293) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [59, 91, 35, 82, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (8449) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [60, 43, 41, 83, 92, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (126611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [36, 64, 93], ⟨areaIndex (0, 3, 9), true, ((mkRat (206457) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [83, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (78207) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 88, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (67281) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [82, 36, 84], ⟨areaIndex (3, 5, 9), true, ((mkRat (15749) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 89], ⟨areaIndex (4, 6, 7), true, ((mkRat (60587) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 94, 11, 87], ⟨areaIndex (0, 3, 5), true, ((mkRat (8049) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 66, 76, 13, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (420157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [96, 64, 31, 76, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (50797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [96, 13, 40, 7, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (337179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 95, 41, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (4977) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 100, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (152499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [78, 17, 31, 4, 23, 12, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (171937) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [23, 74, 36, 4, 79, 17, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (51161) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [81, 17, 82, 12, 31, 90, 52], ⟨areaIndex (4, 5, 6), true, ((mkRat (19077) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [96, 3, 12, 73, 76, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (165213) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [104, 33, 45, 7, 19, 96, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (95061) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 45, 96, 19, 76, 103, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (81193) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [102, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (2749) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [101, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (387897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [107, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (42327) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [103, 55, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (302463) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 23, 105], ⟨areaIndex (1, 3, 4), true, ((mkRat (357937) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [36, 23, 106], ⟨areaIndex (1, 3, 9), true, ((mkRat (144161) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 110, 103], ⟨areaIndex (3, 4, 8), true, ((mkRat (177463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 73, 99, 3, 95, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (130107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 31, 113, 64, 112, 96], ⟨areaIndex (3, 6, 7), true, ((mkRat (25601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 119, 17, 64, 16, 97, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (1868) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 36, 93, 64, 104, 37, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (99767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 103, 19, 95, 112, 96, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (79097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 103, 19, 95, 17, 98, 121], ⟨areaIndex (6, 7, 9), true, ((mkRat (120137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [114, 118, 16, 11, 12, 109], ⟨areaIndex (0, 5, 7), true, ((mkRat (67961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [114, 118, 16, 11, 13, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (120991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [114, 118, 16, 11, 17, 98, 123], ⟨areaIndex (5, 6, 7), true, ((mkRat (64723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [59, 126, 119, 82, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (13723) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [60, 43, 41, 118, 127, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (127313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [108, 3, 124], ⟨areaIndex (0, 1, 7), true, ((mkRat (78827) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [119, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (388707) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [36, 64, 128], ⟨areaIndex (0, 3, 9), true, ((mkRat (25851) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [118, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (316107) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 122, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (172097) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [82, 36, 120], ⟨areaIndex (3, 5, 9), true, ((mkRat (79821) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [41, 118, 43], ⟨areaIndex (4, 5, 7), true, ((mkRat (316107) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (306137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 131, 11, 114], ⟨areaIndex (0, 3, 5), true, ((mkRat (50493) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [133, 64, 31, 130, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (20801) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 132, 41, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (12483) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 111, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (155193) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [23, 109, 36, 129, 116, 17, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (167) 1600))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [126, 115, 136, 73, 135, 23, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (154507) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [133, 3, 12, 73, 130, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (10427) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [140, 33, 45, 7, 19, 133, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (191557) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 45, 133, 19, 130, 139, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (32857) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (457587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [138, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (97577) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [139, 55, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (302301) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [36, 23, 141], ⟨areaIndex (1, 3, 9), true, ((mkRat (2323) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 82, 142], ⟨areaIndex (3, 4, 5), true, ((mkRat (354239) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 145, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (357149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 73, 137, 3, 132, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (130661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [51, 150, 11, 137, 13, 151], ⟨areaIndex (4, 5, 8), true, ((mkRat (5653) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 31, 127, 64, 147, 133], ⟨areaIndex (3, 6, 7), true, ((mkRat (26039) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 154, 17, 64, 16, 134, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (120067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 36, 128, 64, 140, 37, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (50037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [55, 153, 125, 11, 54, 40], ⟨areaIndex (4, 5, 7), false, ((mkRat (677411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 139, 19, 132, 147, 133, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (39881) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 139, 19, 132, 17, 136, 156], ⟨areaIndex (6, 7, 9), true, ((mkRat (120659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [148, 152, 16, 11, 12, 144], ⟨areaIndex (0, 5, 7), true, ((mkRat (17027) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [148, 152, 16, 11, 17, 136, 159], ⟨areaIndex (5, 6, 7), true, ((mkRat (130039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [59, 161, 154, 82, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (68757) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [157, 43, 41, 152, 162, 15, 17], ⟨areaIndex (0, 6, 9), true, ((mkRat (127429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [143, 3, 160], ⟨areaIndex (0, 1, 7), true, ((mkRat (24753) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [154, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (390459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [36, 64, 163], ⟨areaIndex (0, 3, 9), true, ((mkRat (103433) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [152, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (316661) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 158, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (86381) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [82, 36, 155], ⟨areaIndex (3, 5, 9), true, ((mkRat (319799) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 159], ⟨areaIndex (4, 6, 7), true, ((mkRat (306659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 16, 166, 11, 148], ⟨areaIndex (0, 3, 5), true, ((mkRat (101049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [168, 64, 31, 165, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (104431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 167, 41, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (99919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 146, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (78811) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [23, 144, 36, 164, 149, 17, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (105021) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [17, 149, 159, 1, 144, 23, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (25551) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [168, 3, 12, 73, 165, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (167123) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [174, 33, 45, 7, 19, 168, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (192071) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 45, 168, 19, 165, 173, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (82313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [151, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (45981) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [172, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (195367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [36, 64, 176], ⟨areaIndex (0, 3, 9), true, ((mkRat (207029) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [173, 55, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (604547) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [36, 23, 175], ⟨areaIndex (1, 3, 9), true, ((mkRat (291021) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 179, 173], ⟨areaIndex (3, 4, 8), true, ((mkRat (71509) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 73, 171, 3, 167, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (65377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 31, 162, 64, 181, 168], ⟨areaIndex (3, 6, 7), true, ((mkRat (104457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 187, 17, 64, 16, 169, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (120129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 36, 176, 64, 174, 37, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (2007) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 173, 19, 167, 181, 168, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (159753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 173, 19, 167, 17, 170, 189], ⟨areaIndex (6, 7, 9), true, ((mkRat (24167) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [183, 186, 16, 11, 7, 182], ⟨areaIndex (0, 3, 5), true, ((mkRat (101083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [183, 186, 16, 11, 12, 178], ⟨areaIndex (0, 5, 7), true, ((mkRat (34077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [183, 186, 16, 11, 17, 170, 191], ⟨areaIndex (5, 6, 7), true, ((mkRat (2603) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [59, 194, 187, 82, 7, 11, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (171959) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [177, 3, 193], ⟨areaIndex (0, 1, 7), true, ((mkRat (396431) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [187, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (9769) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [186, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (158377) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 190, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (345753) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [82, 36, 188], ⟨areaIndex (3, 5, 9), true, ((mkRat (319861) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 191], ⟨areaIndex (4, 6, 7), true, ((mkRat (61367) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [199, 64, 31, 197, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (13063) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 198, 41, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (12491) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 180, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (78963) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [23, 178, 36, 196, 184, 17, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (52603) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [17, 184, 191, 1, 178, 23, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (31999) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [199, 3, 12, 73, 197, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (167173) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [204, 33, 45, 7, 19, 199, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (12009) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 45, 199, 19, 197, 203, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (41171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [185, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (230103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [202, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (390807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [36, 64, 206], ⟨areaIndex (0, 3, 9), true, ((mkRat (414299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [203, 55, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (302269) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [36, 23, 205], ⟨areaIndex (1, 3, 9), true, ((mkRat (145603) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 209, 203], ⟨areaIndex (3, 4, 8), true, ((mkRat (89403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 73, 192, 3, 198, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (13077) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [51, 31, 195, 64, 211, 199], ⟨areaIndex (3, 6, 7), true, ((mkRat (26127) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 217, 17, 64, 16, 200, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (15017) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 36, 206, 64, 204, 37, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (20077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 203, 19, 198, 211, 199, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (159793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 203, 19, 198, 17, 201, 219], ⟨areaIndex (6, 7, 9), true, ((mkRat (12087) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [213, 216, 16, 11, 7, 212], ⟨areaIndex (0, 3, 5), true, ((mkRat (101103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [213, 216, 16, 11, 12, 208], ⟨areaIndex (0, 5, 7), true, ((mkRat (136321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 8, false⟩, [213, 216, 16, 11, 13, 19], ⟨areaIndex (0, 5, 8), true, ((mkRat (121069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [207, 3, 223], ⟨areaIndex (0, 1, 7), true, ((mkRat (198247) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [217, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (390811) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [216, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (31677) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 220, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (345793) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [82, 36, 218], ⟨areaIndex (3, 5, 9), true, ((mkRat (79967) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 221], ⟨areaIndex (4, 6, 7), true, ((mkRat (30687) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [228, 64, 31, 226, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (104517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 227, 41, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (99929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 210, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (157981) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [23, 208, 36, 225, 214, 17, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (26311) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [17, 214, 221, 1, 208, 23, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (8003) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [228, 3, 12, 73, 226, 25, 51], ⟨areaIndex (1, 5, 7), true, ((mkRat (167181) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [233, 33, 45, 7, 19, 228, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (192157) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 45, 228, 19, 226, 232, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (82347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [215, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (460273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [231, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (19541) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [232, 55, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (604537) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [36, 23, 234], ⟨areaIndex (1, 3, 9), true, ((mkRat (72811) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 238, 232], ⟨areaIndex (3, 4, 8), true, ((mkRat (357623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 73, 222, 3, 227, 26, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (130773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [52, 231, 17, 64, 16, 229, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (120137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 36, 235, 64, 233, 37, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (100391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 232, 19, 227, 240, 228, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (159799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 232, 19, 227, 17, 230, 246], ⟨areaIndex (6, 7, 9), true, ((mkRat (120877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 7, false⟩, [241, 244, 16, 11, 12, 237], ⟨areaIndex (0, 5, 7), true, ((mkRat (136323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 5), [236, 3, 249], ⟨areaIndex (0, 1, 7), true, ((mkRat (49563) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [244, 11, 16], ⟨areaIndex (0, 4, 9), true, ((mkRat (316773) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 247, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (345799) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [41, 39, 248], ⟨areaIndex (4, 6, 7), true, ((mkRat (306877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [252, 64, 31, 240, 51], ⟨areaIndex (3, 6, 7), true, ((mkRat (104519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [40, 251, 41, 13, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (9993) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 239, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (15799) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [23, 237, 36, 250, 242, 17, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (26313) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [17, 242, 248, 1, 237, 23, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (64029) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [256, 33, 45, 7, 19, 252, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (192159) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 45, 252, 19, 240, 255, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (20587) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [243, 7, 55], ⟨areaIndex (0, 3, 8), true, ((mkRat (115071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [254, 64, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (195411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [255, 55, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (75567) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [36, 23, 257], ⟨areaIndex (1, 3, 9), true, ((mkRat (72813) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [53, 36, 258, 64, 256, 37, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (12549) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 1, false⟩, [55, 255, 19, 251, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (573583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [55, 255, 19, 251, 262, 252, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (159801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [55, 255, 19, 251, 17, 253, 265], ⟨areaIndex (6, 7, 9), true, ((mkRat (60439) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 267, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (345801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 13, 40, 261, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (157991) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [17, 264, 268, 1, 259, 23, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (6403) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [270, 33, 45, 7, 19, 269, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (1201) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [36, 64, 271], ⟨areaIndex (0, 3, 9), true, ((mkRat (414363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [263, 244, 16, 11, 7, 273], ⟨areaIndex (0, 3, 5), true, ((mkRat (202217) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 0 true,
    .endpoint 2 true,
    .endpoint 3 true,
    .endpoint 5 false,
    .endpoint 6 false,
    .endpoint 9 true,
    .physical ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    .endpoint 8 false,
    .physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .endpoint 4 true,
    .endpoint 5 true,
    .endpoint 9 false,
    .endpoint 11 false,
    .endpoint 12 false,
    .physical ⟨.endpoint 0 (0, 1, 2) false, [((mkRat (-279) 1000), []), (1, [0, 1])]⟩,
    .physical ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    .physical ⟨.endpoint 3 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    .endpoint 0 false,
    .endpoint 13 false,
    .physical ⟨.endpoint 266 (0, 1, 9) false, [((mkRat (573583) 1000000), []), (-1, [0, 12])]⟩,
    .physical ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .physical ⟨.endpoint 274 (0, 3, 5) true, [((mkRat (-202217) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 7 true,
    .endpoint 11 true,
    .endpoint 12 true,
    .endpoint 13 true,
    .physical ⟨.endpoint 13 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    .physical ⟨.endpoint 224 (0, 5, 8) false, [((mkRat (-121069) 1000000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    .physical ⟨.endpoint 16 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    .endpoint 2 false,
    .physical ⟨.endpoint 17 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    .endpoint 1 false,
    .physical ⟨.endpoint 272 (0, 7, 9) true, [((mkRat (-1201) 6250), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.endpoint 19 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    .endpoint 3 false,
    .endpoint 8 true,
    .physical ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .physical ⟨.endpoint 23 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 25 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 7 false,
    .physical ⟨.endpoint 27 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    .physical ⟨.endpoint 31 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    .endpoint 1 true,
    .endpoint 4 false,
    .physical ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .endpoint 10 false,
    .physical ⟨.endpoint 36 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 37 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .endpoint 10 true,
    .physical ⟨.endpoint 260 (3, 8, 9) true, [((mkRat (-20587) 125000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 39 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    .physical ⟨.endpoint 41 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 255 (4, 8, 9) false, [((mkRat (-9993) 100000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 245 (5, 6, 9) true, [((mkRat (-120137) 1000000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    .physical ⟨.endpoint 43 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.endpoint 45 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .endpoint 6 true], [(13012, [0, 1]), (11069, [0, 2]), (163, [0, 3]), (16204, [0, 4]), (2939, [0, 5]), (345, [0, 6]), (430, [7, 8]), (4115, [9, 1]), (13142, [9, 10]), (12767, [9, 11]), (8978, [9, 12]), (25135, [9, 13]), (12231, [9, 14]), (337, [15, 8]), (21656, [16, 2]), (29978, [16, 11]), (13012, [17, 18]), (8636, [17, 2]), (1123, [17, 5]), (342, [17, 8]), (3022, [17, 6]), (6631, [17, 19]), (1819, [20, 13]), (64706, [21, 18]), (836, [21, 3]), (23375, [21, 11]), (1651, [21, 5]), (9228, [21, 12]), (97, [22, 8]), (26171, [23]), (32316, [23, 1]), (6871, [23, 3]), (1222, [23, 24]), (36636, [23, 25]), (21618, [23, 26]), (3001, [23, 27]), (2975, [28, 1]), (2805, [28, 3]), (8493, [28, 4]), (1547, [28, 6]), (6951, [28, 13]), (8905, [28, 19]), (16741, [29, 19]), (48405, [30]), (5844, [30, 1]), (2355, [30, 31]), (7986, [30, 3]), (2146, [30, 6]), (28776, [30, 25]), (4309, [30, 19]), (20238, [32]), (22694, [32, 18]), (1465, [32, 33]), (635, [32, 31]), (8871, [32, 3]), (1202, [32, 4]), (4517, [32, 12]), (852, [34, 13]), (1564, [35, 1]), (103, [35, 31]), (1045, [35, 36]), (19830, [35, 10]), (24224, [35, 11]), (2323, [35, 37]), (11399, [35, 6]), (6012, [35, 13]), (1013, [35, 19]), (49419, [38]), (17606, [38, 2]), (337, [38, 37]), (3022, [38, 6]), (100000, [39]), (13012, [39, 1]), (13039, [39, 31]), (828, [39, 10]), (12071, [39, 4]), (4876, [39, 37]), (5562, [39, 12]), (6060, [40, 2]), (12276, [40, 41]), (13012, [42, 18]), (70906, [43]), (38591, [43, 1]), (1651, [43, 44]), (13981, [43, 31]), (8784, [43, 3]), (105, [43, 45]), (7827, [43, 4]), (401, [43, 37]), (10020, [46, 12]), (3320, [46, 47]), (3042, [48, 4]), (1187, [48, 12]), (970, [49]), (1564, [49, 1]), (10111, [49, 2]), (1182, [49, 3]), (7229, [49, 12]), (2031, [49, 50]), (8670, [49, 25]), (258, [49, 14]), (4271, [49, 27]), (5087, [51, 8]), (3042, [52, 4]), (408, [53, 19]), (2695, [54, 8]), (8399, [54, 13]), (1187, [55, 12]), (960, [56, 12]), (1172, [56, 13]), (54190, [57]), (1564, [57, 18]), (1778, [57, 31]), (8602, [57, 3]), (6715, [57, 12]), (3320, [57, 47]), (8919, [57, 13]), (408, [57, 27]), (5382, [18, 33, 2]), (563, [18, 33, 12]), (994, [18, 2, 58]), (163, [1, 31, 8]), (163, [1, 2, 47]), (1336, [18, 3, 24]), (120, [18, 3, 13]), (93, [18, 10, 8]), (1647, [18, 10, 19]), (813, [1, 11, 14]), (909, [1, 58, 8]), (4913, [18, 58, 12]), (519, [1, 24, 8]), (334, [18, 41, 8]), (150, [18, 8, 12]), (57, [18, 8, 19]), (150, [1, 12, 47]), (215, [18, 12, 26]), (273, [18, 13, 14]), (46, [33, 2, 3]), (85, [33, 2, 11]), (1236, [33, 2, 12]), (86, [33, 3, 24]), (58, [33, 11, 8]), (523, [33, 11, 12]), (250, [33, 58, 12]), (55, [44, 24, 8]), (556, [2, 31, 3]), (289, [2, 31, 8]), (289, [2, 2, 47]), (4, [2, 36, 10]), (1176, [2, 3, 5]), (67, [31, 3, 8]), (398, [2, 36, 12]), (98, [2, 36, 47]), (366, [31, 10, 8]), (376, [2, 10, 47]), (296, [2, 10, 19]), (161, [2, 11, 5]), (365, [31, 11, 8]), (365, [2, 11, 47]), (599, [31, 58, 8]), (478, [2, 58, 12]), (24, [31, 41, 8]), (464, [31, 8, 12]), (87, [31, 8, 47]), (456, [2, 37, 13]), (258, [31, 8, 13]), (190, [2, 8, 14]), (57, [2, 8, 19]), (768, [2, 12, 47]), (962, [2, 12, 26]), (25, [2, 50, 47]), (34, [31, 47, 47]), (471, [2, 47, 13]), (54, [2, 47, 27]), (206, [31, 13, 14]), (459, [3, 3, 41]), (113, [3, 36, 13]), (1005, [36, 10, 19]), (1539, [36, 11, 13]), (1515, [3, 58, 12]), (52, [3, 41, 8]), (261, [36, 24, 8]), (393, [36, 8, 13]), (450, [3, 8, 19]), (357, [3, 12, 47]), (63, [3, 12, 13]), (1181, [3, 12, 26]), (528, [3, 12, 27]), (444, [3, 47, 27]), (620, [36, 13, 13]), (827, [3, 13, 14]), (66, [3, 13, 19]), (21, [3, 19, 19]), (154, [10, 41, 12]), (480, [10, 8, 6]), (121, [10, 12, 12]), (480, [10, 12, 47]), (148, [10, 12, 13]), (723, [10, 47, 27]), (2169, [10, 13, 14]), (1793, [10, 13, 19]), (542, [10, 27, 19]), (45, [11, 24, 8]), (501, [11, 8, 6]), (43, [11, 8, 25]), (466, [11, 12, 47]), (264, [11, 47, 27]), (1189, [4, 13, 14]), (599, [11, 14, 19]), (771, [58, 12, 12]), (170, [41, 8, 12]), (328, [8, 6, 12]), (1323, [37, 12, 13]), (140, [8, 6, 14]), (306, [8, 12, 26]), (210, [8, 12, 19]), (37, [37, 47, 13]), (119, [8, 47, 19]), (7, [8, 25, 13]), (387, [8, 13, 19]), (836, [12, 12, 47]), (790, [12, 12, 26]), (47, [12, 47, 47]), (926, [12, 47, 13]), (1459, [12, 13, 26]), (121, [47, 47, 27]), (363, [47, 13, 14]), (238, [47, 13, 27]), (22, [50, 19, 19]), (715, [13, 13, 14]), (66, [13, 14, 19])]⟩⟩

def bittt_node_rmmppppmmmmpppppStage0Input : Box := [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]

def bittt_node_rmmppppmmmmpppppStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmpppppStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppppStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppppStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage0Facts0
theorem bittt_node_rmmppppmmmmpppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts0 bittt_node_rmmppppmmmmpppppStage0SignData1 = some bittt_node_rmmppppmmmmpppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppppStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppppStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage0Facts1
theorem bittt_node_rmmppppmmmmpppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts1 bittt_node_rmmppppmmmmpppppStage0SignData2 = some bittt_node_rmmppppmmmmpppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppppStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppppStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage0Facts2
theorem bittt_node_rmmppppmmmmpppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts2 bittt_node_rmmppppmmmmpppppStage0SignData3 = some bittt_node_rmmppppmmmmpppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppppStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppppStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage0Facts3
theorem bittt_node_rmmppppmmmmpppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts3 bittt_node_rmmppppmmmmpppppStage0SignData4 = some bittt_node_rmmppppmmmmpppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppppStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppppStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage0Facts4
theorem bittt_node_rmmppppmmmmpppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts4 bittt_node_rmmppppmmmmpppppStage0SignData5 = some bittt_node_rmmppppmmmmpppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts0 bittt_node_rmmppppmmmmpppppStage0.signs = some bittt_node_rmmppppmmmmpppppStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppppStage0SignData1 ++ (bittt_node_rmmppppmmmmpppppStage0SignData2 ++ (bittt_node_rmmppppmmmmpppppStage0SignData3 ++ (bittt_node_rmmppppmmmmpppppStage0SignData4 ++ (bittt_node_rmmppppmmmmpppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts0 steps = some bittt_node_rmmppppmmmmpppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppppStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppStage0Signs4_checked (bittt_node_rmmppppmmmmpppppStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppppStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.area.seeds (56,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Seeds_checked : bittt_node_rmmppppmmmmpppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppStage0Seeds0_checked, bittt_node_rmmppppmmmmpppppStage0Seeds1_checked, bittt_node_rmmppppmmmmpppppStage0Seeds2_checked, bittt_node_rmmppppmmmmpppppStage0Seeds3_checked, bittt_node_rmmppppmmmmpppppStage0Seeds4_checked, bittt_node_rmmppppmmmmpppppStage0Seeds5_checked, bittt_node_rmmppppmmmmpppppStage0Seeds6_checked, bittt_node_rmmppppmmmmpppppStage0Seeds7_checked]

def bittt_node_rmmppppmmmmpppppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (103513) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (45598822169) 125000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (6987561283) 7812500000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (22213337953) 62500000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (159992713449) 1000000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (441120293089) 500000000000))⟩,
    ⟨14, false, ((mkRat (16035505829) 62500000000))⟩,
    ⟨24, false, ((mkRat (905953) 1000000))⟩,
    ⟨34, false, ((mkRat (990199939961) 1000000000000))⟩,
    ⟨37, false, ((mkRat (395560305167) 500000000000))⟩,
    ⟨39, false, ((mkRat (827994360071) 1000000000000))⟩,
    ⟨47, false, ((mkRat (952948999069) 1000000000000))⟩,
    ⟨48, false, ((mkRat (162594185549) 200000000000))⟩,
    ⟨134, false, ((mkRat (83499198463) 125000000000))⟩,
    ⟨137, false, ((mkRat (778909) 1000000))⟩,
    ⟨147, false, ((mkRat (578430269977) 1000000000000))⟩,
    ⟨347, false, ((mkRat (704539547589) 1000000000000))⟩,
    ⟨348, false, ((mkRat (176134521879) 250000000000))⟩,
    ⟨357, false, ((mkRat (689701331139) 1000000000000))⟩,
    ⟨49, false, ((mkRat (626971) 1000000))⟩,
    ⟨35, true, ((mkRat (87027) 500000))⟩,
    ⟨57, true, ((mkRat (116737) 1000000))⟩,
    ⟨58, true, ((mkRat (116737) 1000000))⟩,
    ⟨79, true, ((mkRat (55653) 500000))⟩,
    ⟨36, true, ((mkRat (182167) 1000000))⟩,
    ⟨489, true, ((mkRat (23739) 250000))⟩,
    ⟨78, true, ((mkRat (34631) 250000))⟩,
    ⟨146, true, ((mkRat (157263) 1000000))⟩,
    ⟨456, true, ((mkRat (128103) 1000000))⟩,
    ⟨69, true, ((mkRat (48019) 500000))⟩,
    ⟨135, true, ((mkRat (23557) 200000))⟩,
    ⟨79, true, ((mkRat (21647) 125000))⟩,
    ⟨379, true, ((mkRat (4821) 50000))⟩,
    ⟨389, true, ((mkRat (28463) 200000))⟩,
    ⟨13, false, ((mkRat (967769) 1000000))⟩,
    ⟨37, true, ((mkRat (368167) 1000000))⟩,
    ⟨49, false, ((mkRat (125003) 200000))⟩,
    ⟨134, true, ((mkRat (343263) 1000000))⟩,
    ⟨345, true, ((mkRat (314103) 1000000))⟩,
    ⟨347, true, ((mkRat (14121) 50000))⟩,
    ⟨348, true, ((mkRat (330271) 1000000))⟩,
    ⟨356, true, ((mkRat (102399) 1000000))⟩,
    ⟨459, true, ((mkRat (115637) 1000000))⟩,
    ⟨458, true, ((mkRat (62791) 250000))⟩,
    ⟨569, true, ((mkRat (22973) 200000))⟩,
    ⟨678, true, ((mkRat (98113) 1000000))⟩,
    ⟨457, false, ((mkRat (696461) 1000000))⟩,
    ⟨379, true, ((mkRat (18351) 125000))⟩,
    ⟨679, true, ((mkRat (1813) 15625))⟩,
    ⟨57, true, ((mkRat (16129) 125000))⟩,
    ⟨58, true, ((mkRat (58551) 500000))⟩,
    ⟨567, true, ((mkRat (124103) 1000000))⟩,
    ⟨46, false, ((mkRat (21923) 31250))⟩,
    ⟨467, false, ((mkRat (117779) 200000))⟩,
    ⟨46, true, ((mkRat (10201) 31250))⟩,
    ⟨69, true, ((mkRat (12417) 100000))⟩,
    ⟨39, true, ((mkRat (399337) 1000000))⟩,
    ⟨49, true, ((mkRat (301637) 1000000))⟩,
    ⟨345, true, ((mkRat (161751) 500000))⟩,
    ⟨347, true, ((mkRat (41601) 125000))⟩,
    ⟨359, true, ((mkRat (38783) 125000))⟩,
    ⟨467, true, ((mkRat (18877) 62500))⟩,
    ⟨35, true, ((mkRat (24063) 125000))⟩,
    ⟨38, true, ((mkRat (398137) 1000000))⟩,
    ⟨367, true, ((mkRat (19161) 200000))⟩,
    ⟨489, true, ((mkRat (19433) 200000))⟩,
    ⟨78, true, ((mkRat (144163) 1000000))⟩,
    ⟨146, true, ((mkRat (82409) 500000))⟩,
    ⟨456, true, ((mkRat (5721) 40000))⟩,
    ⟨157, true, ((mkRat (148387) 1000000))⟩,
    ⟨79, true, ((mkRat (181023) 1000000))⟩,
    ⟨389, true, ((mkRat (31461) 200000))⟩,
    ⟨13, false, ((mkRat (451753) 500000))⟩,
    ⟨38, true, ((mkRat (411707) 1000000))⟩,
    ⟨37, true, ((mkRat (92743) 250000))⟩,
    ⟨46, true, ((mkRat (13161) 40000))⟩,
    ⟨49, false, ((mkRat (311403) 500000))⟩,
    ⟨134, true, ((mkRat (175409) 500000))⟩,
    ⟨345, true, ((mkRat (42303) 125000))⟩,
    ⟨348, true, ((mkRat (34747) 100000))⟩,
    ⟨24, false, ((mkRat (451753) 500000))⟩,
    ⟨459, true, ((mkRat (60099) 500000))⟩,
    ⟨458, true, ((mkRat (10793) 40000))⟩,
    ⟨367, true, ((mkRat (24017) 250000))⟩,
    ⟨569, true, ((mkRat (5927) 50000))⟩,
    ⟨678, true, ((mkRat (49373) 500000))⟩,
    ⟨457, false, ((mkRat (696033) 1000000))⟩,
    ⟨379, true, ((mkRat (30731) 200000))⟩,
    ⟨679, true, ((mkRat (29761) 250000))⟩,
    ⟨57, true, ((mkRat (65331) 500000))⟩,
    ⟨58, true, ((mkRat (58759) 500000))⟩,
    ⟨567, true, ((mkRat (64051) 500000))⟩,
    ⟨16, false, ((mkRat (687649) 1000000))⟩,
    ⟨46, true, ((mkRat (331079) 1000000))⟩,
    ⟨69, true, ((mkRat (12481) 100000))⟩,
    ⟨17, true, ((mkRat (372049) 1000000))⟩,
    ⟨37, true, ((mkRat (74247) 200000))⟩,
    ⟨39, true, ((mkRat (399977) 1000000))⟩,
    ⟨49, true, ((mkRat (153099) 500000))⟩,
    ⟨347, true, ((mkRat (67931) 200000))⟩,
    ⟨359, true, ((mkRat (313939) 1000000))⟩,
    ⟨467, true, ((mkRat (76261) 250000))⟩,
    ⟨35, true, ((mkRat (96641) 500000))⟩,
    ⟨367, true, ((mkRat (12169) 125000))⟩,
    ⟨489, true, ((mkRat (97611) 1000000))⟩,
    ⟨78, true, ((mkRat (72977) 500000))⟩,
    ⟨146, true, ((mkRat (166559) 1000000))⟩,
    ⟨456, true, ((mkRat (144971) 1000000))⟩,
    ⟨135, true, ((mkRat (14763) 125000))⟩,
    ⟨157, true, ((mkRat (74771) 500000))⟩,
    ⟨79, true, ((mkRat (45541) 250000))⟩,
    ⟨389, true, ((mkRat (7923) 50000))⟩,
    ⟨13, false, ((mkRat (895951) 1000000))⟩,
    ⟨38, true, ((mkRat (214453) 500000))⟩,
    ⟨37, true, ((mkRat (372519) 1000000))⟩,
    ⟨49, false, ((mkRat (15559) 25000))⟩,
    ⟨134, true, ((mkRat (352559) 1000000))⟩,
    ⟨345, true, ((mkRat (34037) 100000))⟩,
    ⟨348, true, ((mkRat (349071) 1000000))⟩,
    ⟨24, false, ((mkRat (895951) 1000000))⟩,
    ⟨459, true, ((mkRat (121833) 1000000))⟩,
    ⟨458, true, ((mkRat (271339) 1000000))⟩,
    ⟨367, true, ((mkRat (97473) 1000000))⟩,
    ⟨569, true, ((mkRat (29743) 250000))⟩,
    ⟨678, true, ((mkRat (98947) 1000000))⟩,
    ⟨457, false, ((mkRat (347773) 500000))⟩,
    ⟨379, true, ((mkRat (154777) 1000000))⟩,
    ⟨679, true, ((mkRat (14937) 125000))⟩,
    ⟨57, true, ((mkRat (65463) 500000))⟩,
    ⟨58, true, ((mkRat (58801) 500000))⟩,
    ⟨567, true, ((mkRat (25729) 200000))⟩,
    ⟨16, false, ((mkRat (341099) 500000))⟩,
    ⟨46, true, ((mkRat (33171) 100000))⟩,
    ⟨69, true, ((mkRat (124917) 1000000))⟩,
    ⟨17, true, ((mkRat (93367) 250000))⟩,
    ⟨37, true, ((mkRat (2329) 6250))⟩,
    ⟨39, true, ((mkRat (100021) 250000))⟩,
    ⟨49, true, ((mkRat (307833) 1000000))⟩,
    ⟨347, true, ((mkRat (340777) 1000000))⟩,
    ⟨359, true, ((mkRat (314371) 1000000))⟩,
    ⟨467, true, ((mkRat (38187) 125000))⟩,
    ⟨35, true, ((mkRat (193437) 1000000))⟩,
    ⟨367, true, ((mkRat (97691) 1000000))⟩,
    ⟨489, true, ((mkRat (9777) 100000))⟩,
    ⟨78, true, ((mkRat (5929) 40000))⟩,
    ⟨146, true, ((mkRat (16693) 100000))⟩,
    ⟨456, true, ((mkRat (145231) 1000000))⟩,
    ⟨135, true, ((mkRat (1191) 10000))⟩,
    ⟨157, true, ((mkRat (150477) 1000000))⟩,
    ⟨79, true, ((mkRat (45653) 250000))⟩,
    ⟨389, true, ((mkRat (6351) 40000))⟩,
    ⟨13, false, ((mkRat (89421) 100000))⟩,
    ⟨38, true, ((mkRat (430507) 1000000))⟩,
    ⟨37, true, ((mkRat (186429) 500000))⟩,
    ⟨49, false, ((mkRat (622201) 1000000))⟩,
    ⟨134, true, ((mkRat (35293) 100000))⟩,
    ⟨345, true, ((mkRat (34063) 100000))⟩,
    ⟨348, true, ((mkRat (69909) 200000))⟩,
    ⟨24, false, ((mkRat (89421) 100000))⟩,
    ⟨459, true, ((mkRat (61143) 500000))⟩,
    ⟨458, true, ((mkRat (135783) 500000))⟩,
    ⟨367, true, ((mkRat (97711) 1000000))⟩,
    ⟨569, true, ((mkRat (119023) 1000000))⟩,
    ⟨678, true, ((mkRat (49601) 500000))⟩,
    ⟨457, false, ((mkRat (695447) 1000000))⟩,
    ⟨379, true, ((mkRat (31) 200))⟩,
    ⟨679, true, ((mkRat (14957) 125000))⟩,
    ⟨57, true, ((mkRat (65513) 500000))⟩,
    ⟨58, true, ((mkRat (1838) 15625))⟩,
    ⟨567, true, ((mkRat (25749) 200000))⟩,
    ⟨16, false, ((mkRat (340471) 500000))⟩,
    ⟨46, true, ((mkRat (165913) 500000))⟩,
    ⟨69, true, ((mkRat (124937) 1000000))⟩,
    ⟨17, true, ((mkRat (374503) 1000000))⟩,
    ⟨37, true, ((mkRat (186439) 500000))⟩,
    ⟨39, true, ((mkRat (50013) 125000))⟩,
    ⟨49, true, ((mkRat (154143) 500000))⟩,
    ⟨347, true, ((mkRat (341) 1000))⟩,
    ⟨359, true, ((mkRat (157211) 500000))⟩,
    ⟨467, true, ((mkRat (38207) 125000))⟩,
    ⟨35, true, ((mkRat (193489) 1000000))⟩,
    ⟨367, true, ((mkRat (48877) 500000))⟩,
    ⟨489, true, ((mkRat (48907) 500000))⟩,
    ⟨78, true, ((mkRat (37109) 250000))⟩,
    ⟨146, true, ((mkRat (20887) 125000))⟩,
    ⟨456, true, ((mkRat (145273) 1000000))⟩,
    ⟨135, true, ((mkRat (29833) 250000))⟩,
    ⟨157, true, ((mkRat (150683) 1000000))⟩,
    ⟨79, true, ((mkRat (182669) 1000000))⟩,
    ⟨389, true, ((mkRat (158839) 1000000))⟩,
    ⟨13, false, ((mkRat (893839) 1000000))⟩,
    ⟨38, true, ((mkRat (430981) 1000000))⟩,
    ⟨37, true, ((mkRat (372921) 1000000))⟩,
    ⟨49, false, ((mkRat (622157) 1000000))⟩,
    ⟨134, true, ((mkRat (44137) 125000))⟩,
    ⟨345, true, ((mkRat (5323) 15625))⟩,
    ⟨348, true, ((mkRat (349653) 1000000))⟩,
    ⟨24, false, ((mkRat (893839) 1000000))⟩,
    ⟨459, true, ((mkRat (61201) 500000))⟩,
    ⟨458, true, ((mkRat (54321) 200000))⟩,
    ⟨367, true, ((mkRat (48879) 500000))⟩,
    ⟨569, true, ((mkRat (119029) 1000000))⟩,
    ⟨678, true, ((mkRat (49613) 500000))⟩,
    ⟨457, false, ((mkRat (173853) 250000))⟩,
    ⟨379, true, ((mkRat (155049) 1000000))⟩,
    ⟨679, true, ((mkRat (119687) 1000000))⟩,
    ⟨57, true, ((mkRat (32761) 250000))⟩,
    ⟨58, true, ((mkRat (2941) 25000))⟩,
    ⟨567, true, ((mkRat (16097) 125000))⟩,
    ⟨16, false, ((mkRat (340337) 500000))⟩,
    ⟨46, true, ((mkRat (165931) 500000))⟩,
    ⟨69, true, ((mkRat (124943) 1000000))⟩,
    ⟨239, true, ((mkRat (21323) 200000))⟩,
    ⟨17, true, ((mkRat (374727) 1000000))⟩,
    ⟨37, true, ((mkRat (14917) 40000))⟩,
    ⟨39, true, ((mkRat (40011) 100000))⟩,
    ⟨49, true, ((mkRat (154201) 500000))⟩,
    ⟨347, true, ((mkRat (341049) 1000000))⟩,
    ⟨359, true, ((mkRat (78607) 250000))⟩,
    ⟨467, true, ((mkRat (305687) 1000000))⟩,
    ⟨35, true, ((mkRat (6047) 31250))⟩,
    ⟨367, true, ((mkRat (12221) 125000))⟩,
    ⟨489, true, ((mkRat (48913) 500000))⟩,
    ⟨78, true, ((mkRat (148499) 1000000))⟩,
    ⟨146, true, ((mkRat (83571) 500000))⟩,
    ⟨456, true, ((mkRat (454) 3125))⟩,
    ⟨135, true, ((mkRat (119381) 1000000))⟩,
    ⟨157, true, ((mkRat (150727) 1000000))⟩,
    ⟨79, true, ((mkRat (45671) 250000))⟩,
    ⟨389, true, ((mkRat (158853) 1000000))⟩,
    ⟨13, false, ((mkRat (893673) 1000000))⟩,
    ⟨38, true, ((mkRat (431089) 1000000))⟩,
    ⟨37, true, ((mkRat (74587) 200000))⟩,
    ⟨49, false, ((mkRat (124429) 200000))⟩,
    ⟨134, true, ((mkRat (176571) 500000))⟩,
    ⟨345, true, ((mkRat (340679) 1000000))⟩,
    ⟨348, true, ((mkRat (349679) 1000000))⟩,
    ⟨24, false, ((mkRat (893673) 1000000))⟩,
    ⟨459, true, ((mkRat (12243) 100000))⟩,
    ⟨458, true, ((mkRat (271613) 1000000))⟩,
    ⟨689, true, ((mkRat (100741) 1000000))⟩,
    ⟨678, true, ((mkRat (99233) 1000000))⟩,
    ⟨457, false, ((mkRat (695403) 1000000))⟩,
    ⟨379, true, ((mkRat (7753) 50000))⟩,
    ⟨679, true, ((mkRat (59847) 500000))⟩,
    ⟨57, true, ((mkRat (131049) 1000000))⟩,
    ⟨235, true, ((mkRat (105049) 1000000))⟩,
    ⟨567, true, ((mkRat (128783) 1000000))⟩,
    ⟨16, false, ((mkRat (340277) 500000))⟩,
    ⟨46, true, ((mkRat (33187) 100000))⟩,
    ⟨69, true, ((mkRat (24989) 200000))⟩,
    ⟨17, true, ((mkRat (46847) 125000))⟩,
    ⟨49, true, ((mkRat (30843) 100000))⟩,
    ⟨347, true, ((mkRat (17053) 50000))⟩,
    ⟨467, true, ((mkRat (152847) 500000))⟩,
    ⟨367, true, ((mkRat (9777) 100000))⟩,
    ⟨489, true, ((mkRat (24457) 250000))⟩,
    ⟨78, true, ((mkRat (148513) 1000000))⟩,
    ⟨146, true, ((mkRat (167153) 1000000))⟩,
    ⟨135, true, ((mkRat (29851) 250000))⟩,
    ⟨157, true, ((mkRat (30149) 200000))⟩,
    ⟨79, true, ((mkRat (182687) 1000000))⟩,
    ⟨13, false, ((mkRat (893627) 1000000))⟩,
    ⟨37, true, ((mkRat (372937) 1000000))⟩,
    ⟨49, false, ((mkRat (622143) 1000000))⟩,
    ⟨134, true, ((mkRat (353153) 1000000))⟩,
    ⟨24, false, ((mkRat (893627) 1000000))⟩,
    ⟨459, true, ((mkRat (122439) 1000000))⟩,
    ⟨367, true, ((mkRat (97771) 1000000))⟩,
    ⟨678, true, ((mkRat (19847) 200000))⟩,
    ⟨379, true, ((mkRat (77531) 500000))⟩,
    ⟨679, true, ((mkRat (7481) 62500))⟩,
    ⟨57, true, ((mkRat (2621) 20000))⟩,
    ⟨58, true, ((mkRat (117643) 1000000))⟩,
    ⟨16, false, ((mkRat (680521) 1000000))⟩,
    ⟨17, true, ((mkRat (74959) 200000))⟩,
    ⟨37, true, ((mkRat (186469) 500000))⟩,
    ⟨49, true, ((mkRat (308439) 1000000))⟩,
    ⟨347, true, ((mkRat (170531) 500000))⟩,
    ⟨467, true, ((mkRat (9553) 31250))⟩,
    ⟨489, true, ((mkRat (97829) 1000000))⟩,
    ⟨146, true, ((mkRat (41789) 250000))⟩,
    ⟨135, true, ((mkRat (11941) 100000))⟩,
    ⟨157, true, ((mkRat (150749) 1000000))⟩,
    ⟨389, true, ((mkRat (158857) 1000000))⟩,
    ⟨13, false, ((mkRat (55851) 62500))⟩,
    ⟨17, true, ((mkRat (374799) 1000000))⟩,
    ⟨49, false, ((mkRat (311071) 500000))⟩,
    ⟨134, true, ((mkRat (88289) 250000))⟩,
    ⟨348, true, ((mkRat (174843) 500000))⟩,
    ⟨459, true, ((mkRat (122441) 1000000))⟩,
    ⟨567, true, ((mkRat (25757) 200000))⟩,
    ⟨16, false, ((mkRat (680513) 1000000))⟩,
    ⟨46, true, ((mkRat (331873) 1000000))⟩,
    ⟨49, true, ((mkRat (308441) 1000000))⟩,
    ⟨489, true, ((mkRat (9783) 100000))⟩,
    ⟨146, true, ((mkRat (167157) 1000000))⟩,
    ⟨13, false, ((mkRat (893613) 1000000))⟩,
    ⟨38, true, ((mkRat (215561) 500000))⟩,
    ⟨134, true, ((mkRat (353157) 1000000))⟩,
    ⟨348, true, ((mkRat (349687) 1000000))⟩,
    ⟨468, true, ((mkRat (291571) 1000000))⟩,
    ⟨24, false, ((mkRat (893613) 1000000))⟩,
    ⟨459, true, ((mkRat (61221) 500000))⟩,
    ⟨49, true, ((mkRat (154221) 500000))⟩,
    ⟨135, true, ((mkRat (29853) 250000))⟩,
    ⟨158, true, ((mkRat (78513) 500000))⟩,
    ⟨245, true, ((mkRat (140769) 1000000))⟩,
    ⟨13, false, ((mkRat (223403) 250000))⟩,
    ⟨18, true, ((mkRat (367669) 1000000))⟩,
    ⟨24, true, ((mkRat (326769) 1000000))⟩,
    ⟨24, false, ((mkRat (223403) 250000))⟩]
theorem bittt_node_rmmppppmmmmpppppStage0Records_eq : bittt_node_rmmppppmmmmpppppStage0Records = bittt_node_rmmppppmmmmpppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppppStage0Area0_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area1_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area2_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area3_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area4_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area5_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area6_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area7_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area8_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area9_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area10_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area11_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area12_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area13_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area14_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area15_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area16_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area17_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area18_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area19_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area20_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area21_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area22_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area23_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area24_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records (288,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Area_checked :
    bittt_node_rmmppppmmmmpppppStage0.area.check .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 5)] bittt_node_rmmppppmmmmpppppStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppStage0Area0_checked, bittt_node_rmmppppmmmmpppppStage0Area1_checked, bittt_node_rmmppppmmmmpppppStage0Area2_checked, bittt_node_rmmppppmmmmpppppStage0Area3_checked, bittt_node_rmmppppmmmmpppppStage0Area4_checked, bittt_node_rmmppppmmmmpppppStage0Area5_checked, bittt_node_rmmppppmmmmpppppStage0Area6_checked, bittt_node_rmmppppmmmmpppppStage0Area7_checked, bittt_node_rmmppppmmmmpppppStage0Area8_checked, bittt_node_rmmppppmmmmpppppStage0Area9_checked, bittt_node_rmmppppmmmmpppppStage0Area10_checked, bittt_node_rmmppppmmmmpppppStage0Area11_checked, bittt_node_rmmppppmmmmpppppStage0Area12_checked, bittt_node_rmmppppmmmmpppppStage0Area13_checked, bittt_node_rmmppppmmmmpppppStage0Area14_checked, bittt_node_rmmppppmmmmpppppStage0Area15_checked, bittt_node_rmmppppmmmmpppppStage0Area16_checked, bittt_node_rmmppppmmmmpppppStage0Area17_checked, bittt_node_rmmppppmmmmpppppStage0Area18_checked, bittt_node_rmmppppmmmmpppppStage0Area19_checked, bittt_node_rmmppppmmmmpppppStage0Area20_checked, bittt_node_rmmppppmmmmpppppStage0Area21_checked, bittt_node_rmmppppmmmmpppppStage0Area22_checked, bittt_node_rmmppppmmmmpppppStage0Area23_checked, bittt_node_rmmppppmmmmpppppStage0Area24_checked]

theorem bittt_node_rmmppppmmmmpppppStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Factors_checked : bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppStage0Factors0_checked, bittt_node_rmmppppmmmmpppppStage0Factors1_checked, bittt_node_rmmppppmmmmpppppStage0Factors2_checked, bittt_node_rmmppppmmmmpppppStage0Factors3_checked]

def bittt_node_rmmppppmmmmpppppStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox1 : Box := [((mkRat (103513) 250000), (mkRat (223403) 250000)), ((mkRat (326769) 1000000), (mkRat (223403) 250000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (65859) 250000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0CutData1 = some bittt_node_rmmppppmmmmpppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox2 : Box := [((mkRat (417519) 1000000), (mkRat (210369) 250000)), ((mkRat (326769) 1000000), (mkRat (223403) 250000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (13009) 125000), (mkRat (65859) 250000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (880237) 1000000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox1 bittt_node_rmmppppmmmmpppppStage0CutData2 = some bittt_node_rmmppppmmmmpppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox3 : Box := [((mkRat (417519) 1000000), (mkRat (210369) 250000)), ((mkRat (326769) 1000000), (mkRat (223403) 250000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (13009) 125000), (mkRat (65859) 250000)), ((mkRat (114529) 1000000), (mkRat (67947) 125000)), ((mkRat (112771) 500000), (mkRat (629557) 1000000)), ((mkRat (172261) 500000), (mkRat (874263) 1000000)), ((mkRat (224231) 1000000), (mkRat (312261) 500000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (880237) 1000000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (431677) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox2 bittt_node_rmmppppmmmmpppppStage0CutData3 = some bittt_node_rmmppppmmmmpppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox4 : Box := [((mkRat (417519) 1000000), (mkRat (210369) 250000)), ((mkRat (326769) 1000000), (mkRat (223403) 250000)), ((mkRat (51327) 500000), (mkRat (25049) 62500)), ((mkRat (13009) 125000), (mkRat (65859) 250000)), ((mkRat (14559) 125000), (mkRat (67947) 125000)), ((mkRat (113641) 500000), (mkRat (629557) 1000000)), ((mkRat (356407) 1000000), (mkRat (874263) 1000000)), ((mkRat (235747) 1000000), (mkRat (312261) 500000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (880237) 1000000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (773241) 1000000)), ((mkRat (238201) 500000), (mkRat (431677) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox3 bittt_node_rmmppppmmmmpppppStage0CutData4 = some bittt_node_rmmppppmmmmpppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox5 : Box := [((mkRat (417519) 1000000), (mkRat (210369) 250000)), ((mkRat (326769) 1000000), (mkRat (210369) 250000)), ((mkRat (51327) 500000), (mkRat (395037) 1000000)), ((mkRat (13009) 125000), (mkRat (65859) 250000)), ((mkRat (14559) 125000), (mkRat (67947) 125000)), ((mkRat (113641) 500000), (mkRat (629557) 1000000)), ((mkRat (356407) 1000000), (mkRat (433029) 500000)), ((mkRat (235747) 1000000), (mkRat (312261) 500000)), ((mkRat (440513) 500000), 1), ((mkRat (246401) 500000), (mkRat (880237) 1000000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (179011) 500000), (mkRat (773241) 1000000)), ((mkRat (490517) 1000000), (mkRat (431677) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox4 bittt_node_rmmppppmmmmpppppStage0CutData5 = some bittt_node_rmmppppmmmmpppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox6 : Box := [((mkRat (417519) 1000000), (mkRat (210369) 250000)), ((mkRat (326769) 1000000), (mkRat (210369) 250000)), ((mkRat (2763) 25000), (mkRat (395037) 1000000)), ((mkRat (13009) 125000), (mkRat (65859) 250000)), ((mkRat (14559) 125000), (mkRat (67947) 125000)), ((mkRat (113641) 500000), (mkRat (629557) 1000000)), ((mkRat (356407) 1000000), (mkRat (433029) 500000)), ((mkRat (235747) 1000000), (mkRat (312261) 500000)), ((mkRat (88123) 100000), 1), ((mkRat (246401) 500000), (mkRat (440103) 500000)), ((mkRat (761629) 1000000), (mkRat (880399) 1000000)), ((mkRat (710719) 1000000), 1), ((mkRat (179011) 500000), (mkRat (773241) 1000000)), ((mkRat (490517) 1000000), (mkRat (431677) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox5 bittt_node_rmmppppmmmmpppppStage0CutData6 = some bittt_node_rmmppppmmmmpppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox7 : Box := [((mkRat (26101) 62500), (mkRat (210369) 250000)), ((mkRat (8289) 25000), (mkRat (210369) 250000)), ((mkRat (2763) 25000), (mkRat (395037) 1000000)), ((mkRat (2763) 25000), (mkRat (262269) 1000000)), ((mkRat (14559) 125000), (mkRat (67947) 125000)), ((mkRat (113641) 500000), (mkRat (629557) 1000000)), ((mkRat (356407) 1000000), (mkRat (433029) 500000)), ((mkRat (235747) 1000000), (mkRat (312261) 500000)), ((mkRat (88123) 100000), 1), ((mkRat (246401) 500000), (mkRat (440103) 500000)), ((mkRat (153593) 200000), (mkRat (880399) 1000000)), ((mkRat (710719) 1000000), 1), ((mkRat (179011) 500000), (mkRat (773241) 1000000)), ((mkRat (490517) 1000000), (mkRat (431677) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox6 bittt_node_rmmppppmmmmpppppStage0CutData7 = some bittt_node_rmmppppmmmmpppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox8 : Box := [((mkRat (26101) 62500), (mkRat (83751) 100000)), ((mkRat (8289) 25000), (mkRat (210369) 250000)), ((mkRat (2763) 25000), (mkRat (395037) 1000000)), ((mkRat (2763) 25000), (mkRat (262269) 1000000)), ((mkRat (14559) 125000), (mkRat (20083) 40000)), ((mkRat (113641) 500000), (mkRat (629557) 1000000)), ((mkRat (356407) 1000000), (mkRat (433029) 500000)), ((mkRat (235747) 1000000), (mkRat (312261) 500000)), ((mkRat (88123) 100000), 1), ((mkRat (511321) 1000000), (mkRat (879009) 1000000)), ((mkRat (153593) 200000), (mkRat (219793) 250000)), ((mkRat (710719) 1000000), 1), ((mkRat (179011) 500000), (mkRat (773241) 1000000)), ((mkRat (490517) 1000000), (mkRat (431677) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox7 bittt_node_rmmppppmmmmpppppStage0CutData8 = some bittt_node_rmmppppmmmmpppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox9 : Box := [((mkRat (26101) 62500), (mkRat (83751) 100000)), ((mkRat (8289) 25000), (mkRat (210369) 250000)), ((mkRat (2763) 25000), (mkRat (395037) 1000000)), ((mkRat (2763) 25000), (mkRat (262269) 1000000)), ((mkRat (14559) 125000), (mkRat (20083) 40000)), ((mkRat (113641) 500000), (mkRat (611067) 1000000)), ((mkRat (356407) 1000000), (mkRat (433029) 500000)), ((mkRat (122059) 500000), (mkRat (620673) 1000000)), ((mkRat (88123) 100000), 1), ((mkRat (511321) 1000000), (mkRat (879009) 1000000)), ((mkRat (153593) 200000), (mkRat (219793) 250000)), ((mkRat (710719) 1000000), 1), ((mkRat (179011) 500000), (mkRat (384893) 500000)), ((mkRat (490517) 1000000), (mkRat (861779) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox8 bittt_node_rmmppppmmmmpppppStage0CutData9 = some bittt_node_rmmppppmmmmpppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox10 : Box := [((mkRat (26101) 62500), (mkRat (83751) 100000)), ((mkRat (8289) 25000), (mkRat (210369) 250000)), ((mkRat (2763) 25000), (mkRat (395037) 1000000)), ((mkRat (2763) 25000), (mkRat (262269) 1000000)), ((mkRat (118119) 1000000), (mkRat (20083) 40000)), ((mkRat (114649) 500000), (mkRat (611067) 1000000)), ((mkRat (5608) 15625), (mkRat (2701) 3125)), ((mkRat (244653) 1000000), (mkRat (620673) 1000000)), ((mkRat (88123) 100000), 1), ((mkRat (511321) 1000000), (mkRat (879009) 1000000)), ((mkRat (153593) 200000), (mkRat (219793) 250000)), ((mkRat (710719) 1000000), 1), ((mkRat (179011) 500000), (mkRat (384893) 500000)), ((mkRat (490517) 1000000), (mkRat (861779) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox9 bittt_node_rmmppppmmmmpppppStage0CutData10 = some bittt_node_rmmppppmmmmpppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox11 : Box := [((mkRat (26101) 62500), (mkRat (83751) 100000)), ((mkRat (8289) 25000), (mkRat (83751) 100000)), ((mkRat (2763) 25000), (mkRat (390651) 1000000)), ((mkRat (2763) 25000), (mkRat (262269) 1000000)), ((mkRat (118119) 1000000), (mkRat (20083) 40000)), ((mkRat (114649) 500000), (mkRat (611067) 1000000)), ((mkRat (5608) 15625), (mkRat (2701) 3125)), ((mkRat (244653) 1000000), (mkRat (620673) 1000000)), ((mkRat (888981) 1000000), 1), ((mkRat (511321) 1000000), (mkRat (879009) 1000000)), ((mkRat (153593) 200000), (mkRat (219793) 250000)), ((mkRat (710719) 1000000), 1), ((mkRat (362653) 1000000), (mkRat (384893) 500000)), ((mkRat (498069) 1000000), (mkRat (861779) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox10 bittt_node_rmmppppmmmmpppppStage0CutData11 = some bittt_node_rmmppppmmmmpppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox12 : Box := [((mkRat (26101) 62500), (mkRat (83751) 100000)), ((mkRat (33313) 100000), (mkRat (83751) 100000)), ((mkRat (111043) 1000000), (mkRat (390651) 1000000)), ((mkRat (2763) 25000), (mkRat (262269) 1000000)), ((mkRat (118119) 1000000), (mkRat (20083) 40000)), ((mkRat (114649) 500000), (mkRat (611067) 1000000)), ((mkRat (5608) 15625), (mkRat (2701) 3125)), ((mkRat (244653) 1000000), (mkRat (620673) 1000000)), ((mkRat (888981) 1000000), 1), ((mkRat (511321) 1000000), (mkRat (43949) 50000)), ((mkRat (153593) 200000), (mkRat (109873) 125000)), ((mkRat (143449) 200000), 1), ((mkRat (362653) 1000000), (mkRat (384893) 500000)), ((mkRat (498069) 1000000), (mkRat (861779) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox11 bittt_node_rmmppppmmmmpppppStage0CutData12 = some bittt_node_rmmppppmmmmpppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox13 : Box := [((mkRat (26143) 62500), (mkRat (83751) 100000)), ((mkRat (33313) 100000), (mkRat (83751) 100000)), ((mkRat (111043) 1000000), (mkRat (390651) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118119) 1000000), (mkRat (20083) 40000)), ((mkRat (114649) 500000), (mkRat (611067) 1000000)), ((mkRat (5608) 15625), (mkRat (2701) 3125)), ((mkRat (244653) 1000000), (mkRat (620673) 1000000)), ((mkRat (888981) 1000000), 1), ((mkRat (26061) 50000), (mkRat (43949) 50000)), ((mkRat (773269) 1000000), (mkRat (109873) 125000)), ((mkRat (143449) 200000), 1), ((mkRat (362653) 1000000), (mkRat (384893) 500000)), ((mkRat (498069) 1000000), (mkRat (861779) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox12 bittt_node_rmmppppmmmmpppppStage0CutData13 = some bittt_node_rmmppppmmmmpppppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData14 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox14 : Box := [((mkRat (26143) 62500), (mkRat (416529) 500000)), ((mkRat (33313) 100000), (mkRat (83751) 100000)), ((mkRat (111043) 1000000), (mkRat (390651) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118119) 1000000), (mkRat (9907) 20000)), ((mkRat (114649) 500000), (mkRat (151131) 250000)), ((mkRat (5608) 15625), (mkRat (2701) 3125)), ((mkRat (244653) 1000000), (mkRat (620673) 1000000)), ((mkRat (888981) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (773269) 1000000), (mkRat (878897) 1000000)), ((mkRat (143449) 200000), 1), ((mkRat (362653) 1000000), (mkRat (384893) 500000)), ((mkRat (498069) 1000000), (mkRat (861779) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox13 bittt_node_rmmppppmmmmpppppStage0CutData14 = some bittt_node_rmmppppmmmmpppppStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData15 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox15 : Box := [((mkRat (26143) 62500), (mkRat (416529) 500000)), ((mkRat (33313) 100000), (mkRat (83751) 100000)), ((mkRat (111043) 1000000), (mkRat (390651) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (114649) 500000), (mkRat (151131) 250000)), ((mkRat (5608) 15625), (mkRat (2701) 3125)), ((mkRat (245351) 1000000), (mkRat (620279) 1000000)), ((mkRat (888981) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (773269) 1000000), (mkRat (878897) 1000000)), ((mkRat (143449) 200000), 1), ((mkRat (362653) 1000000), (mkRat (30743) 40000)), ((mkRat (498069) 1000000), (mkRat (861103) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox14 bittt_node_rmmppppmmmmpppppStage0CutData15 = some bittt_node_rmmppppmmmmpppppStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData16 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox16 : Box := [((mkRat (26143) 62500), (mkRat (416529) 500000)), ((mkRat (33313) 100000), (mkRat (83751) 100000)), ((mkRat (111043) 1000000), (mkRat (390651) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (9221) 40000), (mkRat (151131) 250000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (620279) 1000000)), ((mkRat (888981) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (773269) 1000000), (mkRat (878897) 1000000)), ((mkRat (143449) 200000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (498069) 1000000), (mkRat (861103) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox15 bittt_node_rmmppppmmmmpppppStage0CutData16 = some bittt_node_rmmppppmmmmpppppStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData17 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmppppmmmmpppppStage0CutBox17 : Box := [((mkRat (26143) 62500), (mkRat (416529) 500000)), ((mkRat (33313) 100000), (mkRat (416529) 500000)), ((mkRat (111043) 1000000), (mkRat (390293) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (9221) 40000), (mkRat (151131) 250000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (620279) 1000000)), ((mkRat (894387) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (773269) 1000000), (mkRat (439441) 500000)), ((mkRat (143449) 200000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (49909) 100000), (mkRat (861103) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox16 bittt_node_rmmppppmmmmpppppStage0CutData17 = some bittt_node_rmmppppmmmmpppppStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage0CutData18 : List Cut := (bittt_node_rmmppppmmmmpppppStage0.coordinate.updates.drop 85).take 1
def bittt_node_rmmppppmmmmpppppStage0CutBox18 : Box := [((mkRat (26143) 62500), (mkRat (416529) 500000)), ((mkRat (33313) 100000), (mkRat (416529) 500000)), ((mkRat (111043) 1000000), (mkRat (390293) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (9221) 40000), (mkRat (151131) 250000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (620279) 1000000)), ((mkRat (894387) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (773269) 1000000), (mkRat (439441) 500000)), ((mkRat (358853) 500000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (49909) 100000), (mkRat (861103) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage0Cut18_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0CutBox17 bittt_node_rmmppppmmmmpppppStage0CutData18 = some bittt_node_rmmppppmmmmpppppStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppppStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppppStage0CutData1 ++ (bittt_node_rmmppppmmmmpppppStage0CutData2 ++ (bittt_node_rmmppppmmmmpppppStage0CutData3 ++ (bittt_node_rmmppppmmmmpppppStage0CutData4 ++ (bittt_node_rmmppppmmmmpppppStage0CutData5 ++ (bittt_node_rmmppppmmmmpppppStage0CutData6 ++ (bittt_node_rmmppppmmmmpppppStage0CutData7 ++ (bittt_node_rmmppppmmmmpppppStage0CutData8 ++ (bittt_node_rmmppppmmmmpppppStage0CutData9 ++ (bittt_node_rmmppppmmmmpppppStage0CutData10 ++ (bittt_node_rmmppppmmmmpppppStage0CutData11 ++ (bittt_node_rmmppppmmmmpppppStage0CutData12 ++ (bittt_node_rmmppppmmmmpppppStage0CutData13 ++ (bittt_node_rmmppppmmmmpppppStage0CutData14 ++ (bittt_node_rmmppppmmmmpppppStage0CutData15 ++ (bittt_node_rmmppppmmmmpppppStage0CutData16 ++ (bittt_node_rmmppppmmmmpppppStage0CutData17 ++ (bittt_node_rmmppppmmmmpppppStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppppStage0CutBox18 = bittt_node_rmmppppmmmmpppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0Input updates = some bittt_node_rmmppppmmmmpppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage0Cut17_checked (bittt_node_rmmppppmmmmpppppStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmmppppmmmmpppppStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppppStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppppStage0Input bittt_node_rmmppppmmmmpppppStage0Facts5 bittt_node_rmmppppmmmmpppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppppStage0Factors_checked bittt_node_rmmppppmmmmpppppStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppppStage0_checked : bittt_node_rmmppppmmmmpppppStage0.check .bittt bittt_node_rmmppppmmmmpppppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppppStage0Signs_checked bittt_node_rmmppppmmmmpppppStage0Area_checked (bittt_node_rmmppppmmmmpppppStage0Records_eq ▸ bittt_node_rmmppppmmmmpppppStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppppStage1Input : Box := [((mkRat (26143) 62500), (mkRat (416529) 500000)), ((mkRat (33313) 100000), (mkRat (416529) 500000)), ((mkRat (111043) 1000000), (mkRat (390293) 1000000)), ((mkRat (111043) 1000000), (mkRat (25791) 100000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (9221) 40000), (mkRat (151131) 250000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (620279) 1000000)), ((mkRat (894387) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (773269) 1000000), (mkRat (439441) 500000)), ((mkRat (358853) 500000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (49909) 100000), (mkRat (861103) 1000000))]

def bittt_node_rmmppppmmmmpppppStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmpppppStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppppStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppppStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage1Facts0
theorem bittt_node_rmmppppmmmmpppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts0 bittt_node_rmmppppmmmmpppppStage1SignData1 = some bittt_node_rmmppppmmmmpppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppppStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppppStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage1Facts1
theorem bittt_node_rmmppppmmmmpppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts1 bittt_node_rmmppppmmmmpppppStage1SignData2 = some bittt_node_rmmppppmmmmpppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppppStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppppStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage1Facts2
theorem bittt_node_rmmppppmmmmpppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts2 bittt_node_rmmppppmmmmpppppStage1SignData3 = some bittt_node_rmmppppmmmmpppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppppStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppppStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage1Facts3
theorem bittt_node_rmmppppmmmmpppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts3 bittt_node_rmmppppmmmmpppppStage1SignData4 = some bittt_node_rmmppppmmmmpppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppppStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppppStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppStage1Facts4
theorem bittt_node_rmmppppmmmmpppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts4 bittt_node_rmmppppmmmmpppppStage1SignData5 = some bittt_node_rmmppppmmmmpppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts0 bittt_node_rmmppppmmmmpppppStage1.signs = some bittt_node_rmmppppmmmmpppppStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppppStage1SignData1 ++ (bittt_node_rmmppppmmmmpppppStage1SignData2 ++ (bittt_node_rmmppppmmmmpppppStage1SignData3 ++ (bittt_node_rmmppppmmmmpppppStage1SignData4 ++ (bittt_node_rmmppppmmmmpppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts0 steps = some bittt_node_rmmppppmmmmpppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppppStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppStage1Signs4_checked (bittt_node_rmmppppmmmmpppppStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppppStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.area.seeds (56,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Seeds_checked : bittt_node_rmmppppmmmmpppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppStage1Seeds0_checked, bittt_node_rmmppppmmmmpppppStage1Seeds1_checked, bittt_node_rmmppppmmmmpppppStage1Seeds2_checked, bittt_node_rmmppppmmmmpppppStage1Seeds3_checked, bittt_node_rmmppppmmmmpppppStage1Seeds4_checked, bittt_node_rmmppppmmmmpppppStage1Seeds5_checked, bittt_node_rmmppppmmmmpppppStage1Seeds6_checked, bittt_node_rmmppppmmmmpppppStage1Seeds7_checked]

def bittt_node_rmmppppmmmmpppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (26143) 62500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (23381959341) 62500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (89933953237) 100000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (187342253787) 500000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (16233509479) 100000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (57702039841) 250000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (173496407841) 250000000000))⟩,
    ⟨13, false, ((mkRat (416529) 500000))⟩,
    ⟨24, false, ((mkRat (416529) 500000))⟩,
    ⟨34, false, ((mkRat (987669452151) 1000000000000))⟩,
    ⟨37, false, ((mkRat (779568584359) 1000000000000))⟩,
    ⟨39, false, ((mkRat (820711219793) 1000000000000))⟩,
    ⟨47, false, ((mkRat (47106108377) 50000000000))⟩,
    ⟨48, false, ((mkRat (399592886321) 500000000000))⟩,
    ⟨134, false, ((mkRat (13219071159) 20000000000))⟩,
    ⟨137, false, ((mkRat (767841) 1000000))⟩,
    ⟨147, false, ((mkRat (142570530481) 250000000000))⟩,
    ⟨347, false, ((mkRat (682577631837) 1000000000000))⟩,
    ⟨348, false, ((mkRat (682575853923) 1000000000000))⟩,
    ⟨357, false, ((mkRat (676881787299) 1000000000000))⟩,
    ⟨49, false, ((mkRat (306593) 500000))⟩,
    ⟨35, true, ((mkRat (35743) 200000))⟩,
    ⟨58, true, ((mkRat (119361) 1000000))⟩,
    ⟨36, true, ((mkRat (185397) 1000000))⟩,
    ⟨489, true, ((mkRat (6003) 62500))⟩,
    ⟨78, true, ((mkRat (72803) 500000))⟩,
    ⟨135, true, ((mkRat (16113) 125000))⟩,
    ⟨146, true, ((mkRat (80353) 500000))⟩,
    ⟨79, true, ((mkRat (2851) 25000))⟩,
    ⟨459, true, ((mkRat (13183) 125000))⟩,
    ⟨69, true, ((mkRat (98267) 1000000))⟩,
    ⟨135, true, ((mkRat (34137) 250000))⟩,
    ⟨157, true, ((mkRat (148489) 1000000))⟩,
    ⟨79, true, ((mkRat (36077) 200000))⟩,
    ⟨379, true, ((mkRat (3077) 31250))⟩,
    ⟨389, true, ((mkRat (144761) 1000000))⟩,
    ⟨39, true, ((mkRat (379153) 1000000))⟩,
    ⟨37, true, ((mkRat (371397) 1000000))⟩,
    ⟨49, true, ((mkRat (36433) 125000))⟩,
    ⟨134, true, ((mkRat (173353) 500000))⟩,
    ⟨347, true, ((mkRat (17779) 62500))⟩,
    ⟨348, true, ((mkRat (333809) 1000000))⟩,
    ⟨345, true, ((mkRat (41991) 125000))⟩,
    ⟨356, true, ((mkRat (105381) 1000000))⟩,
    ⟨459, true, ((mkRat (12553) 100000))⟩,
    ⟨458, true, ((mkRat (66869) 250000))⟩,
    ⟨569, true, ((mkRat (115189) 1000000))⟩,
    ⟨678, true, ((mkRat (98961) 1000000))⟩,
    ⟨489, true, ((mkRat (48639) 500000))⟩,
    ⟨457, false, ((mkRat (340479) 500000))⟩,
    ⟨49, false, ((mkRat (152227) 250000))⟩,
    ⟨379, true, ((mkRat (149167) 1000000))⟩,
    ⟨679, true, ((mkRat (58409) 500000))⟩,
    ⟨35, true, ((mkRat (195267) 1000000))⟩,
    ⟨57, true, ((mkRat (66773) 500000))⟩,
    ⟨58, true, ((mkRat (601) 5000))⟩,
    ⟨567, true, ((mkRat (62523) 500000))⟩,
    ⟨46, false, ((mkRat (696643) 1000000))⟩,
    ⟨467, false, ((mkRat (114147) 200000))⟩,
    ⟨46, true, ((mkRat (335529) 1000000))⟩,
    ⟨69, true, ((mkRat (63061) 500000))⟩,
    ⟨13, true, ((mkRat (84963) 200000))⟩,
    ⟨17, true, ((mkRat (75007) 200000))⟩,
    ⟨39, true, ((mkRat (404519) 1000000))⟩,
    ⟨49, true, ((mkRat (31153) 100000))⟩,
    ⟨347, true, ((mkRat (335167) 1000000))⟩,
    ⟨359, true, ((mkRat (31357) 100000))⟩,
    ⟨467, true, ((mkRat (151409) 500000))⟩,
    ⟨35, true, ((mkRat (199141) 1000000))⟩,
    ⟨38, true, ((mkRat (412577) 1000000))⟩,
    ⟨36, true, ((mkRat (46579) 250000))⟩,
    ⟨367, true, ((mkRat (98197) 1000000))⟩,
    ⟨348, true, ((mkRat (41959) 125000))⟩,
    ⟨489, true, ((mkRat (99259) 1000000))⟩,
    ⟨78, true, ((mkRat (150769) 1000000))⟩,
    ⟨146, true, ((mkRat (168893) 1000000))⟩,
    ⟨456, true, ((mkRat (7491) 50000))⟩,
    ⟨157, true, ((mkRat (81239) 500000))⟩,
    ⟨79, true, ((mkRat (188741) 1000000))⟩,
    ⟨389, true, ((mkRat (160991) 1000000))⟩,
    ⟨13, true, ((mkRat (428689) 1000000))⟩,
    ⟨38, true, ((mkRat (17433) 40000))⟩,
    ⟨37, true, ((mkRat (377513) 1000000))⟩,
    ⟨39, true, ((mkRat (202719) 500000))⟩,
    ⟨46, true, ((mkRat (16791) 50000))⟩,
    ⟨49, false, ((mkRat (606927) 1000000))⟩,
    ⟨134, true, ((mkRat (354893) 1000000))⟩,
    ⟨345, true, ((mkRat (348201) 1000000))⟩,
    ⟨348, true, ((mkRat (1413) 4000))⟩,
    ⟨356, true, ((mkRat (21101) 200000))⟩,
    ⟨459, true, ((mkRat (128819) 1000000))⟩,
    ⟨458, true, ((mkRat (27793) 100000))⟩,
    ⟨367, true, ((mkRat (98773) 1000000))⟩,
    ⟨569, true, ((mkRat (119313) 1000000))⟩,
    ⟨678, true, ((mkRat (49773) 500000))⟩,
    ⟨457, false, ((mkRat (679969) 1000000))⟩,
    ⟨379, true, ((mkRat (156517) 1000000))⟩,
    ⟨679, true, ((mkRat (119967) 1000000))⟩,
    ⟨35, true, ((mkRat (49983) 250000))⟩,
    ⟨57, true, ((mkRat (135263) 1000000))⟩,
    ⟨58, true, ((mkRat (7537) 62500))⟩,
    ⟨567, true, ((mkRat (64641) 500000))⟩,
    ⟨36, true, ((mkRat (186861) 1000000))⟩,
    ⟨46, true, ((mkRat (68137) 200000))⟩,
    ⟨69, true, ((mkRat (31719) 250000))⟩,
    ⟨13, true, ((mkRat (10737) 25000))⟩,
    ⟨17, true, ((mkRat (390741) 1000000))⟩,
    ⟨37, true, ((mkRat (189317) 500000))⟩,
    ⟨39, true, ((mkRat (406737) 1000000))⟩,
    ⟨49, true, ((mkRat (314819) 1000000))⟩,
    ⟨347, true, ((mkRat (342517) 1000000))⟩,
    ⟨359, true, ((mkRat (158909) 500000))⟩,
    ⟨457, true, ((mkRat (314819) 1000000))⟩,
    ⟨467, true, ((mkRat (305967) 1000000))⟩,
    ⟨35, true, ((mkRat (200131) 1000000))⟩,
    ⟨36, true, ((mkRat (46743) 250000))⟩,
    ⟨367, true, ((mkRat (100493) 1000000))⟩,
    ⟨489, true, ((mkRat (99583) 1000000))⟩,
    ⟨78, true, ((mkRat (153937) 1000000))⟩,
    ⟨146, true, ((mkRat (171743) 1000000))⟩,
    ⟨456, true, ((mkRat (30459) 200000))⟩,
    ⟨157, true, ((mkRat (163851) 1000000))⟩,
    ⟨79, true, ((mkRat (95087) 500000))⟩,
    ⟨389, true, ((mkRat (162609) 1000000))⟩,
    ⟨13, true, ((mkRat (429679) 1000000))⟩,
    ⟨38, true, ((mkRat (453403) 1000000))⟩,
    ⟨37, true, ((mkRat (76093) 200000))⟩,
    ⟨39, true, ((mkRat (6357) 15625))⟩,
    ⟨49, false, ((mkRat (606603) 1000000))⟩,
    ⟨134, true, ((mkRat (357743) 1000000))⟩,
    ⟨345, true, ((mkRat (877) 2500))⟩,
    ⟨348, true, ((mkRat (44399) 125000))⟩,
    ⟨356, true, ((mkRat (105593) 1000000))⟩,
    ⟨459, true, ((mkRat (64679) 500000))⟩,
    ⟨458, true, ((mkRat (279939) 1000000))⟩,
    ⟨367, true, ((mkRat (20133) 200000))⟩,
    ⟨569, true, ((mkRat (5991) 50000))⟩,
    ⟨678, true, ((mkRat (19981) 200000))⟩,
    ⟨39, false, ((mkRat (164127) 200000))⟩,
    ⟨457, false, ((mkRat (679507) 1000000))⟩,
    ⟨379, true, ((mkRat (31571) 200000))⟩,
    ⟨679, true, ((mkRat (60251) 500000))⟩,
    ⟨35, true, ((mkRat (40051) 200000))⟩,
    ⟨57, true, ((mkRat (27111) 200000))⟩,
    ⟨58, true, ((mkRat (120657) 1000000))⟩,
    ⟨567, true, ((mkRat (64933) 500000))⟩,
    ⟨36, true, ((mkRat (187) 1000))⟩,
    ⟨46, true, ((mkRat (341459) 1000000))⟩,
    ⟨69, true, ((mkRat (25401) 200000))⟩,
    ⟨13, true, ((mkRat (429803) 1000000))⟩,
    ⟨17, true, ((mkRat (196203) 500000))⟩,
    ⟨37, true, ((mkRat (76133) 200000))⟩,
    ⟨39, true, ((mkRat (81401) 200000))⟩,
    ⟨49, true, ((mkRat (157679) 500000))⟩,
    ⟨347, true, ((mkRat (68771) 200000))⟩,
    ⟨359, true, ((mkRat (318413) 1000000))⟩,
    ⟨457, true, ((mkRat (157679) 500000))⟩,
    ⟨467, true, ((mkRat (153251) 500000))⟩,
    ⟨35, true, ((mkRat (200279) 1000000))⟩,
    ⟨36, true, ((mkRat (93509) 500000))⟩,
    ⟨367, true, ((mkRat (100953) 1000000))⟩,
    ⟨489, true, ((mkRat (99637) 1000000))⟩,
    ⟨78, true, ((mkRat (39083) 250000))⟩,
    ⟨146, true, ((mkRat (86141) 500000))⟩,
    ⟨456, true, ((mkRat (153207) 1000000))⟩,
    ⟨157, true, ((mkRat (20521) 125000))⟩,
    ⟨79, true, ((mkRat (190683) 1000000))⟩,
    ⟨389, true, ((mkRat (81489) 500000))⟩,
    ⟨13, true, ((mkRat (429827) 1000000))⟩,
    ⟨38, true, ((mkRat (91069) 200000))⟩,
    ⟨37, true, ((mkRat (380971) 1000000))⟩,
    ⟨39, true, ((mkRat (407023) 1000000))⟩,
    ⟨49, false, ((mkRat (606549) 1000000))⟩,
    ⟨134, true, ((mkRat (179141) 500000))⟩,
    ⟨345, true, ((mkRat (1759) 5000))⟩,
    ⟨348, true, ((mkRat (71123) 200000))⟩,
    ⟨356, true, ((mkRat (105599) 1000000))⟩,
    ⟨459, true, ((mkRat (129447) 1000000))⟩,
    ⟨458, true, ((mkRat (140341) 500000))⟩,
    ⟨367, true, ((mkRat (50491) 500000))⟩,
    ⟨569, true, ((mkRat (119891) 1000000))⟩,
    ⟨678, true, ((mkRat (100177) 1000000))⟩,
    ⟨39, false, ((mkRat (205129) 250000))⟩,
    ⟨457, false, ((mkRat (67943) 100000))⟩,
    ⟨379, true, ((mkRat (158093) 1000000))⟩,
    ⟨679, true, ((mkRat (30169) 250000))⟩,
    ⟨35, true, ((mkRat (200299) 1000000))⟩,
    ⟨57, true, ((mkRat (27129) 200000))⟩,
    ⟨58, true, ((mkRat (120667) 1000000))⟩,
    ⟨567, true, ((mkRat (64989) 500000))⟩,
    ⟨36, true, ((mkRat (187021) 1000000))⟩,
    ⟨46, true, ((mkRat (341597) 1000000))⟩,
    ⟨69, true, ((mkRat (127027) 1000000))⟩,
    ⟨13, true, ((mkRat (429847) 1000000))⟩,
    ⟨17, true, ((mkRat (392813) 1000000))⟩,
    ⟨37, true, ((mkRat (381003) 1000000))⟩,
    ⟨39, true, ((mkRat (50881) 125000))⟩,
    ⟨49, true, ((mkRat (315447) 1000000))⟩,
    ⟨347, true, ((mkRat (344093) 1000000))⟩,
    ⟨359, true, ((mkRat (31849) 100000))⟩,
    ⟨457, true, ((mkRat (315447) 1000000))⟩,
    ⟨467, true, ((mkRat (76669) 250000))⟩,
    ⟨35, true, ((mkRat (200303) 1000000))⟩,
    ⟨36, true, ((mkRat (11689) 62500))⟩,
    ⟨367, true, ((mkRat (12629) 125000))⟩,
    ⟨489, true, ((mkRat (19929) 200000))⟩,
    ⟨78, true, ((mkRat (39149) 250000))⟩,
    ⟨146, true, ((mkRat (34479) 200000))⟩,
    ⟨456, true, ((mkRat (9587) 62500))⟩,
    ⟨157, true, ((mkRat (164223) 1000000))⟩,
    ⟨79, true, ((mkRat (190751) 1000000))⟩,
    ⟨389, true, ((mkRat (1019) 6250))⟩,
    ⟨38, true, ((mkRat (56971) 125000))⟩,
    ⟨37, true, ((mkRat (5954) 15625))⟩,
    ⟨39, true, ((mkRat (407051) 1000000))⟩,
    ⟨49, false, ((mkRat (606541) 1000000))⟩,
    ⟨134, true, ((mkRat (71679) 200000))⟩,
    ⟨345, true, ((mkRat (351991) 1000000))⟩,
    ⟨348, true, ((mkRat (71137) 200000))⟩,
    ⟨356, true, ((mkRat (66) 625))⟩,
    ⟨459, true, ((mkRat (129461) 1000000))⟩,
    ⟨458, true, ((mkRat (280823) 1000000))⟩,
    ⟨367, true, ((mkRat (101037) 1000000))⟩,
    ⟨569, true, ((mkRat (1199) 10000))⟩,
    ⟨678, true, ((mkRat (6263) 62500))⟩,
    ⟨39, false, ((mkRat (51281) 62500))⟩,
    ⟨457, false, ((mkRat (679419) 1000000))⟩,
    ⟨379, true, ((mkRat (31627) 200000))⟩,
    ⟨679, true, ((mkRat (12071) 100000))⟩,
    ⟨35, true, ((mkRat (100153) 500000))⟩,
    ⟨57, true, ((mkRat (135657) 1000000))⟩,
    ⟨58, true, ((mkRat (120669) 1000000))⟩,
    ⟨567, true, ((mkRat (130011) 1000000))⟩,
    ⟨46, true, ((mkRat (170819) 500000))⟩,
    ⟨69, true, ((mkRat (127033) 1000000))⟩,
    ⟨13, true, ((mkRat (214927) 500000))⟩,
    ⟨17, true, ((mkRat (4911) 12500))⟩,
    ⟨37, true, ((mkRat (381061) 1000000))⟩,
    ⟨39, true, ((mkRat (407057) 1000000))⟩,
    ⟨49, true, ((mkRat (315461) 1000000))⟩,
    ⟨347, true, ((mkRat (68827) 200000))⟩,
    ⟨359, true, ((mkRat (637) 2000))⟩,
    ⟨457, true, ((mkRat (315461) 1000000))⟩,
    ⟨467, true, ((mkRat (30671) 100000))⟩,
    ⟨35, true, ((mkRat (200307) 1000000))⟩,
    ⟨36, true, ((mkRat (7481) 40000))⟩,
    ⟨367, true, ((mkRat (50523) 500000))⟩,
    ⟨489, true, ((mkRat (99647) 1000000))⟩,
    ⟨78, true, ((mkRat (78327) 500000))⟩,
    ⟨146, true, ((mkRat (2694) 15625))⟩,
    ⟨456, true, ((mkRat (30687) 200000))⟩,
    ⟨157, true, ((mkRat (20529) 125000))⟩,
    ⟨79, true, ((mkRat (38153) 200000))⟩,
    ⟨389, true, ((mkRat (163051) 1000000))⟩,
    ⟨38, true, ((mkRat (227919) 500000))⟩,
    ⟨37, true, ((mkRat (381071) 1000000))⟩,
    ⟨39, true, ((mkRat (203529) 500000))⟩,
    ⟨49, false, ((mkRat (606539) 1000000))⟩,
    ⟨134, true, ((mkRat (22401) 62500))⟩,
    ⟨345, true, ((mkRat (70407) 200000))⟩,
    ⟨348, true, ((mkRat (177849) 500000))⟩,
    ⟨459, true, ((mkRat (129463) 1000000))⟩,
    ⟨458, true, ((mkRat (56171) 200000))⟩,
    ⟨367, true, ((mkRat (101047) 1000000))⟩,
    ⟨569, true, ((mkRat (119901) 1000000))⟩,
    ⟨678, true, ((mkRat (50107) 500000))⟩,
    ⟨39, false, ((mkRat (820493) 1000000))⟩,
    ⟨457, false, ((mkRat (84927) 125000))⟩,
    ⟨379, true, ((mkRat (79071) 500000))⟩,
    ⟨679, true, ((mkRat (30179) 250000))⟩,
    ⟨35, true, ((mkRat (50077) 250000))⟩,
    ⟨57, true, ((mkRat (6783) 50000))⟩,
    ⟨567, true, ((mkRat (130017) 1000000))⟩,
    ⟨46, true, ((mkRat (68329) 200000))⟩,
    ⟨69, true, ((mkRat (25407) 200000))⟩,
    ⟨239, true, ((mkRat (122147) 1000000))⟩,
    ⟨13, true, ((mkRat (13433) 31250))⟩,
    ⟨17, true, ((mkRat (98223) 250000))⟩,
    ⟨37, true, ((mkRat (23817) 62500))⟩,
    ⟨49, true, ((mkRat (315463) 1000000))⟩,
    ⟨347, true, ((mkRat (172071) 500000))⟩,
    ⟨359, true, ((mkRat (318501) 1000000))⟩,
    ⟨467, true, ((mkRat (76679) 250000))⟩,
    ⟨367, true, ((mkRat (12631) 125000))⟩,
    ⟨78, true, ((mkRat (156663) 1000000))⟩,
    ⟨146, true, ((mkRat (8621) 50000))⟩,
    ⟨157, true, ((mkRat (82117) 500000))⟩,
    ⟨389, true, ((mkRat (163053) 1000000))⟩,
    ⟨17, true, ((mkRat (196447) 500000))⟩,
    ⟨38, true, ((mkRat (455851) 1000000))⟩,
    ⟨37, true, ((mkRat (381073) 1000000))⟩,
    ⟨134, true, ((mkRat (17921) 50000))⟩,
    ⟨348, true, ((mkRat (3557) 10000))⟩,
    ⟨459, true, ((mkRat (16183) 125000))⟩,
    ⟨689, true, ((mkRat (101357) 1000000))⟩,
    ⟨678, true, ((mkRat (20043) 200000))⟩,
    ⟨379, true, ((mkRat (158143) 1000000))⟩,
    ⟨679, true, ((mkRat (120717) 1000000))⟩,
    ⟨235, true, ((mkRat (118599) 1000000))⟩,
    ⟨49, true, ((mkRat (39433) 125000))⟩,
    ⟨347, true, ((mkRat (344143) 1000000))⟩,
    ⟨467, true, ((mkRat (306717) 1000000))⟩,
    ⟨468, true, ((mkRat (73501) 250000))⟩,
    ⟨367, true, ((mkRat (101049) 1000000))⟩,
    ⟨78, true, ((mkRat (31333) 200000))⟩,
    ⟨146, true, ((mkRat (172421) 1000000))⟩,
    ⟨245, true, ((mkRat (38413) 250000))⟩,
    ⟨24, true, ((mkRat (84913) 250000))⟩,
    ⟨38, true, ((mkRat (455853) 1000000))⟩,
    ⟨134, true, ((mkRat (358421) 1000000))⟩,
    ⟨678, true, ((mkRat (12527) 125000))⟩,
    ⟨679, true, ((mkRat (60359) 500000))⟩,
    ⟨467, true, ((mkRat (153359) 500000))⟩,
    ⟨158, true, ((mkRat (43091) 250000))⟩,
    ⟨18, true, ((mkRat (386033) 1000000))⟩,
    ⟨567, true, ((mkRat (130019) 1000000))⟩,
    ⟨46, true, ((mkRat (341647) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppppStage1Records_eq : bittt_node_rmmppppmmmmpppppStage1Records = bittt_node_rmmppppmmmmpppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppppStage1Area0_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area1_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area2_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area3_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area4_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area5_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area6_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area7_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area8_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area9_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area10_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area11_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area12_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area13_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area14_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area15_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area16_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area17_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area18_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area19_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area20_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area21_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area22_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area23_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area24_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records (288,9) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Area_checked :
    bittt_node_rmmppppmmmmpppppStage1.area.check .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 9)] bittt_node_rmmppppmmmmpppppStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppStage1Area0_checked, bittt_node_rmmppppmmmmpppppStage1Area1_checked, bittt_node_rmmppppmmmmpppppStage1Area2_checked, bittt_node_rmmppppmmmmpppppStage1Area3_checked, bittt_node_rmmppppmmmmpppppStage1Area4_checked, bittt_node_rmmppppmmmmpppppStage1Area5_checked, bittt_node_rmmppppmmmmpppppStage1Area6_checked, bittt_node_rmmppppmmmmpppppStage1Area7_checked, bittt_node_rmmppppmmmmpppppStage1Area8_checked, bittt_node_rmmppppmmmmpppppStage1Area9_checked, bittt_node_rmmppppmmmmpppppStage1Area10_checked, bittt_node_rmmppppmmmmpppppStage1Area11_checked, bittt_node_rmmppppmmmmpppppStage1Area12_checked, bittt_node_rmmppppmmmmpppppStage1Area13_checked, bittt_node_rmmppppmmmmpppppStage1Area14_checked, bittt_node_rmmppppmmmmpppppStage1Area15_checked, bittt_node_rmmppppmmmmpppppStage1Area16_checked, bittt_node_rmmppppmmmmpppppStage1Area17_checked, bittt_node_rmmppppmmmmpppppStage1Area18_checked, bittt_node_rmmppppmmmmpppppStage1Area19_checked, bittt_node_rmmppppmmmmpppppStage1Area20_checked, bittt_node_rmmppppmmmmpppppStage1Area21_checked, bittt_node_rmmppppmmmmpppppStage1Area22_checked, bittt_node_rmmppppmmmmpppppStage1Area23_checked, bittt_node_rmmppppmmmmpppppStage1Area24_checked]

theorem bittt_node_rmmppppmmmmpppppStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppppStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Factors_checked : bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppStage1Factors0_checked, bittt_node_rmmppppmmmmpppppStage1Factors1_checked, bittt_node_rmmppppmmmmpppppStage1Factors2_checked, bittt_node_rmmppppmmmmpppppStage1Factors3_checked]

def bittt_node_rmmppppmmmmpppppStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox1 : Box := [((mkRat (13433) 31250), (mkRat (416529) 500000)), ((mkRat (84913) 250000), (mkRat (416529) 500000)), ((mkRat (27909) 250000), (mkRat (390293) 1000000)), ((mkRat (111043) 1000000), (mkRat (128801) 500000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (9221) 40000), (mkRat (151131) 250000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (620279) 1000000)), ((mkRat (894387) 1000000), 1), ((mkRat (26061) 50000), (mkRat (219721) 250000)), ((mkRat (12089) 15625), (mkRat (439441) 500000)), ((mkRat (358853) 500000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (49909) 100000), (mkRat (861103) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1CutData1 = some bittt_node_rmmppppmmmmpppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox2 : Box := [((mkRat (439231) 1000000), (mkRat (825463) 1000000)), ((mkRat (84913) 250000), (mkRat (416529) 500000)), ((mkRat (27909) 250000), (mkRat (390293) 1000000)), ((mkRat (27909) 250000), (mkRat (128801) 500000)), ((mkRat (118461) 1000000), (mkRat (9907) 20000)), ((mkRat (9221) 40000), (mkRat (151131) 250000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (620279) 1000000)), ((mkRat (894387) 1000000), 1), ((mkRat (522587) 1000000), (mkRat (219721) 250000)), ((mkRat (12089) 15625), (mkRat (219697) 250000)), ((mkRat (358853) 500000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (49909) 100000), (mkRat (861103) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox1 bittt_node_rmmppppmmmmpppppStage1CutData2 = some bittt_node_rmmppppmmmmpppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox3 : Box := [((mkRat (439231) 1000000), (mkRat (825463) 1000000)), ((mkRat (84913) 250000), (mkRat (416529) 500000)), ((mkRat (27909) 250000), (mkRat (390293) 1000000)), ((mkRat (27909) 250000), (mkRat (128801) 500000)), ((mkRat (118461) 1000000), (mkRat (121937) 250000)), ((mkRat (9221) 40000), (mkRat (298223) 500000)), ((mkRat (359159) 1000000), (mkRat (861513) 1000000)), ((mkRat (24573) 100000), (mkRat (15419) 25000)), ((mkRat (894387) 1000000), 1), ((mkRat (522587) 1000000), (mkRat (878773) 1000000)), ((mkRat (12089) 15625), (mkRat (219697) 250000)), ((mkRat (358853) 500000), 1), ((mkRat (363749) 1000000), (mkRat (30743) 40000)), ((mkRat (49909) 100000), (mkRat (86091) 100000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox2 bittt_node_rmmppppmmmmpppppStage1CutData3 = some bittt_node_rmmppppmmmmpppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox4 : Box := [((mkRat (439231) 1000000), (mkRat (825463) 1000000)), ((mkRat (84913) 250000), (mkRat (416529) 500000)), ((mkRat (27909) 250000), (mkRat (390293) 1000000)), ((mkRat (27909) 250000), (mkRat (128801) 500000)), ((mkRat (59367) 500000), (mkRat (121937) 250000)), ((mkRat (234283) 1000000), (mkRat (298223) 500000)), ((mkRat (45047) 125000), (mkRat (861513) 1000000)), ((mkRat (250103) 1000000), (mkRat (15419) 25000)), ((mkRat (894387) 1000000), 1), ((mkRat (522587) 1000000), (mkRat (878773) 1000000)), ((mkRat (12089) 15625), (mkRat (219697) 250000)), ((mkRat (358853) 500000), 1), ((mkRat (363749) 1000000), (mkRat (95449) 125000)), ((mkRat (49909) 100000), (mkRat (86091) 100000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox3 bittt_node_rmmppppmmmmpppppStage1CutData4 = some bittt_node_rmmppppmmmmpppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox5 : Box := [((mkRat (439231) 1000000), (mkRat (825463) 1000000)), ((mkRat (84913) 250000), (mkRat (825463) 1000000)), ((mkRat (27909) 250000), (mkRat (390293) 1000000)), ((mkRat (27909) 250000), (mkRat (128801) 500000)), ((mkRat (59367) 500000), (mkRat (121937) 250000)), ((mkRat (234283) 1000000), (mkRat (298223) 500000)), ((mkRat (369567) 1000000), (mkRat (427761) 500000)), ((mkRat (250103) 1000000), (mkRat (15419) 25000)), ((mkRat (894387) 1000000), 1), ((mkRat (522587) 1000000), (mkRat (878773) 1000000)), ((mkRat (12089) 15625), (mkRat (219697) 250000)), ((mkRat (358853) 500000), 1), ((mkRat (18559) 50000), (mkRat (95449) 125000)), ((mkRat (10119) 20000), (mkRat (86091) 100000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox4 bittt_node_rmmppppmmmmpppppStage1CutData5 = some bittt_node_rmmppppmmmmpppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox6 : Box := [((mkRat (439231) 1000000), (mkRat (825463) 1000000)), ((mkRat (84913) 250000), (mkRat (825463) 1000000)), ((mkRat (14083) 125000), (mkRat (194943) 500000)), ((mkRat (27909) 250000), (mkRat (128801) 500000)), ((mkRat (59367) 500000), (mkRat (121937) 250000)), ((mkRat (234283) 1000000), (mkRat (298223) 500000)), ((mkRat (369567) 1000000), (mkRat (427761) 500000)), ((mkRat (250103) 1000000), (mkRat (15419) 25000)), ((mkRat (35797) 40000), 1), ((mkRat (522587) 1000000), (mkRat (878773) 1000000)), ((mkRat (12089) 15625), (mkRat (878771) 1000000)), ((mkRat (718229) 1000000), 1), ((mkRat (18559) 50000), (mkRat (95449) 125000)), ((mkRat (10119) 20000), (mkRat (86091) 100000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox5 bittt_node_rmmppppmmmmpppppStage1CutData6 = some bittt_node_rmmppppmmmmpppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox7 : Box := [((mkRat (439287) 1000000), (mkRat (825463) 1000000)), ((mkRat (84913) 250000), (mkRat (825463) 1000000)), ((mkRat (14083) 125000), (mkRat (194943) 500000)), ((mkRat (14083) 125000), (mkRat (12863) 50000)), ((mkRat (59367) 500000), (mkRat (121937) 250000)), ((mkRat (234283) 1000000), (mkRat (298223) 500000)), ((mkRat (369567) 1000000), (mkRat (427761) 500000)), ((mkRat (250103) 1000000), (mkRat (15419) 25000)), ((mkRat (35797) 40000), 1), ((mkRat (32781) 62500), (mkRat (878773) 1000000)), ((mkRat (38709) 50000), (mkRat (878771) 1000000)), ((mkRat (718229) 1000000), 1), ((mkRat (18559) 50000), (mkRat (95449) 125000)), ((mkRat (10119) 20000), (mkRat (86091) 100000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox6 bittt_node_rmmppppmmmmpppppStage1CutData7 = some bittt_node_rmmppppmmmmpppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox8 : Box := [((mkRat (439287) 1000000), (mkRat (412389) 500000)), ((mkRat (84913) 250000), (mkRat (825463) 1000000)), ((mkRat (14083) 125000), (mkRat (194943) 500000)), ((mkRat (14083) 125000), (mkRat (12863) 50000)), ((mkRat (59367) 500000), (mkRat (119557) 250000)), ((mkRat (234283) 1000000), (mkRat (593479) 1000000)), ((mkRat (369567) 1000000), (mkRat (427761) 500000)), ((mkRat (250103) 1000000), (mkRat (15419) 25000)), ((mkRat (35797) 40000), 1), ((mkRat (32781) 62500), (mkRat (439291) 500000)), ((mkRat (38709) 50000), (mkRat (54913) 62500)), ((mkRat (718229) 1000000), 1), ((mkRat (18559) 50000), (mkRat (95449) 125000)), ((mkRat (10119) 20000), (mkRat (86091) 100000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox7 bittt_node_rmmppppmmmmpppppStage1CutData8 = some bittt_node_rmmppppmmmmpppppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox9 : Box := [((mkRat (439287) 1000000), (mkRat (412389) 500000)), ((mkRat (84913) 250000), (mkRat (825463) 1000000)), ((mkRat (14083) 125000), (mkRat (194943) 500000)), ((mkRat (14083) 125000), (mkRat (12863) 50000)), ((mkRat (23879) 200000), (mkRat (119557) 250000)), ((mkRat (234283) 1000000), (mkRat (593479) 1000000)), ((mkRat (369567) 1000000), (mkRat (427761) 500000)), ((mkRat (25243) 100000), (mkRat (123231) 200000)), ((mkRat (35797) 40000), 1), ((mkRat (32781) 62500), (mkRat (439291) 500000)), ((mkRat (38709) 50000), (mkRat (54913) 62500)), ((mkRat (718229) 1000000), 1), ((mkRat (18559) 50000), (mkRat (762441) 1000000)), ((mkRat (10119) 20000), (mkRat (859819) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox8 bittt_node_rmmppppmmmmpppppStage1CutData9 = some bittt_node_rmmppppmmmmpppppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox10 : Box := [((mkRat (439287) 1000000), (mkRat (412389) 500000)), ((mkRat (84913) 250000), (mkRat (825463) 1000000)), ((mkRat (14083) 125000), (mkRat (194943) 500000)), ((mkRat (14083) 125000), (mkRat (12863) 50000)), ((mkRat (23879) 200000), (mkRat (119557) 250000)), ((mkRat (117471) 500000), (mkRat (593479) 1000000)), ((mkRat (185067) 500000), (mkRat (213789) 250000)), ((mkRat (252853) 1000000), (mkRat (123231) 200000)), ((mkRat (35797) 40000), 1), ((mkRat (32781) 62500), (mkRat (439291) 500000)), ((mkRat (38709) 50000), (mkRat (54913) 62500)), ((mkRat (718229) 1000000), 1), ((mkRat (186233) 500000), (mkRat (762441) 1000000)), ((mkRat (10119) 20000), (mkRat (859819) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox9 bittt_node_rmmppppmmmmpppppStage1CutData10 = some bittt_node_rmmppppmmmmpppppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox11 : Box := [((mkRat (439287) 1000000), (mkRat (412389) 500000)), ((mkRat (84913) 250000), (mkRat (412389) 500000)), ((mkRat (14083) 125000), (mkRat (389179) 1000000)), ((mkRat (14083) 125000), (mkRat (12863) 50000)), ((mkRat (23879) 200000), (mkRat (119557) 250000)), ((mkRat (117471) 500000), (mkRat (593479) 1000000)), ((mkRat (185067) 500000), (mkRat (213789) 250000)), ((mkRat (252853) 1000000), (mkRat (123231) 200000)), ((mkRat (447801) 500000), 1), ((mkRat (32781) 62500), (mkRat (439291) 500000)), ((mkRat (38709) 50000), (mkRat (439289) 500000)), ((mkRat (718229) 1000000), 1), ((mkRat (186233) 500000), (mkRat (762441) 1000000)), ((mkRat (253667) 500000), (mkRat (859819) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox10 bittt_node_rmmppppmmmmpppppStage1CutData11 = some bittt_node_rmmppppmmmmpppppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox12 : Box := [((mkRat (439383) 1000000), (mkRat (412389) 500000)), ((mkRat (84913) 250000), (mkRat (412389) 500000)), ((mkRat (112757) 1000000), (mkRat (389179) 1000000)), ((mkRat (14083) 125000), (mkRat (128333) 500000)), ((mkRat (23879) 200000), (mkRat (119557) 250000)), ((mkRat (117471) 500000), (mkRat (593479) 1000000)), ((mkRat (185067) 500000), (mkRat (213789) 250000)), ((mkRat (252853) 1000000), (mkRat (123231) 200000)), ((mkRat (447801) 500000), 1), ((mkRat (32781) 62500), (mkRat (439291) 500000)), ((mkRat (38751) 50000), (mkRat (439289) 500000)), ((mkRat (719137) 1000000), 1), ((mkRat (186233) 500000), (mkRat (762441) 1000000)), ((mkRat (253667) 500000), (mkRat (859819) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox11 bittt_node_rmmppppmmmmpppppStage1CutData12 = some bittt_node_rmmppppmmmmpppppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox13 : Box := [((mkRat (439383) 1000000), (mkRat (824177) 1000000)), ((mkRat (84913) 250000), (mkRat (412389) 500000)), ((mkRat (112757) 1000000), (mkRat (389179) 1000000)), ((mkRat (112757) 1000000), (mkRat (128333) 500000)), ((mkRat (23879) 200000), (mkRat (119557) 250000)), ((mkRat (117471) 500000), (mkRat (593479) 1000000)), ((mkRat (185067) 500000), (mkRat (213789) 250000)), ((mkRat (252853) 1000000), (mkRat (123231) 200000)), ((mkRat (447801) 500000), 1), ((mkRat (526127) 1000000), (mkRat (5491) 6250)), ((mkRat (38751) 50000), (mkRat (878563) 1000000)), ((mkRat (719137) 1000000), 1), ((mkRat (186233) 500000), (mkRat (762441) 1000000)), ((mkRat (253667) 500000), (mkRat (859819) 1000000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox12 bittt_node_rmmppppmmmmpppppStage1CutData13 = some bittt_node_rmmppppmmmmpppppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData14 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox14 : Box := [((mkRat (439383) 1000000), (mkRat (824177) 1000000)), ((mkRat (84913) 250000), (mkRat (412389) 500000)), ((mkRat (112757) 1000000), (mkRat (389179) 1000000)), ((mkRat (112757) 1000000), (mkRat (128333) 500000)), ((mkRat (23879) 200000), (mkRat (19073) 40000)), ((mkRat (117471) 500000), (mkRat (37007) 62500)), ((mkRat (185067) 500000), (mkRat (213789) 250000)), ((mkRat (252853) 1000000), (mkRat (308043) 500000)), ((mkRat (447801) 500000), 1), ((mkRat (526127) 1000000), (mkRat (5491) 6250)), ((mkRat (38751) 50000), (mkRat (878563) 1000000)), ((mkRat (719137) 1000000), 1), ((mkRat (186233) 500000), (mkRat (38111) 50000)), ((mkRat (253667) 500000), (mkRat (429817) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox13 bittt_node_rmmppppmmmmpppppStage1CutData14 = some bittt_node_rmmppppmmmmpppppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData15 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox15 : Box := [((mkRat (439383) 1000000), (mkRat (824177) 1000000)), ((mkRat (84913) 250000), (mkRat (412389) 500000)), ((mkRat (112757) 1000000), (mkRat (389179) 1000000)), ((mkRat (112757) 1000000), (mkRat (128333) 500000)), ((mkRat (119491) 1000000), (mkRat (19073) 40000)), ((mkRat (58789) 250000), (mkRat (37007) 62500)), ((mkRat (370181) 1000000), (mkRat (213693) 250000)), ((mkRat (126533) 500000), (mkRat (308043) 500000)), ((mkRat (447801) 500000), 1), ((mkRat (526127) 1000000), (mkRat (5491) 6250)), ((mkRat (38751) 50000), (mkRat (878563) 1000000)), ((mkRat (719137) 1000000), 1), ((mkRat (186233) 500000), (mkRat (38111) 50000)), ((mkRat (253667) 500000), (mkRat (429817) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox14 bittt_node_rmmppppmmmmpppppStage1CutData15 = some bittt_node_rmmppppmmmmpppppStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData16 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmmpppppStage1CutBox16 : Box := [((mkRat (439383) 1000000), (mkRat (824177) 1000000)), ((mkRat (84913) 250000), (mkRat (824177) 1000000)), ((mkRat (112757) 1000000), (mkRat (77823) 200000)), ((mkRat (112757) 1000000), (mkRat (128333) 500000)), ((mkRat (119491) 1000000), (mkRat (19073) 40000)), ((mkRat (58789) 250000), (mkRat (37007) 62500)), ((mkRat (370181) 1000000), (mkRat (213693) 250000)), ((mkRat (126533) 500000), (mkRat (308043) 500000)), ((mkRat (896461) 1000000), 1), ((mkRat (526127) 1000000), (mkRat (5491) 6250)), ((mkRat (38751) 50000), (mkRat (878563) 1000000)), ((mkRat (719137) 1000000), 1), ((mkRat (372669) 1000000), (mkRat (38111) 50000)), ((mkRat (253767) 500000), (mkRat (429817) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox15 bittt_node_rmmppppmmmmpppppStage1CutData16 = some bittt_node_rmmppppmmmmpppppStage1CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppStage1CutData17 : List Cut := (bittt_node_rmmppppmmmmpppppStage1.coordinate.updates.drop 80).take 1
def bittt_node_rmmppppmmmmpppppStage1CutBox17 : Box := [((mkRat (439383) 1000000), (mkRat (824177) 1000000)), ((mkRat (84913) 250000), (mkRat (824177) 1000000)), ((mkRat (112757) 1000000), (mkRat (77823) 200000)), ((mkRat (112757) 1000000), (mkRat (128333) 500000)), ((mkRat (119491) 1000000), (mkRat (19073) 40000)), ((mkRat (58789) 250000), (mkRat (37007) 62500)), ((mkRat (370181) 1000000), (mkRat (213693) 250000)), ((mkRat (126533) 500000), (mkRat (308043) 500000)), ((mkRat (896461) 1000000), 1), ((mkRat (526127) 1000000), (mkRat (5491) 6250)), ((mkRat (38751) 50000), (mkRat (878563) 1000000)), ((mkRat (35961) 50000), 1), ((mkRat (372669) 1000000), (mkRat (38111) 50000)), ((mkRat (253767) 500000), (mkRat (429817) 500000))]
theorem bittt_node_rmmppppmmmmpppppStage1Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1CutBox16 bittt_node_rmmppppmmmmpppppStage1CutData17 = some bittt_node_rmmppppmmmmpppppStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppppStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppppStage1CutData1 ++ (bittt_node_rmmppppmmmmpppppStage1CutData2 ++ (bittt_node_rmmppppmmmmpppppStage1CutData3 ++ (bittt_node_rmmppppmmmmpppppStage1CutData4 ++ (bittt_node_rmmppppmmmmpppppStage1CutData5 ++ (bittt_node_rmmppppmmmmpppppStage1CutData6 ++ (bittt_node_rmmppppmmmmpppppStage1CutData7 ++ (bittt_node_rmmppppmmmmpppppStage1CutData8 ++ (bittt_node_rmmppppmmmmpppppStage1CutData9 ++ (bittt_node_rmmppppmmmmpppppStage1CutData10 ++ (bittt_node_rmmppppmmmmpppppStage1CutData11 ++ (bittt_node_rmmppppmmmmpppppStage1CutData12 ++ (bittt_node_rmmppppmmmmpppppStage1CutData13 ++ (bittt_node_rmmppppmmmmpppppStage1CutData14 ++ (bittt_node_rmmppppmmmmpppppStage1CutData15 ++ (bittt_node_rmmppppmmmmpppppStage1CutData16 ++ (bittt_node_rmmppppmmmmpppppStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppppStage1CutBox17 = bittt_node_rmmppppmmmmpppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1Input updates = some bittt_node_rmmppppmmmmpppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppppStage1Cut16_checked (bittt_node_rmmppppmmmmpppppStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rmmppppmmmmpppppStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppppStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppppStage1Input bittt_node_rmmppppmmmmpppppStage1Facts5 bittt_node_rmmppppmmmmpppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppppStage1Factors_checked bittt_node_rmmppppmmmmpppppStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppppStage1_checked : bittt_node_rmmppppmmmmpppppStage1.check .bittt bittt_node_rmmppppmmmmpppppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppppStage1Signs_checked bittt_node_rmmppppmmmmpppppStage1Area_checked (bittt_node_rmmppppmmmmpppppStage1Records_eq ▸ bittt_node_rmmppppmmmmpppppStage1Coordinate_checked)

def bittt_node_rmmppppmmmmpppppEndInput : Box := [((mkRat (439383) 1000000), (mkRat (824177) 1000000)), ((mkRat (84913) 250000), (mkRat (824177) 1000000)), ((mkRat (112757) 1000000), (mkRat (77823) 200000)), ((mkRat (112757) 1000000), (mkRat (128333) 500000)), ((mkRat (119491) 1000000), (mkRat (19073) 40000)), ((mkRat (58789) 250000), (mkRat (37007) 62500)), ((mkRat (370181) 1000000), (mkRat (213693) 250000)), ((mkRat (126533) 500000), (mkRat (308043) 500000)), ((mkRat (896461) 1000000), 1), ((mkRat (526127) 1000000), (mkRat (5491) 6250)), ((mkRat (38751) 50000), (mkRat (878563) 1000000)), ((mkRat (35961) 50000), 1), ((mkRat (372669) 1000000), (mkRat (38111) 50000)), ((mkRat (253767) 500000), (mkRat (429817) 500000))]

def bittt_node_rmmppppmmmmpppppEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))

def bittt_node_rmmppppmmmmpppppEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppppEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppppEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppEndFacts0
theorem bittt_node_rmmppppmmmmpppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts0 bittt_node_rmmppppmmmmpppppEndSignData1 = some bittt_node_rmmppppmmmmpppppEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppppEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppppEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppEndFacts1
theorem bittt_node_rmmppppmmmmpppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts1 bittt_node_rmmppppmmmmpppppEndSignData2 = some bittt_node_rmmppppmmmmpppppEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppppEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppppEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppEndFacts2
theorem bittt_node_rmmppppmmmmpppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts2 bittt_node_rmmppppmmmmpppppEndSignData3 = some bittt_node_rmmppppmmmmpppppEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppppEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppppEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppEndFacts3
theorem bittt_node_rmmppppmmmmpppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts3 bittt_node_rmmppppmmmmpppppEndSignData4 = some bittt_node_rmmppppmmmmpppppEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppppEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppppEnd.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppppEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppppEndFacts4
theorem bittt_node_rmmppppmmmmpppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts4 bittt_node_rmmppppmmmmpppppEndSignData5 = some bittt_node_rmmppppmmmmpppppEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts0 bittt_node_rmmppppmmmmpppppEnd.signs = some bittt_node_rmmppppmmmmpppppEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppppEndSignData1 ++ (bittt_node_rmmppppmmmmpppppEndSignData2 ++ (bittt_node_rmmppppmmmmpppppEndSignData3 ++ (bittt_node_rmmppppmmmmpppppEndSignData4 ++ (bittt_node_rmmppppmmmmpppppEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts0 steps = some bittt_node_rmmppppmmmmpppppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppppEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppppEndSigns4_checked (bittt_node_rmmppppmmmmpppppEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppppEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppppEnd.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndSeeds_checked : bittt_node_rmmppppmmmmpppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppEndSeeds0_checked, bittt_node_rmmppppmmmmpppppEndSeeds1_checked, bittt_node_rmmppppmmmmpppppEndSeeds2_checked, bittt_node_rmmppppmmmmpppppEndSeeds3_checked, bittt_node_rmmppppmmmmpppppEndSeeds4_checked, bittt_node_rmmppppmmmmpppppEndSeeds5_checked, bittt_node_rmmppppmmmmpppppEndSeeds6_checked, bittt_node_rmmppppmmmmpppppEndSeeds7_checked]

def bittt_node_rmmppppmmmmpppppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (439383) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (393889723563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (90012740941) 100000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (75471591651) 200000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (85092681599) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (239813837827) 1000000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (679267727329) 1000000000000))⟩,
    ⟨13, false, ((mkRat (824177) 1000000))⟩,
    ⟨14, false, ((mkRat (105769106941) 500000000000))⟩,
    ⟨18, false, ((mkRat (724091417651) 1000000000000))⟩,
    ⟨24, false, ((mkRat (824177) 1000000))⟩,
    ⟨34, false, ((mkRat (987285858951) 1000000000000))⟩,
    ⟨37, false, ((mkRat (777477747023) 1000000000000))⟩,
    ⟨39, false, ((mkRat (817612961567) 1000000000000))⟩,
    ⟨47, false, ((mkRat (940675497861) 1000000000000))⟩,
    ⟨48, false, ((mkRat (39873295523) 50000000000))⟩,
    ⟨134, false, ((mkRat (161112697229) 250000000000))⟩,
    ⟨137, false, ((mkRat (765803) 1000000))⟩,
    ⟨348, false, ((mkRat (339728006429) 500000000000))⟩,
    ⟨357, false, ((mkRat (674296433727) 1000000000000))⟩,
    ⟨457, false, ((mkRat (169446177033) 250000000000))⟩,
    ⟨49, false, ((mkRat (305733) 500000))⟩,
    ⟨35, true, ((mkRat (179337) 1000000))⟩,
    ⟨79, true, ((mkRat (11347) 100000))⟩,
    ⟨36, true, ((mkRat (193303) 1000000))⟩,
    ⟨489, true, ((mkRat (19239) 200000))⟩,
    ⟨78, true, ((mkRat (146641) 1000000))⟩,
    ⟨135, true, ((mkRat (32817) 250000))⟩,
    ⟨146, true, ((mkRat (10219) 62500))⟩,
    ⟨169, true, ((mkRat (47031) 500000))⟩,
    ⟨79, true, ((mkRat (114563) 1000000))⟩,
    ⟨459, true, ((mkRat (107401) 1000000))⟩,
    ⟨69, true, ((mkRat (101153) 1000000))⟩,
    ⟨135, true, ((mkRat (34781) 250000))⟩,
    ⟨79, true, ((mkRat (181463) 1000000))⟩,
    ⟨379, true, ((mkRat (12341) 125000))⟩,
    ⟨37, true, ((mkRat (379303) 1000000))⟩,
    ⟨49, true, ((mkRat (293401) 1000000))⟩,
    ⟨134, true, ((mkRat (5461) 15625))⟩,
    ⟨139, true, ((mkRat (140031) 500000))⟩,
    ⟨347, true, ((mkRat (35591) 125000))⟩,
    ⟨345, true, ((mkRat (86309) 250000))⟩,
    ⟨356, true, ((mkRat (26683) 250000))⟩,
    ⟨459, true, ((mkRat (31707) 250000))⟩,
    ⟨569, true, ((mkRat (7203) 62500))⟩,
    ⟨678, true, ((mkRat (99101) 1000000))⟩,
    ⟨489, true, ((mkRat (97619) 1000000))⟩,
    ⟨49, false, ((mkRat (606847) 1000000))⟩,
    ⟨379, true, ((mkRat (30081) 200000))⟩,
    ⟨679, true, ((mkRat (23387) 200000))⟩,
    ⟨57, true, ((mkRat (26833) 200000))⟩,
    ⟨567, true, ((mkRat (31293) 250000))⟩,
    ⟨46, true, ((mkRat (8449) 25000))⟩,
    ⟨69, true, ((mkRat (126611) 1000000))⟩,
    ⟨39, true, ((mkRat (206457) 500000))⟩,
    ⟨49, true, ((mkRat (78207) 250000))⟩,
    ⟨347, true, ((mkRat (67281) 200000))⟩,
    ⟨359, true, ((mkRat (15749) 50000))⟩,
    ⟨467, true, ((mkRat (60587) 200000))⟩,
    ⟨35, true, ((mkRat (8049) 40000))⟩,
    ⟨38, true, ((mkRat (420157) 1000000))⟩,
    ⟨367, true, ((mkRat (50797) 500000))⟩,
    ⟨348, true, ((mkRat (337179) 1000000))⟩,
    ⟨489, true, ((mkRat (4977) 50000))⟩,
    ⟨78, true, ((mkRat (152499) 1000000))⟩,
    ⟨146, true, ((mkRat (171937) 1000000))⟩,
    ⟨169, true, ((mkRat (51161) 500000))⟩,
    ⟨456, true, ((mkRat (19077) 125000))⟩,
    ⟨157, true, ((mkRat (165213) 1000000))⟩,
    ⟨79, true, ((mkRat (95061) 500000))⟩,
    ⟨389, true, ((mkRat (81193) 500000))⟩,
    ⟨38, true, ((mkRat (2749) 6250))⟩,
    ⟨37, true, ((mkRat (387897) 1000000))⟩,
    ⟨46, true, ((mkRat (42327) 125000))⟩,
    ⟨49, false, ((mkRat (302463) 500000))⟩,
    ⟨134, true, ((mkRat (357937) 1000000))⟩,
    ⟨139, true, ((mkRat (144161) 500000))⟩,
    ⟨348, true, ((mkRat (177463) 500000))⟩,
    ⟨459, true, ((mkRat (130107) 1000000))⟩,
    ⟨367, true, ((mkRat (25601) 250000))⟩,
    ⟨569, true, ((mkRat (1868) 15625))⟩,
    ⟨678, true, ((mkRat (99767) 1000000))⟩,
    ⟨379, true, ((mkRat (79097) 500000))⟩,
    ⟨679, true, ((mkRat (120137) 1000000))⟩,
    ⟨57, true, ((mkRat (67961) 500000))⟩,
    ⟨58, true, ((mkRat (120991) 1000000))⟩,
    ⟨567, true, ((mkRat (64723) 500000))⟩,
    ⟨46, true, ((mkRat (13723) 40000))⟩,
    ⟨69, true, ((mkRat (127313) 1000000))⟩,
    ⟨17, true, ((mkRat (78827) 200000))⟩,
    ⟨37, true, ((mkRat (388707) 1000000))⟩,
    ⟨39, true, ((mkRat (25851) 62500))⟩,
    ⟨49, true, ((mkRat (316107) 1000000))⟩,
    ⟨347, true, ((mkRat (172097) 500000))⟩,
    ⟨359, true, ((mkRat (79821) 250000))⟩,
    ⟨457, true, ((mkRat (316107) 1000000))⟩,
    ⟨467, true, ((mkRat (306137) 1000000))⟩,
    ⟨35, true, ((mkRat (50493) 250000))⟩,
    ⟨367, true, ((mkRat (20801) 200000))⟩,
    ⟨489, true, ((mkRat (12483) 125000))⟩,
    ⟨78, true, ((mkRat (155193) 1000000))⟩,
    ⟨169, true, ((mkRat (167) 1600))⟩,
    ⟨456, true, ((mkRat (154507) 1000000))⟩,
    ⟨157, true, ((mkRat (10427) 62500))⟩,
    ⟨79, true, ((mkRat (191557) 1000000))⟩,
    ⟨389, true, ((mkRat (32857) 200000))⟩,
    ⟨38, true, ((mkRat (457587) 1000000))⟩,
    ⟨37, true, ((mkRat (97577) 250000))⟩,
    ⟨49, false, ((mkRat (302301) 500000))⟩,
    ⟨139, true, ((mkRat (2323) 8000))⟩,
    ⟨345, true, ((mkRat (354239) 1000000))⟩,
    ⟨348, true, ((mkRat (357149) 1000000))⟩,
    ⟨459, true, ((mkRat (130661) 1000000))⟩,
    ⟨458, true, ((mkRat (5653) 20000))⟩,
    ⟨367, true, ((mkRat (26039) 250000))⟩,
    ⟨569, true, ((mkRat (120067) 1000000))⟩,
    ⟨678, true, ((mkRat (50037) 500000))⟩,
    ⟨457, false, ((mkRat (677411) 1000000))⟩,
    ⟨379, true, ((mkRat (39881) 250000))⟩,
    ⟨679, true, ((mkRat (120659) 1000000))⟩,
    ⟨57, true, ((mkRat (17027) 125000))⟩,
    ⟨567, true, ((mkRat (130039) 1000000))⟩,
    ⟨46, true, ((mkRat (68757) 200000))⟩,
    ⟨69, true, ((mkRat (127429) 1000000))⟩,
    ⟨17, true, ((mkRat (24753) 62500))⟩,
    ⟨37, true, ((mkRat (390459) 1000000))⟩,
    ⟨39, true, ((mkRat (103433) 250000))⟩,
    ⟨49, true, ((mkRat (316661) 1000000))⟩,
    ⟨347, true, ((mkRat (86381) 250000))⟩,
    ⟨359, true, ((mkRat (319799) 1000000))⟩,
    ⟨467, true, ((mkRat (306659) 1000000))⟩,
    ⟨35, true, ((mkRat (101049) 500000))⟩,
    ⟨367, true, ((mkRat (104431) 1000000))⟩,
    ⟨489, true, ((mkRat (99919) 1000000))⟩,
    ⟨78, true, ((mkRat (78811) 500000))⟩,
    ⟨169, true, ((mkRat (105021) 1000000))⟩,
    ⟨69, true, ((mkRat (25551) 200000))⟩,
    ⟨157, true, ((mkRat (167123) 1000000))⟩,
    ⟨79, true, ((mkRat (192071) 1000000))⟩,
    ⟨389, true, ((mkRat (82313) 500000))⟩,
    ⟨38, true, ((mkRat (45981) 100000))⟩,
    ⟨37, true, ((mkRat (195367) 500000))⟩,
    ⟨39, true, ((mkRat (207029) 500000))⟩,
    ⟨49, false, ((mkRat (604547) 1000000))⟩,
    ⟨139, true, ((mkRat (291021) 1000000))⟩,
    ⟨348, true, ((mkRat (71509) 200000))⟩,
    ⟨459, true, ((mkRat (65377) 500000))⟩,
    ⟨367, true, ((mkRat (104457) 1000000))⟩,
    ⟨569, true, ((mkRat (120129) 1000000))⟩,
    ⟨678, true, ((mkRat (2007) 20000))⟩,
    ⟨379, true, ((mkRat (159753) 1000000))⟩,
    ⟨679, true, ((mkRat (24167) 200000))⟩,
    ⟨35, true, ((mkRat (101083) 500000))⟩,
    ⟨57, true, ((mkRat (34077) 250000))⟩,
    ⟨567, true, ((mkRat (2603) 20000))⟩,
    ⟨46, true, ((mkRat (171959) 500000))⟩,
    ⟨17, true, ((mkRat (396431) 1000000))⟩,
    ⟨37, true, ((mkRat (9769) 25000))⟩,
    ⟨49, true, ((mkRat (158377) 500000))⟩,
    ⟨347, true, ((mkRat (345753) 1000000))⟩,
    ⟨359, true, ((mkRat (319861) 1000000))⟩,
    ⟨467, true, ((mkRat (61367) 200000))⟩,
    ⟨367, true, ((mkRat (13063) 125000))⟩,
    ⟨489, true, ((mkRat (12491) 125000))⟩,
    ⟨78, true, ((mkRat (78963) 500000))⟩,
    ⟨169, true, ((mkRat (52603) 500000))⟩,
    ⟨69, true, ((mkRat (31999) 250000))⟩,
    ⟨157, true, ((mkRat (167173) 1000000))⟩,
    ⟨79, true, ((mkRat (12009) 62500))⟩,
    ⟨389, true, ((mkRat (41171) 250000))⟩,
    ⟨38, true, ((mkRat (230103) 500000))⟩,
    ⟨37, true, ((mkRat (390807) 1000000))⟩,
    ⟨39, true, ((mkRat (414299) 1000000))⟩,
    ⟨49, false, ((mkRat (302269) 500000))⟩,
    ⟨139, true, ((mkRat (145603) 500000))⟩,
    ⟨348, true, ((mkRat (89403) 250000))⟩,
    ⟨459, true, ((mkRat (13077) 100000))⟩,
    ⟨367, true, ((mkRat (26127) 250000))⟩,
    ⟨569, true, ((mkRat (15017) 125000))⟩,
    ⟨678, true, ((mkRat (20077) 200000))⟩,
    ⟨379, true, ((mkRat (159793) 1000000))⟩,
    ⟨679, true, ((mkRat (12087) 100000))⟩,
    ⟨35, true, ((mkRat (101103) 500000))⟩,
    ⟨57, true, ((mkRat (136321) 1000000))⟩,
    ⟨58, true, ((mkRat (121069) 1000000))⟩,
    ⟨17, true, ((mkRat (198247) 500000))⟩,
    ⟨37, true, ((mkRat (390811) 1000000))⟩,
    ⟨49, true, ((mkRat (31677) 100000))⟩,
    ⟨347, true, ((mkRat (345793) 1000000))⟩,
    ⟨359, true, ((mkRat (79967) 250000))⟩,
    ⟨467, true, ((mkRat (30687) 100000))⟩,
    ⟨367, true, ((mkRat (104517) 1000000))⟩,
    ⟨489, true, ((mkRat (99929) 1000000))⟩,
    ⟨78, true, ((mkRat (157981) 1000000))⟩,
    ⟨169, true, ((mkRat (26311) 250000))⟩,
    ⟨69, true, ((mkRat (8003) 62500))⟩,
    ⟨157, true, ((mkRat (167181) 1000000))⟩,
    ⟨79, true, ((mkRat (192157) 1000000))⟩,
    ⟨389, true, ((mkRat (82347) 500000))⟩,
    ⟨38, true, ((mkRat (460273) 1000000))⟩,
    ⟨37, true, ((mkRat (19541) 50000))⟩,
    ⟨49, false, ((mkRat (604537) 1000000))⟩,
    ⟨139, true, ((mkRat (72811) 250000))⟩,
    ⟨348, true, ((mkRat (357623) 1000000))⟩,
    ⟨459, true, ((mkRat (130773) 1000000))⟩,
    ⟨569, true, ((mkRat (120137) 1000000))⟩,
    ⟨678, true, ((mkRat (100391) 1000000))⟩,
    ⟨379, true, ((mkRat (159799) 1000000))⟩,
    ⟨679, true, ((mkRat (120877) 1000000))⟩,
    ⟨57, true, ((mkRat (136323) 1000000))⟩,
    ⟨17, true, ((mkRat (49563) 125000))⟩,
    ⟨49, true, ((mkRat (316773) 1000000))⟩,
    ⟨347, true, ((mkRat (345799) 1000000))⟩,
    ⟨467, true, ((mkRat (306877) 1000000))⟩,
    ⟨367, true, ((mkRat (104519) 1000000))⟩,
    ⟨489, true, ((mkRat (9993) 100000))⟩,
    ⟨78, true, ((mkRat (15799) 100000))⟩,
    ⟨169, true, ((mkRat (26313) 250000))⟩,
    ⟨69, true, ((mkRat (64029) 500000))⟩,
    ⟨79, true, ((mkRat (192159) 1000000))⟩,
    ⟨389, true, ((mkRat (20587) 125000))⟩,
    ⟨38, true, ((mkRat (115071) 250000))⟩,
    ⟨37, true, ((mkRat (195411) 500000))⟩,
    ⟨49, false, ((mkRat (75567) 125000))⟩,
    ⟨139, true, ((mkRat (72813) 250000))⟩,
    ⟨678, true, ((mkRat (12549) 125000))⟩,
    ⟨19, false, ((mkRat (573583) 1000000))⟩,
    ⟨379, true, ((mkRat (159801) 1000000))⟩,
    ⟨679, true, ((mkRat (60439) 500000))⟩,
    ⟨347, true, ((mkRat (345801) 1000000))⟩,
    ⟨78, true, ((mkRat (157991) 1000000))⟩,
    ⟨69, true, ((mkRat (6403) 50000))⟩,
    ⟨79, true, ((mkRat (1201) 6250))⟩,
    ⟨39, true, ((mkRat (414363) 1000000))⟩,
    ⟨35, true, ((mkRat (202217) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppppEndRecords_eq : bittt_node_rmmppppmmmmpppppEndRecords = bittt_node_rmmppppmmmmpppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppppEndArea0_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea1_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea2_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea3_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea4_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea5_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea6_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea7_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea8_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea9_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea10_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea11_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea12_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea13_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea14_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea15_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea16_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea17_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 bittt_node_rmmppppmmmmpppppEndRecords (204,10) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppppEndArea_checked :
    bittt_node_rmmppppmmmmpppppEnd.area.check .bittt bittt_node_rmmppppmmmmpppppEndInput bittt_node_rmmppppmmmmpppppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 10)] bittt_node_rmmppppmmmmpppppEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppppEndArea0_checked, bittt_node_rmmppppmmmmpppppEndArea1_checked, bittt_node_rmmppppmmmmpppppEndArea2_checked, bittt_node_rmmppppmmmmpppppEndArea3_checked, bittt_node_rmmppppmmmmpppppEndArea4_checked, bittt_node_rmmppppmmmmpppppEndArea5_checked, bittt_node_rmmppppmmmmpppppEndArea6_checked, bittt_node_rmmppppmmmmpppppEndArea7_checked, bittt_node_rmmppppmmmmpppppEndArea8_checked, bittt_node_rmmppppmmmmpppppEndArea9_checked, bittt_node_rmmppppmmmmpppppEndArea10_checked, bittt_node_rmmppppmmmmpppppEndArea11_checked, bittt_node_rmmppppmmmmpppppEndArea12_checked, bittt_node_rmmppppmmmmpppppEndArea13_checked, bittt_node_rmmppppmmmmpppppEndArea14_checked, bittt_node_rmmppppmmmmpppppEndArea15_checked, bittt_node_rmmppppmmmmpppppEndArea16_checked, bittt_node_rmmppppmmmmpppppEndArea17_checked]

theorem bittt_node_rmmppppmmmmpppppEnd_checked : bittt_node_rmmppppmmmmpppppEnd.check .bittt bittt_node_rmmppppmmmmpppppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmmmpppppEndSigns_checked bittt_node_rmmppppmmmmpppppEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppppEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmppppp : Branch :=
  .refine bittt_node_rmmppppmmmmpppppStage0 (.refine bittt_node_rmmppppmmmmpppppStage1 (.weighted bittt_node_rmmppppmmmmpppppEnd))

theorem bittt_node_rmmppppmmmmppppp_checked : bittt_node_rmmppppmmmmppppp.check .bittt [((mkRat (103513) 250000), (mkRat (486913) 500000)), ((mkRat (298949) 1000000), (mkRat (905953) 1000000)), ((mkRat (102641) 1000000), (mkRat (25049) 62500)), ((mkRat (95479) 1000000), (mkRat (32933) 125000)), ((mkRat (114529) 1000000), (mkRat (117779) 200000)), ((mkRat (112771) 500000), (mkRat (67269) 100000)), ((mkRat (172261) 500000), (mkRat (880609) 1000000)), ((mkRat (224231) 1000000), (mkRat (629539) 1000000)), ((mkRat (440513) 500000), 1), ((mkRat (492789) 1000000), (mkRat (17631) 20000)), ((mkRat (761629) 1000000), (mkRat (880603) 1000000)), ((mkRat (141669) 200000), 1), ((mkRat (349769) 1000000), (mkRat (155747) 200000)), ((mkRat (238201) 500000), (mkRat (172779) 200000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppppStage0.check .bittt bittt_node_rmmppppmmmmpppppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) && (bittt_node_rmmppppmmmmpppppStage1.check .bittt bittt_node_rmmppppmmmmpppppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) && (bittt_node_rmmppppmmmmpppppEnd.check .bittt bittt_node_rmmppppmmmmpppppEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppppStage0_checked, bittt_node_rmmppppmmmmpppppStage1_checked, bittt_node_rmmppppmmmmpppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
