module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmmmpmmpParts.Part3

/-! Checked leaf rmmmmpmmp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmmmpmmpEndArea45_checked :
    mmmm_node_rmmmmpmmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmmpEndInput mmmm_node_rmmmmpmmpEndFacts4 mmmm_node_rmmmmpmmpEndRecords (540,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmpEndArea46_checked :
    mmmm_node_rmmmmpmmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmmpEndInput mmmm_node_rmmmmpmmpEndFacts4 mmmm_node_rmmmmpmmpEndRecords (552,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmpEndArea47_checked :
    mmmm_node_rmmmmpmmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmmpEndInput mmmm_node_rmmmmpmmpEndFacts4 mmmm_node_rmmmmpmmpEndRecords (564,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmpEndArea48_checked :
    mmmm_node_rmmmmpmmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmmpEndInput mmmm_node_rmmmmpmmpEndFacts4 mmmm_node_rmmmmpmmpEndRecords (576,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmpEndArea49_checked :
    mmmm_node_rmmmmpmmpEnd.area.checkSlice .mmmm mmmm_node_rmmmmpmmpEndInput mmmm_node_rmmmmpmmpEndFacts4 mmmm_node_rmmmmpmmpEndRecords (588,3) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmpEndArea_checked :
    mmmm_node_rmmmmpmmpEnd.area.check .mmmm mmmm_node_rmmmmpmmpEndInput mmmm_node_rmmmmpmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 3)] mmmm_node_rmmmmpmmpEndRecords_eq (by decide +kernel) mmmm_node_rmmmmpmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmpEndArea0_checked, mmmm_node_rmmmmpmmpEndArea1_checked, mmmm_node_rmmmmpmmpEndArea2_checked, mmmm_node_rmmmmpmmpEndArea3_checked, mmmm_node_rmmmmpmmpEndArea4_checked, mmmm_node_rmmmmpmmpEndArea5_checked, mmmm_node_rmmmmpmmpEndArea6_checked, mmmm_node_rmmmmpmmpEndArea7_checked, mmmm_node_rmmmmpmmpEndArea8_checked, mmmm_node_rmmmmpmmpEndArea9_checked, mmmm_node_rmmmmpmmpEndArea10_checked, mmmm_node_rmmmmpmmpEndArea11_checked, mmmm_node_rmmmmpmmpEndArea12_checked, mmmm_node_rmmmmpmmpEndArea13_checked, mmmm_node_rmmmmpmmpEndArea14_checked, mmmm_node_rmmmmpmmpEndArea15_checked, mmmm_node_rmmmmpmmpEndArea16_checked, mmmm_node_rmmmmpmmpEndArea17_checked, mmmm_node_rmmmmpmmpEndArea18_checked, mmmm_node_rmmmmpmmpEndArea19_checked, mmmm_node_rmmmmpmmpEndArea20_checked, mmmm_node_rmmmmpmmpEndArea21_checked, mmmm_node_rmmmmpmmpEndArea22_checked, mmmm_node_rmmmmpmmpEndArea23_checked, mmmm_node_rmmmmpmmpEndArea24_checked, mmmm_node_rmmmmpmmpEndArea25_checked, mmmm_node_rmmmmpmmpEndArea26_checked, mmmm_node_rmmmmpmmpEndArea27_checked, mmmm_node_rmmmmpmmpEndArea28_checked, mmmm_node_rmmmmpmmpEndArea29_checked, mmmm_node_rmmmmpmmpEndArea30_checked, mmmm_node_rmmmmpmmpEndArea31_checked, mmmm_node_rmmmmpmmpEndArea32_checked, mmmm_node_rmmmmpmmpEndArea33_checked, mmmm_node_rmmmmpmmpEndArea34_checked, mmmm_node_rmmmmpmmpEndArea35_checked, mmmm_node_rmmmmpmmpEndArea36_checked, mmmm_node_rmmmmpmmpEndArea37_checked, mmmm_node_rmmmmpmmpEndArea38_checked, mmmm_node_rmmmmpmmpEndArea39_checked, mmmm_node_rmmmmpmmpEndArea40_checked, mmmm_node_rmmmmpmmpEndArea41_checked, mmmm_node_rmmmmpmmpEndArea42_checked, mmmm_node_rmmmmpmmpEndArea43_checked, mmmm_node_rmmmmpmmpEndArea44_checked, mmmm_node_rmmmmpmmpEndArea45_checked, mmmm_node_rmmmmpmmpEndArea46_checked, mmmm_node_rmmmmpmmpEndArea47_checked, mmmm_node_rmmmmpmmpEndArea48_checked, mmmm_node_rmmmmpmmpEndArea49_checked]

theorem mmmm_node_rmmmmpmmpEnd_checked : mmmm_node_rmmmmpmmpEnd.check .mmmm mmmm_node_rmmmmpmmpEndInput (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmmmpmmpEndSigns_checked mmmm_node_rmmmmpmmpEndArea_checked
  rw [← mmmm_node_rmmmmpmmpEndRecords_eq]
  decide +kernel

def mmmm_node_rmmmmpmmp : Branch :=
  .area mmmm_node_rmmmmpmmpEnd

theorem mmmm_node_rmmmmpmmp_checked : mmmm_node_rmmmmpmmp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))] (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  change mmmm_node_rmmmmpmmpEnd.check .mmmm mmmm_node_rmmmmpmmpEndInput (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true
  rw [mmmm_node_rmmmmpmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
