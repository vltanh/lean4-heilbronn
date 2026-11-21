module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllStage0
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The coordinate refinements following BC_FH/rpmpmmpLHLHLL-0. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllStage0.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12]), ((-59667/250000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,9),true,(59667/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[4, 5]), ((-1),[2, 5]), ((1),[2]), ((-347/500),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,5),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1]), ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,4,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,4,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[2]), ((-1),[4])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hfc]

def factor6 : Polynomial := [((1127541/2000000),[12]), ((-174857/400000),[2]), ((-54907/250000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hbl : (1331/12500) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcu : c ≤ (840919/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hspan : c-b ≤ ((734439/1000000) : ℝ) := by linarith only [hbl,hcu]
  have hb := (S.right_chord_span (eU := (1127541/2000000)) (kL := (31657/250000))
    (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh) hspan (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)).1
  norm_num [IntervalCertificate.Polynomial.eval,physical,max_def] at hb ⊢
  linarith only [hb]

def factor7 : Polynomial := [((1),[11]), ((-1),[9]), ((-67003/244813),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
  have hp := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(108009/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hp
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hp
  have hq := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hq
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hq
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hq
  have hu := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(734439/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hu
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hu
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
  have hd : ((201009/1000000) : ℝ) ≤ (c-b)*(((X 2).2-(X 1).2)) := by nlinarith only [hp,hq]
  have hm : c-b ≤ ((734439/1000000) : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < (201009/1000000)) (sub_pos.mpr hbc) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]

def factor8 : Polynomial := [((1),[0]), ((-138029/1000000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31657/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (1331/12500) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (840919/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (840919/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (31657/250000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (41633/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (1127541/2000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (93/1000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(113560135899/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (113560135899/400000000000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr1' : (106483/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (218343/250000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (157451/200000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (157451/200000) := hfc.trans hr2'
  have hr0' : (136609/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5' : (136609/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53857/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (863391/1000000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (195571/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (195571/250000) := hfc.trans hr2''
  have hr0'' : (27573/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5'' : (27573/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107871/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (172427/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (390821/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (390821/500000) := hfc.trans hr2'''
  have hr0''' : (138029/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5''' : (138029/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26973/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (861971/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (390779/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (390779/500000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0''']

def factor9 : Polynomial := [((1),[1]), ((-26973/250000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31657/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (1331/12500) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (840919/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (840919/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (31657/250000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (41633/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (1127541/2000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (93/1000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(113560135899/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (113560135899/400000000000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr1' : (106483/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (218343/250000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (157451/200000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (157451/200000) := hfc.trans hr2'
  have hr0' : (136609/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5' : (136609/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53857/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (863391/1000000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (195571/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (195571/250000) := hfc.trans hr2''
  have hr0'' : (27573/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5'' : (27573/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107871/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (172427/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (390821/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (390821/500000) := hfc.trans hr2'''
  have hr0''' : (138029/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5''' : (138029/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26973/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (861971/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (390779/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (390779/500000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1'''']

def factor10 : Polynomial := [((-1),[2]), ((390779/500000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31657/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (1331/12500) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (840919/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (840919/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (31657/250000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (41633/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (1127541/2000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (93/1000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(113560135899/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (113560135899/400000000000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr1' : (106483/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (218343/250000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (157451/200000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (157451/200000) := hfc.trans hr2'
  have hr0' : (136609/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5' : (136609/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53857/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (863391/1000000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (195571/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (195571/250000) := hfc.trans hr2''
  have hr0'' : (27573/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5'' : (27573/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107871/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (172427/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (390821/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (390821/500000) := hfc.trans hr2'''
  have hr0''' : (138029/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5''' : (138029/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26973/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (861971/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (390779/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (390779/500000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr2'''']

def factor11 : Polynomial := [((-1),[4]), ((390779/500000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31657/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (1331/12500) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (840919/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (840919/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (31657/250000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (41633/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (1127541/2000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (93/1000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(113560135899/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (113560135899/400000000000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr1' : (106483/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (218343/250000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (157451/200000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (157451/200000) := hfc.trans hr2'
  have hr0' : (136609/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5' : (136609/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53857/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (863391/1000000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (195571/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (195571/250000) := hfc.trans hr2''
  have hr0'' : (27573/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5'' : (27573/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107871/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (172427/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (390821/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (390821/500000) := hfc.trans hr2'''
  have hr0''' : (138029/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5''' : (138029/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26973/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (861971/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (390779/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (390779/500000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr3'''']

def factor12 : Polynomial := [((1),[13]), ((-138029/1000000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (31657/250000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (1331/12500) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (840919/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (840919/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (1) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (31657/250000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (41633/100000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (1127541/2000000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (1) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have haABC := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABC
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at haABC
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABC
  have hABC : (93/1000) ≤ (c-b)*a := by nlinarith only [haABC]
  have haABH := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haABH
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at haABH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haABH
  have hABH : (93/1000) ≤ (h-a)*b := by nlinarith only [haABH]
  have haBCS := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (93/1000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(113560135899/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (113560135899/400000000000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr1' : (106483/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (218343/250000)) (by norm_num)
    (by linarith only [hr4,hr0]) hb.le hABH)
  have hr2' : c ≤ (157451/200000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5 hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3' : f ≤ (157451/200000) := hfc.trans hr2'
  have hr0' : (136609/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) ha.le hABC)
  have hr5' : (136609/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (170193/250000)) (by norm_num)
    (by linarith only [hr2',hr1']) hk hBCS)
  have hr1'' : (53857/500000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (863391/1000000)) (by norm_num)
    (by linarith only [hr4,hr0']) hb.le hABH)
  have hr2'' : c ≤ (195571/250000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'' : f ≤ (195571/250000) := hfc.trans hr2''
  have hr0'' : (27573/200000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) ha.le hABC)
  have hr5'' : (27573/200000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (67457/100000)) (by norm_num)
    (by linarith only [hr2'',hr1'']) hk hBCS)
  have hr1''' : (107871/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (172427/200000)) (by norm_num)
    (by linarith only [hr4,hr0'']) hb.le hABH)
  have hr2''' : c ≤ (390821/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5'' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3''' : f ≤ (390821/500000) := hfc.trans hr2'''
  have hr0''' : (138029/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) ha.le hABC)
  have hr5''' : (138029/1000000) ≤ (X 3).2 := le_trans (by norm_num) (refine_floor (upper := (673771/1000000)) (by norm_num)
    (by linarith only [hr2''',hr1''']) hk hBCS)
  have hr1'''' : (26973/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (861971/1000000)) (by norm_num)
    (by linarith only [hr4,hr0''']) hb.le hABH)
  have hr2'''' : c ≤ (390779/500000) := (refine_contact_upper (by norm_num) heL heU hjU hj hr5''' hc.le (by norm_num) hCES).trans (by norm_num)
  have hr3'''' : f ≤ (390779/500000) := hfc.trans hr2''''
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr5''']

def factor13 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor14 : Polynomial := [((1),[2, 13]), ((-1),[1, 13]), ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor15 : Polynomial := [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8]), ((-303667/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,7),true,(303667/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor16 : Polynomial := [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10]), ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor16.eval phys := by
  unfold factor16
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor17 : Polynomial := [((-1),[8, 11]), ((1),[8]), ((1),[4, 11]), ((1),[9, 10]), ((-1),[4, 9]), ((-1),[10]), ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor17.eval phys := by
  unfold factor17
  have hb := exported_hold S hbox hs
    (⟨areaIndex (4,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (4,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor18 : Polynomial := [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2]), ((-170289/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor18.eval phys := by
  unfold factor18
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,4,8),true,(170289/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor19 : Polynomial := [((1),[9]), ((-1),[0]), ((-1),[3, 8]), ((1),[0, 8]), ((-93/1000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor19.eval phys := by
  unfold factor19
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor20 : Polynomial := [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10]), ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor20.eval phys := by
  unfold factor20
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor21 : Polynomial := [((1),[3]), ((-1),[1, 3]), ((-93/250),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor21.eval phys := by
  unfold factor21
  have hb := S.right_contact_cost
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]

theorem factors_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S hbox hs,
   factor1_nonneg S hbox hs,
   factor2_nonneg S hbox hs,
   factor3_nonneg S hbox hs,
   factor4_nonneg S hbox hs,
   factor5_nonneg S hbox hs,
   factor6_nonneg S hbox hs,
   factor7_nonneg S hbox hs,
   factor8_nonneg S hbox hs,
   factor9_nonneg S hbox hs,
   factor10_nonneg S hbox hs,
   factor11_nonneg S hbox hs,
   factor12_nonneg S hbox hs,
   factor13_nonneg S hbox hs,
   factor14_nonneg S hbox hs,
   factor15_nonneg S hbox hs,
   factor16_nonneg S hbox hs,
   factor17_nonneg S hbox hs,
   factor18_nonneg S hbox hs,
   factor19_nonneg S hbox hs,
   factor20_nonneg S hbox hs,
   factor21_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,13,false,(325103/1000000)⟩, ⟨1,2,false,(157451/200000)⟩,
   ⟨1,12,true,(447099/500000)⟩, ⟨1,13,false,(74361/250000)⟩,
   ⟨2,4,true,(333291/500000)⟩, ⟨3,8,false,(311851/500000)⟩,
   ⟨4,8,true,(383947/1000000)⟩, ⟨5,2,true,(333291/500000)⟩]

def state0 : Box := [((31657/250000),(140267/400000)), ((1331/12500),(568129/2000000)), ((333291/500000),(157451/200000)), ((41633/100000),(1127541/2000000)), ((333291/500000),(840919/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((383947/1000000),(311851/500000)), ((329347/1000000),(307967/500000)), ((845329/2000000),(39247/62500)), ((676197/1000000),(889407/1000000)), ((447099/500000),(1)), ((31657/250000),(74361/250000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨5,4,false,(157451/200000)⟩, ⟨6,12,true,(906431/1000000)⟩,
   ⟨7,9,false,(615717/1000000)⟩, ⟨8,0,true,(138029/1000000)⟩,
   ⟨9,1,true,(26973/250000)⟩, ⟨10,2,false,(390779/500000)⟩,
   ⟨11,4,false,(390779/500000)⟩, ⟨12,13,true,(138029/1000000)⟩]

def state1 : Box := [((138029/1000000),(140267/400000)), ((26973/250000),(568129/2000000)), ((333291/500000),(390779/500000)), ((41633/100000),(1127541/2000000)), ((333291/500000),(390779/500000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((383947/1000000),(311851/500000)), ((329347/1000000),(615717/1000000)), ((845329/2000000),(39247/62500)), ((676197/1000000),(889407/1000000)), ((906431/1000000),(1)), ((138029/1000000),(74361/250000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨13,0,true,(2761/20000)⟩, ⟨14,13,true,(2761/20000)⟩,
   ⟨1,2,false,(781547/1000000)⟩, ⟨1,3,true,(416979/1000000)⟩,
   ⟨1,12,true,(456593/500000)⟩, ⟨1,13,false,(142421/500000)⟩,
   ⟨2,4,true,(33413/50000)⟩, ⟨15,9,false,(30573/50000)⟩]

def state2 : Box := [((2761/20000),(140267/400000)), ((26973/250000),(568129/2000000)), ((333291/500000),(781547/1000000)), ((416979/1000000),(1127541/2000000)), ((33413/50000),(390779/500000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((383947/1000000),(311851/500000)), ((329347/1000000),(30573/50000)), ((845329/2000000),(39247/62500)), ((676197/1000000),(889407/1000000)), ((456593/500000),(1)), ((2761/20000),(142421/500000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨16,11,false,(881007/1000000)⟩, ⟨3,8,false,(77321/125000)⟩,
   ⟨17,10,false,(613969/1000000)⟩, ⟨18,10,false,(152817/250000)⟩,
   ⟨19,9,true,(338143/1000000)⟩, ⟨20,10,false,(565769/1000000)⟩,
   ⟨20,11,true,(723183/1000000)⟩, ⟨4,8,true,(48797/125000)⟩]

def state3 : Box := [((2761/20000),(140267/400000)), ((26973/250000),(568129/2000000)), ((333291/500000),(781547/1000000)), ((416979/1000000),(1127541/2000000)), ((33413/50000),(390779/500000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((48797/125000),(77321/125000)), ((338143/1000000),(30573/50000)), ((845329/2000000),(565769/1000000)), ((723183/1000000),(881007/1000000)), ((456593/500000),(1)), ((2761/20000),(142421/500000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨5,2,true,(33413/50000)⟩, ⟨5,4,false,(781547/1000000)⟩,
   ⟨21,3,true,(416989/1000000)⟩, ⟨7,9,false,(607317/1000000)⟩,
   ⟨1,3,true,(41839/100000)⟩, ⟨1,12,true,(914453/1000000)⟩,
   ⟨1,13,false,(283431/1000000)⟩, ⟨3,8,false,(37073/62500)⟩]

def state4 : Box := [((2761/20000),(140267/400000)), ((26973/250000),(568129/2000000)), ((33413/50000),(781547/1000000)), ((41839/100000),(1127541/2000000)), ((33413/50000),(781547/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((48797/125000),(37073/62500)), ((338143/1000000),(607317/1000000)), ((845329/2000000),(565769/1000000)), ((723183/1000000),(881007/1000000)), ((914453/1000000),(1)), ((2761/20000),(283431/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨19,9,true,(42561/125000)⟩, ⟨20,10,false,(565759/1000000)⟩,
   ⟨4,8,true,(39169/100000)⟩]

def state5 : Box := [((2761/20000),(140267/400000)), ((26973/250000),(568129/2000000)), ((33413/50000),(781547/1000000)), ((41839/100000),(1127541/2000000)), ((33413/50000),(781547/1000000)), ((1545591/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39169/100000),(37073/62500)), ((42561/125000),(607317/1000000)), ((845329/2000000),(565759/1000000)), ((723183/1000000),(881007/1000000)), ((914453/1000000),(1)), ((2761/20000),(283431/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state5.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  exact refineBox_sound h4 hf cuts5_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhlhllStage0.Coordinates
