module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlStage1
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement

/-! The coordinate refinements following BC_EF/rmpmmpmmpLHL-1. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlStage1.Coordinates

open IntervalCertificate Cover SignTrace
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((-1),[0, 1]), ((1),[0, 2]), ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor0.eval phys := by
  unfold factor0
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,2),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor1 : Polynomial := [((1),[1, 5]), ((-1),[0, 1]), ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor1.eval phys := by
  unfold factor1
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,1,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor2 : Polynomial := [((1),[4, 5]), ((-1),[0, 4]), ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor2.eval phys := by
  unfold factor2
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor3 : Polynomial := [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3]), ((-168447/500000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor3.eval phys := by
  unfold factor3
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,9),true,(168447/500000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor4 : Polynomial := [((153/500),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor4.eval phys := by
  unfold factor4
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,3,4),true,(347/500)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor5 : Polynomial := [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((907/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor5.eval phys := by
  unfold factor5
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor6 : Polynomial := [((1),[2, 11]), ((-1),[1, 11]), ((-88839/250000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor6.eval phys := by
  unfold factor6
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,2,8),true,(88839/250000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor7 : Polynomial := [((-1),[8, 11]), ((1),[2, 11]), ((1),[9, 10]), ((-1),[2, 9]), ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor7.eval phys := by
  unfold factor7
  have hb := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor8 : Polynomial := [((-1),[9]), ((1),[1, 9]), ((1),[3, 8]), ((-1),[1, 3]), ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor8.eval phys := by
  unfold factor8
  have hb := exported_hold S hbox hs
    (⟨areaIndex (1,3,7),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor9 : Polynomial := [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10]), ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor9.eval phys := by
  unfold factor9
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,5,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,5,8) true hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor10 : Polynomial := [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12]), ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor10.eval phys := by
  unfold factor10
  have hb := exported_hold S hbox hs
    (⟨areaIndex (0,7,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factor11 : Polynomial := [((1),[5]), ((-1),[3])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (_hbox : box.Holds phys) (_hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor11.eval phys := by
  unfold factor11
  obtain ⟨_,_,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [heh]

def factor12 : Polynomial := [((1),[11]), ((-1),[9]), ((-216309/558830),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor12.eval phys := by
  unfold factor12
  obtain ⟨_,hah,_,_,hbc,_,_,_,_,_⟩ := S.anchors
  have hp := exported_hold S hbox hs
    (⟨areaIndex (1,7,8),true,(123309/1000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hp
  rw [← signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)] at hp
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hp
  have hq := exported_hold S hbox hs
    (⟨areaIndex (2,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hq
  rw [← signed_areaVars_index (2,7,8) false hs (by decide) (by decide +kernel)] at hq
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hq
  have hu := exported_hold S hbox hs
    (⟨areaIndex (1,2,4),false,(55883/100000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hu
  rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at hu
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
  have hd : ((216309/1000000) : ℝ) ≤ (c-b)*(((X 2).2-(X 1).2)) := by nlinarith only [hp,hq]
  have hm : c-b ≤ ((55883/100000) : ℝ) := by linarith only [hu]
  have hx := distance_of_clearance (by norm_num : (0:ℝ) < (216309/1000000)) (sub_pos.mpr hbc) hm hd
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hx ⊢
  linarith only [hx]

def factor13 : Polynomial := [((1),[0]), ((-41733/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor13.eval phys := by
  unfold factor13
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (166147/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (115113/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (673943/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (141723/500000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (966811/1000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (680741/2000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (382787/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(188011814567/2000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (188011814567/2000000000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (93/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr4' : h ≤ (15046/15625) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (166419/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (55883/100000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr1' : (116757/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (31861/40000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr0'' : (16691/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (278593/500000)) (by norm_num)
    (by linarith only [hr2,hr1']) ha.le hABC)
  have hr1'' : (116829/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (398017/500000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr0''' : (166931/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (278557/500000)) (by norm_num)
    (by linarith only [hr2,hr1'']) ha.le hABC)
  have hr1''' : (3651/31250) ≤ b := le_trans (by norm_num) (refine_floor (upper := (796013/1000000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr0'''' : (41733/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (557111/1000000)) (by norm_num)
    (by linarith only [hr2,hr1''']) ha.le hABC)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'''']

def factor14 : Polynomial := [((1),[1]), ((-3651/31250),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor14.eval phys := by
  unfold factor14
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (166147/1000000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (115113/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (673943/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (141723/500000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (966811/1000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (680741/2000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (382787/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(188011814567/2000000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (188011814567/2000000000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
  have haCES := exported_hold S hbox hs
    (⟨areaIndex (2,3,9),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haCES
  rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at haCES
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haCES
  have hCES : (93/1000) ≤ e*((X 3).1-c)-(1-c)*(X 3).2 := by nlinarith only [haCES]
  have haEFH := exported_hold S hbox hs
    (⟨areaIndex (3,4,5),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haEFH
  rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at haEFH
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haEFH
  have hEFH : (93/1000) ≤ 1-e-(1-f)*(h-e) := by nlinarith only [haEFH]
  have hr4' : h ≤ (15046/15625) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (166419/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (55883/100000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr1' : (116757/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (31861/40000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr0'' : (16691/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (278593/500000)) (by norm_num)
    (by linarith only [hr2,hr1']) ha.le hABC)
  have hr1'' : (116829/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (398017/500000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr0''' : (166931/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (278557/500000)) (by norm_num)
    (by linarith only [hr2,hr1'']) ha.le hABC)
  have hr1''' : (3651/31250) ≤ b := le_trans (by norm_num) (refine_floor (upper := (796013/1000000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr0'''' : (41733/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (557111/1000000)) (by norm_num)
    (by linarith only [hr2,hr1''']) ha.le hABC)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1''']

def factor15 : Polynomial := [((-1),[8, 11]), ((1),[3, 8]), ((1),[11]), ((1),[9, 10]), ((-1),[9]), ((-1),[3, 10]), ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) :
    0 ≤ factor15.eval phys := by
  unfold factor15
  have hb := exported_hold S hbox hs
    (⟨areaIndex (3,7,8),true,(93/1000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at hb
  rw [← signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)] at hb
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hb]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15]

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
   factor15_nonneg S hbox hs,List.forall_mem_nil _⟩

def cuts0 : List Cut :=
  [⟨0,0,true,(166419/1000000)⟩, ⟨1,1,true,(116193/1000000)⟩,
   ⟨2,4,true,(116193/1000000)⟩, ⟨3,12,true,(819297/1000000)⟩,
   ⟨4,4,false,(283189/1000000)⟩, ⟨5,5,false,(962873/1000000)⟩,
   ⟨6,1,false,(24773/100000)⟩, ⟨6,2,true,(271203/500000)⟩]

def state0 : Box := [((166419/1000000),(697543/2000000)), ((116193/1000000),(24773/100000)), ((271203/500000),(673943/1000000)), ((382787/500000),(907/1000)), ((116193/1000000),(283189/1000000)), ((382787/500000),(962873/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((565653/1000000),(324441/500000)), ((357697/1000000),(44201/100000)), ((83723/125000),(26121/31250)), ((45499/62500),(833751/1000000)), ((819297/1000000),(1)), ((680741/2000000),(19577/40000))]

theorem cuts0_checked : refineBox factors box cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut :=
  [⟨7,8,false,(129649/200000)⟩, ⟨7,10,true,(680081/1000000)⟩,
   ⟨8,3,true,(30759/40000)⟩, ⟨8,8,true,(567279/1000000)⟩,
   ⟨8,9,false,(110197/250000)⟩, ⟨9,11,false,(1331/1600)⟩,
   ⟨10,9,true,(179049/500000)⟩, ⟨10,13,false,(486137/1000000)⟩]

def state1 : Box := [((166419/1000000),(697543/2000000)), ((116193/1000000),(24773/100000)), ((271203/500000),(673943/1000000)), ((30759/40000),(907/1000)), ((116193/1000000),(283189/1000000)), ((382787/500000),(962873/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((567279/1000000),(129649/200000)), ((179049/500000),(110197/250000)), ((680081/1000000),(26121/31250)), ((45499/62500),(1331/1600)), ((819297/1000000),(1)), ((680741/2000000),(486137/1000000))]

theorem cuts1_checked : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut :=
  [⟨11,5,true,(30759/40000)⟩, ⟨12,11,true,(186293/250000)⟩,
   ⟨13,0,true,(41733/250000)⟩, ⟨14,1,true,(3651/31250)⟩,
   ⟨1,1,true,(58421/500000)⟩, ⟨2,4,true,(58421/500000)⟩,
   ⟨3,12,true,(819703/1000000)⟩, ⟨4,4,false,(1761/6250)⟩]

def state2 : Box := [((41733/250000),(697543/2000000)), ((58421/500000),(24773/100000)), ((271203/500000),(673943/1000000)), ((30759/40000),(907/1000)), ((58421/500000),(1761/6250)), ((30759/40000),(962873/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((567279/1000000),(129649/200000)), ((179049/500000),(110197/250000)), ((680081/1000000),(26121/31250)), ((186293/250000),(1331/1600)), ((819703/1000000),(1)), ((680741/2000000),(486137/1000000))]

theorem cuts2_checked : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut :=
  [⟨5,5,false,(961147/1000000)⟩, ⟨6,1,false,(246769/1000000)⟩,
   ⟨6,2,true,(34001/62500)⟩, ⟨7,8,false,(12959/20000)⟩,
   ⟨7,10,true,(683627/1000000)⟩, ⟨8,3,true,(192643/250000)⟩,
   ⟨8,8,true,(284031/500000)⟩, ⟨8,9,false,(440143/1000000)⟩]

def state3 : Box := [((41733/250000),(697543/2000000)), ((58421/500000),(246769/1000000)), ((34001/62500),(673943/1000000)), ((192643/250000),(907/1000)), ((58421/500000),(1761/6250)), ((30759/40000),(961147/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((284031/500000),(12959/20000)), ((179049/500000),(440143/1000000)), ((683627/1000000),(26121/31250)), ((186293/250000),(1331/1600)), ((819703/1000000),(1)), ((680741/2000000),(486137/1000000))]

theorem cuts3_checked : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut :=
  [⟨9,3,true,(39063/50000)⟩, ⟨9,11,false,(831131/1000000)⟩,
   ⟨10,9,true,(71691/200000)⟩, ⟨10,13,false,(484171/1000000)⟩,
   ⟨11,5,true,(39063/50000)⟩, ⟨12,11,true,(745529/1000000)⟩,
   ⟨1,1,true,(14637/125000)⟩, ⟨2,4,true,(14637/125000)⟩]

def state4 : Box := [((41733/250000),(697543/2000000)), ((14637/125000),(246769/1000000)), ((34001/62500),(673943/1000000)), ((39063/50000),(907/1000)), ((14637/125000),(1761/6250)), ((39063/50000),(961147/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((284031/500000),(12959/20000)), ((71691/200000),(440143/1000000)), ((683627/1000000),(26121/31250)), ((745529/1000000),(831131/1000000)), ((819703/1000000),(1)), ((680741/2000000),(484171/1000000))]

theorem cuts4_checked : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut :=
  [⟨3,12,true,(819861/1000000)⟩, ⟨4,4,false,(56319/200000)⟩,
   ⟨5,5,false,(956287/1000000)⟩, ⟨6,1,false,(123193/500000)⟩,
   ⟨6,2,true,(544653/1000000)⟩, ⟨7,8,false,(647801/1000000)⟩,
   ⟨7,10,true,(6853/10000)⟩, ⟨15,10,false,(830989/1000000)⟩]

def state5 : Box := [((41733/250000),(697543/2000000)), ((14637/125000),(123193/500000)), ((544653/1000000),(673943/1000000)), ((39063/50000),(907/1000)), ((14637/125000),(56319/200000)), ((39063/50000),(956287/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((284031/500000),(647801/1000000)), ((71691/200000),(440143/1000000)), ((6853/10000),(830989/1000000)), ((745529/1000000),(831131/1000000)), ((819861/1000000),(1)), ((680741/2000000),(484171/1000000))]

theorem cuts5_checked : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut :=
  [⟨8,8,true,(568563/1000000)⟩, ⟨8,9,false,(87971/200000)⟩,
   ⟨9,3,true,(196113/250000)⟩, ⟨9,11,false,(829511/1000000)⟩,
   ⟨10,9,true,(179271/500000)⟩, ⟨10,13,false,(96677/200000)⟩,
   ⟨11,5,true,(196113/250000)⟩, ⟨12,11,true,(46601/62500)⟩]

def state6 : Box := [((41733/250000),(697543/2000000)), ((14637/125000),(123193/500000)), ((544653/1000000),(673943/1000000)), ((196113/250000),(907/1000)), ((14637/125000),(56319/200000)), ((196113/250000),(956287/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((568563/1000000),(647801/1000000)), ((179271/500000),(87971/200000)), ((6853/10000),(830989/1000000)), ((46601/62500),(829511/1000000)), ((819861/1000000),(1)), ((680741/2000000),(96677/200000))]

theorem cuts6_checked : refineBox factors state5 cuts6 = some state6 := by decide +kernel

theorem refined (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : state6.Holds phys := by
  have hf := factors_nonneg S hbox hs
  have h0 := refineBox_sound hbox hf cuts0_checked
  have h1 := refineBox_sound h0 hf cuts1_checked
  have h2 := refineBox_sound h1 hf cuts2_checked
  have h3 := refineBox_sound h2 hf cuts3_checked
  have h4 := refineBox_sound h3 hf cuts4_checked
  have h5 := refineBox_sound h4 hf cuts5_checked
  exact refineBox_sound h5 hf cuts6_checked

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlStage1.Coordinates
