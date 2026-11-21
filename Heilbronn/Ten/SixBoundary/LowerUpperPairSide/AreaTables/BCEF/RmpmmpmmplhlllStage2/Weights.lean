module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlllStage2
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.BoxCosts
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactRefinement
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.LowerCuts
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The weighted polynomial contradiction for BC_EF/rmpmmpmmpLHLLL. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlllStage2.Weights

open IntervalCertificate Cover SignTrace
open OneCorner.CentralPairThreeCaps (Combination)
open OneCorner.LowerCentralSidePair (Endpoint areaIndex areaVars signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def factor0 : Polynomial := [((673943/1000000),[]), ((-1),[2])]

theorem factor0_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor0.eval phys := by
  unfold factor0
  have hb : physical a h b c e f X 2 ≤ (673943/1000000) := by
    have h := (hbox 2).2
    norm_num [Box.upper,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor1 : Polynomial := [((-443253/500000),[]), ((1),[5])]

theorem factor1_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor1.eval phys := by
  unfold factor1
  have hb : (443253/500000) ≤ physical a h b c e f X 5 := by
    have h := (hbox 5).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor2 : Polynomial := [((-16937/100000),[]), ((1),[0])]

theorem factor2_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor2.eval phys := by
  unfold factor2
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (84383/500000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (123949/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (673943/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (261307/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (916543/1000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (680741/2000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (443253/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (91687/100000) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(69184388571/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (69184388571/400000000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr4' : h ≤ (3657/4000) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (42273/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274997/500000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr1' : (24961/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (372579/500000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr0'' : (42339/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274569/500000)) (by norm_num)
    (by linarith only [hr2,hr1']) ha.le hABC)
  have hr1'' : (124849/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (372447/500000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr0''' : (169369/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274547/500000)) (by norm_num)
    (by linarith only [hr2,hr1'']) ha.le hABC)
  have hr1''' : (31213/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (744881/1000000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr0'''' : (16937/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (549091/1000000)) (by norm_num)
    (by linarith only [hr2,hr1''']) ha.le hABC)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr0'''']

def factor3 : Polynomial := [((-123949/1000000),[]), ((1),[1])]

theorem factor3_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor3.eval phys := by
  unfold factor3
  have hb : (123949/1000000) ≤ physical a h b c e f X 1 := by
    have h := (hbox 1).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor4 : Polynomial := [((-31213/250000),[]), ((1),[1])]

theorem factor4_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor4.eval phys := by
  unfold factor4
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (84383/500000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (123949/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (673943/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (261307/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (916543/1000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (680741/2000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (443253/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (91687/100000) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(69184388571/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (69184388571/400000000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr4' : h ≤ (3657/4000) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (42273/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274997/500000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr1' : (24961/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (372579/500000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr0'' : (42339/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274569/500000)) (by norm_num)
    (by linarith only [hr2,hr1']) ha.le hABC)
  have hr1'' : (124849/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (372447/500000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr0''' : (169369/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274547/500000)) (by norm_num)
    (by linarith only [hr2,hr1'']) ha.le hABC)
  have hr1''' : (31213/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (744881/1000000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr0'''' : (16937/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (549091/1000000)) (by norm_num)
    (by linarith only [hr2,hr1''']) ha.le hABC)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr1''']

def factor5 : Polynomial := [((-84383/500000),[]), ((1),[0])]

theorem factor5_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor5.eval phys := by
  unfold factor5
  have hb : (84383/500000) ≤ physical a h b c e f X 0 := by
    have h := (hbox 0).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor6 : Polynomial := [((3657/4000),[]), ((-1),[5])]

theorem factor6_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor6.eval phys := by
  unfold factor6
  obtain ⟨ha,hah,_,hb,hbc,hc,hae,heh,hbf,hfc⟩ := S.anchors
  have hj := (S.free_open 3).2.1.le
  have hk := (S.free_open 3).2.2.1.le
  have hr0 : (84383/500000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr1 : (123949/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr2 : c ≤ (673943/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr3 : f ≤ (261307/1000000) := (by have hh := (hbox 4).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr4 : h ≤ (916543/1000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hr5 : (680741/2000000) ≤ (X 3).2 := (by have hh := (hbox 13).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heL : (443253/500000) ≤ e := (by have hh := (hbox 3).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have heU : e ≤ (907/1000) := (by have hh := (hbox 3).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hjU : (X 3).1 ≤ (91687/100000) := (by have hh := (hbox 12).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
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
    (⟨areaIndex (1,2,9),true,(69184388571/400000000000)⟩ : Endpoint) (by decide +kernel)
  simp [Endpoint.Holds] at haBCS
  rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at haBCS
  norm_num [physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at haBCS
  have hBCS : (69184388571/400000000000) ≤ (c-b)*(X 3).2 := by nlinarith only [haBCS]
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
  have hr4' : h ≤ (3657/4000) := (refine_height heL heh (hb.le.trans hbf) hr3 (by norm_num) hEFH).trans (by norm_num)
  have hr0' : (42273/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274997/500000)) (by norm_num)
    (by linarith only [hr2,hr1]) ha.le hABC)
  have hr1' : (24961/200000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (372579/500000)) (by norm_num)
    (by linarith only [hr4',hr0']) hb.le hABH)
  have hr0'' : (42339/250000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274569/500000)) (by norm_num)
    (by linarith only [hr2,hr1']) ha.le hABC)
  have hr1'' : (124849/1000000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (372447/500000)) (by norm_num)
    (by linarith only [hr4',hr0'']) hb.le hABH)
  have hr0''' : (169369/1000000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (274547/500000)) (by norm_num)
    (by linarith only [hr2,hr1'']) ha.le hABC)
  have hr1''' : (31213/250000) ≤ b := le_trans (by norm_num) (refine_floor (upper := (744881/1000000)) (by norm_num)
    (by linarith only [hr4',hr0''']) hb.le hABH)
  have hr0'''' : (16937/100000) ≤ a := le_trans (by norm_num) (refine_floor (upper := (549091/1000000)) (by norm_num)
    (by linarith only [hr2,hr1''']) ha.le hABC)
  norm_num [IntervalCertificate.Polynomial.eval,physical]
  linarith only [hr4']

def factor7 : Polynomial := [((-130177/200000),[]), ((1),[2])]

theorem factor7_nonneg (_S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor7.eval phys := by
  unfold factor7
  have hb : (130177/200000) ≤ physical a h b c e f X 2 := by
    have h := (hbox 2).1
    norm_num [Box.lower,box] at h
    exact h
  norm_num [IntervalCertificate.Polynomial.eval]
  linarith only [hb]

def factor8 : Polynomial := [((-33690149/295502000),[]), ((31000/249259),[0]), ((-1),[0, 1]), ((46500/274997),[1]), ((-1552115750/40631081747),[2]), ((200273/886506),[2, 5]), ((-3104231500/110484799527),[5])]

theorem factor8_nonneg (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (_hs : AllHold (SFact.Holds W) facts) : 0 ≤ factor8.eval phys := by
  unfold factor8
  have haL : (84383/500000) ≤ a := (by have hh := (hbox 0).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hbL : (123949/1000000) ≤ b := (by have hh := (hbox 1).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcU : c ≤ (673943/1000000) := (by have hh := (hbox 2).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hhU : h ≤ (916543/1000000) := (by have hh := (hbox 5).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hhD : h-a ≤ ((747777/1000000) : ℝ) := by
    linarith only [hhU,haL]
  have hcD : c-b ≤ ((274997/500000) : ℝ) := by
    linarith only [hcU,hbL]
  have hp : (31000/249259) ≤ (X 0).1 := by
    have hh := refine_floor (by norm_num : (0:ℝ) < (747777/1000000)) hhD (S.free_open 0).1.le S.lower_clearances.1
    linarith only [hh]
  have hq : (46500/274997) ≤ (X 0).2 := by
    have hh := refine_floor (by norm_num : (0:ℝ) < (274997/500000)) hcD (S.free_open 0).2.2.1.le S.lower_clearances.2.1
    linarith only [hh]
  have haU : a ≤ (200273/1000000) := (by have hh := (hbox 0).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hbU : b ≤ (14273/100000) := (by have hh := (hbox 1).2; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hhL : (443253/500000) ≤ h := (by have hh := (hbox 5).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hcL : (130177/200000) ≤ c := (by have hh := (hbox 2).1; norm_num [Box.lower,Box.upper,box,physical] at hh ⊢; exact hh)
  have hn : (0:ℝ) ≤ (200273/886506) := by norm_num
  have ha' := mul_le_mul_of_nonneg_left hhL hn
  have hb' := mul_le_mul_of_nonneg_left hcL hn
  have hh := (S.lower_budget hp hq hn (by linarith only [haU,ha']) (by linarith only [hbU,hb'])).2
  norm_num [IntervalCertificate.Polynomial.eval,physical] at hh ⊢
  nlinarith only [hh]

def factors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8]

def combination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8],
  [(2,[0, 1]), (54,[2, 3]), (46,[4, 5]), (2,[6, 7]),
   (100,[8])]⟩

theorem combination_checked : combination.check factors box = true := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  apply Combination.false_of_check hbox ?_ combination_checked
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S hbox hs,
   factor1_nonneg S hbox hs,
   factor2_nonneg S hbox hs,
   factor3_nonneg S hbox hs,
   factor4_nonneg S hbox hs,
   factor5_nonneg S hbox hs,
   factor6_nonneg S hbox hs,
   factor7_nonneg S hbox hs,
   factor8_nonneg S hbox hs,List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhlllStage2.Weights
