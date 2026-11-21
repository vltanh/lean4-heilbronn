module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context24
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage71Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage71Areas

/-! The coordinate refinements of stage 72 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage72Coordinates

open Cover IntervalCertificate SignTrace
open LowerUpperPairSide (physical pointAt cloud)
open OneCorner.Pentagon (triangleCost quadCost σ)
open OneCorner.LowerCentralSidePair (Endpoint signed_areaVars_index)

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.unusedVariables false

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "phys" => physical a h b c e f X
local notation "W" => pointAt a h b c e f X

def initial : Box := [((33969/250000),(262341/500000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((200623/1000000),(111241/250000)),
    ((320811/1000000),(39331/62500)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((523169/1000000),(194229/200000)),
    ((70941/125000),(429739/500000)),
    ((64533/200000),(769437/1000000)),
    ((730521/1000000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage71Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((-30209611/62500000),[1,7]),
    ((30209611/62500000),[0,1]),
    ((33727889/62500000),[0,6]),
    ((-1023/1000),[0]),
    ((1023/1000),[7]),
    ((-1023/1000),[3,6])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,1,3)) ≤ (33727889/62500000) := by
    let p : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (33727889/62500000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 1) (b := 3) (c := 8) (d := 6) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,1,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,1,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor18 : Polynomial := [((-56502307141/125000000000),[2,7]),
    ((56502307141/125000000000),[0,2]),
    ((71372692859/125000000000),[0,6]),
    ((-1023/1000),[0]),
    ((1023/1000),[7]),
    ((-1023/1000),[3,6])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (0,2,3)) ≤ (71372692859/125000000000) := by
    let p : Polynomial := [((1),[2,3]),
    ((-1),[0,2]),
    ((1),[0])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (71372692859/125000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 8) (d := 6) (e := 0) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (0,2,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor19 : Polynomial := [((-22228099963/31250000000),[4,13]),
    ((-9740650037/31250000000),[2,13]),
    ((22228099963/31250000000),[12]),
    ((9740650037/31250000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (22228099963/31250000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (22228099963/31250000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (2,4,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,4,9)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor20 : Polynomial := [((1),[10,13]),
    ((-1),[0,10]),
    ((-1),[11,12]),
    ((1),[0,12]),
    ((-78201/250000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context23.given := by
    have hn : Context23.given.all (Context24.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage71Areas.bound70 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6,
    factor7,
    factor8,
    factor9,
    factor10,
    factor11,
    factor12,
    factor13,
    factor14,
    factor15,
    factor16,
    factor17,
    factor18,
    factor19,
    factor20]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context24.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    factor7_nonneg S ht hbox hs,
    factor8_nonneg S ht hbox hs,
    factor9_nonneg S ht hbox hs,
    factor10_nonneg S ht hbox hs,
    factor11_nonneg S ht hbox hs,
    factor12_nonneg S ht hbox hs,
    factor13_nonneg S ht hbox hs,
    factor14_nonneg S ht hbox hs,
    factor15_nonneg S ht hbox hs,
    factor16_nonneg S ht hbox hs,
    factor17_nonneg S ht hbox hs,
    factor18_nonneg S ht hbox hs,
    factor19_nonneg S ht hbox hs,
    factor20_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨6,6,true,(26961/100000)⟩,
    ⟨8,7,false,(542199/1000000)⟩,
    ⟨17,0,false,(498481/1000000)⟩,
    ⟨18,0,false,(49171/100000)⟩,
    ⟨2,0,false,(237561/500000)⟩,
    ⟨4,0,false,(399899/1000000)⟩,
    ⟨4,7,true,(175737/500000)⟩,
    ⟨6,6,true,(69051/250000)⟩]

def state0 : Box := [((33969/250000),(399899/1000000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((69051/250000),(111241/250000)),
    ((175737/500000),(542199/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((523169/1000000),(194229/200000)),
    ((70941/125000),(429739/500000)),
    ((64533/200000),(769437/1000000)),
    ((730521/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨8,2,true,(569297/1000000)⟩,
    ⟨8,5,true,(35997/50000)⟩,
    ⟨8,6,false,(420677/1000000)⟩,
    ⟨8,7,false,(266937/500000)⟩,
    ⟨16,9,false,(36721/100000)⟩,
    ⟨4,0,false,(193337/500000)⟩,
    ⟨4,7,true,(70881/200000)⟩,
    ⟨4,10,true,(133307/250000)⟩]

def state1 : Box := [((33969/250000),(193337/500000)),
    ((107623/1000000),(32/125)),
    ((569297/1000000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((35997/50000),(1)),
    ((69051/250000),(420677/1000000)),
    ((70881/200000),(266937/500000)),
    ((808203/1000000),(1)),
    ((33969/250000),(36721/100000)),
    ((133307/250000),(194229/200000)),
    ((70941/125000),(429739/500000)),
    ((64533/200000),(769437/1000000)),
    ((730521/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨6,6,true,(138417/500000)⟩,
    ⟨6,12,false,(145707/200000)⟩,
    ⟨7,8,true,(829137/1000000)⟩,
    ⟨8,2,true,(572857/1000000)⟩,
    ⟨8,5,true,(362663/500000)⟩,
    ⟨8,6,false,(104589/250000)⟩,
    ⟨8,7,false,(266539/500000)⟩,
    ⟨10,10,false,(93817/100000)⟩]

def state2 : Box := [((33969/250000),(193337/500000)),
    ((107623/1000000),(32/125)),
    ((572857/1000000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((362663/500000),(1)),
    ((138417/500000),(104589/250000)),
    ((70881/200000),(266539/500000)),
    ((829137/1000000),(1)),
    ((33969/250000),(36721/100000)),
    ((133307/250000),(93817/100000)),
    ((70941/125000),(429739/500000)),
    ((64533/200000),(145707/200000)),
    ((730521/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨11,11,true,(291399/500000)⟩,
    ⟨13,11,false,(850221/1000000)⟩,
    ⟨13,12,true,(41317/125000)⟩,
    ⟨16,9,false,(365411/1000000)⟩,
    ⟨19,13,true,(93397/125000)⟩,
    ⟨4,0,false,(371641/1000000)⟩,
    ⟨4,7,true,(183441/500000)⟩,
    ⟨4,10,true,(68203/125000)⟩]

def state3 : Box := [((33969/250000),(371641/1000000)),
    ((107623/1000000),(32/125)),
    ((572857/1000000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((362663/500000),(1)),
    ((138417/500000),(104589/250000)),
    ((183441/500000),(266539/500000)),
    ((829137/1000000),(1)),
    ((33969/250000),(365411/1000000)),
    ((68203/125000),(93817/100000)),
    ((291399/500000),(850221/1000000)),
    ((41317/125000),(145707/200000)),
    ((93397/125000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(56481/200000)⟩,
    ⟨6,12,false,(175273/250000)⟩,
    ⟨7,8,true,(831867/1000000)⟩,
    ⟨8,2,true,(296473/500000)⟩,
    ⟨8,5,true,(150529/200000)⟩,
    ⟨8,6,false,(408473/1000000)⟩,
    ⟨8,7,false,(105209/200000)⟩,
    ⟨10,10,false,(928331/1000000)⟩]

def state4 : Box := [((33969/250000),(371641/1000000)),
    ((107623/1000000),(32/125)),
    ((296473/500000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((150529/200000),(1)),
    ((56481/200000),(408473/1000000)),
    ((183441/500000),(105209/200000)),
    ((831867/1000000),(1)),
    ((33969/250000),(365411/1000000)),
    ((68203/125000),(928331/1000000)),
    ((291399/500000),(850221/1000000)),
    ((41317/125000),(175273/250000)),
    ((93397/125000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨11,11,true,(295571/500000)⟩,
    ⟨12,5,false,(497847/500000)⟩,
    ⟨12,12,true,(91993/250000)⟩,
    ⟨13,11,false,(168659/200000)⟩,
    ⟨16,9,false,(177333/500000)⟩,
    ⟨19,13,true,(15167/20000)⟩,
    ⟨20,10,true,(34741/62500)⟩,
    ⟨1,1,true,(54081/500000)⟩]

def state5 : Box := [((33969/250000),(371641/1000000)),
    ((54081/500000),(32/125)),
    ((296473/500000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((150529/200000),(497847/500000)),
    ((56481/200000),(408473/1000000)),
    ((183441/500000),(105209/200000)),
    ((831867/1000000),(1)),
    ((33969/250000),(177333/500000)),
    ((34741/62500),(928331/1000000)),
    ((295571/500000),(168659/200000)),
    ((91993/250000),(175273/250000)),
    ((15167/20000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨3,4,true,(54081/500000)⟩,
    ⟨4,0,false,(70721/200000)⟩,
    ⟨4,7,true,(7491/20000)⟩,
    ⟨4,10,true,(14197/25000)⟩,
    ⟨5,9,true,(135983/1000000)⟩,
    ⟨6,6,true,(298473/1000000)⟩,
    ⟨6,12,false,(82707/125000)⟩,
    ⟨7,2,false,(396009/500000)⟩]

def state6 : Box := [((33969/250000),(70721/200000)),
    ((54081/500000),(32/125)),
    ((296473/500000),(396009/500000)),
    ((13027/31250),(18223/31250)),
    ((54081/500000),(36207/100000)),
    ((150529/200000),(497847/500000)),
    ((298473/1000000),(408473/1000000)),
    ((7491/20000),(105209/200000)),
    ((831867/1000000),(1)),
    ((135983/1000000),(177333/500000)),
    ((14197/25000),(928331/1000000)),
    ((295571/500000),(168659/200000)),
    ((91993/250000),(82707/125000)),
    ((15167/20000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨7,8,true,(16947/20000)⟩,
    ⟨8,2,true,(39261/62500)⟩,
    ⟨8,5,true,(789493/1000000)⟩,
    ⟨8,6,false,(400683/1000000)⟩,
    ⟨8,7,false,(125761/250000)⟩,
    ⟨10,10,false,(900651/1000000)⟩,
    ⟨11,11,true,(617687/1000000)⟩,
    ⟨12,5,false,(981623/1000000)⟩]

def state7 : Box := [((33969/250000),(70721/200000)),
    ((54081/500000),(32/125)),
    ((39261/62500),(396009/500000)),
    ((13027/31250),(18223/31250)),
    ((54081/500000),(36207/100000)),
    ((789493/1000000),(981623/1000000)),
    ((298473/1000000),(400683/1000000)),
    ((7491/20000),(125761/250000)),
    ((16947/20000),(1)),
    ((135983/1000000),(177333/500000)),
    ((14197/25000),(900651/1000000)),
    ((617687/1000000),(168659/200000)),
    ((91993/250000),(82707/125000)),
    ((15167/20000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨12,12,true,(6066/15625)⟩,
    ⟨13,11,false,(831977/1000000)⟩,
    ⟨14,3,false,(145721/250000)⟩,
    ⟨15,3,true,(104279/250000)⟩,
    ⟨16,2,false,(791901/1000000)⟩,
    ⟨16,9,false,(166383/500000)⟩,
    ⟨19,13,true,(30989/40000)⟩,
    ⟨20,10,true,(144613/250000)⟩]

def state8 : Box := [((33969/250000),(70721/200000)),
    ((54081/500000),(32/125)),
    ((39261/62500),(791901/1000000)),
    ((104279/250000),(145721/250000)),
    ((54081/500000),(36207/100000)),
    ((789493/1000000),(981623/1000000)),
    ((298473/1000000),(400683/1000000)),
    ((7491/20000),(125761/250000)),
    ((16947/20000),(1)),
    ((135983/1000000),(166383/500000)),
    ((144613/250000),(900651/1000000)),
    ((617687/1000000),(831977/1000000)),
    ((6066/15625),(82707/125000)),
    ((30989/40000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨0,0,true,(8501/62500)⟩,
    ⟨1,1,true,(5499/50000)⟩,
    ⟨3,4,true,(5499/50000)⟩,
    ⟨4,0,false,(145891/500000)⟩,
    ⟨4,7,true,(199449/500000)⟩,
    ⟨4,10,true,(645089/1000000)⟩,
    ⟨5,9,true,(136379/1000000)⟩,
    ⟨6,1,false,(63559/250000)⟩]

def state9 : Box := [((8501/62500),(145891/500000)),
    ((5499/50000),(63559/250000)),
    ((39261/62500),(791901/1000000)),
    ((104279/250000),(145721/250000)),
    ((5499/50000),(36207/100000)),
    ((789493/1000000),(981623/1000000)),
    ((298473/1000000),(400683/1000000)),
    ((199449/500000),(125761/250000)),
    ((16947/20000),(1)),
    ((136379/1000000),(166383/500000)),
    ((645089/1000000),(900651/1000000)),
    ((617687/1000000),(831977/1000000)),
    ((6066/15625),(82707/125000)),
    ((30989/40000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨6,6,true,(31397/100000)⟩,
    ⟨6,12,false,(605603/1000000)⟩,
    ⟨7,2,false,(197929/250000)⟩,
    ⟨7,8,true,(218681/250000)⟩,
    ⟨8,2,true,(688489/1000000)⟩,
    ⟨8,5,true,(855713/1000000)⟩,
    ⟨8,6,false,(375249/1000000)⟩,
    ⟨8,7,false,(118719/250000)⟩]

def state10 : Box := [((8501/62500),(145891/500000)),
    ((5499/50000),(63559/250000)),
    ((688489/1000000),(197929/250000)),
    ((104279/250000),(145721/250000)),
    ((5499/50000),(36207/100000)),
    ((855713/1000000),(981623/1000000)),
    ((31397/100000),(375249/1000000)),
    ((199449/500000),(118719/250000)),
    ((218681/250000),(1)),
    ((136379/1000000),(166383/500000)),
    ((645089/1000000),(900651/1000000)),
    ((617687/1000000),(831977/1000000)),
    ((6066/15625),(605603/1000000)),
    ((30989/40000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,13,true,(779903/1000000)⟩,
    ⟨10,10,false,(215401/250000)⟩,
    ⟨11,11,true,(325601/500000)⟩,
    ⟨12,5,false,(945349/1000000)⟩,
    ⟨12,12,true,(454313/1000000)⟩,
    ⟨12,13,false,(840193/1000000)⟩]

def state11 : Box := [((8501/62500),(145891/500000)),
    ((5499/50000),(63559/250000)),
    ((688489/1000000),(197929/250000)),
    ((104279/250000),(145721/250000)),
    ((5499/50000),(36207/100000)),
    ((855713/1000000),(945349/1000000)),
    ((31397/100000),(375249/1000000)),
    ((199449/500000),(118719/250000)),
    ((218681/250000),(1)),
    ((136379/1000000),(166383/500000)),
    ((645089/1000000),(215401/250000)),
    ((325601/500000),(831977/1000000)),
    ((454313/1000000),(605603/1000000)),
    ((779903/1000000),(840193/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def final : Box := state11

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context24.given) : Box.Holds initial phys := by
  have hs := Context24.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context23.given := by
    have hc : Context23.given.all (Context24.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage71Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context24.given) : Box.Holds final phys := by
  have hs := Context24.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  have h7 := refineBox_sound h6 hf refine6
  have h8 := refineBox_sound h7 hf refine7
  have h9 := refineBox_sound h8 hf refine8
  have h10 := refineBox_sound h9 hf refine9
  have h11 := refineBox_sound h10 hf refine10
  have h12 := refineBox_sound h11 hf refine11
  exact h12

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context24.given) : False := by
  have hs := Context24.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor13.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor13_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage72Coordinates
