module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage122Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage122Areas

/-! The coordinate refinements of stage 123 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage123Coordinates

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

def initial : Box := [((87957/500000),(287519/500000)),
    ((117423/1000000),(32/125)),
    ((35043/62500),(788619/1000000)),
    ((428333/1000000),(144627/250000)),
    ((117423/1000000),(349763/1000000)),
    ((343623/500000),(38667/40000)),
    ((210423/1000000),(488371/1000000)),
    ((3916/15625),(48443/100000)),
    ((826067/1000000),(1)),
    ((27709/200000),(263203/1000000)),
    ((105303/200000),(930087/1000000)),
    ((152229/250000),(845817/1000000)),
    ((355223/1000000),(720601/1000000)),
    ((770691/1000000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage122Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor14 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor16 : Polynomial := [((-34787217431/50000000000),[4,13]),
    ((-16362782569/50000000000),[2,13]),
    ((34787217431/50000000000),[12]),
    ((16362782569/50000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (34787217431/50000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (34787217431/50000000000)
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

def factor17 : Polynomial := [((-157913272053/250000000000),[]),
    ((-97836727947/250000000000),[2]),
    ((157913272053/250000000000),[3,4]),
    ((-157913272053/250000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (97836727947/250000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (97836727947/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 9) (d := 4) (e := 2) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor18 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-308917/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage122Areas.bound477 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor19 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-79001/250000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage122Areas.bound516 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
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
    factor19]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(175943/1000000)⟩,
    ⟨1,1,true,(29403/250000)⟩,
    ⟨2,7,false,(483733/1000000)⟩,
    ⟨3,4,true,(29403/250000)⟩,
    ⟨4,7,true,(125339/500000)⟩,
    ⟨5,9,true,(138597/1000000)⟩,
    ⟨6,6,true,(52653/250000)⟩,
    ⟨7,2,false,(394297/500000)⟩]

def state0 : Box := [((175943/1000000),(287519/500000)),
    ((29403/250000),(32/125)),
    ((35043/62500),(394297/500000)),
    ((428333/1000000),(144627/250000)),
    ((29403/250000),(349763/1000000)),
    ((343623/500000),(38667/40000)),
    ((52653/250000),(488371/1000000)),
    ((125339/500000),(483733/1000000)),
    ((826067/1000000),(1)),
    ((138597/1000000),(263203/1000000)),
    ((105303/200000),(930087/1000000)),
    ((152229/250000),(845817/1000000)),
    ((355223/1000000),(720601/1000000)),
    ((770691/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(165339/200000)⟩,
    ⟨8,6,false,(48789/100000)⟩,
    ⟨9,10,false,(29023/31250)⟩,
    ⟨10,11,true,(76301/125000)⟩,
    ⟨10,12,false,(718797/1000000)⟩,
    ⟨11,5,false,(482663/500000)⟩,
    ⟨12,11,false,(422653/500000)⟩,
    ⟨12,12,true,(356323/1000000)⟩]

def state1 : Box := [((175943/1000000),(287519/500000)),
    ((29403/250000),(32/125)),
    ((35043/62500),(394297/500000)),
    ((428333/1000000),(144627/250000)),
    ((29403/250000),(349763/1000000)),
    ((343623/500000),(482663/500000)),
    ((52653/250000),(48789/100000)),
    ((125339/500000),(483733/1000000)),
    ((165339/200000),(1)),
    ((138597/1000000),(263203/1000000)),
    ((105303/200000),(29023/31250)),
    ((76301/125000),(422653/500000)),
    ((356323/1000000),(718797/1000000)),
    ((770691/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,2,true,(8773/15625)⟩,
    ⟨13,5,true,(85913/125000)⟩,
    ⟨14,3,false,(578417/1000000)⟩,
    ⟨14,4,false,(43659/125000)⟩,
    ⟨15,2,false,(15771/20000)⟩,
    ⟨16,13,true,(77333/100000)⟩,
    ⟨17,10,true,(8272/15625)⟩,
    ⟨18,0,false,(573573/1000000)⟩]

def state2 : Box := [((175943/1000000),(573573/1000000)),
    ((29403/250000),(32/125)),
    ((8773/15625),(15771/20000)),
    ((428333/1000000),(578417/1000000)),
    ((29403/250000),(43659/125000)),
    ((85913/125000),(482663/500000)),
    ((52653/250000),(48789/100000)),
    ((125339/500000),(483733/1000000)),
    ((165339/200000),(1)),
    ((138597/1000000),(263203/1000000)),
    ((8272/15625),(29023/31250)),
    ((76301/125000),(422653/500000)),
    ((356323/1000000),(718797/1000000)),
    ((77333/100000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(21483/50000)⟩,
    ⟨19,9,false,(262413/1000000)⟩,
    ⟨0,0,true,(87987/500000)⟩,
    ⟨1,1,true,(58909/500000)⟩,
    ⟨2,7,false,(482937/1000000)⟩,
    ⟨3,4,true,(58909/500000)⟩,
    ⟨4,7,true,(125369/500000)⟩,
    ⟨5,9,true,(69327/500000)⟩]

def state3 : Box := [((87987/500000),(573573/1000000)),
    ((58909/500000),(32/125)),
    ((8773/15625),(15771/20000)),
    ((21483/50000),(578417/1000000)),
    ((58909/500000),(43659/125000)),
    ((85913/125000),(482663/500000)),
    ((52653/250000),(48789/100000)),
    ((125369/500000),(482937/1000000)),
    ((165339/200000),(1)),
    ((69327/500000),(262413/1000000)),
    ((8272/15625),(29023/31250)),
    ((76301/125000),(422653/500000)),
    ((356323/1000000),(718797/1000000)),
    ((77333/100000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(105409/500000)⟩,
    ⟨7,2,false,(788523/1000000)⟩,
    ⟨7,8,true,(51711/62500)⟩,
    ⟨8,6,false,(487369/1000000)⟩,
    ⟨9,10,false,(46349/50000)⟩,
    ⟨10,11,true,(613129/1000000)⟩,
    ⟨10,12,false,(715877/1000000)⟩,
    ⟨11,5,false,(38491/40000)⟩]

def state4 : Box := [((87987/500000),(573573/1000000)),
    ((58909/500000),(32/125)),
    ((8773/15625),(788523/1000000)),
    ((21483/50000),(578417/1000000)),
    ((58909/500000),(43659/125000)),
    ((85913/125000),(38491/40000)),
    ((105409/500000),(487369/1000000)),
    ((125369/500000),(482937/1000000)),
    ((51711/62500),(1)),
    ((69327/500000),(262413/1000000)),
    ((8272/15625),(46349/50000)),
    ((613129/1000000),(422653/500000)),
    ((356323/1000000),(715877/1000000)),
    ((77333/100000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(844497/1000000)⟩,
    ⟨12,12,true,(5597/15625)⟩,
    ⟨13,2,true,(140813/250000)⟩,
    ⟨13,5,true,(343683/500000)⟩,
    ⟨14,3,false,(578319/1000000)⟩,
    ⟨14,4,false,(173879/500000)⟩,
    ⟨15,2,false,(197119/250000)⟩,
    ⟨16,13,true,(387829/500000)⟩]

def state5 : Box := [((87987/500000),(573573/1000000)),
    ((58909/500000),(32/125)),
    ((140813/250000),(197119/250000)),
    ((21483/50000),(578319/1000000)),
    ((58909/500000),(173879/500000)),
    ((343683/500000),(38491/40000)),
    ((105409/500000),(487369/1000000)),
    ((125369/500000),(482937/1000000)),
    ((51711/62500),(1)),
    ((69327/500000),(262413/1000000)),
    ((8272/15625),(46349/50000)),
    ((613129/1000000),(844497/1000000)),
    ((5597/15625),(715877/1000000)),
    ((387829/500000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,10,true,(265317/500000)⟩,
    ⟨18,0,false,(285243/500000)⟩,
    ⟨19,3,true,(430491/1000000)⟩,
    ⟨19,9,false,(52463/200000)⟩,
    ⟨0,0,true,(22001/125000)⟩,
    ⟨1,1,true,(2957/25000)⟩,
    ⟨2,7,false,(60163/125000)⟩,
    ⟨3,4,true,(2957/25000)⟩]

def state6 : Box := [((22001/125000),(285243/500000)),
    ((2957/25000),(32/125)),
    ((140813/250000),(197119/250000)),
    ((430491/1000000),(578319/1000000)),
    ((2957/25000),(173879/500000)),
    ((343683/500000),(38491/40000)),
    ((105409/500000),(487369/1000000)),
    ((125369/500000),(60163/125000)),
    ((51711/62500),(1)),
    ((69327/500000),(52463/200000)),
    ((265317/500000),(46349/50000)),
    ((613129/1000000),(844497/1000000)),
    ((5597/15625),(715877/1000000)),
    ((387829/500000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(125401/500000)⟩,
    ⟨5,9,true,(27753/200000)⟩,
    ⟨6,6,true,(2641/12500)⟩,
    ⟨7,2,false,(394211/500000)⟩,
    ⟨7,8,true,(414429/500000)⟩,
    ⟨8,6,false,(486287/1000000)⟩,
    ⟨9,10,false,(462043/500000)⟩,
    ⟨10,11,true,(24649/40000)⟩]

def state7 : Box := [((22001/125000),(285243/500000)),
    ((2957/25000),(32/125)),
    ((140813/250000),(394211/500000)),
    ((430491/1000000),(578319/1000000)),
    ((2957/25000),(173879/500000)),
    ((343683/500000),(38491/40000)),
    ((2641/12500),(486287/1000000)),
    ((125401/500000),(60163/125000)),
    ((414429/500000),(1)),
    ((27753/200000),(52463/200000)),
    ((265317/500000),(462043/500000)),
    ((24649/40000),(844497/1000000)),
    ((5597/15625),(715877/1000000)),
    ((387829/500000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(28483/40000)⟩,
    ⟨11,5,false,(958873/1000000)⟩,
    ⟨12,11,false,(843381/1000000)⟩,
    ⟨12,12,true,(360609/1000000)⟩,
    ⟨13,2,true,(565251/1000000)⟩,
    ⟨13,5,true,(343727/500000)⟩,
    ⟨14,3,false,(289049/500000)⟩,
    ⟨14,4,false,(173403/500000)⟩]

def state8 : Box := [((22001/125000),(285243/500000)),
    ((2957/25000),(32/125)),
    ((565251/1000000),(394211/500000)),
    ((430491/1000000),(289049/500000)),
    ((2957/25000),(173403/500000)),
    ((343727/500000),(958873/1000000)),
    ((2641/12500),(486287/1000000)),
    ((125401/500000),(60163/125000)),
    ((414429/500000),(1)),
    ((27753/200000),(52463/200000)),
    ((265317/500000),(462043/500000)),
    ((24649/40000),(843381/1000000)),
    ((360609/1000000),(28483/40000)),
    ((387829/500000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,2,false,(197079/250000)⟩,
    ⟨16,13,true,(777909/1000000)⟩,
    ⟨17,10,true,(21281/40000)⟩,
    ⟨18,0,false,(141751/250000)⟩,
    ⟨19,3,true,(215797/500000)⟩,
    ⟨19,9,false,(131047/500000)⟩,
    ⟨0,0,true,(44021/250000)⟩,
    ⟨1,1,true,(23761/200000)⟩]

def state9 : Box := [((44021/250000),(141751/250000)),
    ((23761/200000),(32/125)),
    ((565251/1000000),(197079/250000)),
    ((215797/500000),(289049/500000)),
    ((2957/25000),(173403/500000)),
    ((343727/500000),(958873/1000000)),
    ((2641/12500),(486287/1000000)),
    ((125401/500000),(60163/125000)),
    ((414429/500000),(1)),
    ((27753/200000),(131047/500000)),
    ((21281/40000),(462043/500000)),
    ((24649/40000),(843381/1000000)),
    ((360609/1000000),(28483/40000)),
    ((777909/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(479399/1000000)⟩,
    ⟨3,4,true,(23761/200000)⟩,
    ⟨4,7,true,(31367/125000)⟩,
    ⟨5,9,true,(138907/1000000)⟩,
    ⟨6,6,true,(42361/200000)⟩,
    ⟨7,2,false,(98531/125000)⟩,
    ⟨7,8,true,(415293/500000)⟩,
    ⟨8,6,false,(30311/62500)⟩]

def state10 : Box := [((44021/250000),(141751/250000)),
    ((23761/200000),(32/125)),
    ((565251/1000000),(98531/125000)),
    ((215797/500000),(289049/500000)),
    ((23761/200000),(173403/500000)),
    ((343727/500000),(958873/1000000)),
    ((42361/200000),(30311/62500)),
    ((31367/125000),(479399/1000000)),
    ((415293/500000),(1)),
    ((138907/1000000),(131047/500000)),
    ((21281/40000),(462043/500000)),
    ((24649/40000),(843381/1000000)),
    ((360609/1000000),(28483/40000)),
    ((777909/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(920607/1000000)⟩,
    ⟨10,11,true,(310023/500000)⟩,
    ⟨10,12,false,(353693/500000)⟩,
    ⟨11,5,false,(95569/100000)⟩,
    ⟨12,11,false,(841993/1000000)⟩,
    ⟨12,12,true,(363571/1000000)⟩,
    ⟨13,2,true,(567133/1000000)⟩,
    ⟨13,5,true,(137521/200000)⟩]

def state11 : Box := [((44021/250000),(141751/250000)),
    ((23761/200000),(32/125)),
    ((567133/1000000),(98531/125000)),
    ((215797/500000),(289049/500000)),
    ((23761/200000),(173403/500000)),
    ((137521/200000),(95569/100000)),
    ((42361/200000),(30311/62500)),
    ((31367/125000),(479399/1000000)),
    ((415293/500000),(1)),
    ((138907/1000000),(131047/500000)),
    ((21281/40000),(920607/1000000)),
    ((310023/500000),(841993/1000000)),
    ((363571/1000000),(353693/500000)),
    ((777909/1000000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,3,false,(288923/500000)⟩,
    ⟨14,4,false,(345539/1000000)⟩,
    ⟨15,2,false,(394063/500000)⟩,
    ⟨16,13,true,(156147/200000)⟩,
    ⟨17,10,true,(427/800)⟩,
    ⟨18,0,false,(563727/1000000)⟩,
    ⟨19,3,true,(86543/200000)⟩,
    ⟨19,9,false,(130921/500000)⟩]

def state12 : Box := [((44021/250000),(563727/1000000)),
    ((23761/200000),(32/125)),
    ((567133/1000000),(394063/500000)),
    ((86543/200000),(288923/500000)),
    ((23761/200000),(345539/1000000)),
    ((137521/200000),(95569/100000)),
    ((42361/200000),(30311/62500)),
    ((31367/125000),(479399/1000000)),
    ((415293/500000),(1)),
    ((138907/1000000),(130921/500000)),
    ((427/800),(920607/1000000)),
    ((310023/500000),(841993/1000000)),
    ((363571/1000000),(353693/500000)),
    ((156147/200000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(176171/1000000)⟩,
    ⟨1,1,true,(14913/125000)⟩,
    ⟨2,7,false,(19103/40000)⟩,
    ⟨3,4,true,(14913/125000)⟩,
    ⟨4,7,true,(125549/500000)⟩,
    ⟨5,9,true,(2781/20000)⟩,
    ⟨6,6,true,(13269/62500)⟩,
    ⟨7,2,false,(788057/1000000)⟩]

def state13 : Box := [((176171/1000000),(563727/1000000)),
    ((14913/125000),(32/125)),
    ((567133/1000000),(788057/1000000)),
    ((86543/200000),(288923/500000)),
    ((14913/125000),(345539/1000000)),
    ((137521/200000),(95569/100000)),
    ((13269/62500),(30311/62500)),
    ((125549/500000),(19103/40000)),
    ((415293/500000),(1)),
    ((2781/20000),(130921/500000)),
    ((427/800),(920607/1000000)),
    ((310023/500000),(841993/1000000)),
    ((363571/1000000),(353693/500000)),
    ((156147/200000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(416119/500000)⟩,
    ⟨8,6,false,(120923/250000)⟩,
    ⟨9,10,false,(917121/1000000)⟩,
    ⟨10,11,true,(624163/1000000)⟩,
    ⟨10,12,false,(702297/1000000)⟩,
    ⟨11,5,false,(951689/1000000)⟩,
    ⟨12,11,false,(840479/1000000)⟩,
    ⟨12,12,true,(366751/1000000)⟩]

def state14 : Box := [((176171/1000000),(563727/1000000)),
    ((14913/125000),(32/125)),
    ((567133/1000000),(788057/1000000)),
    ((86543/200000),(288923/500000)),
    ((14913/125000),(345539/1000000)),
    ((137521/200000),(951689/1000000)),
    ((13269/62500),(120923/250000)),
    ((125549/500000),(19103/40000)),
    ((416119/500000),(1)),
    ((2781/20000),(130921/500000)),
    ((427/800),(917121/1000000)),
    ((624163/1000000),(840479/1000000)),
    ((366751/1000000),(702297/1000000)),
    ((156147/200000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,2,true,(569517/1000000)⟩,
    ⟨13,5,true,(171943/250000)⟩,
    ⟨14,3,false,(577607/1000000)⟩,
    ⟨14,4,false,(68849/200000)⟩,
    ⟨15,2,false,(787941/1000000)⟩,
    ⟨16,13,true,(391853/500000)⟩,
    ⟨17,10,true,(133887/250000)⟩,
    ⟨18,0,false,(559633/1000000)⟩]

def state15 : Box := [((176171/1000000),(559633/1000000)),
    ((14913/125000),(32/125)),
    ((569517/1000000),(787941/1000000)),
    ((86543/200000),(577607/1000000)),
    ((14913/125000),(68849/200000)),
    ((171943/250000),(951689/1000000)),
    ((13269/62500),(120923/250000)),
    ((125549/500000),(19103/40000)),
    ((416119/500000),(1)),
    ((2781/20000),(130921/500000)),
    ((133887/250000),(917121/1000000)),
    ((624163/1000000),(840479/1000000)),
    ((366751/1000000),(702297/1000000)),
    ((391853/500000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(433973/1000000)⟩,
    ⟨19,9,false,(261603/1000000)⟩,
    ⟨0,0,true,(176253/1000000)⟩,
    ⟨1,1,true,(29983/250000)⟩,
    ⟨2,7,false,(475327/1000000)⟩,
    ⟨3,4,true,(29983/250000)⟩,
    ⟨4,7,true,(125629/500000)⟩,
    ⟨5,9,true,(139219/1000000)⟩]

def state16 : Box := [((176253/1000000),(559633/1000000)),
    ((29983/250000),(32/125)),
    ((569517/1000000),(787941/1000000)),
    ((433973/1000000),(577607/1000000)),
    ((29983/250000),(68849/200000)),
    ((171943/250000),(951689/1000000)),
    ((13269/62500),(120923/250000)),
    ((125629/500000),(475327/1000000)),
    ((416119/500000),(1)),
    ((139219/1000000),(261603/1000000)),
    ((133887/250000),(917121/1000000)),
    ((624163/1000000),(840479/1000000)),
    ((366751/1000000),(702297/1000000)),
    ((391853/500000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(53233/250000)⟩,
    ⟨7,2,false,(39393/50000)⟩,
    ⟨7,8,true,(208571/250000)⟩,
    ⟨8,6,false,(241067/500000)⟩,
    ⟨9,10,false,(228257/250000)⟩,
    ⟨10,11,true,(628867/1000000)⟩,
    ⟨10,12,false,(174099/250000)⟩,
    ⟨11,5,false,(947347/1000000)⟩]

def state17 : Box := [((176253/1000000),(559633/1000000)),
    ((29983/250000),(32/125)),
    ((569517/1000000),(39393/50000)),
    ((433973/1000000),(577607/1000000)),
    ((29983/250000),(68849/200000)),
    ((171943/250000),(947347/1000000)),
    ((53233/250000),(241067/500000)),
    ((125629/500000),(475327/1000000)),
    ((208571/250000),(1)),
    ((139219/1000000),(261603/1000000)),
    ((133887/250000),(228257/250000)),
    ((628867/1000000),(840479/1000000)),
    ((366751/1000000),(174099/250000)),
    ((391853/500000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(52417/62500)⟩,
    ⟨12,12,true,(92629/250000)⟩,
    ⟨13,2,true,(17879/31250)⟩,
    ⟨13,5,true,(85993/125000)⟩,
    ⟨14,3,false,(288653/500000)⟩,
    ⟨14,4,false,(85697/250000)⟩,
    ⟨15,2,false,(393857/500000)⟩,
    ⟨16,13,true,(393551/500000)⟩]

def state18 : Box := [((176253/1000000),(559633/1000000)),
    ((29983/250000),(32/125)),
    ((17879/31250),(393857/500000)),
    ((433973/1000000),(288653/500000)),
    ((29983/250000),(85697/250000)),
    ((85993/125000),(947347/1000000)),
    ((53233/250000),(241067/500000)),
    ((125629/500000),(475327/1000000)),
    ((208571/250000),(1)),
    ((139219/1000000),(261603/1000000)),
    ((133887/250000),(228257/250000)),
    ((628867/1000000),(52417/62500)),
    ((92629/250000),(174099/250000)),
    ((393551/500000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,10,true,(537677/1000000)⟩,
    ⟨18,0,false,(555179/1000000)⟩,
    ⟨19,3,true,(54421/125000)⟩,
    ⟨19,9,false,(130651/500000)⟩]

def state19 : Box := [((176253/1000000),(555179/1000000)),
    ((29983/250000),(32/125)),
    ((17879/31250),(393857/500000)),
    ((54421/125000),(288653/500000)),
    ((29983/250000),(85697/250000)),
    ((85993/125000),(947347/1000000)),
    ((53233/250000),(241067/500000)),
    ((125629/500000),(475327/1000000)),
    ((208571/250000),(1)),
    ((139219/1000000),(130651/500000)),
    ((537677/1000000),(228257/250000)),
    ((628867/1000000),(52417/62500)),
    ((92629/250000),(174099/250000)),
    ((393551/500000),(1))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds initial phys := by
  have hs := Context34.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hc : Context34.given.all (Context34.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage122Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds final phys := by
  have hs := Context34.facts_hold S ht hgiven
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
  have h13 := refineBox_sound h12 hf refine12
  have h14 := refineBox_sound h13 hf refine13
  have h15 := refineBox_sound h14 hf refine14
  have h16 := refineBox_sound h15 hf refine15
  have h17 := refineBox_sound h16 hf refine16
  have h18 := refineBox_sound h17 hf refine17
  have h19 := refineBox_sound h18 hf refine18
  have h20 := refineBox_sound h19 hf refine19
  exact h20

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage123Coordinates
