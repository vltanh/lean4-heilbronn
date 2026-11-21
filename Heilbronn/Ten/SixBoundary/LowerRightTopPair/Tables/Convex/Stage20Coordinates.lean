module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context8
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage19Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage19Areas

/-! The coordinate refinements of stage 20 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage20Coordinates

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

def initial : Box := [((28319/125000),(539281/1000000)),
    ((1503/12500),(32/125)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((344097/500000),(1)),
    ((313347/1000000),(547093/1000000)),
    ((9363/50000),(394523/1000000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((50413/100000),(23879/25000)),
    ((116501/200000),(853863/1000000)),
    ((342997/1000000),(378313/500000)),
    ((137643/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage19Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-279/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor12.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor18 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor19 : Polynomial := [((-87677558339/125000000000),[4,13]),
    ((-40197441661/125000000000),[2,13]),
    ((87677558339/125000000000),[12]),
    ((40197441661/125000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (87677558339/125000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (87677558339/125000000000)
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

def factor20 : Polynomial := [((-953241999/1562500000),[]),
    ((-645195501/1562500000),[2]),
    ((953241999/1562500000),[3,4]),
    ((-953241999/1562500000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (645195501/1562500000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (645195501/1562500000)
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

def factor21 : Polynomial := [((412779909053/1000000000000),[4,7]),
    ((610220090947/1000000000000),[3,4]),
    ((610220090947/1000000000000),[7]),
    ((-412779909053/1000000000000),[6]),
    ((-610220090947/1000000000000),[]),
    ((-610220090947/1000000000000),[3,6]),
    ((1023/1000),[6,11]),
    ((-1023/1000),[7,10]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,6,8)) ≤ (412779909053/1000000000000) := by
    let p : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (412779909053/1000000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 9) (d := 4) (e := 6) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (3,4,6)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,4,6)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor22 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-2533/8000),[])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage19Areas.bound24 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hv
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
    factor20,
    factor21,
    factor22]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor21_nonneg S ht hbox hs,
    factor22_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,0,true,(246277/1000000)⟩,
    ⟨2,4,true,(123387/1000000)⟩,
    ⟨8,10,true,(6331/12500)⟩,
    ⟨9,13,true,(43073/62500)⟩,
    ⟨11,11,true,(58257/100000)⟩,
    ⟨11,12,false,(756527/1000000)⟩,
    ⟨13,11,false,(426557/500000)⟩,
    ⟨13,12,true,(173089/500000)⟩]

def state0 : Box := [((246277/1000000),(539281/1000000)),
    ((1503/12500),(32/125)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((123387/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((313347/1000000),(547093/1000000)),
    ((9363/50000),(394523/1000000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((6331/12500),(23879/25000)),
    ((58257/100000),(426557/500000)),
    ((173089/500000),(756527/1000000)),
    ((43073/62500),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨15,3,false,(14391/25000)⟩,
    ⟨17,2,false,(157367/200000)⟩,
    ⟨17,9,false,(186291/500000)⟩,
    ⟨18,0,false,(134737/250000)⟩,
    ⟨18,7,true,(97717/500000)⟩,
    ⟨19,13,true,(46933/62500)⟩,
    ⟨20,10,true,(515259/1000000)⟩,
    ⟨0,1,true,(123387/1000000)⟩]

def state1 : Box := [((246277/1000000),(134737/250000)),
    ((123387/1000000),(32/125)),
    ((135501/250000),(157367/200000)),
    ((211421/500000),(14391/25000)),
    ((123387/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((313347/1000000),(547093/1000000)),
    ((97717/500000),(394523/1000000)),
    ((32549/40000),(1)),
    ((871/6250),(186291/500000)),
    ((515259/1000000),(23879/25000)),
    ((58257/100000),(426557/500000)),
    ((173089/500000),(756527/1000000)),
    ((46933/62500),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨1,0,true,(246799/1000000)⟩,
    ⟨2,4,true,(123473/1000000)⟩,
    ⟨3,7,false,(196909/500000)⟩,
    ⟨4,9,true,(8761/62500)⟩,
    ⟨5,6,true,(32217/100000)⟩,
    ⟨6,2,false,(157287/200000)⟩,
    ⟨6,8,true,(815091/1000000)⟩,
    ⟨7,6,false,(539739/1000000)⟩]

def state2 : Box := [((246799/1000000),(134737/250000)),
    ((123387/1000000),(32/125)),
    ((135501/250000),(157287/200000)),
    ((211421/500000),(14391/25000)),
    ((123473/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((32217/100000),(539739/1000000)),
    ((97717/500000),(196909/500000)),
    ((815091/1000000),(1)),
    ((8761/62500),(186291/500000)),
    ((515259/1000000),(23879/25000)),
    ((58257/100000),(426557/500000)),
    ((173089/500000),(756527/1000000)),
    ((46933/62500),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨10,10,false,(952457/1000000)⟩,
    ⟨11,11,true,(588939/1000000)⟩,
    ⟨11,12,false,(373803/500000)⟩,
    ⟨12,5,false,(988617/1000000)⟩,
    ⟨13,11,false,(425497/500000)⟩,
    ⟨13,12,true,(87429/250000)⟩,
    ⟨14,2,true,(137061/250000)⟩,
    ⟨14,5,true,(689191/1000000)⟩]

def state3 : Box := [((246799/1000000),(134737/250000)),
    ((123387/1000000),(32/125)),
    ((137061/250000),(157287/200000)),
    ((211421/500000),(14391/25000)),
    ((123473/1000000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((32217/100000),(539739/1000000)),
    ((97717/500000),(196909/500000)),
    ((815091/1000000),(1)),
    ((8761/62500),(186291/500000)),
    ((515259/1000000),(952457/1000000)),
    ((588939/1000000),(425497/500000)),
    ((87429/250000),(373803/500000)),
    ((46933/62500),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨15,3,false,(287799/500000)⟩,
    ⟨16,3,true,(10609/25000)⟩,
    ⟨17,2,false,(157283/200000)⟩,
    ⟨17,9,false,(73947/200000)⟩,
    ⟨18,0,false,(265999/500000)⟩,
    ⟨18,7,true,(39389/200000)⟩,
    ⟨19,13,true,(188979/250000)⟩,
    ⟨20,10,true,(517399/1000000)⟩]

def state4 : Box := [((246799/1000000),(265999/500000)),
    ((123387/1000000),(32/125)),
    ((137061/250000),(157283/200000)),
    ((10609/25000),(287799/500000)),
    ((123473/1000000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((32217/100000),(539739/1000000)),
    ((39389/200000),(196909/500000)),
    ((815091/1000000),(1)),
    ((8761/62500),(73947/200000)),
    ((517399/1000000),(952457/1000000)),
    ((588939/1000000),(425497/500000)),
    ((87429/250000),(373803/500000)),
    ((188979/250000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨0,1,true,(125367/1000000)⟩,
    ⟨1,0,true,(247779/1000000)⟩,
    ⟨2,4,true,(125533/1000000)⟩,
    ⟨3,7,false,(193361/500000)⟩,
    ⟨4,9,true,(28137/200000)⟩,
    ⟨5,6,true,(162689/500000)⟩,
    ⟨6,2,false,(157233/200000)⟩,
    ⟨6,8,true,(820231/1000000)⟩]

def state5 : Box := [((247779/1000000),(265999/500000)),
    ((125367/1000000),(32/125)),
    ((137061/250000),(157233/200000)),
    ((10609/25000),(287799/500000)),
    ((125533/1000000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((162689/500000),(539739/1000000)),
    ((39389/200000),(193361/500000)),
    ((820231/1000000),(1)),
    ((28137/200000),(73947/200000)),
    ((517399/1000000),(952457/1000000)),
    ((588939/1000000),(425497/500000)),
    ((87429/250000),(373803/500000)),
    ((188979/250000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨7,6,false,(535481/1000000)⟩,
    ⟨10,10,false,(37701/40000)⟩,
    ⟨11,11,true,(298339/500000)⟩,
    ⟨11,12,false,(737349/1000000)⟩,
    ⟨12,5,false,(245917/250000)⟩,
    ⟨13,11,false,(423997/500000)⟩,
    ⟨13,12,true,(356117/1000000)⟩,
    ⟨14,2,true,(275501/500000)⟩]

def state6 : Box := [((247779/1000000),(265999/500000)),
    ((125367/1000000),(32/125)),
    ((275501/500000),(157233/200000)),
    ((10609/25000),(287799/500000)),
    ((125533/1000000),(355463/1000000)),
    ((689191/1000000),(245917/250000)),
    ((162689/500000),(535481/1000000)),
    ((39389/200000),(193361/500000)),
    ((820231/1000000),(1)),
    ((28137/200000),(73947/200000)),
    ((517399/1000000),(37701/40000)),
    ((298339/500000),(423997/500000)),
    ((356117/1000000),(737349/1000000)),
    ((188979/250000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨14,5,true,(689427/1000000)⟩,
    ⟨15,3,false,(574599/1000000)⟩,
    ⟨15,4,false,(353763/1000000)⟩,
    ⟨16,3,true,(425321/1000000)⟩,
    ⟨17,2,false,(98209/125000)⟩,
    ⟨17,9,false,(22967/62500)⟩,
    ⟨18,0,false,(522617/1000000)⟩,
    ⟨18,7,true,(99041/500000)⟩]

def state7 : Box := [((247779/1000000),(522617/1000000)),
    ((125367/1000000),(32/125)),
    ((275501/500000),(98209/125000)),
    ((425321/1000000),(574599/1000000)),
    ((125533/1000000),(353763/1000000)),
    ((689427/1000000),(245917/250000)),
    ((162689/500000),(535481/1000000)),
    ((99041/500000),(193361/500000)),
    ((820231/1000000),(1)),
    ((28137/200000),(22967/62500)),
    ((517399/1000000),(37701/40000)),
    ((298339/500000),(423997/500000)),
    ((356117/1000000),(737349/1000000)),
    ((188979/250000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨19,13,true,(761191/1000000)⟩,
    ⟨20,10,true,(260567/500000)⟩,
    ⟨22,9,true,(148767/1000000)⟩,
    ⟨0,1,true,(126377/1000000)⟩,
    ⟨1,0,true,(124279/500000)⟩,
    ⟨2,4,true,(126511/1000000)⟩,
    ⟨3,7,false,(379137/1000000)⟩,
    ⟨5,6,true,(164129/500000)⟩]

def state8 : Box := [((124279/500000),(522617/1000000)),
    ((126377/1000000),(32/125)),
    ((275501/500000),(98209/125000)),
    ((425321/1000000),(574599/1000000)),
    ((126511/1000000),(353763/1000000)),
    ((689427/1000000),(245917/250000)),
    ((164129/500000),(535481/1000000)),
    ((99041/500000),(379137/1000000)),
    ((820231/1000000),(1)),
    ((148767/1000000),(22967/62500)),
    ((260567/500000),(37701/40000)),
    ((298339/500000),(423997/500000)),
    ((356117/1000000),(737349/1000000)),
    ((761191/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨6,2,false,(156321/200000)⟩,
    ⟨6,8,true,(414551/500000)⟩,
    ⟨7,6,false,(529669/1000000)⟩,
    ⟨10,10,false,(57807/62500)⟩,
    ⟨11,11,true,(24357/40000)⟩,
    ⟨11,12,false,(144061/200000)⟩,
    ⟨12,5,false,(976761/1000000)⟩,
    ⟨13,11,false,(843381/1000000)⟩]

def state9 : Box := [((124279/500000),(522617/1000000)),
    ((126377/1000000),(32/125)),
    ((275501/500000),(156321/200000)),
    ((425321/1000000),(574599/1000000)),
    ((126511/1000000),(353763/1000000)),
    ((689427/1000000),(976761/1000000)),
    ((164129/500000),(529669/1000000)),
    ((99041/500000),(379137/1000000)),
    ((414551/500000),(1)),
    ((148767/1000000),(22967/62500)),
    ((260567/500000),(57807/62500)),
    ((24357/40000),(843381/1000000)),
    ((356117/1000000),(144061/200000)),
    ((761191/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨13,12,true,(364317/1000000)⟩,
    ⟨14,2,true,(554899/1000000)⟩,
    ⟨14,5,true,(13869/20000)⟩,
    ⟨15,3,false,(287061/500000)⟩,
    ⟨15,4,false,(352683/1000000)⟩,
    ⟨16,3,true,(106453/250000)⟩,
    ⟨17,2,false,(9767/12500)⟩,
    ⟨17,9,false,(365181/1000000)⟩]

def state10 : Box := [((124279/500000),(522617/1000000)),
    ((126377/1000000),(32/125)),
    ((554899/1000000),(9767/12500)),
    ((106453/250000),(287061/500000)),
    ((126511/1000000),(352683/1000000)),
    ((13869/20000),(976761/1000000)),
    ((164129/500000),(529669/1000000)),
    ((99041/500000),(379137/1000000)),
    ((414551/500000),(1)),
    ((148767/1000000),(365181/1000000)),
    ((260567/500000),(57807/62500)),
    ((24357/40000),(843381/1000000)),
    ((364317/1000000),(144061/200000)),
    ((761191/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨18,0,false,(102003/200000)⟩,
    ⟨18,7,true,(8011/40000)⟩,
    ⟨19,13,true,(7689/10000)⟩,
    ⟨20,10,true,(2103/4000)⟩,
    ⟨21,10,true,(526843/1000000)⟩,
    ⟨22,9,true,(161501/1000000)⟩,
    ⟨0,1,true,(127711/1000000)⟩,
    ⟨1,0,true,(124673/500000)⟩]

def state11 : Box := [((124673/500000),(102003/200000)),
    ((127711/1000000),(32/125)),
    ((554899/1000000),(9767/12500)),
    ((106453/250000),(287061/500000)),
    ((126511/1000000),(352683/1000000)),
    ((13869/20000),(976761/1000000)),
    ((164129/500000),(529669/1000000)),
    ((8011/40000),(379137/1000000)),
    ((414551/500000),(1)),
    ((161501/1000000),(365181/1000000)),
    ((526843/1000000),(57807/62500)),
    ((24357/40000),(843381/1000000)),
    ((364317/1000000),(144061/200000)),
    ((7689/10000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨2,4,true,(127849/1000000)⟩,
    ⟨3,7,false,(369473/1000000)⟩,
    ⟨5,6,true,(166381/500000)⟩,
    ⟨6,2,false,(193653/250000)⟩,
    ⟨6,8,true,(210523/250000)⟩,
    ⟨7,6,false,(520573/1000000)⟩,
    ⟨8,10,true,(52771/100000)⟩,
    ⟨10,10,false,(224403/250000)⟩]

def state12 : Box := [((124673/500000),(102003/200000)),
    ((127711/1000000),(32/125)),
    ((554899/1000000),(193653/250000)),
    ((106453/250000),(287061/500000)),
    ((127849/1000000),(352683/1000000)),
    ((13869/20000),(976761/1000000)),
    ((166381/500000),(520573/1000000)),
    ((8011/40000),(369473/1000000)),
    ((210523/250000),(1)),
    ((161501/1000000),(365181/1000000)),
    ((52771/100000),(224403/250000)),
    ((24357/40000),(843381/1000000)),
    ((364317/1000000),(144061/200000)),
    ((7689/10000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨11,11,true,(627371/1000000)⟩,
    ⟨11,12,false,(346579/500000)⟩,
    ⟨12,5,false,(966239/1000000)⟩,
    ⟨13,11,false,(835489/1000000)⟩,
    ⟨13,12,true,(188713/500000)⟩,
    ⟨14,2,true,(560941/1000000)⟩,
    ⟨14,5,true,(69971/100000)⟩,
    ⟨15,3,false,(573469/1000000)⟩]

def state13 : Box := [((124673/500000),(102003/200000)),
    ((127711/1000000),(32/125)),
    ((560941/1000000),(193653/250000)),
    ((106453/250000),(573469/1000000)),
    ((127849/1000000),(352683/1000000)),
    ((69971/100000),(966239/1000000)),
    ((166381/500000),(520573/1000000)),
    ((8011/40000),(369473/1000000)),
    ((210523/250000),(1)),
    ((161501/1000000),(365181/1000000)),
    ((52771/100000),(224403/250000)),
    ((627371/1000000),(835489/1000000)),
    ((188713/500000),(346579/500000)),
    ((7689/10000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨15,4,false,(352129/1000000)⟩,
    ⟨16,3,true,(13327/31250)⟩,
    ⟨17,2,false,(154851/200000)⟩,
    ⟨17,9,false,(361653/1000000)⟩,
    ⟨18,0,false,(246063/500000)⟩,
    ⟨18,7,true,(203671/1000000)⟩,
    ⟨19,13,true,(78097/100000)⟩,
    ⟨20,10,true,(133303/250000)⟩]

def state14 : Box := [((124673/500000),(246063/500000)),
    ((127711/1000000),(32/125)),
    ((560941/1000000),(154851/200000)),
    ((13327/31250),(573469/1000000)),
    ((127849/1000000),(352129/1000000)),
    ((69971/100000),(966239/1000000)),
    ((166381/500000),(520573/1000000)),
    ((203671/1000000),(369473/1000000)),
    ((210523/250000),(1)),
    ((161501/1000000),(361653/1000000)),
    ((133303/250000),(224403/250000)),
    ((627371/1000000),(835489/1000000)),
    ((188713/500000),(346579/500000)),
    ((78097/100000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨21,10,true,(537467/1000000)⟩,
    ⟨22,9,true,(179257/1000000)⟩,
    ⟨0,1,true,(64863/500000)⟩,
    ⟨1,0,true,(783/3125)⟩,
    ⟨2,4,true,(64973/500000)⟩,
    ⟨3,7,false,(35571/100000)⟩,
    ⟨5,6,true,(170217/500000)⟩,
    ⟨6,2,false,(764087/1000000)⟩]

def state15 : Box := [((783/3125),(246063/500000)),
    ((64863/500000),(32/125)),
    ((560941/1000000),(764087/1000000)),
    ((13327/31250),(573469/1000000)),
    ((64973/500000),(352129/1000000)),
    ((69971/100000),(966239/1000000)),
    ((170217/500000),(520573/1000000)),
    ((203671/1000000),(35571/100000)),
    ((210523/250000),(1)),
    ((179257/1000000),(361653/1000000)),
    ((537467/1000000),(224403/250000)),
    ((627371/1000000),(835489/1000000)),
    ((188713/500000),(346579/500000)),
    ((78097/100000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨6,8,true,(430177/500000)⟩,
    ⟨7,6,false,(253389/500000)⟩,
    ⟨8,10,true,(541661/1000000)⟩,
    ⟨10,10,false,(171381/200000)⟩,
    ⟨11,10,true,(272009/500000)⟩,
    ⟨11,11,true,(164331/250000)⟩,
    ⟨11,12,false,(648609/1000000)⟩,
    ⟨12,5,false,(473231/500000)⟩]

def state16 : Box := [((783/3125),(246063/500000)),
    ((64863/500000),(32/125)),
    ((560941/1000000),(764087/1000000)),
    ((13327/31250),(573469/1000000)),
    ((64973/500000),(352129/1000000)),
    ((69971/100000),(473231/500000)),
    ((170217/500000),(253389/500000)),
    ((203671/1000000),(35571/100000)),
    ((430177/500000),(1)),
    ((179257/1000000),(361653/1000000)),
    ((272009/500000),(171381/200000)),
    ((164331/250000),(835489/1000000)),
    ((188713/500000),(648609/1000000)),
    ((78097/100000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨13,11,false,(820693/1000000)⟩,
    ⟨13,12,true,(401339/1000000)⟩,
    ⟨13,13,true,(159073/200000)⟩,
    ⟨14,2,true,(572663/1000000)⟩,
    ⟨14,5,true,(177337/250000)⟩,
    ⟨15,3,false,(572441/1000000)⟩,
    ⟨15,4,false,(351393/1000000)⟩,
    ⟨16,3,true,(427451/1000000)⟩]

def state17 : Box := [((783/3125),(246063/500000)),
    ((64863/500000),(32/125)),
    ((572663/1000000),(764087/1000000)),
    ((427451/1000000),(572441/1000000)),
    ((64973/500000),(351393/1000000)),
    ((177337/250000),(473231/500000)),
    ((170217/500000),(253389/500000)),
    ((203671/1000000),(35571/100000)),
    ((430177/500000),(1)),
    ((179257/1000000),(361653/1000000)),
    ((272009/500000),(171381/200000)),
    ((164331/250000),(820693/1000000)),
    ((401339/1000000),(648609/1000000)),
    ((159073/200000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨17,2,false,(76347/100000)⟩,
    ⟨17,9,false,(70963/200000)⟩,
    ⟨18,0,false,(57949/125000)⟩,
    ⟨18,7,true,(209529/1000000)⟩,
    ⟨19,13,true,(800391/1000000)⟩,
    ⟨20,10,true,(136523/250000)⟩,
    ⟨21,10,true,(110811/200000)⟩,
    ⟨22,9,true,(103477/500000)⟩]

def state18 : Box := [((783/3125),(57949/125000)),
    ((64863/500000),(32/125)),
    ((572663/1000000),(76347/100000)),
    ((427451/1000000),(572441/1000000)),
    ((64973/500000),(351393/1000000)),
    ((177337/250000),(473231/500000)),
    ((170217/500000),(253389/500000)),
    ((209529/1000000),(35571/100000)),
    ((430177/500000),(1)),
    ((103477/500000),(70963/200000)),
    ((110811/200000),(171381/200000)),
    ((164331/250000),(820693/1000000)),
    ((401339/1000000),(648609/1000000)),
    ((800391/1000000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def final : Box := state18

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds initial phys := by
  have hs := Context8.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hc : Context8.given.all (Context8.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage19Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds final phys := by
  have hs := Context8.facts_hold S ht hgiven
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
  exact h19

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage20Coordinates
