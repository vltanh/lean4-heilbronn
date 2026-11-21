module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context11
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage33Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage33Areas

/-! The coordinate refinements of stage 34 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage34Coordinates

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

def initial : Box := [((28319/125000),(288579/500000)),
    ((1503/12500),(32/125)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((344097/500000),(1)),
    ((5331/25000),(477309/1000000)),
    ((198627/1000000),(220429/500000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((50413/100000),(23879/25000)),
    ((306121/500000),(853863/1000000)),
    ((8923/20000),(378313/500000)),
    ((137643/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage33Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[2,7]),
    ((-1),[0,2]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor5.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[6,13]),
    ((1),[1,13]),
    ((1),[7,12]),
    ((-1),[1,7]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor15 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor16 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor17 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor18 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor19 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor20 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor21 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor22 : Polynomial := [((-87677558339/125000000000),[4,13]),
    ((-40197441661/125000000000),[2,13]),
    ((87677558339/125000000000),[12]),
    ((40197441661/125000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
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

def factor23 : Polynomial := [((-953241999/1562500000),[]),
    ((-645195501/1562500000),[2]),
    ((953241999/1562500000),[3,4]),
    ((-953241999/1562500000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor23.eval phys := by
  norm_num [factor23,IntervalCertificate.Polynomial.eval,physical]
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

def factor24 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-154559/500000),[])]

theorem factor24_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor24.eval phys := by
  norm_num [factor24,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context11.given := by
    have hn : Context11.given.all (Context11.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage33Areas.bound20 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor25 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-314727/1000000),[])]

theorem factor25_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor25.eval phys := by
  norm_num [factor25,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context11.given := by
    have hn : Context11.given.all (Context11.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage33Areas.bound24 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor26 : Polynomial := [((-1),[4,13]),
    ((1),[1,13]),
    ((1),[12]),
    ((-1),[1]),
    ((-32591/100000),[])]

theorem factor26_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : 0 ≤ factor26.eval phys := by
  norm_num [factor26,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context11.given := by
    have hn : Context11.given.all (Context11.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage33Areas.bound106 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,9) false hs (by decide) (by decide +kernel)] at hv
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
    factor22,
    factor23,
    factor24,
    factor25,
    factor26]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context11.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor23_nonneg S ht hbox hs,
    factor24_nonneg S ht hbox hs,
    factor25_nonneg S ht hbox hs,
    factor26_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,0,true,(246277/1000000)⟩,
    ⟨2,7,true,(200981/1000000)⟩,
    ⟨3,4,true,(123387/1000000)⟩,
    ⟨6,6,true,(13367/62500)⟩,
    ⟨7,6,false,(11039/25000)⟩,
    ⟨10,10,true,(6331/12500)⟩,
    ⟨11,13,true,(43073/62500)⟩,
    ⟨13,11,true,(612319/1000000)⟩]

def state0 : Box := [((246277/1000000),(288579/500000)),
    ((1503/12500),(32/125)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((123387/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((13367/62500),(11039/25000)),
    ((200981/1000000),(220429/500000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((6331/12500),(23879/25000)),
    ((612319/1000000),(853863/1000000)),
    ((8923/20000),(378313/500000)),
    ((43073/62500),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨13,12,false,(756527/1000000)⟩,
    ⟨15,11,false,(426557/500000)⟩,
    ⟨18,3,false,(14391/25000)⟩,
    ⟨20,2,false,(157367/200000)⟩,
    ⟨20,9,false,(186291/500000)⟩,
    ⟨22,13,true,(46933/62500)⟩,
    ⟨23,10,true,(515259/1000000)⟩,
    ⟨26,12,true,(448513/1000000)⟩]

def state1 : Box := [((246277/1000000),(288579/500000)),
    ((1503/12500),(32/125)),
    ((135501/250000),(157367/200000)),
    ((211421/500000),(14391/25000)),
    ((123387/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((13367/62500),(11039/25000)),
    ((200981/1000000),(220429/500000)),
    ((32549/40000),(1)),
    ((871/6250),(186291/500000)),
    ((515259/1000000),(23879/25000)),
    ((612319/1000000),(426557/500000)),
    ((448513/1000000),(756527/1000000)),
    ((46933/62500),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨0,1,true,(123387/1000000)⟩,
    ⟨1,0,true,(246799/1000000)⟩,
    ⟨2,7,true,(108661/500000)⟩,
    ⟨3,4,true,(123473/1000000)⟩,
    ⟨4,0,true,(65273/250000)⟩,
    ⟨4,7,false,(88081/200000)⟩,
    ⟨5,9,true,(8761/62500)⟩,
    ⟨6,6,true,(43281/200000)⟩]

def state2 : Box := [((65273/250000),(288579/500000)),
    ((123387/1000000),(32/125)),
    ((135501/250000),(157367/200000)),
    ((211421/500000),(14391/25000)),
    ((123473/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((43281/200000),(11039/25000)),
    ((108661/500000),(88081/200000)),
    ((32549/40000),(1)),
    ((8761/62500),(186291/500000)),
    ((515259/1000000),(23879/25000)),
    ((612319/1000000),(426557/500000)),
    ((448513/1000000),(756527/1000000)),
    ((46933/62500),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨7,6,false,(425703/1000000)⟩,
    ⟨8,2,false,(157287/200000)⟩,
    ⟨8,8,true,(815091/1000000)⟩,
    ⟨9,10,true,(4211/8000)⟩,
    ⟨12,10,false,(952457/1000000)⟩,
    ⟨13,10,true,(35013/62500)⟩,
    ⟨13,11,true,(7747/12500)⟩,
    ⟨13,12,false,(373803/500000)⟩]

def state3 : Box := [((65273/250000),(288579/500000)),
    ((123387/1000000),(32/125)),
    ((135501/250000),(157287/200000)),
    ((211421/500000),(14391/25000)),
    ((123473/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((43281/200000),(425703/1000000)),
    ((108661/500000),(88081/200000)),
    ((815091/1000000),(1)),
    ((8761/62500),(186291/500000)),
    ((35013/62500),(952457/1000000)),
    ((7747/12500),(426557/500000)),
    ((448513/1000000),(373803/500000)),
    ((46933/62500),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨14,5,false,(988617/1000000)⟩,
    ⟨15,11,false,(425497/500000)⟩,
    ⟨16,0,false,(14391/25000)⟩,
    ⟨17,2,true,(137061/250000)⟩,
    ⟨17,5,true,(689191/1000000)⟩,
    ⟨18,3,false,(287799/500000)⟩,
    ⟨19,3,true,(10609/25000)⟩,
    ⟨20,2,false,(157283/200000)⟩]

def state4 : Box := [((65273/250000),(14391/25000)),
    ((123387/1000000),(32/125)),
    ((137061/250000),(157283/200000)),
    ((10609/25000),(287799/500000)),
    ((123473/1000000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((43281/200000),(425703/1000000)),
    ((108661/500000),(88081/200000)),
    ((815091/1000000),(1)),
    ((8761/62500),(186291/500000)),
    ((35013/62500),(952457/1000000)),
    ((7747/12500),(425497/500000)),
    ((448513/1000000),(373803/500000)),
    ((46933/62500),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨20,9,false,(73947/200000)⟩,
    ⟨21,0,false,(22803/40000)⟩,
    ⟨22,13,true,(188979/250000)⟩,
    ⟨26,12,true,(224681/500000)⟩,
    ⟨0,1,true,(12783/100000)⟩,
    ⟨2,7,true,(22799/100000)⟩,
    ⟨3,4,true,(12783/100000)⟩,
    ⟨4,0,true,(284857/1000000)⟩]

def state5 : Box := [((284857/1000000),(22803/40000)),
    ((12783/100000),(32/125)),
    ((137061/250000),(157283/200000)),
    ((10609/25000),(287799/500000)),
    ((12783/100000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((43281/200000),(425703/1000000)),
    ((22799/100000),(88081/200000)),
    ((815091/1000000),(1)),
    ((8761/62500),(73947/200000)),
    ((35013/62500),(952457/1000000)),
    ((7747/12500),(425497/500000)),
    ((224681/500000),(373803/500000)),
    ((188979/250000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨4,7,false,(433721/1000000)⟩,
    ⟨5,9,true,(141211/1000000)⟩,
    ⟨6,6,true,(22083/100000)⟩,
    ⟨7,6,false,(415039/1000000)⟩,
    ⟨8,2,false,(392953/500000)⟩,
    ⟨8,8,true,(205161/250000)⟩,
    ⟨12,10,false,(235449/250000)⟩,
    ⟨13,10,true,(285977/500000)⟩]

def state6 : Box := [((284857/1000000),(22803/40000)),
    ((12783/100000),(32/125)),
    ((137061/250000),(392953/500000)),
    ((10609/25000),(287799/500000)),
    ((12783/100000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((22083/100000),(415039/1000000)),
    ((22799/100000),(433721/1000000)),
    ((205161/250000),(1)),
    ((141211/1000000),(73947/200000)),
    ((285977/500000),(235449/250000)),
    ((7747/12500),(425497/500000)),
    ((224681/500000),(373803/500000)),
    ((188979/250000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨13,11,true,(628301/1000000)⟩,
    ⟨13,12,false,(368391/500000)⟩,
    ⟨14,5,false,(245911/250000)⟩,
    ⟨15,11,false,(847279/1000000)⟩,
    ⟨17,2,true,(68877/125000)⟩,
    ⟨17,5,true,(344827/500000)⟩,
    ⟨18,3,false,(286739/500000)⟩,
    ⟨18,4,false,(353763/1000000)⟩]

def state7 : Box := [((284857/1000000),(22803/40000)),
    ((12783/100000),(32/125)),
    ((68877/125000),(392953/500000)),
    ((10609/25000),(286739/500000)),
    ((12783/100000),(353763/1000000)),
    ((344827/500000),(245911/250000)),
    ((22083/100000),(415039/1000000)),
    ((22799/100000),(433721/1000000)),
    ((205161/250000),(1)),
    ((141211/1000000),(73947/200000)),
    ((285977/500000),(235449/250000)),
    ((628301/1000000),(847279/1000000)),
    ((224681/500000),(368391/500000)),
    ((188979/250000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨19,3,true,(213261/500000)⟩,
    ⟨20,2,false,(98107/125000)⟩,
    ⟨20,9,false,(45793/125000)⟩,
    ⟨21,0,false,(561507/1000000)⟩,
    ⟨22,13,true,(762937/1000000)⟩,
    ⟨26,12,true,(22687/50000)⟩,
    ⟨0,1,true,(133087/1000000)⟩,
    ⟨2,7,true,(119537/500000)⟩]

def state8 : Box := [((284857/1000000),(561507/1000000)),
    ((133087/1000000),(32/125)),
    ((68877/125000),(98107/125000)),
    ((213261/500000),(286739/500000)),
    ((12783/100000),(353763/1000000)),
    ((344827/500000),(245911/250000)),
    ((22083/100000),(415039/1000000)),
    ((119537/500000),(433721/1000000)),
    ((205161/250000),(1)),
    ((141211/1000000),(45793/125000)),
    ((285977/500000),(235449/250000)),
    ((628301/1000000),(847279/1000000)),
    ((22687/50000),(368391/500000)),
    ((762937/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨3,4,true,(133087/1000000)⟩,
    ⟨4,0,true,(153879/500000)⟩,
    ⟨4,7,false,(42541/100000)⟩,
    ⟨5,9,true,(4459/31250)⟩,
    ⟨6,6,true,(226087/1000000)⟩,
    ⟨7,6,false,(80437/200000)⟩,
    ⟨8,2,false,(392059/500000)⟩,
    ⟨8,8,true,(12889/15625)⟩]

def state9 : Box := [((153879/500000),(561507/1000000)),
    ((133087/1000000),(32/125)),
    ((68877/125000),(392059/500000)),
    ((213261/500000),(286739/500000)),
    ((133087/1000000),(353763/1000000)),
    ((344827/500000),(245911/250000)),
    ((226087/1000000),(80437/200000)),
    ((119537/500000),(42541/100000)),
    ((12889/15625),(1)),
    ((4459/31250),(45793/125000)),
    ((285977/500000),(235449/250000)),
    ((628301/1000000),(847279/1000000)),
    ((22687/50000),(368391/500000)),
    ((762937/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨12,10,false,(931919/1000000)⟩,
    ⟨13,10,true,(37077/62500)⟩,
    ⟨13,11,true,(319349/500000)⟩,
    ⟨13,12,false,(90567/125000)⟩,
    ⟨14,5,false,(3048/3125)⟩,
    ⟨15,11,false,(21069/25000)⟩,
    ⟨17,2,true,(34731/62500)⟩,
    ⟨17,5,true,(691227/1000000)⟩]

def state10 : Box := [((153879/500000),(561507/1000000)),
    ((133087/1000000),(32/125)),
    ((34731/62500),(392059/500000)),
    ((213261/500000),(286739/500000)),
    ((133087/1000000),(353763/1000000)),
    ((691227/1000000),(3048/3125)),
    ((226087/1000000),(80437/200000)),
    ((119537/500000),(42541/100000)),
    ((12889/15625),(1)),
    ((4459/31250),(45793/125000)),
    ((37077/62500),(931919/1000000)),
    ((319349/500000),(21069/25000)),
    ((22687/50000),(90567/125000)),
    ((762937/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨18,3,false,(142723/250000)⟩,
    ⟨18,4,false,(351327/1000000)⟩,
    ⟨19,3,true,(107277/250000)⟩,
    ⟨20,2,false,(391407/500000)⟩,
    ⟨20,9,false,(45197/125000)⟩,
    ⟨21,0,false,(137379/250000)⟩,
    ⟨22,13,true,(77103/100000)⟩,
    ⟨24,5,true,(351319/500000)⟩]

def state11 : Box := [((153879/500000),(137379/250000)),
    ((133087/1000000),(32/125)),
    ((34731/62500),(391407/500000)),
    ((107277/250000),(142723/250000)),
    ((133087/1000000),(351327/1000000)),
    ((351319/500000),(3048/3125)),
    ((226087/1000000),(80437/200000)),
    ((119537/500000),(42541/100000)),
    ((12889/15625),(1)),
    ((4459/31250),(45197/125000)),
    ((37077/62500),(931919/1000000)),
    ((319349/500000),(21069/25000)),
    ((22687/50000),(90567/125000)),
    ((77103/100000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨26,12,true,(458997/1000000)⟩,
    ⟨0,1,true,(17413/125000)⟩,
    ⟨2,7,true,(2019/8000)⟩,
    ⟨3,4,true,(17413/125000)⟩,
    ⟨4,0,true,(13379/40000)⟩,
    ⟨4,7,false,(207013/500000)⟩,
    ⟨5,9,true,(144519/1000000)⟩,
    ⟨6,6,true,(14519/62500)⟩]

def state12 : Box := [((13379/40000),(137379/250000)),
    ((17413/125000),(32/125)),
    ((34731/62500),(391407/500000)),
    ((107277/250000),(142723/250000)),
    ((17413/125000),(351327/1000000)),
    ((351319/500000),(3048/3125)),
    ((14519/62500),(80437/200000)),
    ((2019/8000),(207013/500000)),
    ((12889/15625),(1)),
    ((144519/1000000),(45197/125000)),
    ((37077/62500),(931919/1000000)),
    ((319349/500000),(21069/25000)),
    ((458997/1000000),(90567/125000)),
    ((77103/100000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨7,6,false,(12093/31250)⟩,
    ⟨8,2,false,(390941/500000)⟩,
    ⟨8,8,true,(25971/31250)⟩,
    ⟨12,10,false,(918751/1000000)⟩,
    ⟨13,10,true,(308747/500000)⟩,
    ⟨13,11,true,(652361/1000000)⟩,
    ⟨13,12,false,(354007/500000)⟩,
    ⟨14,5,false,(964797/1000000)⟩]

def state13 : Box := [((13379/40000),(137379/250000)),
    ((17413/125000),(32/125)),
    ((34731/62500),(390941/500000)),
    ((107277/250000),(142723/250000)),
    ((17413/125000),(351327/1000000)),
    ((351319/500000),(964797/1000000)),
    ((14519/62500),(12093/31250)),
    ((2019/8000),(207013/500000)),
    ((25971/31250),(1)),
    ((144519/1000000),(45197/125000)),
    ((308747/500000),(918751/1000000)),
    ((652361/1000000),(21069/25000)),
    ((458997/1000000),(354007/500000)),
    ((77103/100000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨15,11,false,(836473/1000000)⟩,
    ⟨15,13,true,(781037/1000000)⟩,
    ⟨17,2,true,(28089/50000)⟩,
    ⟨18,3,false,(35487/62500)⟩,
    ⟨18,4,false,(348389/1000000)⟩,
    ⟨19,3,true,(27013/62500)⟩,
    ⟨20,2,false,(195071/250000)⟩,
    ⟨20,9,false,(35557/100000)⟩]

def state14 : Box := [((13379/40000),(137379/250000)),
    ((17413/125000),(32/125)),
    ((28089/50000),(195071/250000)),
    ((27013/62500),(35487/62500)),
    ((17413/125000),(348389/1000000)),
    ((351319/500000),(964797/1000000)),
    ((14519/62500),(12093/31250)),
    ((2019/8000),(207013/500000)),
    ((25971/31250),(1)),
    ((144519/1000000),(35557/100000)),
    ((308747/500000),(918751/1000000)),
    ((652361/1000000),(836473/1000000)),
    ((458997/1000000),(354007/500000)),
    ((781037/1000000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨21,0,false,(266741/500000)⟩,
    ⟨22,13,true,(781349/1000000)⟩,
    ⟨24,5,true,(146127/200000)⟩,
    ⟨26,12,true,(232607/500000)⟩,
    ⟨0,1,true,(147543/1000000)⟩,
    ⟨2,7,true,(13481/50000)⟩,
    ⟨3,4,true,(147543/1000000)⟩,
    ⟨4,0,true,(364753/1000000)⟩]

def state15 : Box := [((364753/1000000),(266741/500000)),
    ((147543/1000000),(32/125)),
    ((28089/50000),(195071/250000)),
    ((27013/62500),(35487/62500)),
    ((147543/1000000),(348389/1000000)),
    ((146127/200000),(964797/1000000)),
    ((14519/62500),(12093/31250)),
    ((13481/50000),(207013/500000)),
    ((25971/31250),(1)),
    ((144519/1000000),(35557/100000)),
    ((308747/500000),(918751/1000000)),
    ((652361/1000000),(836473/1000000)),
    ((232607/500000),(354007/500000)),
    ((781349/1000000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨4,7,false,(399153/1000000)⟩,
    ⟨5,9,true,(146979/1000000)⟩,
    ⟨6,6,true,(240543/1000000)⟩,
    ⟨7,6,false,(367887/1000000)⟩,
    ⟨8,2,false,(779/1000)⟩,
    ⟨8,8,true,(83901/100000)⟩,
    ⟨12,10,false,(902123/1000000)⟩,
    ⟨13,10,true,(647147/1000000)⟩]

def state16 : Box := [((364753/1000000),(266741/500000)),
    ((147543/1000000),(32/125)),
    ((28089/50000),(779/1000)),
    ((27013/62500),(35487/62500)),
    ((147543/1000000),(348389/1000000)),
    ((146127/200000),(964797/1000000)),
    ((240543/1000000),(367887/1000000)),
    ((13481/50000),(399153/1000000)),
    ((83901/100000),(1)),
    ((146979/1000000),(35557/100000)),
    ((647147/1000000),(902123/1000000)),
    ((652361/1000000),(836473/1000000)),
    ((232607/500000),(354007/500000)),
    ((781349/1000000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨13,11,true,(670009/1000000)⟩,
    ⟨13,12,false,(685423/1000000)⟩,
    ⟨14,5,false,(475041/500000)⟩,
    ⟨15,11,false,(827099/1000000)⟩,
    ⟨15,13,true,(415437/500000)⟩,
    ⟨17,2,true,(570481/1000000)⟩,
    ⟨18,3,false,(112723/200000)⟩,
    ⟨18,4,false,(344831/1000000)⟩]

def state17 : Box := [((364753/1000000),(266741/500000)),
    ((147543/1000000),(32/125)),
    ((570481/1000000),(779/1000)),
    ((27013/62500),(112723/200000)),
    ((147543/1000000),(344831/1000000)),
    ((146127/200000),(475041/500000)),
    ((240543/1000000),(367887/1000000)),
    ((13481/50000),(399153/1000000)),
    ((83901/100000),(1)),
    ((146979/1000000),(35557/100000)),
    ((647147/1000000),(902123/1000000)),
    ((670009/1000000),(827099/1000000)),
    ((232607/500000),(685423/1000000)),
    ((415437/500000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨19,3,true,(87277/200000)⟩,
    ⟨20,2,false,(48549/62500)⟩,
    ⟨20,9,false,(173547/500000)⟩,
    ⟨21,0,false,(127911/250000)⟩,
    ⟨24,5,true,(381349/500000)⟩,
    ⟨25,9,true,(83233/500000)⟩,
    ⟨26,12,true,(473453/1000000)⟩]

def state18 : Box := [((364753/1000000),(127911/250000)),
    ((147543/1000000),(32/125)),
    ((570481/1000000),(48549/62500)),
    ((87277/200000),(112723/200000)),
    ((147543/1000000),(344831/1000000)),
    ((381349/500000),(475041/500000)),
    ((240543/1000000),(367887/1000000)),
    ((13481/50000),(399153/1000000)),
    ((83901/100000),(1)),
    ((83233/500000),(173547/500000)),
    ((647147/1000000),(902123/1000000)),
    ((670009/1000000),(827099/1000000)),
    ((473453/1000000),(685423/1000000)),
    ((415437/500000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def final : Box := state18

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context11.given) : Box.Holds initial phys := by
  have hs := Context11.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context11.given := by
    have hc : Context11.given.all (Context11.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage33Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context11.given) : Box.Holds final phys := by
  have hs := Context11.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage34Coordinates
