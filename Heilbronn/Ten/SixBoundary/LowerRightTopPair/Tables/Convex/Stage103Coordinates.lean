module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context33
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage102Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage102Areas

/-! The coordinate refinements of stage 103 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage103Coordinates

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

def initial : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((984/3125),(517783/1000000)),
    ((57219/250000),(97009/200000)),
    ((808203/1000000),(1)),
    ((33969/250000),(27489/100000)),
    ((240269/500000),(971863/1000000)),
    ((564269/1000000),(860529/1000000)),
    ((321057/1000000),(30977/40000)),
    ((133697/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage102Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor4.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor5.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor6.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor12.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor15 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor16 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor18 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor19 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor20 : Polynomial := [((-22228099963/31250000000),[4,13]),
    ((-9740650037/31250000000),[2,13]),
    ((22228099963/31250000000),[12]),
    ((9740650037/31250000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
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

def factor21 : Polynomial := [((-29651906137/50000000000),[]),
    ((-21498093863/50000000000),[2]),
    ((29651906137/50000000000),[3,4]),
    ((-29651906137/50000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (21498093863/50000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (21498093863/50000000000)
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

def factor22 : Polynomial := [((50202048407/125000000000),[4,7]),
    ((77672951593/125000000000),[3,4]),
    ((77672951593/125000000000),[7]),
    ((-50202048407/125000000000),[6]),
    ((-77672951593/125000000000),[]),
    ((-77672951593/125000000000),[3,6]),
    ((1023/1000),[6,11]),
    ((-1023/1000),[7,10]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor22_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor22.eval phys := by
  norm_num [factor22,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,6,8)) ≤ (50202048407/125000000000) := by
    let p : Polynomial := [((-1),[6,11]),
    ((1),[3,6]),
    ((1),[11]),
    ((1),[7,10]),
    ((-1),[7]),
    ((-1),[3,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (50202048407/125000000000)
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

def factor23 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-154123/500000),[])]

theorem factor23_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : 0 ≤ factor23.eval phys := by
  norm_num [factor23,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context33.given := by
    have hn : Context33.given.all (Context33.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage102Areas.bound36 S ht hs'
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
    factor19,
    factor20,
    factor21,
    factor22,
    factor23]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context33.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(174351/1000000)⟩,
    ⟨1,1,true,(56319/500000)⟩,
    ⟨2,4,true,(56319/500000)⟩,
    ⟨3,7,true,(247429/1000000)⟩,
    ⟨4,9,true,(136879/1000000)⟩,
    ⟨5,6,true,(326493/1000000)⟩,
    ⟨6,2,false,(1979/2500)⟩,
    ⟨6,8,true,(808991/1000000)⟩]

def state0 : Box := [((174351/1000000),(18223/31250)),
    ((56319/500000),(32/125)),
    ((135501/250000),(1979/2500)),
    ((13027/31250),(18223/31250)),
    ((56319/500000),(36207/100000)),
    ((684289/1000000),(1)),
    ((326493/1000000),(517783/1000000)),
    ((247429/1000000),(97009/200000)),
    ((808991/1000000),(1)),
    ((136879/1000000),(27489/100000)),
    ((240269/500000),(971863/1000000)),
    ((564269/1000000),(860529/1000000)),
    ((321057/1000000),(30977/40000)),
    ((133697/200000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,2,true,(557413/1000000)⟩,
    ⟨7,6,false,(31421/62500)⟩,
    ⟨7,7,false,(47007/100000)⟩,
    ⟨8,10,true,(242177/500000)⟩,
    ⟨9,13,true,(669907/1000000)⟩,
    ⟨10,10,false,(970513/1000000)⟩,
    ⟨11,11,true,(564831/1000000)⟩,
    ⟨11,12,false,(154713/200000)⟩]

def state1 : Box := [((174351/1000000),(18223/31250)),
    ((56319/500000),(32/125)),
    ((557413/1000000),(1979/2500)),
    ((13027/31250),(18223/31250)),
    ((56319/500000),(36207/100000)),
    ((684289/1000000),(1)),
    ((326493/1000000),(31421/62500)),
    ((247429/1000000),(47007/100000)),
    ((808991/1000000),(1)),
    ((136879/1000000),(27489/100000)),
    ((242177/500000),(970513/1000000)),
    ((564831/1000000),(860529/1000000)),
    ((321057/1000000),(154713/200000)),
    ((669907/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,11,false,(859289/1000000)⟩,
    ⟨13,12,true,(81587/250000)⟩,
    ⟨15,5,true,(342347/500000)⟩,
    ⟨16,3,false,(29039/50000)⟩,
    ⟨17,3,true,(20961/50000)⟩,
    ⟨18,2,false,(395247/500000)⟩,
    ⟨20,13,true,(731981/1000000)⟩,
    ⟨21,10,true,(247103/500000)⟩]

def state2 : Box := [((174351/1000000),(18223/31250)),
    ((56319/500000),(32/125)),
    ((557413/1000000),(395247/500000)),
    ((20961/50000),(29039/50000)),
    ((56319/500000),(36207/100000)),
    ((342347/500000),(1)),
    ((326493/1000000),(31421/62500)),
    ((247429/1000000),(47007/100000)),
    ((808991/1000000),(1)),
    ((136879/1000000),(27489/100000)),
    ((247103/500000),(970513/1000000)),
    ((564831/1000000),(859289/1000000)),
    ((81587/250000),(154713/200000)),
    ((731981/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨22,10,true,(495527/1000000)⟩,
    ⟨23,9,false,(54597/200000)⟩,
    ⟨0,0,true,(175161/1000000)⟩,
    ⟨1,1,true,(112749/1000000)⟩,
    ⟨2,4,true,(112749/1000000)⟩,
    ⟨3,7,true,(49783/200000)⟩,
    ⟨4,9,true,(137219/1000000)⟩,
    ⟨5,6,true,(331859/1000000)⟩]

def state3 : Box := [((175161/1000000),(18223/31250)),
    ((112749/1000000),(32/125)),
    ((557413/1000000),(395247/500000)),
    ((20961/50000),(29039/50000)),
    ((112749/1000000),(36207/100000)),
    ((342347/500000),(1)),
    ((331859/1000000),(31421/62500)),
    ((49783/200000),(47007/100000)),
    ((808991/1000000),(1)),
    ((137219/1000000),(54597/200000)),
    ((495527/1000000),(970513/1000000)),
    ((564831/1000000),(859289/1000000)),
    ((81587/250000),(154713/200000)),
    ((731981/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,2,false,(395167/500000)⟩,
    ⟨6,8,true,(822111/1000000)⟩,
    ⟨7,2,true,(28283/50000)⟩,
    ⟨7,6,false,(500609/1000000)⟩,
    ⟨7,7,false,(14451/31250)⟩,
    ⟨10,10,false,(473907/500000)⟩,
    ⟨11,11,true,(290751/500000)⟩,
    ⟨11,12,false,(751581/1000000)⟩]

def state4 : Box := [((175161/1000000),(18223/31250)),
    ((112749/1000000),(32/125)),
    ((28283/50000),(395167/500000)),
    ((20961/50000),(29039/50000)),
    ((112749/1000000),(36207/100000)),
    ((342347/500000),(1)),
    ((331859/1000000),(500609/1000000)),
    ((49783/200000),(14451/31250)),
    ((822111/1000000),(1)),
    ((137219/1000000),(54597/200000)),
    ((495527/1000000),(473907/500000)),
    ((290751/500000),(859289/1000000)),
    ((81587/250000),(751581/1000000)),
    ((731981/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨13,11,false,(427211/500000)⟩,
    ⟨13,12,true,(83743/250000)⟩,
    ⟨14,0,false,(29039/50000)⟩,
    ⟨15,5,true,(685791/1000000)⟩,
    ⟨16,3,false,(72591/125000)⟩,
    ⟨16,4,false,(359483/1000000)⟩,
    ⟨17,3,true,(52409/125000)⟩,
    ⟨18,2,false,(790309/1000000)⟩]

def state5 : Box := [((175161/1000000),(29039/50000)),
    ((112749/1000000),(32/125)),
    ((28283/50000),(790309/1000000)),
    ((52409/125000),(72591/125000)),
    ((112749/1000000),(359483/1000000)),
    ((685791/1000000),(1)),
    ((331859/1000000),(500609/1000000)),
    ((49783/200000),(14451/31250)),
    ((822111/1000000),(1)),
    ((137219/1000000),(54597/200000)),
    ((495527/1000000),(473907/500000)),
    ((290751/500000),(427211/500000)),
    ((83743/250000),(751581/1000000)),
    ((731981/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨20,13,true,(370491/500000)⟩,
    ⟨21,10,true,(497629/1000000)⟩,
    ⟨22,10,true,(251103/500000)⟩,
    ⟨23,9,false,(68123/250000)⟩,
    ⟨0,0,true,(175179/1000000)⟩,
    ⟨1,1,true,(112751/1000000)⟩,
    ⟨2,4,true,(112751/1000000)⟩,
    ⟨3,7,true,(9967/40000)⟩]

def state6 : Box := [((175179/1000000),(29039/50000)),
    ((112751/1000000),(32/125)),
    ((28283/50000),(790309/1000000)),
    ((52409/125000),(72591/125000)),
    ((112751/1000000),(359483/1000000)),
    ((685791/1000000),(1)),
    ((331859/1000000),(500609/1000000)),
    ((9967/40000),(14451/31250)),
    ((822111/1000000),(1)),
    ((137219/1000000),(68123/250000)),
    ((251103/500000),(473907/500000)),
    ((290751/500000),(427211/500000)),
    ((83743/250000),(751581/1000000)),
    ((370491/500000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,9,true,(137257/1000000)⟩,
    ⟨5,6,true,(335173/1000000)⟩,
    ⟨6,2,false,(790291/1000000)⟩,
    ⟨6,8,true,(828461/1000000)⟩,
    ⟨7,2,true,(57027/100000)⟩,
    ⟨7,6,false,(500371/1000000)⟩,
    ⟨7,7,false,(458209/1000000)⟩,
    ⟨10,10,false,(233729/250000)⟩]

def state7 : Box := [((175179/1000000),(29039/50000)),
    ((112751/1000000),(32/125)),
    ((57027/100000),(790291/1000000)),
    ((52409/125000),(72591/125000)),
    ((112751/1000000),(359483/1000000)),
    ((685791/1000000),(1)),
    ((335173/1000000),(500371/1000000)),
    ((9967/40000),(458209/1000000)),
    ((828461/1000000),(1)),
    ((137257/1000000),(68123/250000)),
    ((251103/500000),(233729/250000)),
    ((290751/500000),(427211/500000)),
    ((83743/250000),(751581/1000000)),
    ((370491/500000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨11,11,true,(2953/5000)⟩,
    ⟨11,12,false,(184541/250000)⟩,
    ⟨13,11,false,(851299/1000000)⟩,
    ⟨13,12,true,(42489/125000)⟩,
    ⟨14,0,false,(72591/125000)⟩,
    ⟨15,5,true,(171457/250000)⟩,
    ⟨16,3,false,(580727/1000000)⟩,
    ⟨16,4,false,(14377/40000)⟩]

def state8 : Box := [((175179/1000000),(72591/125000)),
    ((112751/1000000),(32/125)),
    ((57027/100000),(790291/1000000)),
    ((52409/125000),(580727/1000000)),
    ((112751/1000000),(14377/40000)),
    ((171457/250000),(1)),
    ((335173/1000000),(500371/1000000)),
    ((9967/40000),(458209/1000000)),
    ((828461/1000000),(1)),
    ((137257/1000000),(68123/250000)),
    ((251103/500000),(233729/250000)),
    ((2953/5000),(851299/1000000)),
    ((42489/125000),(184541/250000)),
    ((370491/500000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨17,3,true,(419273/1000000)⟩,
    ⟨20,13,true,(29857/40000)⟩,
    ⟨22,10,true,(252849/500000)⟩,
    ⟨23,9,false,(136241/500000)⟩,
    ⟨3,7,true,(249203/1000000)⟩,
    ⟨4,9,true,(137261/1000000)⟩,
    ⟨5,6,true,(5266/15625)⟩,
    ⟨6,2,false,(790289/1000000)⟩]

def state9 : Box := [((175179/1000000),(72591/125000)),
    ((112751/1000000),(32/125)),
    ((57027/100000),(790289/1000000)),
    ((419273/1000000),(580727/1000000)),
    ((112751/1000000),(14377/40000)),
    ((171457/250000),(1)),
    ((5266/15625),(500371/1000000)),
    ((249203/1000000),(458209/1000000)),
    ((828461/1000000),(1)),
    ((137261/1000000),(136241/500000)),
    ((252849/500000),(233729/250000)),
    ((2953/5000),(851299/1000000)),
    ((42489/125000),(184541/250000)),
    ((29857/40000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨6,8,true,(166397/200000)⟩,
    ⟨7,2,true,(143189/250000)⟩,
    ⟨7,6,false,(500347/1000000)⟩,
    ⟨7,7,false,(91173/200000)⟩,
    ⟨10,10,false,(927617/1000000)⟩,
    ⟨11,11,true,(596037/1000000)⟩,
    ⟨11,12,false,(182481/250000)⟩,
    ⟨12,5,false,(994983/1000000)⟩]

def state10 : Box := [((175179/1000000),(72591/125000)),
    ((112751/1000000),(32/125)),
    ((143189/250000),(790289/1000000)),
    ((419273/1000000),(580727/1000000)),
    ((112751/1000000),(14377/40000)),
    ((171457/250000),(994983/1000000)),
    ((5266/15625),(500347/1000000)),
    ((249203/1000000),(91173/200000)),
    ((166397/200000),(1)),
    ((137261/1000000),(136241/500000)),
    ((252849/500000),(927617/1000000)),
    ((596037/1000000),(851299/1000000)),
    ((42489/125000),(182481/250000)),
    ((29857/40000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨13,11,false,(849313/1000000)⟩,
    ⟨13,12,true,(34297/100000)⟩,
    ⟨14,0,false,(580727/1000000)⟩,
    ⟨15,5,true,(68583/100000)⟩,
    ⟨16,4,false,(5616/15625)⟩,
    ⟨20,13,true,(374883/500000)⟩,
    ⟨22,10,true,(507751/1000000)⟩,
    ⟨23,9,false,(272481/1000000)⟩]

def state11 : Box := [((175179/1000000),(580727/1000000)),
    ((112751/1000000),(32/125)),
    ((143189/250000),(790289/1000000)),
    ((419273/1000000),(580727/1000000)),
    ((112751/1000000),(5616/15625)),
    ((68583/100000),(994983/1000000)),
    ((5266/15625),(500347/1000000)),
    ((249203/1000000),(91173/200000)),
    ((166397/200000),(1)),
    ((137261/1000000),(272481/1000000)),
    ((507751/1000000),(927617/1000000)),
    ((596037/1000000),(849313/1000000)),
    ((34297/100000),(182481/250000)),
    ((374883/500000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨1,1,true,(113441/1000000)⟩,
    ⟨2,4,true,(113441/1000000)⟩,
    ⟨3,7,true,(124603/500000)⟩,
    ⟨4,9,true,(137401/1000000)⟩,
    ⟨5,6,true,(338639/1000000)⟩,
    ⟨6,2,false,(790223/1000000)⟩,
    ⟨6,8,true,(416993/500000)⟩,
    ⟨7,2,true,(576499/1000000)⟩]

def state12 : Box := [((175179/1000000),(580727/1000000)),
    ((113441/1000000),(32/125)),
    ((576499/1000000),(790223/1000000)),
    ((419273/1000000),(580727/1000000)),
    ((113441/1000000),(5616/15625)),
    ((68583/100000),(994983/1000000)),
    ((338639/1000000),(500347/1000000)),
    ((124603/500000),(91173/200000)),
    ((416993/500000),(1)),
    ((137401/1000000),(272481/1000000)),
    ((507751/1000000),(927617/1000000)),
    ((596037/1000000),(849313/1000000)),
    ((34297/100000),(182481/250000)),
    ((374883/500000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨7,6,false,(498833/1000000)⟩,
    ⟨7,7,false,(450909/1000000)⟩,
    ⟨10,10,false,(57709/62500)⟩,
    ⟨11,11,true,(599377/1000000)⟩,
    ⟨11,12,false,(72483/100000)⟩,
    ⟨12,5,false,(991627/1000000)⟩,
    ⟨13,11,false,(52993/62500)⟩,
    ⟨13,12,true,(345579/1000000)⟩]

def state13 : Box := [((175179/1000000),(580727/1000000)),
    ((113441/1000000),(32/125)),
    ((576499/1000000),(790223/1000000)),
    ((419273/1000000),(580727/1000000)),
    ((113441/1000000),(5616/15625)),
    ((68583/100000),(991627/1000000)),
    ((338639/1000000),(498833/1000000)),
    ((124603/500000),(450909/1000000)),
    ((416993/500000),(1)),
    ((137401/1000000),(272481/1000000)),
    ((507751/1000000),(57709/62500)),
    ((599377/1000000),(52993/62500)),
    ((345579/1000000),(72483/100000)),
    ((374883/500000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨15,5,true,(685887/1000000)⟩,
    ⟨16,3,false,(580401/1000000)⟩,
    ⟨17,3,true,(419599/1000000)⟩,
    ⟨18,2,false,(197517/250000)⟩,
    ⟨20,13,true,(376127/500000)⟩,
    ⟨22,10,true,(511271/1000000)⟩,
    ⟨23,9,false,(27221/100000)⟩,
    ⟨0,0,true,(43823/250000)⟩]

def state14 : Box := [((43823/250000),(580727/1000000)),
    ((113441/1000000),(32/125)),
    ((576499/1000000),(197517/250000)),
    ((419599/1000000),(580401/1000000)),
    ((113441/1000000),(5616/15625)),
    ((685887/1000000),(991627/1000000)),
    ((338639/1000000),(498833/1000000)),
    ((124603/500000),(450909/1000000)),
    ((416993/500000),(1)),
    ((137401/1000000),(27221/100000)),
    ((511271/1000000),(57709/62500)),
    ((599377/1000000),(52993/62500)),
    ((345579/1000000),(72483/100000)),
    ((376127/500000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨1,1,true,(113923/1000000)⟩,
    ⟨2,4,true,(113923/1000000)⟩,
    ⟨3,7,true,(24939/100000)⟩,
    ⟨4,9,true,(17193/125000)⟩,
    ⟨5,6,true,(340479/1000000)⟩,
    ⟨6,2,false,(79/100)⟩,
    ⟨6,8,true,(418547/500000)⟩,
    ⟨7,2,true,(36261/62500)⟩]

def state15 : Box := [((43823/250000),(580727/1000000)),
    ((113923/1000000),(32/125)),
    ((36261/62500),(79/100)),
    ((419599/1000000),(580401/1000000)),
    ((113923/1000000),(5616/15625)),
    ((685887/1000000),(991627/1000000)),
    ((340479/1000000),(498833/1000000)),
    ((24939/100000),(450909/1000000)),
    ((418547/500000),(1)),
    ((17193/125000),(27221/100000)),
    ((511271/1000000),(57709/62500)),
    ((599377/1000000),(52993/62500)),
    ((345579/1000000),(72483/100000)),
    ((376127/500000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨7,6,false,(248767/500000)⟩,
    ⟨7,7,false,(446529/1000000)⟩,
    ⟨10,10,false,(229411/250000)⟩,
    ⟨11,11,true,(150893/250000)⟩,
    ⟨11,12,false,(718891/1000000)⟩,
    ⟨12,5,false,(989/1000)⟩,
    ⟨13,11,false,(846273/1000000)⟩,
    ⟨13,12,true,(348517/1000000)⟩]

def state16 : Box := [((43823/250000),(580727/1000000)),
    ((113923/1000000),(32/125)),
    ((36261/62500),(79/100)),
    ((419599/1000000),(580401/1000000)),
    ((113923/1000000),(5616/15625)),
    ((685887/1000000),(989/1000)),
    ((340479/1000000),(248767/500000)),
    ((24939/100000),(446529/1000000)),
    ((418547/500000),(1)),
    ((17193/125000),(27221/100000)),
    ((511271/1000000),(229411/250000)),
    ((150893/250000),(846273/1000000)),
    ((348517/1000000),(718891/1000000)),
    ((376127/500000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨14,0,false,(580401/1000000)⟩,
    ⟨15,5,true,(686081/1000000)⟩,
    ⟨16,3,false,(145043/250000)⟩,
    ⟨16,4,false,(44883/125000)⟩,
    ⟨17,3,true,(104957/250000)⟩,
    ⟨18,2,false,(197473/250000)⟩,
    ⟨19,0,false,(576279/1000000)⟩,
    ⟨20,13,true,(377479/500000)⟩]

def state17 : Box := [((43823/250000),(576279/1000000)),
    ((113923/1000000),(32/125)),
    ((36261/62500),(197473/250000)),
    ((104957/250000),(145043/250000)),
    ((113923/1000000),(44883/125000)),
    ((686081/1000000),(989/1000)),
    ((340479/1000000),(248767/500000)),
    ((24939/100000),(446529/1000000)),
    ((418547/500000),(1)),
    ((17193/125000),(27221/100000)),
    ((511271/1000000),(229411/250000)),
    ((150893/250000),(846273/1000000)),
    ((348517/1000000),(718891/1000000)),
    ((377479/500000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨22,10,true,(257217/500000)⟩,
    ⟨23,3,true,(84079/200000)⟩,
    ⟨23,9,false,(135963/500000)⟩]

def state18 : Box := [((43823/250000),(576279/1000000)),
    ((113923/1000000),(32/125)),
    ((36261/62500),(197473/250000)),
    ((84079/200000),(145043/250000)),
    ((113923/1000000),(44883/125000)),
    ((686081/1000000),(989/1000)),
    ((340479/1000000),(248767/500000)),
    ((24939/100000),(446529/1000000)),
    ((418547/500000),(1)),
    ((17193/125000),(135963/500000)),
    ((257217/500000),(229411/250000)),
    ((150893/250000),(846273/1000000)),
    ((348517/1000000),(718891/1000000)),
    ((377479/500000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def final : Box := state18

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context33.given) : Box.Holds initial phys := by
  have hs := Context33.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context33.given := by
    have hc : Context33.given.all (Context33.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage102Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context33.given) : Box.Holds final phys := by
  have hs := Context33.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage103Coordinates
