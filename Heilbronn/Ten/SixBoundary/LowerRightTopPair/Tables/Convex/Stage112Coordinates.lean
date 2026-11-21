module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage111Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage111Areas

/-! The coordinate refinements of stage 112 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage112Coordinates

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

def initial : Box := [((175199/1000000),(580669/1000000)),
    ((112899/1000000),(32/125)),
    ((542723/1000000),(790237/1000000)),
    ((105127/250000),(580657/1000000)),
    ((112899/1000000),(35809/100000)),
    ((68587/100000),(39947/40000)),
    ((205899/1000000),(124993/250000)),
    ((62311/250000),(487677/1000000)),
    ((810897/1000000),(1)),
    ((1373/10000),(53433/200000)),
    ((251221/500000),(962473/1000000)),
    ((144507/250000),(42801/50000)),
    ((83323/250000),(379409/500000)),
    ((370973/500000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage111Coordinates.final = initial := by decide +kernel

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

def factor13 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((-11044645537/15625000000),[4,13]),
    ((-4939729463/15625000000),[2,13]),
    ((11044645537/15625000000),[12]),
    ((4939729463/15625000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (11044645537/15625000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (11044645537/15625000000)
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

def factor18 : Polynomial := [((-608172297843/1000000000000),[]),
    ((-414827702157/1000000000000),[2]),
    ((608172297843/1000000000000),[3,4]),
    ((-608172297843/1000000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (414827702157/1000000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (414827702157/1000000000000)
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

def factor19 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-156827/500000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage111Areas.bound448 S ht hs'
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

def cuts0 : List Cut := [⟨0,0,true,(43801/250000)⟩,
    ⟨1,1,true,(14117/125000)⟩,
    ⟨2,7,false,(487667/1000000)⟩,
    ⟨3,4,true,(14117/125000)⟩,
    ⟨4,7,true,(249253/1000000)⟩,
    ⟨5,9,true,(137309/1000000)⟩,
    ⟨6,6,true,(12871/62500)⟩,
    ⟨7,2,false,(790233/1000000)⟩]

def state0 : Box := [((43801/250000),(580669/1000000)),
    ((14117/125000),(32/125)),
    ((542723/1000000),(790233/1000000)),
    ((105127/250000),(580657/1000000)),
    ((14117/125000),(35809/100000)),
    ((68587/100000),(39947/40000)),
    ((12871/62500),(124993/250000)),
    ((249253/1000000),(487667/1000000)),
    ((810897/1000000),(1)),
    ((137309/1000000),(53433/200000)),
    ((251221/500000),(962473/1000000)),
    ((144507/250000),(42801/50000)),
    ((83323/250000),(379409/500000)),
    ((370973/500000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(811019/1000000)⟩,
    ⟨8,6,false,(499881/1000000)⟩,
    ⟨9,10,false,(96223/100000)⟩,
    ⟨10,11,true,(578209/1000000)⟩,
    ⟨10,12,false,(379291/500000)⟩,
    ⟨11,5,false,(998519/1000000)⟩,
    ⟨12,11,false,(855959/1000000)⟩,
    ⟨12,12,true,(20839/62500)⟩]

def state1 : Box := [((43801/250000),(580669/1000000)),
    ((14117/125000),(32/125)),
    ((542723/1000000),(790233/1000000)),
    ((105127/250000),(580657/1000000)),
    ((14117/125000),(35809/100000)),
    ((68587/100000),(998519/1000000)),
    ((12871/62500),(499881/1000000)),
    ((249253/1000000),(487667/1000000)),
    ((811019/1000000),(1)),
    ((137309/1000000),(53433/200000)),
    ((251221/500000),(96223/100000)),
    ((578209/1000000),(855959/1000000)),
    ((20839/62500),(379291/500000)),
    ((370973/500000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(580657/1000000)⟩,
    ⟨14,2,true,(542807/1000000)⟩,
    ⟨14,5,true,(342939/500000)⟩,
    ⟨15,3,false,(3629/6250)⟩,
    ⟨15,4,false,(358059/1000000)⟩,
    ⟨16,2,false,(31609/40000)⟩,
    ⟨17,13,true,(742357/1000000)⟩,
    ⟨18,10,true,(12613/25000)⟩]

def state2 : Box := [((43801/250000),(580657/1000000)),
    ((14117/125000),(32/125)),
    ((542807/1000000),(31609/40000)),
    ((105127/250000),(3629/6250)),
    ((14117/125000),(358059/1000000)),
    ((342939/500000),(998519/1000000)),
    ((12871/62500),(499881/1000000)),
    ((249253/1000000),(487667/1000000)),
    ((811019/1000000),(1)),
    ((137309/1000000),(53433/200000)),
    ((12613/25000),(96223/100000)),
    ((578209/1000000),(855959/1000000)),
    ((20839/62500),(379291/500000)),
    ((742357/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(210371/500000)⟩,
    ⟨19,9,false,(26699/100000)⟩,
    ⟨0,0,true,(175209/1000000)⟩,
    ⟨1,1,true,(56479/500000)⟩,
    ⟨2,7,false,(243827/500000)⟩,
    ⟨3,4,true,(56479/500000)⟩,
    ⟨4,7,true,(249263/1000000)⟩,
    ⟨5,9,true,(34329/250000)⟩]

def state3 : Box := [((175209/1000000),(580657/1000000)),
    ((56479/500000),(32/125)),
    ((542807/1000000),(31609/40000)),
    ((210371/500000),(3629/6250)),
    ((56479/500000),(358059/1000000)),
    ((342939/500000),(998519/1000000)),
    ((12871/62500),(499881/1000000)),
    ((249263/1000000),(243827/500000)),
    ((811019/1000000),(1)),
    ((34329/250000),(26699/100000)),
    ((12613/25000),(96223/100000)),
    ((578209/1000000),(855959/1000000)),
    ((20839/62500),(379291/500000)),
    ((742357/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(102979/500000)⟩,
    ⟨7,2,false,(395111/500000)⟩,
    ⟨7,8,true,(811097/1000000)⟩,
    ⟨8,6,false,(499819/1000000)⟩,
    ⟨9,10,false,(120243/125000)⟩,
    ⟨10,11,true,(289311/500000)⟩,
    ⟨10,12,false,(47387/62500)⟩,
    ⟨11,5,false,(99813/100000)⟩]

def state4 : Box := [((175209/1000000),(580657/1000000)),
    ((56479/500000),(32/125)),
    ((542807/1000000),(395111/500000)),
    ((210371/500000),(3629/6250)),
    ((56479/500000),(358059/1000000)),
    ((342939/500000),(99813/100000)),
    ((102979/500000),(499819/1000000)),
    ((249263/1000000),(243827/500000)),
    ((811097/1000000),(1)),
    ((34329/250000),(26699/100000)),
    ((12613/25000),(120243/125000)),
    ((289311/500000),(855959/1000000)),
    ((20839/62500),(47387/62500)),
    ((742357/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(855867/1000000)⟩,
    ⟨12,12,true,(166831/500000)⟩,
    ⟨13,0,false,(3629/6250)⟩,
    ⟨14,2,true,(543019/1000000)⟩,
    ⟨14,5,true,(10717/15625)⟩,
    ⟨15,3,false,(580629/1000000)⟩,
    ⟨15,4,false,(1789/5000)⟩,
    ⟨16,2,false,(98777/125000)⟩]

def state5 : Box := [((175209/1000000),(3629/6250)),
    ((56479/500000),(32/125)),
    ((543019/1000000),(98777/125000)),
    ((210371/500000),(580629/1000000)),
    ((56479/500000),(1789/5000)),
    ((10717/15625),(99813/100000)),
    ((102979/500000),(499819/1000000)),
    ((249263/1000000),(243827/500000)),
    ((811097/1000000),(1)),
    ((34329/250000),(26699/100000)),
    ((12613/25000),(120243/125000)),
    ((289311/500000),(855867/1000000)),
    ((166831/500000),(47387/62500)),
    ((742357/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,13,true,(742739/1000000)⟩,
    ⟨18,10,true,(126173/250000)⟩,
    ⟨19,3,true,(42077/100000)⟩,
    ⟨19,9,false,(133489/500000)⟩,
    ⟨0,0,true,(175213/1000000)⟩,
    ⟨1,1,true,(28253/250000)⟩,
    ⟨2,7,false,(243819/500000)⟩,
    ⟨3,4,true,(28253/250000)⟩]

def state6 : Box := [((175213/1000000),(3629/6250)),
    ((28253/250000),(32/125)),
    ((543019/1000000),(98777/125000)),
    ((42077/100000),(580629/1000000)),
    ((28253/250000),(1789/5000)),
    ((10717/15625),(99813/100000)),
    ((102979/500000),(499819/1000000)),
    ((249263/1000000),(243819/500000)),
    ((811097/1000000),(1)),
    ((34329/250000),(133489/500000)),
    ((126173/250000),(120243/125000)),
    ((289311/500000),(855867/1000000)),
    ((166831/500000),(47387/62500)),
    ((742739/1000000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(249271/1000000)⟩,
    ⟨5,9,true,(137329/1000000)⟩,
    ⟨6,6,true,(51503/250000)⟩,
    ⟨7,2,false,(79021/100000)⟩,
    ⟨7,8,true,(405637/500000)⟩,
    ⟨8,6,false,(499691/1000000)⟩,
    ⟨9,10,false,(480797/500000)⟩,
    ⟨10,11,true,(36181/62500)⟩]

def state7 : Box := [((175213/1000000),(3629/6250)),
    ((28253/250000),(32/125)),
    ((543019/1000000),(79021/100000)),
    ((42077/100000),(580629/1000000)),
    ((28253/250000),(1789/5000)),
    ((10717/15625),(99813/100000)),
    ((51503/250000),(499691/1000000)),
    ((249271/1000000),(243819/500000)),
    ((405637/500000),(1)),
    ((137329/1000000),(133489/500000)),
    ((126173/250000),(480797/500000)),
    ((36181/62500),(855867/1000000)),
    ((166831/500000),(47387/62500)),
    ((742739/1000000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(151567/200000)⟩,
    ⟨11,5,false,(997621/1000000)⟩,
    ⟨12,11,false,(34231/40000)⟩,
    ⟨12,12,true,(16693/50000)⟩,
    ⟨13,0,false,(580629/1000000)⟩,
    ⟨14,2,true,(8489/15625)⟩,
    ⟨14,5,true,(342949/500000)⟩,
    ⟨15,3,false,(145151/250000)⟩]

def state8 : Box := [((175213/1000000),(580629/1000000)),
    ((28253/250000),(32/125)),
    ((8489/15625),(79021/100000)),
    ((42077/100000),(145151/250000)),
    ((28253/250000),(1789/5000)),
    ((342949/500000),(997621/1000000)),
    ((51503/250000),(499691/1000000)),
    ((249271/1000000),(243819/500000)),
    ((405637/500000),(1)),
    ((137329/1000000),(133489/500000)),
    ((126173/250000),(480797/500000)),
    ((36181/62500),(34231/40000)),
    ((16693/50000),(151567/200000)),
    ((742739/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,false,(357769/1000000)⟩,
    ⟨16,2,false,(395099/500000)⟩,
    ⟨17,13,true,(371459/500000)⟩,
    ⟨18,10,true,(252401/500000)⟩,
    ⟨19,3,true,(420823/1000000)⟩,
    ⟨19,9,false,(53391/200000)⟩,
    ⟨0,0,true,(87611/500000)⟩,
    ⟨1,1,true,(113083/1000000)⟩]

def state9 : Box := [((87611/500000),(580629/1000000)),
    ((113083/1000000),(32/125)),
    ((8489/15625),(395099/500000)),
    ((420823/1000000),(145151/250000)),
    ((28253/250000),(357769/1000000)),
    ((342949/500000),(997621/1000000)),
    ((51503/250000),(499691/1000000)),
    ((249271/1000000),(243819/500000)),
    ((405637/500000),(1)),
    ((137329/1000000),(53391/200000)),
    ((252401/500000),(480797/500000)),
    ((36181/62500),(34231/40000)),
    ((16693/50000),(151567/200000)),
    ((371459/500000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(60953/125000)⟩,
    ⟨3,4,true,(113083/1000000)⟩,
    ⟨4,7,true,(249287/1000000)⟩,
    ⟨5,9,true,(137347/1000000)⟩,
    ⟨6,6,true,(206083/1000000)⟩,
    ⟨7,2,false,(79019/100000)⟩,
    ⟨7,8,true,(811511/1000000)⟩,
    ⟨8,6,false,(99903/200000)⟩]

def state10 : Box := [((87611/500000),(580629/1000000)),
    ((113083/1000000),(32/125)),
    ((8489/15625),(79019/100000)),
    ((420823/1000000),(145151/250000)),
    ((113083/1000000),(357769/1000000)),
    ((342949/500000),(997621/1000000)),
    ((206083/1000000),(99903/200000)),
    ((249287/1000000),(60953/125000)),
    ((811511/1000000),(1)),
    ((137347/1000000),(53391/200000)),
    ((252401/500000),(480797/500000)),
    ((36181/62500),(34231/40000)),
    ((16693/50000),(151567/200000)),
    ((371459/500000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(961139/1000000)⟩,
    ⟨10,11,true,(579223/1000000)⟩,
    ⟨10,12,false,(378703/500000)⟩,
    ⟨11,5,false,(498719/500000)⟩,
    ⟨12,11,false,(855663/1000000)⟩,
    ⟨12,12,true,(167051/500000)⟩,
    ⟨13,0,false,(145151/250000)⟩,
    ⟨14,2,true,(135849/250000)⟩]

def state11 : Box := [((87611/500000),(145151/250000)),
    ((113083/1000000),(32/125)),
    ((135849/250000),(79019/100000)),
    ((420823/1000000),(145151/250000)),
    ((113083/1000000),(357769/1000000)),
    ((342949/500000),(498719/500000)),
    ((206083/1000000),(99903/200000)),
    ((249287/1000000),(60953/125000)),
    ((811511/1000000),(1)),
    ((137347/1000000),(53391/200000)),
    ((252401/500000),(961139/1000000)),
    ((579223/1000000),(855663/1000000)),
    ((167051/500000),(378703/500000)),
    ((371459/500000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,5,true,(171479/250000)⟩,
    ⟨15,3,false,(58057/100000)⟩,
    ⟨15,4,false,(35771/100000)⟩,
    ⟨16,2,false,(395087/500000)⟩,
    ⟨17,13,true,(743151/1000000)⟩,
    ⟨18,10,true,(504947/1000000)⟩,
    ⟨19,3,true,(210449/500000)⟩,
    ⟨19,9,false,(266923/1000000)⟩]

def state12 : Box := [((87611/500000),(145151/250000)),
    ((113083/1000000),(32/125)),
    ((135849/250000),(395087/500000)),
    ((210449/500000),(58057/100000)),
    ((113083/1000000),(35771/100000)),
    ((171479/250000),(498719/500000)),
    ((206083/1000000),(99903/200000)),
    ((249287/1000000),(60953/125000)),
    ((811511/1000000),(1)),
    ((137347/1000000),(266923/1000000)),
    ((504947/1000000),(961139/1000000)),
    ((579223/1000000),(855663/1000000)),
    ((167051/500000),(378703/500000)),
    ((743151/1000000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(175233/1000000)⟩,
    ⟨1,1,true,(11311/100000)⟩,
    ⟨2,7,false,(487597/1000000)⟩,
    ⟨3,4,true,(11311/100000)⟩,
    ⟨4,7,true,(62327/250000)⟩,
    ⟨5,9,true,(137357/1000000)⟩,
    ⟨6,6,true,(20611/100000)⟩,
    ⟨7,2,false,(790169/1000000)⟩]

def state13 : Box := [((175233/1000000),(145151/250000)),
    ((11311/100000),(32/125)),
    ((135849/250000),(790169/1000000)),
    ((210449/500000),(58057/100000)),
    ((11311/100000),(35771/100000)),
    ((171479/250000),(498719/500000)),
    ((20611/100000),(99903/200000)),
    ((62327/250000),(487597/1000000)),
    ((811511/1000000),(1)),
    ((137357/1000000),(266923/1000000)),
    ((504947/1000000),(961139/1000000)),
    ((579223/1000000),(855663/1000000)),
    ((167051/500000),(378703/500000)),
    ((743151/1000000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(811611/1000000)⟩,
    ⟨8,6,false,(499429/1000000)⟩,
    ⟨9,10,false,(96087/100000)⟩,
    ⟨10,11,true,(115899/200000)⟩,
    ⟨10,12,false,(23659/31250)⟩,
    ⟨11,5,false,(99719/100000)⟩,
    ⟨12,11,false,(427793/500000)⟩,
    ⟨12,12,true,(5223/15625)⟩]

def state14 : Box := [((175233/1000000),(145151/250000)),
    ((11311/100000),(32/125)),
    ((135849/250000),(790169/1000000)),
    ((210449/500000),(58057/100000)),
    ((11311/100000),(35771/100000)),
    ((171479/250000),(99719/100000)),
    ((20611/100000),(499429/1000000)),
    ((62327/250000),(487597/1000000)),
    ((811611/1000000),(1)),
    ((137357/1000000),(266923/1000000)),
    ((504947/1000000),(96087/100000)),
    ((115899/200000),(427793/500000)),
    ((5223/15625),(23659/31250)),
    ((743151/1000000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,0,false,(58057/100000)⟩,
    ⟨14,2,true,(543531/1000000)⟩,
    ⟨14,5,true,(342967/500000)⟩,
    ⟨15,3,false,(580557/1000000)⟩,
    ⟨15,4,false,(357627/1000000)⟩,
    ⟨16,2,false,(790163/1000000)⟩,
    ⟨17,13,true,(148671/200000)⟩,
    ⟨18,10,true,(63131/125000)⟩]

def state15 : Box := [((175233/1000000),(58057/100000)),
    ((11311/100000),(32/125)),
    ((543531/1000000),(790163/1000000)),
    ((210449/500000),(580557/1000000)),
    ((11311/100000),(357627/1000000)),
    ((342967/500000),(99719/100000)),
    ((20611/100000),(499429/1000000)),
    ((62327/250000),(487597/1000000)),
    ((811611/1000000),(1)),
    ((137357/1000000),(266923/1000000)),
    ((63131/125000),(96087/100000)),
    ((115899/200000),(427793/500000)),
    ((5223/15625),(23659/31250)),
    ((148671/200000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(210469/500000)⟩,
    ⟨19,9,false,(133453/500000)⟩,
    ⟨0,0,true,(87619/500000)⟩,
    ⟨1,1,true,(22629/200000)⟩,
    ⟨2,7,false,(30473/62500)⟩,
    ⟨3,4,true,(22629/200000)⟩,
    ⟨4,7,true,(249319/1000000)⟩,
    ⟨5,9,true,(137367/1000000)⟩]

def state16 : Box := [((87619/500000),(58057/100000)),
    ((22629/200000),(32/125)),
    ((543531/1000000),(790163/1000000)),
    ((210469/500000),(580557/1000000)),
    ((22629/200000),(357627/1000000)),
    ((342967/500000),(99719/100000)),
    ((20611/100000),(499429/1000000)),
    ((249319/1000000),(30473/62500)),
    ((811611/1000000),(1)),
    ((137367/1000000),(133453/500000)),
    ((63131/125000),(96087/100000)),
    ((115899/200000),(427793/500000)),
    ((5223/15625),(23659/31250)),
    ((148671/200000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(41229/200000)⟩,
    ⟨7,2,false,(395079/500000)⟩,
    ⟨7,8,true,(50733/62500)⟩,
    ⟨8,6,false,(24967/50000)⟩,
    ⟨9,10,false,(960617/1000000)⟩,
    ⟨10,11,true,(144927/250000)⟩,
    ⟨10,12,false,(37841/50000)⟩,
    ⟨11,5,false,(124619/125000)⟩]

def state17 : Box := [((87619/500000),(58057/100000)),
    ((22629/200000),(32/125)),
    ((543531/1000000),(395079/500000)),
    ((210469/500000),(580557/1000000)),
    ((22629/200000),(357627/1000000)),
    ((342967/500000),(124619/125000)),
    ((41229/200000),(24967/50000)),
    ((249319/1000000),(30473/62500)),
    ((50733/62500),(1)),
    ((137367/1000000),(133453/500000)),
    ((63131/125000),(960617/1000000)),
    ((144927/250000),(427793/500000)),
    ((5223/15625),(37841/50000)),
    ((148671/200000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(427759/500000)⟩,
    ⟨12,12,true,(334419/1000000)⟩,
    ⟨13,0,false,(580557/1000000)⟩,
    ⟨14,2,true,(543661/1000000)⟩,
    ⟨14,5,true,(685943/1000000)⟩,
    ⟨15,3,false,(580541/1000000)⟩,
    ⟨15,4,false,(178791/500000)⟩,
    ⟨16,2,false,(790151/1000000)⟩]

def state18 : Box := [((87619/500000),(580557/1000000)),
    ((22629/200000),(32/125)),
    ((543661/1000000),(790151/1000000)),
    ((210469/500000),(580541/1000000)),
    ((22629/200000),(178791/500000)),
    ((685943/1000000),(124619/125000)),
    ((41229/200000),(24967/50000)),
    ((249319/1000000),(30473/62500)),
    ((50733/62500),(1)),
    ((137367/1000000),(133453/500000)),
    ((63131/125000),(960617/1000000)),
    ((144927/250000),(427759/500000)),
    ((334419/1000000),(37841/50000)),
    ((148671/200000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,13,true,(148701/200000)⟩,
    ⟨18,10,true,(505133/1000000)⟩,
    ⟨19,3,true,(26311/62500)⟩,
    ⟨19,9,false,(266891/1000000)⟩]

def state19 : Box := [((87619/500000),(580557/1000000)),
    ((22629/200000),(32/125)),
    ((543661/1000000),(790151/1000000)),
    ((26311/62500),(580541/1000000)),
    ((22629/200000),(178791/500000)),
    ((685943/1000000),(124619/125000)),
    ((41229/200000),(24967/50000)),
    ((249319/1000000),(30473/62500)),
    ((50733/62500),(1)),
    ((137367/1000000),(266891/1000000)),
    ((505133/1000000),(960617/1000000)),
    ((144927/250000),(427759/500000)),
    ((334419/1000000),(37841/50000)),
    ((148701/200000),(1))]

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
  have hstart := intersectBoxes_sound hstart (Stage111Coordinates.final_holds S ht hs')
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage112Coordinates
