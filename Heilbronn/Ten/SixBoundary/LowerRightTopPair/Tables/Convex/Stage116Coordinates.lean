module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage115Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage115Areas

/-! The coordinate refinements of stage 116 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage116Coordinates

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

def initial : Box := [((35073/200000),(145047/250000)),
    ((113933/1000000),(32/125)),
    ((546713/1000000),(789871/1000000)),
    ((105567/250000),(72521/125000)),
    ((113933/1000000),(44519/125000)),
    ((85773/125000),(198277/200000)),
    ((206933/1000000),(248653/500000)),
    ((124783/500000),(487201/1000000)),
    ((101799/125000),(1)),
    ((137583/1000000),(10647/40000)),
    ((509651/1000000),(954809/1000000)),
    ((584931/1000000),(426947/500000)),
    ((42249/125000),(375227/500000)),
    ((748621/1000000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage115Coordinates.final = initial := by decide +kernel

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

def factor17 : Polynomial := [((-4402325669/6250000000),[4,13]),
    ((-1991424331/6250000000),[2,13]),
    ((4402325669/6250000000),[12]),
    ((1991424331/6250000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (4402325669/6250000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (4402325669/6250000000)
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

def factor18 : Polynomial := [((-307219382003/500000000000),[]),
    ((-204280617997/500000000000),[2]),
    ((307219382003/500000000000),[3,4]),
    ((-307219382003/500000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (204280617997/500000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (204280617997/500000000000)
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
    ((-314121/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage115Areas.bound448 S ht hs'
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

def cuts0 : List Cut := [⟨0,0,true,(43843/250000)⟩,
    ⟨1,1,true,(7123/62500)⟩,
    ⟨2,7,false,(30449/62500)⟩,
    ⟨3,4,true,(7123/62500)⟩,
    ⟨4,7,true,(249579/1000000)⟩,
    ⟨5,9,true,(137593/1000000)⟩,
    ⟨6,6,true,(25871/125000)⟩,
    ⟨7,2,false,(789867/1000000)⟩]

def state0 : Box := [((43843/250000),(145047/250000)),
    ((7123/62500),(32/125)),
    ((546713/1000000),(789867/1000000)),
    ((105567/250000),(72521/125000)),
    ((7123/62500),(44519/125000)),
    ((85773/125000),(198277/200000)),
    ((25871/125000),(248653/500000)),
    ((249579/1000000),(30449/62500)),
    ((101799/125000),(1)),
    ((137593/1000000),(10647/40000)),
    ((509651/1000000),(954809/1000000)),
    ((584931/1000000),(426947/500000)),
    ((42249/125000),(375227/500000)),
    ((748621/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(814513/1000000)⟩,
    ⟨8,6,false,(124303/250000)⟩,
    ⟨9,10,false,(954549/1000000)⟩,
    ⟨10,11,true,(117031/200000)⟩,
    ⟨10,12,false,(750171/1000000)⟩,
    ⟨11,5,false,(123899/125000)⟩,
    ⟨12,11,false,(853821/1000000)⟩,
    ⟨12,12,true,(84537/250000)⟩]

def state1 : Box := [((43843/250000),(145047/250000)),
    ((7123/62500),(32/125)),
    ((546713/1000000),(789867/1000000)),
    ((105567/250000),(72521/125000)),
    ((7123/62500),(44519/125000)),
    ((85773/125000),(123899/125000)),
    ((25871/125000),(124303/250000)),
    ((249579/1000000),(30449/62500)),
    ((814513/1000000),(1)),
    ((137593/1000000),(10647/40000)),
    ((509651/1000000),(954549/1000000)),
    ((117031/200000),(853821/1000000)),
    ((84537/250000),(750171/1000000)),
    ((748621/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(72521/125000)⟩,
    ⟨14,2,true,(27341/50000)⟩,
    ⟨14,5,true,(171549/250000)⟩,
    ⟨15,3,false,(580151/1000000)⟩,
    ⟨15,4,false,(356103/1000000)⟩,
    ⟨16,2,false,(789859/1000000)⟩,
    ⟨17,13,true,(187307/250000)⟩,
    ⟨18,10,true,(510407/1000000)⟩]

def state2 : Box := [((43843/250000),(72521/125000)),
    ((7123/62500),(32/125)),
    ((27341/50000),(789859/1000000)),
    ((105567/250000),(580151/1000000)),
    ((7123/62500),(356103/1000000)),
    ((171549/250000),(123899/125000)),
    ((25871/125000),(124303/250000)),
    ((249579/1000000),(30449/62500)),
    ((814513/1000000),(1)),
    ((137593/1000000),(10647/40000)),
    ((510407/1000000),(954549/1000000)),
    ((117031/200000),(853821/1000000)),
    ((84537/250000),(750171/1000000)),
    ((187307/250000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(422461/1000000)⟩,
    ⟨19,9,false,(133017/500000)⟩,
    ⟨0,0,true,(87689/500000)⟩,
    ⟨1,1,true,(28499/250000)⟩,
    ⟨2,7,false,(97433/200000)⟩,
    ⟨3,4,true,(28499/250000)⟩,
    ⟨4,7,true,(24959/100000)⟩,
    ⟨5,9,true,(137601/1000000)⟩]

def state3 : Box := [((87689/500000),(72521/125000)),
    ((28499/250000),(32/125)),
    ((27341/50000),(789859/1000000)),
    ((422461/1000000),(580151/1000000)),
    ((28499/250000),(356103/1000000)),
    ((171549/250000),(123899/125000)),
    ((25871/125000),(124303/250000)),
    ((24959/100000),(97433/200000)),
    ((814513/1000000),(1)),
    ((137601/1000000),(133017/500000)),
    ((510407/1000000),(954549/1000000)),
    ((117031/200000),(853821/1000000)),
    ((84537/250000),(750171/1000000)),
    ((187307/250000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(51749/250000)⟩,
    ⟨7,2,false,(157971/200000)⟩,
    ⟨7,8,true,(50913/62500)⟩,
    ⟨8,6,false,(497137/1000000)⟩,
    ⟨9,10,false,(954261/1000000)⟩,
    ⟨10,11,true,(585557/1000000)⟩,
    ⟨10,12,false,(149951/200000)⟩,
    ⟨11,5,false,(990603/1000000)⟩]

def state4 : Box := [((87689/500000),(72521/125000)),
    ((28499/250000),(32/125)),
    ((27341/50000),(157971/200000)),
    ((422461/1000000),(580151/1000000)),
    ((28499/250000),(356103/1000000)),
    ((171549/250000),(990603/1000000)),
    ((51749/250000),(497137/1000000)),
    ((24959/100000),(97433/200000)),
    ((50913/62500),(1)),
    ((137601/1000000),(133017/500000)),
    ((510407/1000000),(954261/1000000)),
    ((585557/1000000),(853821/1000000)),
    ((84537/250000),(149951/200000)),
    ((187307/250000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(853719/1000000)⟩,
    ⟨12,12,true,(338393/1000000)⟩,
    ⟨13,0,false,(580151/1000000)⟩,
    ⟨14,2,true,(109429/200000)⟩,
    ⟨14,5,true,(343103/500000)⟩,
    ⟨15,3,false,(290069/500000)⟩,
    ⟨15,4,false,(22243/62500)⟩,
    ⟨16,2,false,(789849/1000000)⟩]

def state5 : Box := [((87689/500000),(580151/1000000)),
    ((28499/250000),(32/125)),
    ((109429/200000),(789849/1000000)),
    ((422461/1000000),(290069/500000)),
    ((28499/250000),(22243/62500)),
    ((343103/500000),(990603/1000000)),
    ((51749/250000),(497137/1000000)),
    ((24959/100000),(97433/200000)),
    ((50913/62500),(1)),
    ((137601/1000000),(133017/500000)),
    ((510407/1000000),(954261/1000000)),
    ((585557/1000000),(853719/1000000)),
    ((338393/1000000),(149951/200000)),
    ((187307/250000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,13,true,(374789/500000)⟩,
    ⟨18,10,true,(510573/1000000)⟩,
    ⟨19,3,true,(422493/1000000)⟩,
    ⟨19,9,false,(13301/50000)⟩,
    ⟨0,0,true,(87691/500000)⟩,
    ⟨1,1,true,(114079/1000000)⟩,
    ⟨2,7,false,(487149/1000000)⟩,
    ⟨3,4,true,(114079/1000000)⟩]

def state6 : Box := [((87691/500000),(580151/1000000)),
    ((114079/1000000),(32/125)),
    ((109429/200000),(789849/1000000)),
    ((422493/1000000),(290069/500000)),
    ((114079/1000000),(22243/62500)),
    ((343103/500000),(990603/1000000)),
    ((51749/250000),(497137/1000000)),
    ((24959/100000),(487149/1000000)),
    ((50913/62500),(1)),
    ((137601/1000000),(13301/50000)),
    ((510573/1000000),(954261/1000000)),
    ((585557/1000000),(853719/1000000)),
    ((338393/1000000),(149951/200000)),
    ((374789/500000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(249599/1000000)⟩,
    ⟨5,9,true,(6881/50000)⟩,
    ⟨6,6,true,(207079/1000000)⟩,
    ⟨7,2,false,(9873/12500)⟩,
    ⟨7,8,true,(814877/1000000)⟩,
    ⟨8,6,false,(99389/200000)⟩,
    ⟨9,10,false,(953769/1000000)⟩,
    ⟨10,11,true,(117183/200000)⟩]

def state7 : Box := [((87691/500000),(580151/1000000)),
    ((114079/1000000),(32/125)),
    ((109429/200000),(9873/12500)),
    ((422493/1000000),(290069/500000)),
    ((114079/1000000),(22243/62500)),
    ((343103/500000),(990603/1000000)),
    ((207079/1000000),(99389/200000)),
    ((249599/1000000),(487149/1000000)),
    ((814877/1000000),(1)),
    ((6881/50000),(13301/50000)),
    ((510573/1000000),(953769/1000000)),
    ((117183/200000),(853719/1000000)),
    ((338393/1000000),(149951/200000)),
    ((374789/500000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(74927/100000)⟩,
    ⟨11,5,false,(990143/1000000)⟩,
    ⟨12,11,false,(213397/250000)⟩,
    ⟨12,12,true,(33867/100000)⟩,
    ⟨13,0,false,(290069/500000)⟩,
    ⟨14,2,true,(547399/1000000)⟩,
    ⟨14,5,true,(686219/1000000)⟩,
    ⟨15,3,false,(290049/500000)⟩]

def state8 : Box := [((87691/500000),(290069/500000)),
    ((114079/1000000),(32/125)),
    ((547399/1000000),(9873/12500)),
    ((422493/1000000),(290049/500000)),
    ((114079/1000000),(22243/62500)),
    ((686219/1000000),(990143/1000000)),
    ((207079/1000000),(99389/200000)),
    ((249599/1000000),(487149/1000000)),
    ((814877/1000000),(1)),
    ((6881/50000),(13301/50000)),
    ((510573/1000000),(953769/1000000)),
    ((117183/200000),(213397/250000)),
    ((33867/100000),(74927/100000)),
    ((374789/500000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,false,(88963/250000)⟩,
    ⟨16,2,false,(789821/1000000)⟩,
    ⟨17,13,true,(374907/500000)⟩,
    ⟨18,10,true,(51073/100000)⟩,
    ⟨19,3,true,(422571/1000000)⟩,
    ⟨19,9,false,(53197/200000)⟩,
    ⟨0,0,true,(43849/250000)⟩,
    ⟨1,1,true,(22829/200000)⟩]

def state9 : Box := [((43849/250000),(290069/500000)),
    ((22829/200000),(32/125)),
    ((547399/1000000),(789821/1000000)),
    ((422571/1000000),(290049/500000)),
    ((114079/1000000),(88963/250000)),
    ((686219/1000000),(990143/1000000)),
    ((207079/1000000),(99389/200000)),
    ((249599/1000000),(487149/1000000)),
    ((814877/1000000),(1)),
    ((6881/50000),(53197/200000)),
    ((51073/100000),(953769/1000000)),
    ((117183/200000),(213397/250000)),
    ((33867/100000),(74927/100000)),
    ((374907/500000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(48713/100000)⟩,
    ⟨3,4,true,(22829/200000)⟩,
    ⟨4,7,true,(249623/1000000)⟩,
    ⟨5,9,true,(137639/1000000)⟩,
    ⟨6,6,true,(41429/200000)⟩,
    ⟨7,2,false,(197453/250000)⟩,
    ⟨7,8,true,(12736/15625)⟩,
    ⟨8,6,false,(496769/1000000)⟩]

def state10 : Box := [((43849/250000),(290069/500000)),
    ((22829/200000),(32/125)),
    ((547399/1000000),(197453/250000)),
    ((422571/1000000),(290049/500000)),
    ((22829/200000),(88963/250000)),
    ((686219/1000000),(990143/1000000)),
    ((41429/200000),(496769/1000000)),
    ((249623/1000000),(48713/100000)),
    ((12736/15625),(1)),
    ((137639/1000000),(53197/200000)),
    ((51073/100000),(953769/1000000)),
    ((117183/200000),(213397/250000)),
    ((33867/100000),(74927/100000)),
    ((374907/500000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(953299/1000000)⟩,
    ⟨10,11,true,(117261/200000)⟩,
    ⟨10,12,false,(29951/40000)⟩,
    ⟨11,5,false,(197979/200000)⟩,
    ⟨12,11,false,(426729/500000)⟩,
    ⟨12,12,true,(84737/250000)⟩,
    ⟨13,0,false,(290049/500000)⟩,
    ⟨14,2,true,(34221/62500)⟩]

def state11 : Box := [((43849/250000),(290049/500000)),
    ((22829/200000),(32/125)),
    ((34221/62500),(197453/250000)),
    ((422571/1000000),(290049/500000)),
    ((22829/200000),(88963/250000)),
    ((686219/1000000),(197979/200000)),
    ((41429/200000),(496769/1000000)),
    ((249623/1000000),(48713/100000)),
    ((12736/15625),(1)),
    ((137639/1000000),(53197/200000)),
    ((51073/100000),(953299/1000000)),
    ((117261/200000),(426729/500000)),
    ((84737/250000),(29951/40000)),
    ((374907/500000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,5,true,(171561/250000)⟩,
    ⟨15,3,false,(580067/1000000)⟩,
    ⟨15,4,false,(71153/200000)⟩,
    ⟨16,2,false,(789797/1000000)⟩,
    ⟨17,13,true,(375047/500000)⟩,
    ⟨18,10,true,(255447/500000)⟩,
    ⟨19,3,true,(52831/125000)⟩,
    ⟨19,9,false,(8311/31250)⟩]

def state12 : Box := [((43849/250000),(290049/500000)),
    ((22829/200000),(32/125)),
    ((34221/62500),(789797/1000000)),
    ((52831/125000),(580067/1000000)),
    ((22829/200000),(71153/200000)),
    ((171561/250000),(197979/200000)),
    ((41429/200000),(496769/1000000)),
    ((249623/1000000),(48713/100000)),
    ((12736/15625),(1)),
    ((137639/1000000),(8311/31250)),
    ((255447/500000),(953299/1000000)),
    ((117261/200000),(426729/500000)),
    ((84737/250000),(29951/40000)),
    ((375047/500000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(175407/1000000)⟩,
    ⟨1,1,true,(57091/500000)⟩,
    ⟨2,7,false,(121773/250000)⟩,
    ⟨3,4,true,(57091/500000)⟩,
    ⟨4,7,true,(49929/200000)⟩,
    ⟨5,9,true,(34413/250000)⟩,
    ⟨6,6,true,(103591/500000)⟩,
    ⟨7,2,false,(789791/1000000)⟩]

def state13 : Box := [((175407/1000000),(290049/500000)),
    ((57091/500000),(32/125)),
    ((34221/62500),(789791/1000000)),
    ((52831/125000),(580067/1000000)),
    ((57091/500000),(71153/200000)),
    ((171561/250000),(197979/200000)),
    ((103591/500000),(496769/1000000)),
    ((49929/200000),(121773/250000)),
    ((12736/15625),(1)),
    ((34413/250000),(8311/31250)),
    ((255447/500000),(953299/1000000)),
    ((117261/200000),(426729/500000)),
    ((84737/250000),(29951/40000)),
    ((375047/500000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(815233/1000000)⟩,
    ⟨8,6,false,(248331/500000)⟩,
    ⟨9,10,false,(47649/50000)⟩,
    ⟨10,11,true,(586623/1000000)⟩,
    ⟨10,12,false,(74839/100000)⟩,
    ⟨11,5,false,(494789/500000)⟩,
    ⟨12,11,false,(853361/1000000)⟩,
    ⟨12,12,true,(169579/500000)⟩]

def state14 : Box := [((175407/1000000),(290049/500000)),
    ((57091/500000),(32/125)),
    ((34221/62500),(789791/1000000)),
    ((52831/125000),(580067/1000000)),
    ((57091/500000),(71153/200000)),
    ((171561/250000),(494789/500000)),
    ((103591/500000),(248331/500000)),
    ((49929/200000),(121773/250000)),
    ((815233/1000000),(1)),
    ((34413/250000),(8311/31250)),
    ((255447/500000),(47649/50000)),
    ((586623/1000000),(853361/1000000)),
    ((169579/500000),(74839/100000)),
    ((375047/500000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,0,false,(580067/1000000)⟩,
    ⟨14,2,true,(8558/15625)⟩,
    ⟨14,5,true,(343131/500000)⟩,
    ⟨15,3,false,(11601/20000)⟩,
    ⟨15,4,false,(2223/6250)⟩,
    ⟨16,2,false,(789783/1000000)⟩,
    ⟨17,13,true,(30013/40000)⟩,
    ⟨18,10,true,(63877/125000)⟩]

def state15 : Box := [((175407/1000000),(580067/1000000)),
    ((57091/500000),(32/125)),
    ((8558/15625),(789783/1000000)),
    ((52831/125000),(11601/20000)),
    ((57091/500000),(2223/6250)),
    ((343131/500000),(494789/500000)),
    ((103591/500000),(248331/500000)),
    ((49929/200000),(121773/250000)),
    ((815233/1000000),(1)),
    ((34413/250000),(8311/31250)),
    ((63877/125000),(47649/50000)),
    ((586623/1000000),(853361/1000000)),
    ((169579/500000),(74839/100000)),
    ((30013/40000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(52837/125000)⟩,
    ⟨19,9,false,(265933/1000000)⟩,
    ⟨0,0,true,(43853/250000)⟩,
    ⟨1,1,true,(114227/1000000)⟩,
    ⟨2,7,false,(60883/125000)⟩,
    ⟨3,4,true,(114227/1000000)⟩,
    ⟨4,7,true,(124829/500000)⟩,
    ⟨5,9,true,(2151/15625)⟩]

def state16 : Box := [((43853/250000),(580067/1000000)),
    ((114227/1000000),(32/125)),
    ((8558/15625),(789783/1000000)),
    ((52837/125000),(11601/20000)),
    ((114227/1000000),(2223/6250)),
    ((343131/500000),(494789/500000)),
    ((103591/500000),(248331/500000)),
    ((124829/500000),(60883/125000)),
    ((815233/1000000),(1)),
    ((2151/15625),(265933/1000000)),
    ((63877/125000),(47649/50000)),
    ((586623/1000000),(853361/1000000)),
    ((169579/500000),(74839/100000)),
    ((30013/40000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(207227/1000000)⟩,
    ⟨7,2,false,(789777/1000000)⟩,
    ⟨7,8,true,(163077/200000)⟩,
    ⟨8,6,false,(496547/1000000)⟩,
    ⟨9,10,false,(952663/1000000)⟩,
    ⟨10,11,true,(293447/500000)⟩,
    ⟨10,12,false,(187011/250000)⟩,
    ⟨11,5,false,(989307/1000000)⟩]

def state17 : Box := [((43853/250000),(580067/1000000)),
    ((114227/1000000),(32/125)),
    ((8558/15625),(789777/1000000)),
    ((52837/125000),(11601/20000)),
    ((114227/1000000),(2223/6250)),
    ((343131/500000),(989307/1000000)),
    ((207227/1000000),(496547/1000000)),
    ((124829/500000),(60883/125000)),
    ((163077/200000),(1)),
    ((2151/15625),(265933/1000000)),
    ((63877/125000),(952663/1000000)),
    ((293447/500000),(853361/1000000)),
    ((169579/500000),(187011/250000)),
    ((30013/40000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(85327/100000)⟩,
    ⟨12,12,true,(6787/20000)⟩,
    ⟨13,0,false,(11601/20000)⟩,
    ⟨14,2,true,(273931/500000)⟩,
    ⟨14,5,true,(343137/500000)⟩,
    ⟨15,3,false,(145007/250000)⟩,
    ⟨15,4,false,(177813/500000)⟩,
    ⟨16,2,false,(394883/500000)⟩]

def state18 : Box := [((43853/250000),(11601/20000)),
    ((114227/1000000),(32/125)),
    ((273931/500000),(394883/500000)),
    ((52837/125000),(145007/250000)),
    ((114227/1000000),(177813/500000)),
    ((343137/500000),(989307/1000000)),
    ((207227/1000000),(496547/1000000)),
    ((124829/500000),(60883/125000)),
    ((163077/200000),(1)),
    ((2151/15625),(265933/1000000)),
    ((63877/125000),(952663/1000000)),
    ((293447/500000),(85327/100000)),
    ((6787/20000),(187011/250000)),
    ((30013/40000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,13,true,(150103/200000)⟩,
    ⟨18,10,true,(511127/1000000)⟩,
    ⟨19,3,true,(422743/1000000)⟩,
    ⟨19,9,false,(33239/125000)⟩]

def state19 : Box := [((43853/250000),(11601/20000)),
    ((114227/1000000),(32/125)),
    ((273931/500000),(394883/500000)),
    ((422743/1000000),(145007/250000)),
    ((114227/1000000),(177813/500000)),
    ((343137/500000),(989307/1000000)),
    ((207227/1000000),(496547/1000000)),
    ((124829/500000),(60883/125000)),
    ((163077/200000),(1)),
    ((2151/15625),(33239/125000)),
    ((511127/1000000),(952663/1000000)),
    ((293447/500000),(85327/100000)),
    ((6787/20000),(187011/250000)),
    ((150103/200000),(1))]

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
  have hstart := intersectBoxes_sound hstart (Stage115Coordinates.final_holds S ht hs')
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage116Coordinates
