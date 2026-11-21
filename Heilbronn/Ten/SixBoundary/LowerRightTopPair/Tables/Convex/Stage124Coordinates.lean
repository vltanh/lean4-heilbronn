module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage123Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage123Areas

/-! The coordinate refinements of stage 124 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage124Coordinates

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

def initial : Box := [((176253/1000000),(555179/1000000)),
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

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage123Coordinates.final = initial := by decide +kernel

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

def factor16 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor17 : Polynomial := [((-86115932997/125000000000),[4,13]),
    ((-41759067003/125000000000),[2,13]),
    ((86115932997/125000000000),[12]),
    ((41759067003/125000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (86115932997/125000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (86115932997/125000000000)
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

def factor18 : Polynomial := [((-64426696501/100000000000),[]),
    ((-37873303499/100000000000),[2]),
    ((64426696501/100000000000),[3,4]),
    ((-64426696501/100000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (37873303499/100000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (37873303499/100000000000)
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

def factor19 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279137/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage123Areas.bound566 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor20 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-154547/500000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage123Areas.bound447 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor21 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-9961/31250),[])]

theorem factor21_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor21.eval phys := by
  norm_num [factor21,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage123Areas.bound610 S ht hs'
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
    factor21]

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
    factor20_nonneg S ht hbox hs,
    factor21_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(176357/1000000)⟩,
    ⟨1,1,true,(7539/62500)⟩,
    ⟨2,7,false,(29553/62500)⟩,
    ⟨3,4,true,(7539/62500)⟩,
    ⟨4,7,true,(251451/1000000)⟩,
    ⟨5,9,true,(139411/1000000)⟩,
    ⟨6,6,true,(26703/125000)⟩,
    ⟨7,2,false,(787621/1000000)⟩]

def state0 : Box := [((176357/1000000),(555179/1000000)),
    ((7539/62500),(32/125)),
    ((17879/31250),(787621/1000000)),
    ((54421/125000),(288653/500000)),
    ((7539/62500),(85697/250000)),
    ((85993/125000),(947347/1000000)),
    ((26703/125000),(241067/500000)),
    ((251451/1000000),(29553/62500)),
    ((208571/250000),(1)),
    ((139411/1000000),(130651/500000)),
    ((537677/1000000),(228257/250000)),
    ((628867/1000000),(52417/62500)),
    ((92629/250000),(174099/250000)),
    ((393551/500000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(167309/200000)⟩,
    ⟨8,6,false,(480397/1000000)⟩,
    ⟨9,10,false,(227127/250000)⟩,
    ⟨10,10,true,(542627/1000000)⟩,
    ⟨10,11,true,(63423/100000)⟩,
    ⟨10,12,false,(172403/250000)⟩,
    ⟨11,5,false,(942273/1000000)⟩,
    ⟨12,11,false,(104569/125000)⟩]

def state1 : Box := [((176357/1000000),(555179/1000000)),
    ((7539/62500),(32/125)),
    ((17879/31250),(787621/1000000)),
    ((54421/125000),(288653/500000)),
    ((7539/62500),(85697/250000)),
    ((85993/125000),(942273/1000000)),
    ((26703/125000),(480397/1000000)),
    ((251451/1000000),(29553/62500)),
    ((167309/200000),(1)),
    ((139411/1000000),(130651/500000)),
    ((542627/1000000),(227127/250000)),
    ((63423/100000),(104569/125000)),
    ((92629/250000),(172403/250000)),
    ((393551/500000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨12,12,true,(187441/500000)⟩,
    ⟨13,2,true,(575209/1000000)⟩,
    ⟨13,5,true,(688153/1000000)⟩,
    ⟨14,3,false,(576973/1000000)⟩,
    ⟨14,4,false,(85291/250000)⟩,
    ⟨15,2,false,(787459/1000000)⟩,
    ⟨17,13,true,(795259/1000000)⟩,
    ⟨18,10,true,(136577/250000)⟩]

def state2 : Box := [((176357/1000000),(555179/1000000)),
    ((7539/62500),(32/125)),
    ((575209/1000000),(787459/1000000)),
    ((54421/125000),(576973/1000000)),
    ((7539/62500),(85291/250000)),
    ((688153/1000000),(942273/1000000)),
    ((26703/125000),(480397/1000000)),
    ((251451/1000000),(29553/62500)),
    ((167309/200000),(1)),
    ((139411/1000000),(130651/500000)),
    ((136577/250000),(227127/250000)),
    ((63423/100000),(104569/125000)),
    ((187441/500000),(172403/250000)),
    ((795259/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,0,true,(35331/200000)⟩,
    ⟨20,0,false,(549753/1000000)⟩,
    ⟨21,3,true,(220133/500000)⟩,
    ⟨21,9,false,(258221/1000000)⟩,
    ⟨1,1,true,(12147/100000)⟩,
    ⟨2,7,false,(46983/100000)⟩,
    ⟨3,4,true,(12147/100000)⟩,
    ⟨4,7,true,(251763/1000000)⟩]

def state3 : Box := [((35331/200000),(549753/1000000)),
    ((12147/100000),(32/125)),
    ((575209/1000000),(787459/1000000)),
    ((220133/500000),(576973/1000000)),
    ((12147/100000),(85291/250000)),
    ((688153/1000000),(942273/1000000)),
    ((26703/125000),(480397/1000000)),
    ((251763/1000000),(46983/100000)),
    ((167309/200000),(1)),
    ((139411/1000000),(258221/1000000)),
    ((136577/250000),(227127/250000)),
    ((63423/100000),(104569/125000)),
    ((187441/500000),(172403/250000)),
    ((795259/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,9,true,(139641/1000000)⟩,
    ⟨6,6,true,(21447/100000)⟩,
    ⟨7,2,false,(787347/1000000)⟩,
    ⟨7,8,true,(209801/250000)⟩,
    ⟨8,6,false,(478281/1000000)⟩,
    ⟨9,10,false,(902607/1000000)⟩,
    ⟨10,10,true,(35259/62500)⟩,
    ⟨10,11,true,(128869/200000)⟩]

def state4 : Box := [((35331/200000),(549753/1000000)),
    ((12147/100000),(32/125)),
    ((575209/1000000),(787347/1000000)),
    ((220133/500000),(576973/1000000)),
    ((12147/100000),(85291/250000)),
    ((688153/1000000),(942273/1000000)),
    ((21447/100000),(478281/1000000)),
    ((251763/1000000),(46983/100000)),
    ((209801/250000),(1)),
    ((139641/1000000),(258221/1000000)),
    ((35259/62500),(902607/1000000)),
    ((128869/200000),(104569/125000)),
    ((187441/500000),(172403/250000)),
    ((795259/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨10,12,false,(678077/1000000)⟩,
    ⟨11,5,false,(931289/1000000)⟩,
    ⟨12,11,false,(832917/1000000)⟩,
    ⟨12,12,true,(382959/1000000)⟩,
    ⟨13,2,true,(581993/1000000)⟩,
    ⟨13,5,true,(86049/125000)⟩,
    ⟨14,3,false,(288283/500000)⟩,
    ⟨14,4,false,(335399/1000000)⟩]

def state5 : Box := [((35331/200000),(549753/1000000)),
    ((12147/100000),(32/125)),
    ((581993/1000000),(787347/1000000)),
    ((220133/500000),(288283/500000)),
    ((12147/100000),(335399/1000000)),
    ((86049/125000),(931289/1000000)),
    ((21447/100000),(478281/1000000)),
    ((251763/1000000),(46983/100000)),
    ((209801/250000),(1)),
    ((139641/1000000),(258221/1000000)),
    ((35259/62500),(902607/1000000)),
    ((128869/200000),(832917/1000000)),
    ((382959/1000000),(678077/1000000)),
    ((795259/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨15,2,false,(787149/1000000)⟩,
    ⟨17,13,true,(160739/200000)⟩,
    ⟨19,0,true,(35359/200000)⟩,
    ⟨20,0,false,(269307/500000)⟩,
    ⟨21,3,true,(221511/500000)⟩,
    ⟨21,9,false,(128907/500000)⟩,
    ⟨1,1,true,(123261/1000000)⟩,
    ⟨2,7,false,(231883/500000)⟩]

def state6 : Box := [((35359/200000),(269307/500000)),
    ((123261/1000000),(32/125)),
    ((581993/1000000),(787149/1000000)),
    ((221511/500000),(288283/500000)),
    ((12147/100000),(335399/1000000)),
    ((86049/125000),(931289/1000000)),
    ((21447/100000),(478281/1000000)),
    ((251763/1000000),(231883/500000)),
    ((209801/250000),(1)),
    ((139641/1000000),(128907/500000)),
    ((35259/62500),(902607/1000000)),
    ((128869/200000),(832917/1000000)),
    ((382959/1000000),(678077/1000000)),
    ((160739/200000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨3,4,true,(123261/1000000)⟩,
    ⟨4,7,true,(31503/125000)⟩,
    ⟨5,9,true,(140083/1000000)⟩,
    ⟨6,6,true,(216261/1000000)⟩,
    ⟨7,2,false,(393467/500000)⟩,
    ⟨7,8,true,(211213/250000)⟩,
    ⟨8,6,false,(237057/500000)⟩,
    ⟨9,10,false,(89269/100000)⟩]

def state7 : Box := [((35359/200000),(269307/500000)),
    ((123261/1000000),(32/125)),
    ((581993/1000000),(393467/500000)),
    ((221511/500000),(288283/500000)),
    ((123261/1000000),(335399/1000000)),
    ((86049/125000),(931289/1000000)),
    ((216261/1000000),(237057/500000)),
    ((31503/125000),(231883/500000)),
    ((211213/250000),(1)),
    ((140083/1000000),(128907/500000)),
    ((35259/62500),(89269/100000)),
    ((128869/200000),(832917/1000000)),
    ((382959/1000000),(678077/1000000)),
    ((160739/200000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,10,true,(590817/1000000)⟩,
    ⟨10,11,true,(328233/500000)⟩,
    ⟨10,12,false,(662207/1000000)⟩,
    ⟨11,5,false,(183379/200000)⟩,
    ⟨12,11,false,(827441/1000000)⟩,
    ⟨12,12,true,(49247/125000)⟩,
    ⟨13,2,true,(591129/1000000)⟩,
    ⟨13,5,true,(344377/500000)⟩]

def state8 : Box := [((35359/200000),(269307/500000)),
    ((123261/1000000),(32/125)),
    ((591129/1000000),(393467/500000)),
    ((221511/500000),(288283/500000)),
    ((123261/1000000),(335399/1000000)),
    ((344377/500000),(183379/200000)),
    ((216261/1000000),(237057/500000)),
    ((31503/125000),(231883/500000)),
    ((211213/250000),(1)),
    ((140083/1000000),(128907/500000)),
    ((590817/1000000),(89269/100000)),
    ((328233/500000),(827441/1000000)),
    ((49247/125000),(662207/1000000)),
    ((160739/200000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨14,3,false,(575701/1000000)⟩,
    ⟨14,4,false,(332111/1000000)⟩,
    ⟨15,2,false,(786511/1000000)⟩,
    ⟨17,13,true,(811887/1000000)⟩,
    ⟨19,0,true,(177093/1000000)⟩,
    ⟨20,0,false,(261951/500000)⟩,
    ⟨21,3,true,(223443/500000)⟩,
    ⟨21,9,false,(256949/1000000)⟩]

def state9 : Box := [((177093/1000000),(261951/500000)),
    ((123261/1000000),(32/125)),
    ((591129/1000000),(786511/1000000)),
    ((223443/500000),(575701/1000000)),
    ((123261/1000000),(332111/1000000)),
    ((344377/500000),(183379/200000)),
    ((216261/1000000),(237057/500000)),
    ((31503/125000),(231883/500000)),
    ((211213/250000),(1)),
    ((140083/1000000),(256949/1000000)),
    ((590817/1000000),(89269/100000)),
    ((328233/500000),(827441/1000000)),
    ((49247/125000),(662207/1000000)),
    ((811887/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨1,1,true,(125709/1000000)⟩,
    ⟨2,7,false,(455461/1000000)⟩,
    ⟨3,4,true,(125709/1000000)⟩,
    ⟨4,7,true,(126273/500000)⟩,
    ⟨5,9,true,(70369/500000)⟩,
    ⟨6,6,true,(218709/1000000)⟩,
    ⟨7,2,false,(786189/1000000)⟩,
    ⟨7,8,true,(6821/8000)⟩]

def state10 : Box := [((177093/1000000),(261951/500000)),
    ((125709/1000000),(32/125)),
    ((591129/1000000),(786189/1000000)),
    ((223443/500000),(575701/1000000)),
    ((125709/1000000),(332111/1000000)),
    ((344377/500000),(183379/200000)),
    ((218709/1000000),(237057/500000)),
    ((126273/500000),(455461/1000000)),
    ((6821/8000),(1)),
    ((70369/500000),(256949/1000000)),
    ((590817/1000000),(89269/100000)),
    ((328233/500000),(827441/1000000)),
    ((49247/125000),(662207/1000000)),
    ((811887/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨8,6,false,(93643/200000)⟩,
    ⟨9,10,false,(879419/1000000)⟩,
    ⟨10,10,true,(19467/31250)⟩,
    ⟨10,11,true,(672969/1000000)⟩,
    ⟨10,12,false,(19999/31250)⟩,
    ⟨11,5,false,(180169/200000)⟩,
    ⟨12,11,false,(409579/500000)⟩,
    ⟨12,12,true,(82017/200000)⟩]

def state11 : Box := [((177093/1000000),(261951/500000)),
    ((125709/1000000),(32/125)),
    ((591129/1000000),(786189/1000000)),
    ((223443/500000),(575701/1000000)),
    ((125709/1000000),(332111/1000000)),
    ((344377/500000),(180169/200000)),
    ((218709/1000000),(93643/200000)),
    ((126273/500000),(455461/1000000)),
    ((6821/8000),(1)),
    ((70369/500000),(256949/1000000)),
    ((19467/31250),(879419/1000000)),
    ((672969/1000000),(409579/500000)),
    ((82017/200000),(19999/31250)),
    ((811887/1000000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨12,13,true,(424403/500000)⟩,
    ⟨13,2,true,(601661/1000000)⟩,
    ⟨13,5,true,(344703/500000)⟩,
    ⟨14,3,false,(574513/1000000)⟩,
    ⟨14,4,false,(65489/200000)⟩,
    ⟨15,2,false,(196401/250000)⟩,
    ⟨19,0,true,(88751/500000)⟩,
    ⟨20,0,false,(253699/500000)⟩]

def state12 : Box := [((88751/500000),(253699/500000)),
    ((125709/1000000),(32/125)),
    ((601661/1000000),(196401/250000)),
    ((223443/500000),(574513/1000000)),
    ((125709/1000000),(65489/200000)),
    ((344703/500000),(180169/200000)),
    ((218709/1000000),(93643/200000)),
    ((126273/500000),(455461/1000000)),
    ((6821/8000),(1)),
    ((70369/500000),(256949/1000000)),
    ((19467/31250),(879419/1000000)),
    ((672969/1000000),(409579/500000)),
    ((82017/200000),(19999/31250)),
    ((424403/500000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨21,3,true,(451209/1000000)⟩,
    ⟨21,9,false,(255761/1000000)⟩,
    ⟨1,1,true,(128569/1000000)⟩,
    ⟨2,7,false,(445823/1000000)⟩,
    ⟨3,4,true,(128569/1000000)⟩,
    ⟨4,7,true,(31661/125000)⟩,
    ⟨5,9,true,(17693/125000)⟩,
    ⟨6,6,true,(221569/1000000)⟩]

def state13 : Box := [((88751/500000),(253699/500000)),
    ((128569/1000000),(32/125)),
    ((601661/1000000),(196401/250000)),
    ((451209/1000000),(574513/1000000)),
    ((128569/1000000),(65489/200000)),
    ((344703/500000),(180169/200000)),
    ((221569/1000000),(93643/200000)),
    ((31661/125000),(445823/1000000)),
    ((6821/8000),(1)),
    ((17693/125000),(255761/1000000)),
    ((19467/31250),(879419/1000000)),
    ((672969/1000000),(409579/500000)),
    ((82017/200000),(19999/31250)),
    ((424403/500000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,2,false,(157041/200000)⟩,
    ⟨7,8,true,(215419/250000)⟩,
    ⟨8,6,false,(92239/200000)⟩,
    ⟨9,10,false,(172807/200000)⟩,
    ⟨10,10,true,(343989/500000)⟩,
    ⟨10,11,true,(700497/1000000)⟩,
    ⟨10,12,false,(75041/125000)⟩,
    ⟨11,5,false,(844071/1000000)⟩]

def state14 : Box := [((88751/500000),(253699/500000)),
    ((128569/1000000),(32/125)),
    ((601661/1000000),(157041/200000)),
    ((451209/1000000),(574513/1000000)),
    ((128569/1000000),(65489/200000)),
    ((344703/500000),(844071/1000000)),
    ((221569/1000000),(92239/200000)),
    ((31661/125000),(445823/1000000)),
    ((215419/250000),(1)),
    ((17693/125000),(255761/1000000)),
    ((343989/500000),(172807/200000)),
    ((700497/1000000),(409579/500000)),
    ((82017/200000),(75041/125000)),
    ((424403/500000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨12,4,false,(144907/500000)⟩,
    ⟨12,11,false,(401433/500000)⟩,
    ⟨12,12,true,(439083/1000000)⟩,
    ⟨12,13,true,(91367/100000)⟩,
    ⟨13,2,true,(64213/100000)⟩,
    ⟨13,5,true,(69027/100000)⟩,
    ⟨14,3,false,(143279/250000)⟩,
    ⟨15,2,false,(784509/1000000)⟩]

def state15 : Box := [((88751/500000),(253699/500000)),
    ((128569/1000000),(32/125)),
    ((64213/100000),(784509/1000000)),
    ((451209/1000000),(143279/250000)),
    ((128569/1000000),(144907/500000)),
    ((69027/100000),(844071/1000000)),
    ((221569/1000000),(92239/200000)),
    ((31661/125000),(445823/1000000)),
    ((215419/250000),(1)),
    ((17693/125000),(255761/1000000)),
    ((343989/500000),(172807/200000)),
    ((700497/1000000),(401433/500000)),
    ((439083/1000000),(75041/125000)),
    ((91367/100000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨16,0,false,(244739/500000)⟩,
    ⟨19,0,true,(88991/500000)⟩,
    ⟨20,0,false,(18003/40000)⟩,
    ⟨21,3,true,(57537/125000)⟩,
    ⟨21,9,false,(63591/250000)⟩,
    ⟨1,1,true,(6981/50000)⟩,
    ⟨2,7,false,(413821/1000000)⟩,
    ⟨3,4,true,(6981/50000)⟩]

def state16 : Box := [((88991/500000),(18003/40000)),
    ((6981/50000),(32/125)),
    ((64213/100000),(784509/1000000)),
    ((57537/125000),(143279/250000)),
    ((6981/50000),(144907/500000)),
    ((69027/100000),(844071/1000000)),
    ((221569/1000000),(92239/200000)),
    ((31661/125000),(413821/1000000)),
    ((215419/250000),(1)),
    ((17693/125000),(63591/250000)),
    ((343989/500000),(172807/200000)),
    ((700497/1000000),(401433/500000)),
    ((439083/1000000),(75041/125000)),
    ((91367/100000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨4,7,true,(7943/31250)⟩,
    ⟨5,9,true,(14421/100000)⟩,
    ⟨6,6,true,(11631/50000)⟩,
    ⟨7,2,false,(78317/100000)⟩,
    ⟨7,8,true,(894449/1000000)⟩,
    ⟨8,6,false,(437153/1000000)⟩,
    ⟨9,10,false,(83971/100000)⟩,
    ⟨10,3,false,(263199/500000)⟩]

def state17 : Box := [((88991/500000),(18003/40000)),
    ((6981/50000),(32/125)),
    ((64213/100000),(78317/100000)),
    ((57537/125000),(263199/500000)),
    ((6981/50000),(144907/500000)),
    ((69027/100000),(844071/1000000)),
    ((11631/50000),(437153/1000000)),
    ((7943/31250),(413821/1000000)),
    ((894449/1000000),(1)),
    ((14421/100000),(63591/250000)),
    ((343989/500000),(83971/100000)),
    ((700497/1000000),(401433/500000)),
    ((439083/1000000),(75041/125000)),
    ((91367/100000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨10,10,true,(781299/1000000)⟩,
    ⟨10,11,true,(755653/1000000)⟩,
    ⟨10,12,false,(516387/1000000)⟩,
    ⟨11,5,false,(157031/200000)⟩]

def state18 : Box := [((88991/500000),(18003/40000)),
    ((6981/50000),(32/125)),
    ((64213/100000),(78317/100000)),
    ((57537/125000),(263199/500000)),
    ((6981/50000),(144907/500000)),
    ((69027/100000),(157031/200000)),
    ((11631/50000),(437153/1000000)),
    ((7943/31250),(413821/1000000)),
    ((894449/1000000),(1)),
    ((14421/100000),(63591/250000)),
    ((781299/1000000),(83971/100000)),
    ((755653/1000000),(401433/500000)),
    ((439083/1000000),(516387/1000000)),
    ((91367/100000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def final : Box := state18

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds initial phys := by
  have hs := Context34.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hc : Context34.given.all (Context34.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage123Coordinates.final_holds S ht hs')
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
  exact h19

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : False := by
  have hs := Context34.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor12.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor12_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage124Coordinates
