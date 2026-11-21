module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context8
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage20Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage20Areas

/-! The coordinate refinements of stage 21 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage21Coordinates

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

def initial : Box := [((783/3125),(57949/125000)),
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

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage20Coordinates.final = initial := by decide +kernel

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

def factor4 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (7,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor14 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor14.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor15.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor18 : Polynomial := [((70580789757/200000000000),[4,5]),
    ((134019210243/200000000000),[3,4]),
    ((134019210243/200000000000),[5]),
    ((-134019210243/200000000000),[]),
    ((-1023/1000),[5,10]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea false (Bracket.eval W (3,5,8)) ≤ (70580789757/200000000000) := by
    let p : Polynomial := [((1),[11]),
    ((1),[5,10]),
    ((-1),[5]),
    ((-1),[3,10])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (70580789757/200000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 9) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (3,4,5)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (3,4,5)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor19 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-80603/250000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage20Areas.bound806 S ht hs'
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
    factor19]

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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,1,true,(133639/1000000)⟩,
    ⟨1,0,true,(252913/1000000)⟩,
    ⟨2,4,true,(33523/250000)⟩,
    ⟨3,7,false,(333561/1000000)⟩,
    ⟨4,6,true,(354293/1000000)⟩,
    ⟨5,2,false,(149109/200000)⟩,
    ⟨5,8,true,(889619/1000000)⟩,
    ⟨6,2,true,(290613/500000)⟩]

def state0 : Box := [((252913/1000000),(57949/125000)),
    ((133639/1000000),(32/125)),
    ((290613/500000),(149109/200000)),
    ((427451/1000000),(572441/1000000)),
    ((33523/250000),(351393/1000000)),
    ((177337/250000),(473231/500000)),
    ((354293/1000000),(253389/500000)),
    ((209529/1000000),(333561/1000000)),
    ((889619/1000000),(1)),
    ((103477/500000),(70963/200000)),
    ((110811/200000),(171381/200000)),
    ((164331/250000),(820693/1000000)),
    ((401339/1000000),(648609/1000000)),
    ((800391/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨6,6,false,(96447/200000)⟩,
    ⟨7,10,true,(283851/500000)⟩,
    ⟨8,10,false,(20513/25000)⟩,
    ⟨9,10,true,(618119/1000000)⟩,
    ⟨9,11,true,(138921/200000)⟩,
    ⟨9,12,false,(593291/1000000)⟩,
    ⟨10,5,false,(905503/1000000)⟩,
    ⟨11,4,false,(4512/15625)⟩]

def state1 : Box := [((252913/1000000),(57949/125000)),
    ((133639/1000000),(32/125)),
    ((290613/500000),(149109/200000)),
    ((427451/1000000),(572441/1000000)),
    ((33523/250000),(4512/15625)),
    ((177337/250000),(905503/1000000)),
    ((354293/1000000),(96447/200000)),
    ((209529/1000000),(333561/1000000)),
    ((889619/1000000),(1)),
    ((103477/500000),(70963/200000)),
    ((618119/1000000),(20513/25000)),
    ((138921/200000),(820693/1000000)),
    ((401339/1000000),(593291/1000000)),
    ((800391/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨11,11,false,(398737/500000)⟩,
    ⟨11,12,true,(87723/200000)⟩,
    ⟨11,13,true,(112801/125000)⟩,
    ⟨12,10,true,(64039/100000)⟩,
    ⟨13,2,true,(299283/500000)⟩,
    ⟨13,5,true,(72699/100000)⟩,
    ⟨14,3,false,(285197/500000)⟩,
    ⟨15,3,true,(214691/500000)⟩]

def state2 : Box := [((252913/1000000),(57949/125000)),
    ((133639/1000000),(32/125)),
    ((299283/500000),(149109/200000)),
    ((214691/500000),(285197/500000)),
    ((33523/250000),(4512/15625)),
    ((72699/100000),(905503/1000000)),
    ((354293/1000000),(96447/200000)),
    ((209529/1000000),(333561/1000000)),
    ((889619/1000000),(1)),
    ((103477/500000),(70963/200000)),
    ((64039/100000),(20513/25000)),
    ((138921/200000),(398737/500000)),
    ((87723/200000),(593291/1000000)),
    ((112801/125000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨16,2,false,(46507/62500)⟩,
    ⟨16,3,true,(438623/1000000)⟩,
    ⟨16,9,false,(13549/40000)⟩,
    ⟨17,0,false,(102973/250000)⟩,
    ⟨17,7,true,(110927/500000)⟩,
    ⟨18,10,true,(133449/200000)⟩,
    ⟨19,0,true,(137487/500000)⟩,
    ⟨19,9,true,(262401/1000000)⟩]

def state3 : Box := [((137487/500000),(102973/250000)),
    ((133639/1000000),(32/125)),
    ((299283/500000),(46507/62500)),
    ((438623/1000000),(285197/500000)),
    ((33523/250000),(4512/15625)),
    ((72699/100000),(905503/1000000)),
    ((354293/1000000),(96447/200000)),
    ((110927/500000),(333561/1000000)),
    ((889619/1000000),(1)),
    ((262401/1000000),(13549/40000)),
    ((133449/200000),(20513/25000)),
    ((138921/200000),(398737/500000)),
    ((87723/200000),(593291/1000000)),
    ((112801/125000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨0,1,true,(29499/200000)⟩,
    ⟨2,4,true,(29499/200000)⟩,
    ⟨3,0,true,(292621/1000000)⟩,
    ⟨3,7,false,(29297/100000)⟩,
    ⟨4,1,false,(62341/250000)⟩,
    ⟨4,6,true,(81741/200000)⟩,
    ⟨5,2,false,(349023/500000)⟩,
    ⟨5,3,true,(49407/100000)⟩]

def state4 : Box := [((292621/1000000),(102973/250000)),
    ((29499/200000),(62341/250000)),
    ((299283/500000),(349023/500000)),
    ((49407/100000),(285197/500000)),
    ((29499/200000),(4512/15625)),
    ((72699/100000),(905503/1000000)),
    ((81741/200000),(96447/200000)),
    ((110927/500000),(29297/100000)),
    ((889619/1000000),(1)),
    ((262401/1000000),(13549/40000)),
    ((133449/200000),(20513/25000)),
    ((138921/200000),(398737/500000)),
    ((87723/200000),(593291/1000000)),
    ((112801/125000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨5,8,true,(236571/250000)⟩,
    ⟨6,2,true,(67737/100000)⟩,
    ⟨6,5,true,(856651/1000000)⟩,
    ⟨6,6,false,(84863/200000)⟩,
    ⟨6,7,false,(30263/125000)⟩,
    ⟨7,10,true,(10509/15625)⟩,
    ⟨7,11,true,(354837/500000)⟩,
    ⟨8,3,true,(497169/1000000)⟩]

def state5 : Box := [((292621/1000000),(102973/250000)),
    ((29499/200000),(62341/250000)),
    ((67737/100000),(349023/500000)),
    ((497169/1000000),(285197/500000)),
    ((29499/200000),(4512/15625)),
    ((856651/1000000),(905503/1000000)),
    ((81741/200000),(84863/200000)),
    ((110927/500000),(30263/125000)),
    ((236571/250000),(1)),
    ((262401/1000000),(13549/40000)),
    ((10509/15625),(20513/25000)),
    ((354837/500000),(398737/500000)),
    ((87723/200000),(593291/1000000)),
    ((112801/125000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨8,9,false,(323613/1000000)⟩,
    ⟨8,10,false,(14753/20000)⟩]

def state6 : Box := [((292621/1000000),(102973/250000)),
    ((29499/200000),(62341/250000)),
    ((67737/100000),(349023/500000)),
    ((497169/1000000),(285197/500000)),
    ((29499/200000),(4512/15625)),
    ((856651/1000000),(905503/1000000)),
    ((81741/200000),(84863/200000)),
    ((110927/500000),(30263/125000)),
    ((236571/250000),(1)),
    ((262401/1000000),(323613/1000000)),
    ((10509/15625),(14753/20000)),
    ((354837/500000),(398737/500000)),
    ((87723/200000),(593291/1000000)),
    ((112801/125000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def final : Box := state6

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds initial phys := by
  have hs := Context8.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hc : Context8.given.all (Context8.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage20Coordinates.final_holds S ht hs')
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
  exact h7

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : False := by
  have hs := Context8.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor9.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor9_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage21Coordinates
