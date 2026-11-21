module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context54
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage145Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage145Areas

/-! The coordinate refinements of stage 146 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Coordinates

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

def initial : Box := [((3197/25000),(62151/100000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((305231/1000000),(556689/1000000)),
    ((2761/12500),(261217/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(377529/1000000)),
    ((116941/200000),(1)),
    ((82073/100000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage145Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor2.eval phys := by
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[8,11]),
    ((-1),[0,8]),
    ((-1),[9,10]),
    ((1),[0,10]),
    ((-13857/20000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,7,8)) (sg := true)
    (ps := [6,
    9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor7.eval phys := by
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor14 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor15 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-378419/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage145Areas.bound3360 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-163193/500000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage145Areas.bound3170 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-16821/50000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage145Areas.bound3243 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor18 : Polynomial := [((1),[10,13]),
    ((-1),[9,10]),
    ((-1),[8,13]),
    ((-1),[11,12]),
    ((1),[8,11]),
    ((1),[9,12]),
    ((-166509/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage145Areas.bound3032 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)] at hv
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
    factor18]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨15,0,false,(546193/1000000)⟩,
    ⟨16,3,true,(425617/1000000)⟩,
    ⟨16,9,false,(11291/31250)⟩,
    ⟨17,7,false,(462403/1000000)⟩,
    ⟨18,12,false,(202269/250000)⟩,
    ⟨9,4,false,(257131/500000)⟩,
    ⟨9,10,true,(296187/500000)⟩,
    ⟨10,12,true,(21523/50000)⟩]

def state0 : Box := [((3197/25000),(546193/1000000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((425617/1000000),(343849/500000)),
    ((26659/250000),(257131/500000)),
    ((324991/500000),(1)),
    ((305231/1000000),(556689/1000000)),
    ((2761/12500),(462403/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(11291/31250)),
    ((296187/500000),(1)),
    ((82073/100000),(1)),
    ((21523/50000),(202269/250000)),
    ((156151/250000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨10,13,true,(652471/1000000)⟩,
    ⟨11,5,false,(998337/1000000)⟩,
    ⟨13,2,true,(271453/500000)⟩,
    ⟨15,0,false,(54453/100000)⟩,
    ⟨16,3,true,(85227/200000)⟩,
    ⟨17,7,false,(230833/500000)⟩,
    ⟨1,1,true,(2671/25000)⟩,
    ⟨2,4,true,(2671/25000)⟩]

def state1 : Box := [((3197/25000),(54453/100000)),
    ((2671/25000),(349/1000)),
    ((271453/500000),(6671/8000)),
    ((85227/200000),(343849/500000)),
    ((2671/25000),(257131/500000)),
    ((324991/500000),(998337/1000000)),
    ((305231/1000000),(556689/1000000)),
    ((2761/12500),(230833/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(11291/31250)),
    ((296187/500000),(1)),
    ((82073/100000),(1)),
    ((21523/50000),(202269/250000)),
    ((652471/1000000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨5,9,true,(31979/250000)⟩,
    ⟨6,6,true,(76771/250000)⟩,
    ⟨7,2,false,(104233/125000)⟩,
    ⟨7,8,true,(381581/500000)⟩,
    ⟨8,6,false,(556219/1000000)⟩,
    ⟨9,3,false,(343813/500000)⟩,
    ⟨9,4,false,(513823/1000000)⟩,
    ⟨9,10,true,(593017/1000000)⟩]

def state2 : Box := [((3197/25000),(54453/100000)),
    ((2671/25000),(349/1000)),
    ((271453/500000),(104233/125000)),
    ((85227/200000),(343813/500000)),
    ((2671/25000),(513823/1000000)),
    ((324991/500000),(998337/1000000)),
    ((76771/250000),(556219/1000000)),
    ((2761/12500),(230833/500000)),
    ((381581/500000),(1)),
    ((31979/250000),(11291/31250)),
    ((593017/1000000),(1)),
    ((82073/100000),(1)),
    ((21523/50000),(202269/250000)),
    ((652471/1000000),(8959/10000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨10,12,true,(430919/1000000)⟩,
    ⟨10,13,true,(65293/100000)⟩,
    ⟨11,5,false,(31193/31250)⟩,
    ⟨12,13,false,(223969/250000)⟩,
    ⟨13,2,true,(271497/500000)⟩,
    ⟨13,5,true,(64999/100000)⟩,
    ⟨14,2,false,(833843/1000000)⟩,
    ⟨15,0,false,(544351/1000000)⟩]

def state3 : Box := [((3197/25000),(544351/1000000)),
    ((2671/25000),(349/1000)),
    ((271497/500000),(833843/1000000)),
    ((85227/200000),(343813/500000)),
    ((2671/25000),(513823/1000000)),
    ((64999/100000),(31193/31250)),
    ((76771/250000),(556219/1000000)),
    ((2761/12500),(230833/500000)),
    ((381581/500000),(1)),
    ((31979/250000),(11291/31250)),
    ((593017/1000000),(1)),
    ((82073/100000),(1)),
    ((430919/1000000),(202269/250000)),
    ((65293/100000),(223969/250000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨16,3,true,(106589/250000)⟩,
    ⟨16,9,false,(9031/25000)⟩,
    ⟨17,7,false,(115343/250000)⟩,
    ⟨18,12,false,(202267/250000)⟩,
    ⟨0,0,true,(63961/500000)⟩,
    ⟨1,1,true,(21373/200000)⟩,
    ⟨2,4,true,(21373/200000)⟩,
    ⟨3,7,true,(110459/500000)⟩]

def state4 : Box := [((63961/500000),(544351/1000000)),
    ((21373/200000),(349/1000)),
    ((271497/500000),(833843/1000000)),
    ((106589/250000),(343813/500000)),
    ((21373/200000),(513823/1000000)),
    ((64999/100000),(31193/31250)),
    ((76771/250000),(556219/1000000)),
    ((110459/500000),(115343/250000)),
    ((381581/500000),(1)),
    ((31979/250000),(9031/25000)),
    ((593017/1000000),(1)),
    ((82073/100000),(1)),
    ((430919/1000000),(202267/250000)),
    ((65293/100000),(223969/250000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨4,11,true,(410383/500000)⟩,
    ⟨5,9,true,(63963/500000)⟩,
    ⟨6,6,true,(4801/15625)⟩,
    ⟨7,2,false,(10423/12500)⟩,
    ⟨7,8,true,(763263/1000000)⟩,
    ⟨8,6,false,(139031/250000)⟩,
    ⟨9,3,false,(343809/500000)⟩,
    ⟨9,4,false,(128409/250000)⟩]

def state5 : Box := [((63961/500000),(544351/1000000)),
    ((21373/200000),(349/1000)),
    ((271497/500000),(10423/12500)),
    ((106589/250000),(343809/500000)),
    ((21373/200000),(128409/250000)),
    ((64999/100000),(31193/31250)),
    ((4801/15625),(139031/250000)),
    ((110459/500000),(115343/250000)),
    ((763263/1000000),(1)),
    ((63963/500000),(9031/25000)),
    ((593017/1000000),(1)),
    ((410383/500000),(1)),
    ((430919/1000000),(202267/250000)),
    ((65293/100000),(223969/250000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨9,10,true,(593229/1000000)⟩,
    ⟨10,12,true,(215551/500000)⟩,
    ⟨10,13,true,(130623/200000)⟩,
    ⟨11,5,false,(99807/100000)⟩,
    ⟨12,13,false,(895873/1000000)⟩,
    ⟨13,2,true,(135763/250000)⟩,
    ⟨13,5,true,(650009/1000000)⟩,
    ⟨14,2,false,(416919/500000)⟩]

def state6 : Box := [((63961/500000),(544351/1000000)),
    ((21373/200000),(349/1000)),
    ((135763/250000),(416919/500000)),
    ((106589/250000),(343809/500000)),
    ((21373/200000),(128409/250000)),
    ((650009/1000000),(99807/100000)),
    ((4801/15625),(139031/250000)),
    ((110459/500000),(115343/250000)),
    ((763263/1000000),(1)),
    ((63963/500000),(9031/25000)),
    ((593229/1000000),(1)),
    ((410383/500000),(1)),
    ((215551/500000),(202267/250000)),
    ((130623/200000),(895873/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨15,0,false,(544243/1000000)⟩,
    ⟨16,3,true,(213209/500000)⟩,
    ⟨16,9,false,(22577/62500)⟩,
    ⟨17,7,false,(461281/1000000)⟩,
    ⟨18,12,false,(404533/500000)⟩,
    ⟨0,0,true,(127927/1000000)⟩,
    ⟨1,1,true,(53439/500000)⟩,
    ⟨2,4,true,(53439/500000)⟩]

def state7 : Box := [((127927/1000000),(544243/1000000)),
    ((53439/500000),(349/1000)),
    ((135763/250000),(416919/500000)),
    ((213209/500000),(343809/500000)),
    ((53439/500000),(128409/250000)),
    ((650009/1000000),(99807/100000)),
    ((4801/15625),(139031/250000)),
    ((110459/500000),(461281/1000000)),
    ((763263/1000000),(1)),
    ((63963/500000),(22577/62500)),
    ((593229/1000000),(1)),
    ((410383/500000),(1)),
    ((215551/500000),(404533/500000)),
    ((130623/200000),(895873/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨3,7,true,(110463/500000)⟩,
    ⟨4,11,true,(102597/125000)⟩,
    ⟨5,9,true,(12793/100000)⟩,
    ⟨6,6,true,(12293/40000)⟩,
    ⟨7,2,false,(208459/250000)⟩,
    ⟨7,8,true,(152663/200000)⟩,
    ⟨8,6,false,(139021/250000)⟩,
    ⟨9,3,false,(687613/1000000)⟩]

def state8 : Box := [((127927/1000000),(544243/1000000)),
    ((53439/500000),(349/1000)),
    ((135763/250000),(208459/250000)),
    ((213209/500000),(687613/1000000)),
    ((53439/500000),(128409/250000)),
    ((650009/1000000),(99807/100000)),
    ((12293/40000),(139021/250000)),
    ((110463/500000),(461281/1000000)),
    ((152663/200000),(1)),
    ((12793/100000),(22577/62500)),
    ((593229/1000000),(1)),
    ((102597/125000),(1)),
    ((215551/500000),(404533/500000)),
    ((130623/200000),(895873/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨9,4,false,(32099/62500)⟩,
    ⟨9,10,true,(296647/500000)⟩,
    ⟨10,12,true,(26947/62500)⟩,
    ⟨10,13,true,(40823/62500)⟩,
    ⟨11,5,false,(24951/25000)⟩,
    ⟨12,13,false,(895871/1000000)⟩,
    ⟨13,2,true,(135767/250000)⟩,
    ⟨13,5,true,(162503/250000)⟩]

def state9 : Box := [((127927/1000000),(544243/1000000)),
    ((53439/500000),(349/1000)),
    ((135767/250000),(208459/250000)),
    ((213209/500000),(687613/1000000)),
    ((53439/500000),(32099/62500)),
    ((162503/250000),(24951/25000)),
    ((12293/40000),(139021/250000)),
    ((110463/500000),(461281/1000000)),
    ((152663/200000),(1)),
    ((12793/100000),(22577/62500)),
    ((296647/500000),(1)),
    ((102597/125000),(1)),
    ((26947/62500),(404533/500000)),
    ((40823/62500),(895871/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨14,2,false,(166767/200000)⟩,
    ⟨15,0,false,(544211/1000000)⟩,
    ⟨16,3,true,(426441/1000000)⟩,
    ⟨16,9,false,(361227/1000000)⟩,
    ⟨17,7,false,(7207/15625)⟩,
    ⟨18,12,false,(161813/200000)⟩,
    ⟨0,0,true,(12793/100000)⟩,
    ⟨1,1,true,(106883/1000000)⟩]

def state10 : Box := [((12793/100000),(544211/1000000)),
    ((106883/1000000),(349/1000)),
    ((135767/250000),(166767/200000)),
    ((426441/1000000),(687613/1000000)),
    ((53439/500000),(32099/62500)),
    ((162503/250000),(24951/25000)),
    ((12293/40000),(139021/250000)),
    ((110463/500000),(7207/15625)),
    ((152663/200000),(1)),
    ((12793/100000),(361227/1000000)),
    ((296647/500000),(1)),
    ((102597/125000),(1)),
    ((26947/62500),(161813/200000)),
    ((40823/62500),(895871/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨2,4,true,(106883/1000000)⟩,
    ⟨3,7,true,(22093/100000)⟩,
    ⟨4,11,true,(41039/50000)⟩,
    ⟨5,9,true,(127931/1000000)⟩,
    ⟨6,6,true,(61469/200000)⟩,
    ⟨7,8,true,(763331/1000000)⟩,
    ⟨8,6,false,(69509/125000)⟩,
    ⟨9,3,false,(687611/1000000)⟩]

def state11 : Box := [((12793/100000),(544211/1000000)),
    ((106883/1000000),(349/1000)),
    ((135767/250000),(166767/200000)),
    ((426441/1000000),(687611/1000000)),
    ((106883/1000000),(32099/62500)),
    ((162503/250000),(24951/25000)),
    ((61469/200000),(69509/125000)),
    ((22093/100000),(7207/15625)),
    ((763331/1000000),(1)),
    ((127931/1000000),(361227/1000000)),
    ((296647/500000),(1)),
    ((41039/50000),(1)),
    ((26947/62500),(161813/200000)),
    ((40823/62500),(895871/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨9,4,false,(128391/250000)⟩,
    ⟨9,10,true,(593319/1000000)⟩,
    ⟨10,12,true,(107793/250000)⟩,
    ⟨10,13,true,(163297/250000)⟩,
    ⟨11,5,false,(998029/1000000)⟩,
    ⟨13,2,true,(271537/500000)⟩,
    ⟨13,5,true,(650013/1000000)⟩,
    ⟨14,2,false,(416917/500000)⟩]

def state12 : Box := [((12793/100000),(544211/1000000)),
    ((106883/1000000),(349/1000)),
    ((271537/500000),(416917/500000)),
    ((426441/1000000),(687611/1000000)),
    ((106883/1000000),(128391/250000)),
    ((650013/1000000),(998029/1000000)),
    ((61469/200000),(69509/125000)),
    ((22093/100000),(7207/15625)),
    ((763331/1000000),(1)),
    ((127931/1000000),(361227/1000000)),
    ((593319/1000000),(1)),
    ((41039/50000),(1)),
    ((107793/250000),(161813/200000)),
    ((163297/250000),(895871/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨15,0,false,(544199/1000000)⟩,
    ⟨16,3,true,(426449/1000000)⟩,
    ⟨16,9,false,(14449/40000)⟩,
    ⟨17,7,false,(230619/500000)⟩]

def state13 : Box := [((12793/100000),(544199/1000000)),
    ((106883/1000000),(349/1000)),
    ((271537/500000),(416917/500000)),
    ((426449/1000000),(687611/1000000)),
    ((106883/1000000),(128391/250000)),
    ((650013/1000000),(998029/1000000)),
    ((61469/200000),(69509/125000)),
    ((22093/100000),(230619/500000)),
    ((763331/1000000),(1)),
    ((127931/1000000),(14449/40000)),
    ((593319/1000000),(1)),
    ((41039/50000),(1)),
    ((107793/250000),(161813/200000)),
    ((163297/250000),(895871/1000000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def final : Box := state13

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds initial phys := by
  have hs := Context54.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hc : Context54.given.all (Context54.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage145Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds final phys := by
  have hs := Context54.facts_hold S ht hgiven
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
  exact h14

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Coordinates
