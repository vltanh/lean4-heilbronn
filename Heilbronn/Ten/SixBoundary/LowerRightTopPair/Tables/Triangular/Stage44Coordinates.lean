module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Areas

/-! The coordinate refinements of stage 44 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Coordinates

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

def initial : Box := [((3197/25000),(405829/1000000)),
    ((26659/250000),(348471/1000000)),
    ((120979/200000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((173249/250000),(1)),
    ((80519/250000),(479201/1000000)),
    ((156903/500000),(502233/1000000)),
    ((203399/250000),(1)),
    ((3197/25000),(226159/500000)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage43Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor1.eval phys := by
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-13857/20000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-279/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor14 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor15 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-147827/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage43Areas.bound2255 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1301151/1000000),[]),
    ((-1),[3,10])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage43Areas.bound2303 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hv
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
    factor16]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨2,0,false,(405827/1000000)⟩,
    ⟨6,1,false,(174233/500000)⟩,
    ⟨8,8,true,(1017/1250)⟩,
    ⟨15,12,false,(3197/4000)⟩,
    ⟨16,3,false,(662903/1000000)⟩,
    ⟨16,11,true,(1507/2000)⟩,
    ⟨5,4,false,(372747/1000000)⟩,
    ⟨7,12,false,(798561/1000000)⟩]

def state0 : Box := [((3197/25000),(405827/1000000)),
    ((26659/250000),(174233/500000)),
    ((120979/200000),(6671/8000)),
    ((416403/1000000),(662903/1000000)),
    ((26659/250000),(372747/1000000)),
    ((173249/250000),(1)),
    ((80519/250000),(479201/1000000)),
    ((156903/500000),(502233/1000000)),
    ((1017/1250),(1)),
    ((3197/25000),(226159/500000)),
    ((399743/500000),(1)),
    ((1507/2000),(1)),
    ((425347/1000000),(798561/1000000)),
    ((127343/200000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨8,2,false,(12909/15625)⟩,
    ⟨8,8,true,(410703/500000)⟩,
    ⟨8,9,false,(427523/1000000)⟩,
    ⟨9,5,true,(698787/1000000)⟩,
    ⟨9,6,false,(236959/500000)⟩,
    ⟨9,7,false,(248797/500000)⟩,
    ⟨10,13,true,(130419/200000)⟩,
    ⟨11,5,false,(499109/500000)⟩]

def state1 : Box := [((3197/25000),(405827/1000000)),
    ((26659/250000),(174233/500000)),
    ((120979/200000),(12909/15625)),
    ((416403/1000000),(662903/1000000)),
    ((26659/250000),(372747/1000000)),
    ((698787/1000000),(499109/500000)),
    ((80519/250000),(236959/500000)),
    ((156903/500000),(248797/500000)),
    ((410703/500000),(1)),
    ((3197/25000),(427523/1000000)),
    ((399743/500000),(1)),
    ((1507/2000),(1)),
    ((425347/1000000),(798561/1000000)),
    ((130419/200000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨15,12,false,(388229/500000)⟩,
    ⟨0,0,true,(129249/1000000)⟩,
    ⟨1,1,true,(107023/1000000)⟩,
    ⟨2,0,false,(49873/125000)⟩,
    ⟨2,7,true,(157367/500000)⟩,
    ⟨3,4,true,(107023/1000000)⟩,
    ⟨4,9,true,(64659/500000)⟩,
    ⟨5,4,false,(18631/50000)⟩]

def state2 : Box := [((129249/1000000),(49873/125000)),
    ((107023/1000000),(174233/500000)),
    ((120979/200000),(12909/15625)),
    ((416403/1000000),(662903/1000000)),
    ((107023/1000000),(18631/50000)),
    ((698787/1000000),(499109/500000)),
    ((80519/250000),(236959/500000)),
    ((157367/500000),(248797/500000)),
    ((410703/500000),(1)),
    ((64659/500000),(427523/1000000)),
    ((399743/500000),(1)),
    ((1507/2000),(1)),
    ((425347/1000000),(388229/500000)),
    ((130419/200000),(8959/10000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨5,10,true,(799873/1000000)⟩,
    ⟨6,1,false,(340199/1000000)⟩,
    ⟨6,6,true,(322657/1000000)⟩,
    ⟨8,2,false,(206427/250000)⟩,
    ⟨8,8,true,(822263/1000000)⟩,
    ⟨9,2,true,(607303/1000000)⟩,
    ⟨9,5,true,(175369/250000)⟩,
    ⟨9,6,false,(2361/5000)⟩]

def state3 : Box := [((129249/1000000),(49873/125000)),
    ((107023/1000000),(340199/1000000)),
    ((607303/1000000),(206427/250000)),
    ((416403/1000000),(662903/1000000)),
    ((107023/1000000),(18631/50000)),
    ((175369/250000),(499109/500000)),
    ((322657/1000000),(2361/5000)),
    ((157367/500000),(248797/500000)),
    ((822263/1000000),(1)),
    ((64659/500000),(427523/1000000)),
    ((799873/1000000),(1)),
    ((1507/2000),(1)),
    ((425347/1000000),(388229/500000)),
    ((130419/200000),(8959/10000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,7,false,(3097/6250)⟩,
    ⟨10,12,true,(85133/200000)⟩,
    ⟨10,13,true,(333321/500000)⟩,
    ⟨11,5,false,(998169/1000000)⟩,
    ⟨12,13,false,(447927/500000)⟩,
    ⟨13,3,true,(52073/125000)⟩,
    ⟨14,9,false,(2663/6250)⟩,
    ⟨15,12,false,(776331/1000000)⟩]

def state4 : Box := [((129249/1000000),(49873/125000)),
    ((107023/1000000),(340199/1000000)),
    ((607303/1000000),(206427/250000)),
    ((52073/125000),(662903/1000000)),
    ((107023/1000000),(18631/50000)),
    ((175369/250000),(998169/1000000)),
    ((322657/1000000),(2361/5000)),
    ((157367/500000),(3097/6250)),
    ((822263/1000000),(1)),
    ((64659/500000),(2663/6250)),
    ((799873/1000000),(1)),
    ((1507/2000),(1)),
    ((85133/200000),(776331/1000000)),
    ((333321/500000),(447927/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨16,3,false,(662757/1000000)⟩,
    ⟨16,11,true,(753827/1000000)⟩,
    ⟨0,0,true,(129403/1000000)⟩,
    ⟨1,1,true,(13381/125000)⟩,
    ⟨2,0,false,(395821/1000000)⟩,
    ⟨2,7,true,(315063/1000000)⟩,
    ⟨3,4,true,(13381/125000)⟩,
    ⟨4,9,true,(129407/1000000)⟩]

def state5 : Box := [((129403/1000000),(395821/1000000)),
    ((13381/125000),(340199/1000000)),
    ((607303/1000000),(206427/250000)),
    ((52073/125000),(662757/1000000)),
    ((13381/125000),(18631/50000)),
    ((175369/250000),(998169/1000000)),
    ((322657/1000000),(2361/5000)),
    ((315063/1000000),(3097/6250)),
    ((822263/1000000),(1)),
    ((129407/1000000),(2663/6250)),
    ((799873/1000000),(1)),
    ((753827/1000000),(1)),
    ((85133/200000),(776331/1000000)),
    ((333321/500000),(447927/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨5,4,false,(372497/1000000)⟩,
    ⟨5,10,true,(399949/500000)⟩,
    ⟨6,1,false,(168659/500000)⟩,
    ⟨6,6,true,(161457/500000)⟩,
    ⟨8,2,false,(825631/1000000)⟩,
    ⟨8,8,true,(412151/500000)⟩,
    ⟨8,9,false,(212967/500000)⟩,
    ⟨9,2,true,(607991/1000000)⟩]

def state6 : Box := [((129403/1000000),(395821/1000000)),
    ((13381/125000),(168659/500000)),
    ((607991/1000000),(825631/1000000)),
    ((52073/125000),(662757/1000000)),
    ((13381/125000),(372497/1000000)),
    ((175369/250000),(998169/1000000)),
    ((161457/500000),(2361/5000)),
    ((315063/1000000),(3097/6250)),
    ((412151/500000),(1)),
    ((129407/1000000),(212967/500000)),
    ((399949/500000),(1)),
    ((753827/1000000),(1)),
    ((85133/200000),(776331/1000000)),
    ((333321/500000),(447927/500000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨9,5,true,(351217/500000)⟩,
    ⟨9,6,false,(235929/500000)⟩,
    ⟨9,7,false,(495133/1000000)⟩,
    ⟨10,12,true,(85171/200000)⟩,
    ⟨10,13,true,(166717/250000)⟩,
    ⟨11,5,false,(997927/1000000)⟩,
    ⟨12,13,false,(223963/250000)⟩,
    ⟨13,3,true,(83319/200000)⟩]

def state7 : Box := [((129403/1000000),(395821/1000000)),
    ((13381/125000),(168659/500000)),
    ((607991/1000000),(825631/1000000)),
    ((83319/200000),(662757/1000000)),
    ((13381/125000),(372497/1000000)),
    ((351217/500000),(997927/1000000)),
    ((161457/500000),(235929/500000)),
    ((315063/1000000),(495133/1000000)),
    ((412151/500000),(1)),
    ((129407/1000000),(212967/500000)),
    ((399949/500000),(1)),
    ((753827/1000000),(1)),
    ((85171/200000),(776331/1000000)),
    ((166717/250000),(223963/250000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨14,9,false,(212759/500000)⟩,
    ⟨15,12,false,(776033/1000000)⟩,
    ⟨16,3,false,(662747/1000000)⟩,
    ⟨16,11,true,(94231/125000)⟩,
    ⟨0,0,true,(129421/1000000)⟩,
    ⟨1,1,true,(2677/25000)⟩,
    ⟨2,0,false,(98809/250000)⟩,
    ⟨2,7,true,(315153/1000000)⟩]

def state8 : Box := [((129421/1000000),(98809/250000)),
    ((2677/25000),(168659/500000)),
    ((607991/1000000),(825631/1000000)),
    ((83319/200000),(662747/1000000)),
    ((13381/125000),(372497/1000000)),
    ((351217/500000),(997927/1000000)),
    ((161457/500000),(235929/500000)),
    ((315153/1000000),(495133/1000000)),
    ((412151/500000),(1)),
    ((129407/1000000),(212759/500000)),
    ((399949/500000),(1)),
    ((94231/125000),(1)),
    ((85171/200000),(776033/1000000)),
    ((166717/250000),(223963/250000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨3,4,true,(2677/25000)⟩,
    ⟨4,9,true,(129427/1000000)⟩,
    ⟨5,4,false,(372479/1000000)⟩,
    ⟨5,10,true,(79993/100000)⟩,
    ⟨6,1,false,(336673/1000000)⟩,
    ⟨6,6,true,(161517/500000)⟩,
    ⟨8,2,false,(825621/1000000)⟩,
    ⟨8,8,true,(82487/100000)⟩]

def state9 : Box := [((129421/1000000),(98809/250000)),
    ((2677/25000),(336673/1000000)),
    ((607991/1000000),(825621/1000000)),
    ((83319/200000),(662747/1000000)),
    ((2677/25000),(372479/1000000)),
    ((351217/500000),(997927/1000000)),
    ((161517/500000),(235929/500000)),
    ((315153/1000000),(495133/1000000)),
    ((82487/100000),(1)),
    ((129427/1000000),(212759/500000)),
    ((79993/100000),(1)),
    ((94231/125000),(1)),
    ((85171/200000),(776033/1000000)),
    ((166717/250000),(223963/250000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨8,9,false,(106377/250000)⟩,
    ⟨9,2,true,(152087/250000)⟩,
    ⟨9,5,true,(702757/1000000)⟩,
    ⟨9,6,false,(471691/1000000)⟩,
    ⟨9,7,false,(247417/500000)⟩,
    ⟨10,12,true,(42589/100000)⟩,
    ⟨10,13,true,(16677/25000)⟩,
    ⟨11,5,false,(997907/1000000)⟩]

def state10 : Box := [((129421/1000000),(98809/250000)),
    ((2677/25000),(336673/1000000)),
    ((152087/250000),(825621/1000000)),
    ((83319/200000),(662747/1000000)),
    ((2677/25000),(372479/1000000)),
    ((702757/1000000),(997907/1000000)),
    ((161517/500000),(471691/1000000)),
    ((315153/1000000),(247417/500000)),
    ((82487/100000),(1)),
    ((129427/1000000),(106377/250000)),
    ((79993/100000),(1)),
    ((94231/125000),(1)),
    ((42589/100000),(776033/1000000)),
    ((16677/25000),(223963/250000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨12,13,false,(111981/125000)⟩,
    ⟨13,3,true,(41661/100000)⟩,
    ⟨14,9,false,(106323/250000)⟩,
    ⟨15,12,false,(194001/250000)⟩,
    ⟨16,3,false,(132547/200000)⟩,
    ⟨16,11,true,(6031/8000)⟩,
    ⟨0,0,true,(32357/250000)⟩,
    ⟨1,1,true,(107083/1000000)⟩]

def state11 : Box := [((32357/250000),(98809/250000)),
    ((107083/1000000),(336673/1000000)),
    ((152087/250000),(825621/1000000)),
    ((41661/100000),(132547/200000)),
    ((2677/25000),(372479/1000000)),
    ((702757/1000000),(997907/1000000)),
    ((161517/500000),(471691/1000000)),
    ((315153/1000000),(247417/500000)),
    ((82487/100000),(1)),
    ((129427/1000000),(106323/250000)),
    ((79993/100000),(1)),
    ((6031/8000),(1)),
    ((42589/100000),(194001/250000)),
    ((16677/25000),(111981/125000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨2,0,false,(12337/31250)⟩,
    ⟨2,7,true,(315197/1000000)⟩,
    ⟨3,4,true,(107083/1000000)⟩,
    ⟨4,9,true,(129429/1000000)⟩,
    ⟨5,4,false,(93117/250000)⟩,
    ⟨5,10,true,(799933/1000000)⟩,
    ⟨6,1,false,(336389/1000000)⟩,
    ⟨6,6,true,(40383/125000)⟩]

def state12 : Box := [((32357/250000),(12337/31250)),
    ((107083/1000000),(336389/1000000)),
    ((152087/250000),(825621/1000000)),
    ((41661/100000),(132547/200000)),
    ((107083/1000000),(93117/250000)),
    ((702757/1000000),(997907/1000000)),
    ((40383/125000),(471691/1000000)),
    ((315197/1000000),(247417/500000)),
    ((82487/100000),(1)),
    ((129429/1000000),(106323/250000)),
    ((799933/1000000),(1)),
    ((6031/8000),(1)),
    ((42589/100000),(194001/250000)),
    ((16677/25000),(111981/125000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨8,2,false,(825617/1000000)⟩,
    ⟨8,8,true,(825163/1000000)⟩,
    ⟨8,9,false,(1329/3125)⟩,
    ⟨9,2,true,(608439/1000000)⟩,
    ⟨9,5,true,(5623/8000)⟩,
    ⟨9,6,false,(94329/200000)⟩,
    ⟨9,7,false,(494783/1000000)⟩,
    ⟨10,12,true,(425907/1000000)⟩]

def state13 : Box := [((32357/250000),(12337/31250)),
    ((107083/1000000),(336389/1000000)),
    ((608439/1000000),(825617/1000000)),
    ((41661/100000),(132547/200000)),
    ((107083/1000000),(93117/250000)),
    ((5623/8000),(997907/1000000)),
    ((40383/125000),(94329/200000)),
    ((315197/1000000),(494783/1000000)),
    ((825163/1000000),(1)),
    ((129429/1000000),(1329/3125)),
    ((799933/1000000),(1)),
    ((6031/8000),(1)),
    ((425907/1000000),(194001/250000)),
    ((16677/25000),(111981/125000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨10,13,true,(667111/1000000)⟩,
    ⟨11,5,false,(997887/1000000)⟩,
    ⟨12,13,false,(895847/1000000)⟩,
    ⟨13,3,true,(104153/250000)⟩,
    ⟨14,9,false,(17009/40000)⟩,
    ⟨15,12,false,(387989/500000)⟩,
    ⟨16,3,false,(331367/500000)⟩,
    ⟨16,11,true,(376939/500000)⟩]

def state14 : Box := [((32357/250000),(12337/31250)),
    ((107083/1000000),(336389/1000000)),
    ((608439/1000000),(825617/1000000)),
    ((104153/250000),(331367/500000)),
    ((107083/1000000),(93117/250000)),
    ((5623/8000),(997887/1000000)),
    ((40383/125000),(94329/200000)),
    ((315197/1000000),(494783/1000000)),
    ((825163/1000000),(1)),
    ((129429/1000000),(17009/40000)),
    ((799933/1000000),(1)),
    ((376939/500000),(1)),
    ((425907/1000000),(387989/500000)),
    ((667111/1000000),(895847/1000000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def final : Box := state14

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage43Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds final phys := by
  have hs := Context16.facts_hold S ht hgiven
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
  exact h15

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Coordinates
