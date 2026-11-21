module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context54
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage146Areas

/-! The coordinate refinements of stage 147 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Coordinates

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

def initial : Box := [((12793/100000),(544199/1000000)),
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

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage146Coordinates.final = initial := by decide +kernel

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
    ((-47869/125000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage146Areas.bound2376 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-81737/250000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage146Areas.bound2349 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-5284/15625),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage146Areas.bound2297 S ht hs'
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
    ((-166941/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage146Areas.bound1808 S ht hs'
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

def cuts0 : List Cut := [⟨0,0,true,(127931/1000000)⟩,
    ⟨1,1,true,(26721/250000)⟩,
    ⟨2,4,true,(26721/250000)⟩,
    ⟨3,7,true,(220931/1000000)⟩,
    ⟨4,11,true,(820781/1000000)⟩,
    ⟨6,6,true,(38419/125000)⟩,
    ⟨7,8,true,(95417/125000)⟩,
    ⟨8,6,false,(556067/1000000)⟩]

def state0 : Box := [((127931/1000000),(544199/1000000)),
    ((26721/250000),(349/1000)),
    ((271537/500000),(416917/500000)),
    ((426449/1000000),(687611/1000000)),
    ((26721/250000),(128391/250000)),
    ((650013/1000000),(998029/1000000)),
    ((38419/125000),(556067/1000000)),
    ((220931/1000000),(230619/500000)),
    ((95417/125000),(1)),
    ((127931/1000000),(14449/40000)),
    ((593319/1000000),(1)),
    ((820781/1000000),(1)),
    ((107793/250000),(161813/200000)),
    ((163297/250000),(895871/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨9,4,false,(513557/1000000)⟩,
    ⟨9,10,true,(593327/1000000)⟩,
    ⟨10,12,true,(215589/500000)⟩,
    ⟨10,13,true,(130639/200000)⟩,
    ⟨11,5,false,(39921/40000)⟩,
    ⟨13,2,true,(135769/250000)⟩,
    ⟨13,5,true,(325007/500000)⟩,
    ⟨15,0,false,(538759/1000000)⟩]

def state1 : Box := [((127931/1000000),(538759/1000000)),
    ((26721/250000),(349/1000)),
    ((135769/250000),(416917/500000)),
    ((426449/1000000),(687611/1000000)),
    ((26721/250000),(513557/1000000)),
    ((325007/500000),(39921/40000)),
    ((38419/125000),(556067/1000000)),
    ((220931/1000000),(230619/500000)),
    ((95417/125000),(1)),
    ((127931/1000000),(14449/40000)),
    ((593327/1000000),(1)),
    ((820781/1000000),(1)),
    ((215589/500000),(161813/200000)),
    ((130639/200000),(895871/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨16,3,true,(53609/125000)⟩,
    ⟨16,9,false,(360663/1000000)⟩,
    ⟨17,7,false,(57133/125000)⟩,
    ⟨18,12,false,(80857/100000)⟩,
    ⟨1,1,true,(21377/200000)⟩,
    ⟨2,4,true,(21377/200000)⟩,
    ⟨6,6,true,(61471/200000)⟩,
    ⟨7,8,true,(381669/500000)⟩]

def state2 : Box := [((127931/1000000),(538759/1000000)),
    ((21377/200000),(349/1000)),
    ((135769/250000),(416917/500000)),
    ((53609/125000),(687611/1000000)),
    ((21377/200000),(513557/1000000)),
    ((325007/500000),(39921/40000)),
    ((61471/200000),(556067/1000000)),
    ((220931/1000000),(57133/125000)),
    ((381669/500000),(1)),
    ((127931/1000000),(360663/1000000)),
    ((593327/1000000),(1)),
    ((820781/1000000),(1)),
    ((215589/500000),(80857/100000)),
    ((130639/200000),(895871/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨8,6,false,(278033/500000)⟩,
    ⟨9,4,false,(255747/500000)⟩,
    ⟨9,10,true,(595391/1000000)⟩,
    ⟨10,12,true,(216277/500000)⟩,
    ⟨10,13,true,(655417/1000000)⟩,
    ⟨11,5,false,(997277/1000000)⟩,
    ⟨13,2,true,(543483/1000000)⟩,
    ⟨15,0,false,(538011/1000000)⟩]

def state3 : Box := [((127931/1000000),(538011/1000000)),
    ((21377/200000),(349/1000)),
    ((543483/1000000),(416917/500000)),
    ((53609/125000),(687611/1000000)),
    ((21377/200000),(255747/500000)),
    ((325007/500000),(997277/1000000)),
    ((61471/200000),(278033/500000)),
    ((220931/1000000),(57133/125000)),
    ((381669/500000),(1)),
    ((127931/1000000),(360663/1000000)),
    ((595391/1000000),(1)),
    ((820781/1000000),(1)),
    ((216277/500000),(80857/100000)),
    ((655417/1000000),(895871/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨16,3,true,(85821/200000)⟩,
    ⟨17,7,false,(114183/250000)⟩,
    ⟨1,1,true,(3343/31250)⟩,
    ⟨2,4,true,(3343/31250)⟩,
    ⟨5,9,true,(127947/1000000)⟩,
    ⟨6,6,true,(153941/500000)⟩,
    ⟨7,2,false,(833829/1000000)⟩,
    ⟨7,8,true,(4773/6250)⟩]

def state4 : Box := [((127931/1000000),(538011/1000000)),
    ((3343/31250),(349/1000)),
    ((543483/1000000),(833829/1000000)),
    ((85821/200000),(687611/1000000)),
    ((3343/31250),(255747/500000)),
    ((325007/500000),(997277/1000000)),
    ((153941/500000),(278033/500000)),
    ((220931/1000000),(114183/250000)),
    ((4773/6250),(1)),
    ((127947/1000000),(360663/1000000)),
    ((595391/1000000),(1)),
    ((820781/1000000),(1)),
    ((216277/500000),(80857/100000)),
    ((655417/1000000),(895871/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨8,6,false,(277927/500000)⟩,
    ⟨9,3,false,(687579/1000000)⟩,
    ⟨9,4,false,(255647/500000)⟩,
    ⟨9,10,true,(297841/500000)⟩,
    ⟨10,12,true,(216381/500000)⟩,
    ⟨10,13,true,(655623/1000000)⟩,
    ⟨11,5,false,(199441/200000)⟩,
    ⟨12,13,false,(44793/50000)⟩]

def state5 : Box := [((127931/1000000),(538011/1000000)),
    ((3343/31250),(349/1000)),
    ((543483/1000000),(833829/1000000)),
    ((85821/200000),(687579/1000000)),
    ((3343/31250),(255647/500000)),
    ((325007/500000),(199441/200000)),
    ((153941/500000),(277927/500000)),
    ((220931/1000000),(114183/250000)),
    ((4773/6250),(1)),
    ((127947/1000000),(360663/1000000)),
    ((297841/500000),(1)),
    ((820781/1000000),(1)),
    ((216381/500000),(80857/100000)),
    ((655623/1000000),(44793/50000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨13,2,true,(543523/1000000)⟩,
    ⟨13,5,true,(325009/500000)⟩,
    ⟨14,2,false,(41691/50000)⟩,
    ⟨15,0,false,(537931/1000000)⟩,
    ⟨16,3,true,(429199/1000000)⟩,
    ⟨16,9,false,(360631/1000000)⟩,
    ⟨17,7,false,(228299/500000)⟩,
    ⟨18,12,false,(404283/500000)⟩]

def state6 : Box := [((127931/1000000),(537931/1000000)),
    ((3343/31250),(349/1000)),
    ((543523/1000000),(41691/50000)),
    ((429199/1000000),(687579/1000000)),
    ((3343/31250),(255647/500000)),
    ((325009/500000),(199441/200000)),
    ((153941/500000),(277927/500000)),
    ((220931/1000000),(228299/500000)),
    ((4773/6250),(1)),
    ((127947/1000000),(360631/1000000)),
    ((297841/500000),(1)),
    ((820781/1000000),(1)),
    ((216381/500000),(404283/500000)),
    ((655623/1000000),(44793/50000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨0,0,true,(2559/20000)⟩,
    ⟨1,1,true,(26747/250000)⟩,
    ⟨2,4,true,(26747/250000)⟩,
    ⟨3,7,true,(55237/250000)⟩,
    ⟨4,11,true,(820797/1000000)⟩,
    ⟨5,9,true,(7997/62500)⟩,
    ⟨6,6,true,(307963/1000000)⟩,
    ⟨7,2,false,(416909/500000)⟩]

def state7 : Box := [((2559/20000),(537931/1000000)),
    ((26747/250000),(349/1000)),
    ((543523/1000000),(416909/500000)),
    ((429199/1000000),(687579/1000000)),
    ((26747/250000),(255647/500000)),
    ((325009/500000),(199441/200000)),
    ((307963/1000000),(277927/500000)),
    ((55237/250000),(228299/500000)),
    ((4773/6250),(1)),
    ((7997/62500),(360631/1000000)),
    ((297841/500000),(1)),
    ((820797/1000000),(1)),
    ((216381/500000),(404283/500000)),
    ((655623/1000000),(44793/50000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨7,8,true,(381863/500000)⟩,
    ⟨8,6,false,(555811/1000000)⟩,
    ⟨9,3,false,(27503/40000)⟩,
    ⟨9,4,false,(255607/500000)⟩,
    ⟨9,10,true,(297887/500000)⟩,
    ⟨10,12,true,(216421/500000)⟩,
    ⟨10,13,true,(327851/500000)⟩,
    ⟨11,5,false,(997159/1000000)⟩]

def state8 : Box := [((2559/20000),(537931/1000000)),
    ((26747/250000),(349/1000)),
    ((543523/1000000),(416909/500000)),
    ((429199/1000000),(27503/40000)),
    ((26747/250000),(255607/500000)),
    ((325009/500000),(997159/1000000)),
    ((307963/1000000),(555811/1000000)),
    ((55237/250000),(228299/500000)),
    ((381863/500000),(1)),
    ((7997/62500),(360631/1000000)),
    ((297887/500000),(1)),
    ((820797/1000000),(1)),
    ((216421/500000),(404283/500000)),
    ((327851/500000),(44793/50000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨12,13,false,(895859/1000000)⟩,
    ⟨13,2,true,(135887/250000)⟩,
    ⟨13,5,true,(325013/500000)⟩,
    ⟨14,2,false,(833817/1000000)⟩,
    ⟨15,0,false,(134471/250000)⟩,
    ⟨16,3,true,(429227/1000000)⟩,
    ⟨16,9,false,(360627/1000000)⟩,
    ⟨17,7,false,(228279/500000)⟩]

def state9 : Box := [((2559/20000),(134471/250000)),
    ((26747/250000),(349/1000)),
    ((135887/250000),(833817/1000000)),
    ((429227/1000000),(27503/40000)),
    ((26747/250000),(255607/500000)),
    ((325013/500000),(997159/1000000)),
    ((307963/1000000),(555811/1000000)),
    ((55237/250000),(228279/500000)),
    ((381863/500000),(1)),
    ((7997/62500),(360627/1000000)),
    ((297887/500000),(1)),
    ((820797/1000000),(1)),
    ((216421/500000),(404283/500000)),
    ((327851/500000),(895859/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨18,12,false,(161713/200000)⟩,
    ⟨0,0,true,(127953/1000000)⟩,
    ⟨1,1,true,(53497/500000)⟩,
    ⟨2,4,true,(53497/500000)⟩,
    ⟨3,7,true,(27619/125000)⟩,
    ⟨4,11,true,(410401/500000)⟩,
    ⟨5,9,true,(63977/500000)⟩,
    ⟨6,6,true,(30799/100000)⟩]

def state10 : Box := [((127953/1000000),(134471/250000)),
    ((53497/500000),(349/1000)),
    ((135887/250000),(833817/1000000)),
    ((429227/1000000),(27503/40000)),
    ((53497/500000),(255607/500000)),
    ((325013/500000),(997159/1000000)),
    ((30799/100000),(555811/1000000)),
    ((27619/125000),(228279/500000)),
    ((381863/500000),(1)),
    ((63977/500000),(360627/1000000)),
    ((297887/500000),(1)),
    ((410401/500000),(1)),
    ((216421/500000),(161713/200000)),
    ((327851/500000),(895859/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨7,8,true,(763749/1000000)⟩,
    ⟨8,6,false,(277897/500000)⟩,
    ⟨9,3,false,(687573/1000000)⟩,
    ⟨9,4,false,(51119/100000)⟩,
    ⟨9,10,true,(148951/250000)⟩,
    ⟨10,12,true,(86573/200000)⟩,
    ⟨10,13,true,(655727/1000000)⟩,
    ⟨11,5,false,(199429/200000)⟩]

def state11 : Box := [((127953/1000000),(134471/250000)),
    ((53497/500000),(349/1000)),
    ((135887/250000),(833817/1000000)),
    ((429227/1000000),(687573/1000000)),
    ((53497/500000),(51119/100000)),
    ((325013/500000),(199429/200000)),
    ((30799/100000),(277897/500000)),
    ((27619/125000),(228279/500000)),
    ((763749/1000000),(1)),
    ((63977/500000),(360627/1000000)),
    ((148951/250000),(1)),
    ((410401/500000),(1)),
    ((86573/200000),(161713/200000)),
    ((655727/1000000),(895859/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨12,13,false,(447929/500000)⟩,
    ⟨13,2,true,(108711/200000)⟩,
    ⟨13,5,true,(650027/1000000)⟩,
    ⟨14,2,false,(104227/125000)⟩,
    ⟨15,0,false,(537869/1000000)⟩,
    ⟨16,3,true,(429237/1000000)⟩,
    ⟨16,9,false,(577/1600)⟩,
    ⟨17,7,false,(456543/1000000)⟩]

def state12 : Box := [((127953/1000000),(537869/1000000)),
    ((53497/500000),(349/1000)),
    ((108711/200000),(104227/125000)),
    ((429237/1000000),(687573/1000000)),
    ((53497/500000),(51119/100000)),
    ((650027/1000000),(199429/200000)),
    ((30799/100000),(277897/500000)),
    ((27619/125000),(456543/1000000)),
    ((763749/1000000),(1)),
    ((63977/500000),(577/1600)),
    ((148951/250000),(1)),
    ((410401/500000),(1)),
    ((86573/200000),(161713/200000)),
    ((655727/1000000),(447929/500000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨18,12,false,(202141/250000)⟩,
    ⟨0,0,true,(63977/500000)⟩,
    ⟨1,1,true,(26749/250000)⟩,
    ⟨2,4,true,(26749/250000)⟩,
    ⟨3,7,true,(110477/500000)⟩,
    ⟨4,11,true,(205201/250000)⟩,
    ⟨6,6,true,(77/250)⟩,
    ⟨7,8,true,(152751/200000)⟩]

def state13 : Box := [((63977/500000),(537869/1000000)),
    ((26749/250000),(349/1000)),
    ((108711/200000),(104227/125000)),
    ((429237/1000000),(687573/1000000)),
    ((26749/250000),(51119/100000)),
    ((650027/1000000),(199429/200000)),
    ((77/250),(277897/500000)),
    ((110477/500000),(456543/1000000)),
    ((152751/200000),(1)),
    ((63977/500000),(577/1600)),
    ((148951/250000),(1)),
    ((205201/250000),(1)),
    ((86573/200000),(202141/250000)),
    ((655727/1000000),(447929/500000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨8,6,false,(138947/250000)⟩,
    ⟨9,3,false,(171893/250000)⟩,
    ⟨9,4,false,(511181/1000000)⟩,
    ⟨9,10,true,(119163/200000)⟩,
    ⟨10,12,true,(216437/500000)⟩,
    ⟨10,13,true,(81967/125000)⟩,
    ⟨11,5,false,(49857/50000)⟩,
    ⟨13,2,true,(271779/500000)⟩]

def state14 : Box := [((63977/500000),(537869/1000000)),
    ((26749/250000),(349/1000)),
    ((271779/500000),(104227/125000)),
    ((429237/1000000),(171893/250000)),
    ((26749/250000),(511181/1000000)),
    ((650027/1000000),(49857/50000)),
    ((77/250),(138947/250000)),
    ((110477/500000),(456543/1000000)),
    ((152751/200000),(1)),
    ((63977/500000),(577/1600)),
    ((119163/200000),(1)),
    ((205201/250000),(1)),
    ((216437/500000),(202141/250000)),
    ((81967/125000),(447929/500000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,5,true,(162507/250000)⟩,
    ⟨15,0,false,(67233/125000)⟩,
    ⟨16,3,true,(10731/25000)⟩,
    ⟨16,9,false,(22539/62500)⟩,
    ⟨17,7,false,(228269/500000)⟩]

def state15 : Box := [((63977/500000),(67233/125000)),
    ((26749/250000),(349/1000)),
    ((271779/500000),(104227/125000)),
    ((10731/25000),(171893/250000)),
    ((26749/250000),(511181/1000000)),
    ((162507/250000),(49857/50000)),
    ((77/250),(138947/250000)),
    ((110477/500000),(228269/500000)),
    ((152751/200000),(1)),
    ((63977/500000),(22539/62500)),
    ((119163/200000),(1)),
    ((205201/250000),(1)),
    ((216437/500000),(202141/250000)),
    ((81967/125000),(447929/500000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def final : Box := state15

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds initial phys := by
  have hs := Context54.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hc : Context54.given.all (Context54.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage146Coordinates.final_holds S ht hs')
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
  have h15 := refineBox_sound h14 hf refine14
  have h16 := refineBox_sound h15 hf refine15
  exact h16

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Coordinates
