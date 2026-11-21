module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context54
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Areas

/-! The coordinate refinements of stage 149 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Coordinates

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

def initial : Box := [((3199/25000),(134103/250000)),
    ((6689/62500),(349/1000)),
    ((1699/3125),(833811/1000000)),
    ((429941/1000000),(343781/500000)),
    ((6689/62500),(255289/500000)),
    ((40627/62500),(249229/250000)),
    ((154083/500000),(138929/250000)),
    ((1381/6250),(455343/1000000)),
    ((763863/1000000),(1)),
    ((3199/25000),(360439/1000000)),
    ((298223/500000),(1)),
    ((82081/100000),(1)),
    ((86661/200000),(404191/500000)),
    ((656411/1000000),(447927/500000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage148Coordinates.final = initial := by decide +kernel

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
    ((-192131/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage148Areas.bound2085 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-13087/40000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage148Areas.bound1934 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-169419/500000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage148Areas.bound1974 S ht hs'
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
    ((-83573/500000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage148Areas.bound2031 S ht hs'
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

def cuts0 : List Cut := [⟨7,8,true,(95483/125000)⟩,
    ⟨8,6,false,(111143/200000)⟩,
    ⟨9,4,false,(510577/1000000)⟩,
    ⟨9,10,true,(596447/1000000)⟩,
    ⟨10,13,true,(164103/250000)⟩,
    ⟨15,0,false,(268033/500000)⟩,
    ⟨16,3,true,(107529/250000)⟩,
    ⟨16,9,false,(360387/1000000)⟩]

def state0 : Box := [((3199/25000),(268033/500000)),
    ((6689/62500),(349/1000)),
    ((1699/3125),(833811/1000000)),
    ((107529/250000),(343781/500000)),
    ((6689/62500),(510577/1000000)),
    ((40627/62500),(249229/250000)),
    ((154083/500000),(111143/200000)),
    ((1381/6250),(455343/1000000)),
    ((95483/125000),(1)),
    ((3199/25000),(360387/1000000)),
    ((596447/1000000),(1)),
    ((82081/100000),(1)),
    ((86661/200000),(404191/500000)),
    ((164103/250000),(447927/500000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨17,7,false,(113761/250000)⟩,
    ⟨18,12,false,(101041/125000)⟩,
    ⟨9,4,false,(510427/1000000)⟩,
    ⟨9,10,true,(596597/1000000)⟩,
    ⟨10,12,true,(86681/200000)⟩,
    ⟨10,13,true,(82073/125000)⟩,
    ⟨11,5,false,(498431/500000)⟩,
    ⟨13,2,true,(54371/100000)⟩]

def state1 : Box := [((3199/25000),(268033/500000)),
    ((6689/62500),(349/1000)),
    ((54371/100000),(833811/1000000)),
    ((107529/250000),(343781/500000)),
    ((6689/62500),(510427/1000000)),
    ((40627/62500),(498431/500000)),
    ((154083/500000),(111143/200000)),
    ((1381/6250),(113761/250000)),
    ((95483/125000),(1)),
    ((3199/25000),(360387/1000000)),
    ((596597/1000000),(1)),
    ((82081/100000),(1)),
    ((86681/200000),(101041/125000)),
    ((82073/125000),(447927/500000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨15,0,false,(134003/250000)⟩,
    ⟨16,3,true,(430133/1000000)⟩,
    ⟨17,7,false,(22751/50000)⟩,
    ⟨1,1,true,(107031/1000000)⟩,
    ⟨2,4,true,(107031/1000000)⟩,
    ⟨5,9,true,(127961/1000000)⟩,
    ⟨6,6,true,(61641/200000)⟩,
    ⟨7,8,true,(763889/1000000)⟩]

def state2 : Box := [((3199/25000),(134003/250000)),
    ((107031/1000000),(349/1000)),
    ((54371/100000),(833811/1000000)),
    ((430133/1000000),(343781/500000)),
    ((107031/1000000),(510427/1000000)),
    ((40627/62500),(498431/500000)),
    ((61641/200000),(111143/200000)),
    ((1381/6250),(22751/50000)),
    ((763889/1000000),(1)),
    ((127961/1000000),(360387/1000000)),
    ((596597/1000000),(1)),
    ((82081/100000),(1)),
    ((86681/200000),(101041/125000)),
    ((82073/125000),(447927/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨8,6,false,(5557/10000)⟩,
    ⟨9,3,false,(17189/25000)⟩,
    ⟨9,4,false,(510413/1000000)⟩,
    ⟨9,10,true,(298309/500000)⟩,
    ⟨10,12,true,(433421/1000000)⟩,
    ⟨10,13,true,(656599/1000000)⟩,
    ⟨11,5,false,(996857/1000000)⟩,
    ⟨13,2,true,(16991/31250)⟩]

def state3 : Box := [((3199/25000),(134003/250000)),
    ((107031/1000000),(349/1000)),
    ((16991/31250),(833811/1000000)),
    ((430133/1000000),(17189/25000)),
    ((107031/1000000),(510413/1000000)),
    ((40627/62500),(996857/1000000)),
    ((61641/200000),(5557/10000)),
    ((1381/6250),(22751/50000)),
    ((763889/1000000),(1)),
    ((127961/1000000),(360387/1000000)),
    ((298309/500000),(1)),
    ((82081/100000),(1)),
    ((433421/1000000),(101041/125000)),
    ((656599/1000000),(447927/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨14,2,false,(83381/100000)⟩,
    ⟨15,0,false,(536007/1000000)⟩,
    ⟨16,3,true,(430139/1000000)⟩,
    ⟨16,9,false,(72077/200000)⟩,
    ⟨17,7,false,(45501/100000)⟩,
    ⟨0,0,true,(127961/1000000)⟩,
    ⟨1,1,true,(13379/125000)⟩,
    ⟨2,4,true,(13379/125000)⟩]

def state4 : Box := [((127961/1000000),(536007/1000000)),
    ((13379/125000),(349/1000)),
    ((16991/31250),(83381/100000)),
    ((430139/1000000),(17189/25000)),
    ((13379/125000),(510413/1000000)),
    ((40627/62500),(996857/1000000)),
    ((61641/200000),(5557/10000)),
    ((1381/6250),(45501/100000)),
    ((763889/1000000),(1)),
    ((127961/1000000),(72077/200000)),
    ((298309/500000),(1)),
    ((82081/100000),(1)),
    ((433421/1000000),(101041/125000)),
    ((656599/1000000),(447927/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨3,7,true,(220961/1000000)⟩,
    ⟨4,11,true,(820811/1000000)⟩,
    ⟨5,9,true,(63981/500000)⟩,
    ⟨6,6,true,(308211/1000000)⟩,
    ⟨7,8,true,(190973/250000)⟩,
    ⟨8,6,false,(555697/1000000)⟩,
    ⟨9,3,false,(687559/1000000)⟩,
    ⟨9,4,false,(510407/1000000)⟩]

def state5 : Box := [((127961/1000000),(536007/1000000)),
    ((13379/125000),(349/1000)),
    ((16991/31250),(83381/100000)),
    ((430139/1000000),(687559/1000000)),
    ((13379/125000),(510407/1000000)),
    ((40627/62500),(996857/1000000)),
    ((308211/1000000),(555697/1000000)),
    ((220961/1000000),(45501/100000)),
    ((190973/250000),(1)),
    ((63981/500000),(72077/200000)),
    ((298309/500000),(1)),
    ((820811/1000000),(1)),
    ((433421/1000000),(101041/125000)),
    ((656599/1000000),(447927/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨9,10,true,(4773/8000)⟩,
    ⟨10,12,true,(17337/40000)⟩,
    ⟨10,13,true,(164151/250000)⟩,
    ⟨11,5,false,(498427/500000)⟩,
    ⟨12,13,false,(895853/1000000)⟩,
    ⟨13,2,true,(271857/500000)⟩,
    ⟨14,2,false,(833809/1000000)⟩,
    ⟨15,0,false,(536003/1000000)⟩]

def state6 : Box := [((127961/1000000),(536003/1000000)),
    ((13379/125000),(349/1000)),
    ((271857/500000),(833809/1000000)),
    ((430139/1000000),(687559/1000000)),
    ((13379/125000),(510407/1000000)),
    ((40627/62500),(498427/500000)),
    ((308211/1000000),(555697/1000000)),
    ((220961/1000000),(45501/100000)),
    ((190973/250000),(1)),
    ((63981/500000),(72077/200000)),
    ((4773/8000),(1)),
    ((820811/1000000),(1)),
    ((17337/40000),(101041/125000)),
    ((164151/250000),(895853/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨16,3,true,(215071/500000)⟩,
    ⟨16,9,false,(5631/15625)⟩,
    ⟨17,7,false,(455007/1000000)⟩,
    ⟨0,0,true,(63981/500000)⟩,
    ⟨3,7,true,(110481/500000)⟩,
    ⟨4,11,true,(205203/250000)⟩,
    ⟨6,6,true,(308213/1000000)⟩,
    ⟨7,8,true,(381947/500000)⟩]

def state7 : Box := [((63981/500000),(536003/1000000)),
    ((13379/125000),(349/1000)),
    ((271857/500000),(833809/1000000)),
    ((215071/500000),(687559/1000000)),
    ((13379/125000),(510407/1000000)),
    ((40627/62500),(498427/500000)),
    ((308213/1000000),(555697/1000000)),
    ((110481/500000),(455007/1000000)),
    ((381947/500000),(1)),
    ((63981/500000),(5631/15625)),
    ((4773/8000),(1)),
    ((205203/250000),(1)),
    ((17337/40000),(101041/125000)),
    ((164151/250000),(895853/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,6,false,(277847/500000)⟩,
    ⟨9,4,false,(102081/200000)⟩,
    ⟨9,10,true,(596627/1000000)⟩,
    ⟨10,12,true,(108357/250000)⟩,
    ⟨10,13,true,(328303/500000)⟩,
    ⟨11,5,false,(249213/250000)⟩,
    ⟨13,2,true,(108743/200000)⟩,
    ⟨13,5,true,(650033/1000000)⟩]

def state8 : Box := [((63981/500000),(536003/1000000)),
    ((13379/125000),(349/1000)),
    ((108743/200000),(833809/1000000)),
    ((215071/500000),(687559/1000000)),
    ((13379/125000),(102081/200000)),
    ((650033/1000000),(249213/250000)),
    ((308213/1000000),(277847/500000)),
    ((110481/500000),(455007/1000000)),
    ((381947/500000),(1)),
    ((63981/500000),(5631/15625)),
    ((596627/1000000),(1)),
    ((205203/250000),(1)),
    ((108357/250000),(101041/125000)),
    ((328303/500000),(895853/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,0,false,(536001/1000000)⟩,
    ⟨16,3,true,(430143/1000000)⟩,
    ⟨17,7,false,(91001/200000)⟩,
    ⟨1,1,true,(107033/1000000)⟩,
    ⟨2,4,true,(107033/1000000)⟩,
    ⟨6,6,true,(154107/500000)⟩,
    ⟨7,8,true,(152779/200000)⟩,
    ⟨9,4,false,(127601/250000)⟩]

def state9 : Box := [((63981/500000),(536001/1000000)),
    ((107033/1000000),(349/1000)),
    ((108743/200000),(833809/1000000)),
    ((430143/1000000),(687559/1000000)),
    ((107033/1000000),(127601/250000)),
    ((650033/1000000),(249213/250000)),
    ((154107/500000),(277847/500000)),
    ((110481/500000),(91001/200000)),
    ((152779/200000),(1)),
    ((63981/500000),(5631/15625)),
    ((596627/1000000),(1)),
    ((205203/250000),(1)),
    ((108357/250000),(101041/125000)),
    ((328303/500000),(895853/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨9,10,true,(596629/1000000)⟩,
    ⟨10,12,true,(43343/100000)⟩,
    ⟨10,13,true,(656607/1000000)⟩]

def state10 : Box := [((63981/500000),(536001/1000000)),
    ((107033/1000000),(349/1000)),
    ((108743/200000),(833809/1000000)),
    ((430143/1000000),(687559/1000000)),
    ((107033/1000000),(127601/250000)),
    ((650033/1000000),(249213/250000)),
    ((154107/500000),(277847/500000)),
    ((110481/500000),(91001/200000)),
    ((152779/200000),(1)),
    ((63981/500000),(5631/15625)),
    ((596629/1000000),(1)),
    ((205203/250000),(1)),
    ((43343/100000),(101041/125000)),
    ((656607/1000000),(895853/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def final : Box := state10

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds initial phys := by
  have hs := Context54.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hc : Context54.given.all (Context54.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage148Coordinates.final_holds S ht hs')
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
  exact h11

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage149Coordinates
