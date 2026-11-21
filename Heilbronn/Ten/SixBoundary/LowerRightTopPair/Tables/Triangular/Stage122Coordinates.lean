module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context46
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage121Areas

/-! The coordinate refinements of stage 122 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage122Coordinates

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

def initial : Box := [((191153/1000000),(306519/500000)),
    ((28197/250000),(393187/1000000)),
    ((135501/250000),(161159/200000)),
    ((41929/100000),(306519/500000)),
    ((279/1000),(130091/250000)),
    ((84079/125000),(1)),
    ((147133/1000000),(1146/3125)),
    ((263077/1000000),(260019/500000)),
    ((793939/1000000),(1)),
    ((134163/1000000),(303179/1000000)),
    ((189659/250000),(1)),
    ((805271/1000000),(1)),
    ((149689/250000),(420061/500000)),
    ((676079/1000000),(871013/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false false false true) Stage121Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor9.eval phys := by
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor18 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-178123/500000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context45.given := by
    have hn : Context45.given.all (Context46.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage121Areas.bound2470 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor19 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-321467/1000000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context45.given := by
    have hn : Context45.given.all (Context46.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage121Areas.bound2401 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor20 : Polynomial := [((356867/1000000),[]),
    ((-1),[7]),
    ((1),[2,7]),
    ((1),[3,6]),
    ((-1),[2,3])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context45.given := by
    have hn : Context45.given.all (Context46.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage121Areas.bound313 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)] at hv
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
    factor20]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context46.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,1,true,(57489/500000)⟩,
    ⟨1,0,true,(8291/40000)⟩,
    ⟨2,7,true,(273463/1000000)⟩,
    ⟨3,9,true,(134623/1000000)⟩,
    ⟨4,6,false,(91581/250000)⟩,
    ⟨5,6,true,(29637/200000)⟩,
    ⟨6,2,false,(805609/1000000)⟩,
    ⟨6,8,true,(794283/1000000)⟩]

def state0 : Box := [((8291/40000),(306519/500000)),
    ((57489/500000),(393187/1000000)),
    ((135501/250000),(805609/1000000)),
    ((41929/100000),(306519/500000)),
    ((279/1000),(130091/250000)),
    ((84079/125000),(1)),
    ((29637/200000),(91581/250000)),
    ((273463/1000000),(260019/500000)),
    ((794283/1000000),(1)),
    ((134623/1000000),(303179/1000000)),
    ((189659/250000),(1)),
    ((805271/1000000),(1)),
    ((149689/250000),(420061/500000)),
    ((676079/1000000),(871013/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,4,false,(259777/500000)⟩,
    ⟨7,10,true,(379723/500000)⟩,
    ⟨7,11,true,(201563/250000)⟩,
    ⟨8,12,true,(9364/15625)⟩,
    ⟨8,13,true,(338523/500000)⟩,
    ⟨10,12,false,(209963/250000)⟩,
    ⟨14,5,true,(672787/1000000)⟩,
    ⟨15,3,true,(52541/125000)⟩]

def state1 : Box := [((8291/40000),(306519/500000)),
    ((57489/500000),(393187/1000000)),
    ((135501/250000),(805609/1000000)),
    ((52541/125000),(306519/500000)),
    ((279/1000),(259777/500000)),
    ((672787/1000000),(1)),
    ((29637/200000),(91581/250000)),
    ((273463/1000000),(260019/500000)),
    ((794283/1000000),(1)),
    ((134623/1000000),(303179/1000000)),
    ((379723/500000),(1)),
    ((201563/250000),(1)),
    ((9364/15625),(209963/250000)),
    ((338523/500000),(871013/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨18,3,true,(459227/1000000)⟩,
    ⟨18,9,false,(32099/125000)⟩,
    ⟨19,4,true,(57317/200000)⟩,
    ⟨0,1,true,(29329/250000)⟩,
    ⟨1,0,true,(223919/1000000)⟩,
    ⟨2,7,true,(284207/1000000)⟩,
    ⟨3,9,true,(33779/250000)⟩,
    ⟨4,6,false,(365903/1000000)⟩]

def state2 : Box := [((223919/1000000),(306519/500000)),
    ((29329/250000),(393187/1000000)),
    ((135501/250000),(805609/1000000)),
    ((459227/1000000),(306519/500000)),
    ((57317/200000),(259777/500000)),
    ((672787/1000000),(1)),
    ((29637/200000),(365903/1000000)),
    ((284207/1000000),(260019/500000)),
    ((794283/1000000),(1)),
    ((33779/250000),(32099/125000)),
    ((379723/500000),(1)),
    ((201563/250000),(1)),
    ((9364/15625),(209963/250000)),
    ((338523/500000),(871013/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨5,6,true,(149307/1000000)⟩,
    ⟨6,2,false,(25169/31250)⟩,
    ⟨6,8,true,(794651/1000000)⟩,
    ⟨7,3,false,(152231/250000)⟩,
    ⟨7,4,false,(60509/125000)⟩,
    ⟨7,10,true,(802513/1000000)⟩,
    ⟨7,11,true,(850303/1000000)⟩,
    ⟨8,12,true,(628727/1000000)⟩]

def state3 : Box := [((223919/1000000),(306519/500000)),
    ((29329/250000),(393187/1000000)),
    ((135501/250000),(25169/31250)),
    ((459227/1000000),(152231/250000)),
    ((57317/200000),(60509/125000)),
    ((672787/1000000),(1)),
    ((149307/1000000),(365903/1000000)),
    ((284207/1000000),(260019/500000)),
    ((794651/1000000),(1)),
    ((33779/250000),(32099/125000)),
    ((802513/1000000),(1)),
    ((850303/1000000),(1)),
    ((628727/1000000),(209963/250000)),
    ((338523/500000),(871013/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨8,13,true,(710979/1000000)⟩,
    ⟨10,12,false,(103503/125000)⟩,
    ⟨11,5,false,(960197/1000000)⟩,
    ⟨12,13,false,(434821/500000)⟩,
    ⟨13,0,false,(152231/250000)⟩,
    ⟨14,2,true,(564471/1000000)⟩,
    ⟨14,5,true,(134591/200000)⟩,
    ⟨15,1,false,(389087/1000000)⟩]

def state4 : Box := [((223919/1000000),(152231/250000)),
    ((29329/250000),(389087/1000000)),
    ((564471/1000000),(25169/31250)),
    ((459227/1000000),(152231/250000)),
    ((57317/200000),(60509/125000)),
    ((134591/200000),(960197/1000000)),
    ((149307/1000000),(365903/1000000)),
    ((284207/1000000),(260019/500000)),
    ((794651/1000000),(1)),
    ((33779/250000),(32099/125000)),
    ((802513/1000000),(1)),
    ((850303/1000000),(1)),
    ((628727/1000000),(103503/125000)),
    ((710979/1000000),(434821/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨16,2,false,(401859/500000)⟩,
    ⟨18,3,true,(230491/500000)⟩,
    ⟨18,9,false,(126339/500000)⟩,
    ⟨19,4,true,(72151/250000)⟩,
    ⟨0,1,true,(12631/100000)⟩,
    ⟨1,0,true,(48699/200000)⟩,
    ⟨1,7,false,(128981/250000)⟩,
    ⟨2,7,true,(148419/500000)⟩]

def state5 : Box := [((48699/200000),(152231/250000)),
    ((12631/100000),(389087/1000000)),
    ((564471/1000000),(401859/500000)),
    ((230491/500000),(152231/250000)),
    ((72151/250000),(60509/125000)),
    ((134591/200000),(960197/1000000)),
    ((149307/1000000),(365903/1000000)),
    ((148419/500000),(128981/250000)),
    ((794651/1000000),(1)),
    ((33779/250000),(126339/500000)),
    ((802513/1000000),(1)),
    ((850303/1000000),(1)),
    ((628727/1000000),(103503/125000)),
    ((710979/1000000),(434821/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨3,9,true,(17161/125000)⟩,
    ⟨4,6,false,(345093/1000000)⟩,
    ⟨5,6,true,(155297/1000000)⟩,
    ⟨6,2,false,(160563/200000)⟩,
    ⟨6,8,true,(815393/1000000)⟩,
    ⟨7,3,false,(303907/500000)⟩,
    ⟨7,4,false,(482393/1000000)⟩,
    ⟨7,10,true,(806211/1000000)⟩]

def state6 : Box := [((48699/200000),(152231/250000)),
    ((12631/100000),(389087/1000000)),
    ((564471/1000000),(160563/200000)),
    ((230491/500000),(303907/500000)),
    ((72151/250000),(482393/1000000)),
    ((134591/200000),(960197/1000000)),
    ((155297/1000000),(345093/1000000)),
    ((148419/500000),(128981/250000)),
    ((815393/1000000),(1)),
    ((17161/125000),(126339/500000)),
    ((806211/1000000),(1)),
    ((850303/1000000),(1)),
    ((628727/1000000),(103503/125000)),
    ((710979/1000000),(434821/500000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨7,11,true,(53323/62500)⟩,
    ⟨8,12,true,(316593/500000)⟩,
    ⟨8,13,true,(144403/200000)⟩,
    ⟨9,8,false,(995367/1000000)⟩,
    ⟨10,12,false,(165493/200000)⟩,
    ⟨11,5,false,(95717/100000)⟩,
    ⟨12,13,false,(108659/125000)⟩,
    ⟨13,0,false,(303907/500000)⟩]

def state7 : Box := [((48699/200000),(303907/500000)),
    ((12631/100000),(389087/1000000)),
    ((564471/1000000),(160563/200000)),
    ((230491/500000),(303907/500000)),
    ((72151/250000),(482393/1000000)),
    ((134591/200000),(95717/100000)),
    ((155297/1000000),(345093/1000000)),
    ((148419/500000),(128981/250000)),
    ((815393/1000000),(995367/1000000)),
    ((17161/125000),(126339/500000)),
    ((806211/1000000),(1)),
    ((53323/62500),(1)),
    ((316593/500000),(165493/200000)),
    ((144403/200000),(108659/125000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨14,2,true,(35391/62500)⟩,
    ⟨14,5,true,(675129/1000000)⟩,
    ⟨15,1,false,(387971/1000000)⟩,
    ⟨16,2,false,(802349/1000000)⟩,
    ⟨17,0,false,(302993/500000)⟩,
    ⟨18,3,true,(234037/500000)⟩,
    ⟨18,9,false,(6289/25000)⟩,
    ⟨19,4,true,(57893/200000)⟩]

def state8 : Box := [((48699/200000),(302993/500000)),
    ((12631/100000),(387971/1000000)),
    ((35391/62500),(802349/1000000)),
    ((234037/500000),(303907/500000)),
    ((57893/200000),(482393/1000000)),
    ((675129/1000000),(95717/100000)),
    ((155297/1000000),(345093/1000000)),
    ((148419/500000),(128981/250000)),
    ((815393/1000000),(995367/1000000)),
    ((17161/125000),(6289/25000)),
    ((806211/1000000),(1)),
    ((53323/62500),(1)),
    ((316593/500000),(165493/200000)),
    ((144403/200000),(108659/125000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨0,1,true,(130311/1000000)⟩,
    ⟨1,0,true,(137489/500000)⟩,
    ⟨1,7,false,(513617/1000000)⟩,
    ⟨2,0,false,(592011/1000000)⟩,
    ⟨2,7,true,(320673/1000000)⟩,
    ⟨3,9,true,(27677/200000)⟩,
    ⟨4,6,false,(85867/250000)⟩,
    ⟨5,6,true,(157547/1000000)⟩]

def state9 : Box := [((137489/500000),(592011/1000000)),
    ((130311/1000000),(387971/1000000)),
    ((35391/62500),(802349/1000000)),
    ((234037/500000),(303907/500000)),
    ((57893/200000),(482393/1000000)),
    ((675129/1000000),(95717/100000)),
    ((157547/1000000),(85867/250000)),
    ((320673/1000000),(513617/1000000)),
    ((815393/1000000),(995367/1000000)),
    ((27677/200000),(6289/25000)),
    ((806211/1000000),(1)),
    ((53323/62500),(1)),
    ((316593/500000),(165493/200000)),
    ((144403/200000),(108659/125000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨6,2,false,(795889/1000000)⟩,
    ⟨6,8,true,(25563/31250)⟩,
    ⟨7,3,false,(607339/1000000)⟩,
    ⟨7,4,false,(475491/1000000)⟩,
    ⟨7,10,true,(406987/500000)⟩,
    ⟨7,11,true,(172147/200000)⟩,
    ⟨8,12,true,(159731/250000)⟩,
    ⟨8,13,true,(233/320)⟩]

def state10 : Box := [((137489/500000),(592011/1000000)),
    ((130311/1000000),(387971/1000000)),
    ((35391/62500),(795889/1000000)),
    ((234037/500000),(607339/1000000)),
    ((57893/200000),(475491/1000000)),
    ((675129/1000000),(95717/100000)),
    ((157547/1000000),(85867/250000)),
    ((320673/1000000),(513617/1000000)),
    ((25563/31250),(995367/1000000)),
    ((27677/200000),(6289/25000)),
    ((406987/500000),(1)),
    ((172147/200000),(1)),
    ((159731/250000),(165493/200000)),
    ((233/320),(108659/125000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,8,false,(39413/40000)⟩,
    ⟨10,12,false,(206291/250000)⟩,
    ⟨11,5,false,(474471/500000)⟩,
    ⟨12,13,false,(869113/1000000)⟩,
    ⟨14,2,true,(285583/500000)⟩,
    ⟨14,5,true,(170251/250000)⟩,
    ⟨15,1,false,(96873/250000)⟩,
    ⟨18,3,true,(236483/500000)⟩]

def state11 : Box := [((137489/500000),(592011/1000000)),
    ((130311/1000000),(96873/250000)),
    ((285583/500000),(795889/1000000)),
    ((236483/500000),(607339/1000000)),
    ((57893/200000),(475491/1000000)),
    ((170251/250000),(474471/500000)),
    ((157547/1000000),(85867/250000)),
    ((320673/1000000),(513617/1000000)),
    ((25563/31250),(39413/40000)),
    ((27677/200000),(6289/25000)),
    ((406987/500000),(1)),
    ((172147/200000),(1)),
    ((159731/250000),(206291/250000)),
    ((233/320),(869113/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨18,9,false,(250869/1000000)⟩,
    ⟨19,4,true,(290539/1000000)⟩,
    ⟨0,1,true,(137989/1000000)⟩,
    ⟨1,0,true,(62471/200000)⟩,
    ⟨1,7,false,(126069/250000)⟩,
    ⟨2,0,false,(917/1600)⟩,
    ⟨2,7,true,(346097/1000000)⟩,
    ⟨3,9,true,(70679/500000)⟩]

def state12 : Box := [((62471/200000),(917/1600)),
    ((137989/1000000),(96873/250000)),
    ((285583/500000),(795889/1000000)),
    ((236483/500000),(607339/1000000)),
    ((290539/1000000),(475491/1000000)),
    ((170251/250000),(474471/500000)),
    ((157547/1000000),(85867/250000)),
    ((346097/1000000),(126069/250000)),
    ((25563/31250),(39413/40000)),
    ((70679/500000),(250869/1000000)),
    ((406987/500000),(1)),
    ((172147/200000),(1)),
    ((159731/250000),(206291/250000)),
    ((233/320),(869113/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨4,6,false,(84717/250000)⟩,
    ⟨5,6,true,(20333/125000)⟩,
    ⟨6,2,false,(156259/200000)⟩,
    ⟨6,8,true,(103013/125000)⟩,
    ⟨7,3,false,(75843/125000)⟩,
    ⟨7,4,false,(470623/1000000)⟩,
    ⟨7,10,true,(204979/250000)⟩,
    ⟨7,11,true,(433111/500000)⟩]

def state13 : Box := [((62471/200000),(917/1600)),
    ((137989/1000000),(96873/250000)),
    ((285583/500000),(156259/200000)),
    ((236483/500000),(75843/125000)),
    ((290539/1000000),(470623/1000000)),
    ((170251/250000),(474471/500000)),
    ((20333/125000),(84717/250000)),
    ((346097/1000000),(126069/250000)),
    ((103013/125000),(39413/40000)),
    ((70679/500000),(250869/1000000)),
    ((204979/250000),(1)),
    ((433111/500000),(1)),
    ((159731/250000),(206291/250000)),
    ((233/320),(869113/1000000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨8,12,true,(64319/100000)⟩,
    ⟨8,13,true,(733931/1000000)⟩,
    ⟨9,8,false,(244157/250000)⟩,
    ⟨9,10,false,(199821/200000)⟩,
    ⟨10,12,false,(411549/500000)⟩,
    ⟨11,5,false,(943157/1000000)⟩,
    ⟨12,13,false,(868749/1000000)⟩,
    ⟨14,2,true,(574669/1000000)⟩]

def state14 : Box := [((62471/200000),(917/1600)),
    ((137989/1000000),(96873/250000)),
    ((574669/1000000),(156259/200000)),
    ((236483/500000),(75843/125000)),
    ((290539/1000000),(470623/1000000)),
    ((170251/250000),(943157/1000000)),
    ((20333/125000),(84717/250000)),
    ((346097/1000000),(126069/250000)),
    ((103013/125000),(244157/250000)),
    ((70679/500000),(250869/1000000)),
    ((204979/250000),(199821/200000)),
    ((433111/500000),(1)),
    ((64319/100000),(411549/500000)),
    ((733931/1000000),(868749/1000000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨14,5,true,(27749/40000)⟩,
    ⟨15,1,false,(96723/250000)⟩,
    ⟨18,3,true,(120371/250000)⟩,
    ⟨18,9,false,(249713/1000000)⟩,
    ⟨19,4,true,(146291/500000)⟩,
    ⟨0,1,true,(147431/1000000)⟩,
    ⟨1,0,true,(22073/62500)⟩,
    ⟨1,7,false,(245759/500000)⟩]

def state15 : Box := [((22073/62500),(917/1600)),
    ((147431/1000000),(96723/250000)),
    ((574669/1000000),(156259/200000)),
    ((120371/250000),(75843/125000)),
    ((146291/500000),(470623/1000000)),
    ((27749/40000),(943157/1000000)),
    ((20333/125000),(84717/250000)),
    ((346097/1000000),(245759/500000)),
    ((103013/125000),(244157/250000)),
    ((70679/500000),(249713/1000000)),
    ((204979/250000),(199821/200000)),
    ((433111/500000),(1)),
    ((64319/100000),(411549/500000)),
    ((733931/1000000),(868749/1000000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨2,0,false,(136099/250000)⟩,
    ⟨2,7,true,(3749/10000)⟩,
    ⟨3,9,true,(146719/1000000)⟩,
    ⟨4,6,false,(41881/125000)⟩,
    ⟨5,6,true,(169203/1000000)⟩,
    ⟨6,2,false,(767011/1000000)⟩,
    ⟨6,8,true,(830797/1000000)⟩,
    ⟨7,3,false,(605109/1000000)⟩]

def state16 : Box := [((22073/62500),(136099/250000)),
    ((147431/1000000),(96723/250000)),
    ((574669/1000000),(767011/1000000)),
    ((120371/250000),(605109/1000000)),
    ((146291/500000),(470623/1000000)),
    ((27749/40000),(943157/1000000)),
    ((169203/1000000),(41881/125000)),
    ((3749/10000),(245759/500000)),
    ((830797/1000000),(244157/250000)),
    ((146719/1000000),(249713/1000000)),
    ((204979/250000),(199821/200000)),
    ((433111/500000),(1)),
    ((64319/100000),(411549/500000)),
    ((733931/1000000),(868749/1000000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨7,4,false,(461031/1000000)⟩,
    ⟨7,10,true,(12979/15625)⟩,
    ⟨7,11,true,(219133/250000)⟩,
    ⟨8,12,true,(651007/1000000)⟩,
    ⟨8,13,true,(742611/1000000)⟩,
    ⟨9,8,false,(961067/1000000)⟩,
    ⟨9,10,false,(984271/1000000)⟩,
    ⟨10,12,false,(812721/1000000)⟩]

def state17 : Box := [((22073/62500),(136099/250000)),
    ((147431/1000000),(96723/250000)),
    ((574669/1000000),(767011/1000000)),
    ((120371/250000),(605109/1000000)),
    ((146291/500000),(461031/1000000)),
    ((27749/40000),(943157/1000000)),
    ((169203/1000000),(41881/125000)),
    ((3749/10000),(245759/500000)),
    ((830797/1000000),(961067/1000000)),
    ((146719/1000000),(249713/1000000)),
    ((12979/15625),(984271/1000000)),
    ((219133/250000),(1)),
    ((651007/1000000),(812721/1000000)),
    ((742611/1000000),(868749/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨11,5,false,(18621/20000)⟩,
    ⟨12,13,false,(865547/1000000)⟩,
    ⟨14,2,true,(291071/500000)⟩,
    ⟨14,5,true,(176661/250000)⟩,
    ⟨15,1,false,(77047/200000)⟩,
    ⟨18,3,true,(494527/1000000)⟩,
    ⟨18,9,false,(493/2000)⟩,
    ⟨19,4,true,(147497/500000)⟩]

def state18 : Box := [((22073/62500),(136099/250000)),
    ((147431/1000000),(77047/200000)),
    ((291071/500000),(767011/1000000)),
    ((494527/1000000),(605109/1000000)),
    ((147497/500000),(461031/1000000)),
    ((176661/250000),(18621/20000)),
    ((169203/1000000),(41881/125000)),
    ((3749/10000),(245759/500000)),
    ((830797/1000000),(961067/1000000)),
    ((146719/1000000),(493/2000)),
    ((12979/15625),(984271/1000000)),
    ((219133/250000),(1)),
    ((651007/1000000),(812721/1000000)),
    ((742611/1000000),(865547/1000000))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨20,6,true,(88643/500000)⟩]

def state19 : Box := [((22073/62500),(136099/250000)),
    ((147431/1000000),(77047/200000)),
    ((291071/500000),(767011/1000000)),
    ((494527/1000000),(605109/1000000)),
    ((147497/500000),(461031/1000000)),
    ((176661/250000),(18621/20000)),
    ((88643/500000),(41881/125000)),
    ((3749/10000),(245759/500000)),
    ((830797/1000000),(961067/1000000)),
    ((146719/1000000),(493/2000)),
    ((12979/15625),(984271/1000000)),
    ((219133/250000),(1)),
    ((651007/1000000),(812721/1000000)),
    ((742611/1000000),(865547/1000000))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context46.given) : Box.Holds initial phys := by
  have hs := Context46.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context45.given := by
    have hc : Context45.given.all (Context46.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage121Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context46.given) : Box.Holds final phys := by
  have hs := Context46.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage122Coordinates
