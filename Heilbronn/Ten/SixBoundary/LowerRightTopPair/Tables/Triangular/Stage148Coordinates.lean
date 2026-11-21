module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context54
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage147Areas

/-! The coordinate refinements of stage 148 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Coordinates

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

def initial : Box := [((63977/500000),(67233/125000)),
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

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage147Coordinates.final = initial := by decide +kernel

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
    ((-191987/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage147Areas.bound1907 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-327123/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage147Areas.bound1555 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[6,11]),
    ((-1),[0,6]),
    ((-1),[7,10]),
    ((1),[0,10]),
    ((-338693/1000000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage147Areas.bound1841 S ht hs'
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
    ((-167099/1000000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context54.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hn : Context54.given.all (Context54.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage147Areas.bound1497 S ht hs'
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

def cuts0 : List Cut := [⟨6,6,true,(154001/500000)⟩,
    ⟨7,8,true,(381879/500000)⟩,
    ⟨8,6,false,(277893/500000)⟩,
    ⟨9,4,false,(511179/1000000)⟩,
    ⟨9,10,true,(595817/1000000)⟩,
    ⟨10,12,true,(3463/8000)⟩,
    ⟨10,13,true,(327869/500000)⟩,
    ⟨11,5,false,(997139/1000000)⟩]

def state0 : Box := [((63977/500000),(67233/125000)),
    ((26749/250000),(349/1000)),
    ((271779/500000),(104227/125000)),
    ((10731/25000),(171893/250000)),
    ((26749/250000),(511179/1000000)),
    ((162507/250000),(997139/1000000)),
    ((154001/500000),(277893/500000)),
    ((110477/500000),(228269/500000)),
    ((381879/500000),(1)),
    ((63977/500000),(22539/62500)),
    ((595817/1000000),(1)),
    ((205201/250000),(1)),
    ((3463/8000),(202141/250000)),
    ((327869/500000),(447929/500000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨13,2,true,(543559/1000000)⟩,
    ⟨15,0,false,(536637/1000000)⟩,
    ⟨16,3,true,(429849/1000000)⟩,
    ⟨16,9,false,(360449/1000000)⟩,
    ⟨17,7,false,(18219/40000)⟩,
    ⟨18,12,false,(808383/1000000)⟩,
    ⟨7,8,true,(763759/1000000)⟩,
    ⟨9,4,false,(7979/15625)⟩]

def state1 : Box := [((63977/500000),(536637/1000000)),
    ((26749/250000),(349/1000)),
    ((543559/1000000),(104227/125000)),
    ((429849/1000000),(171893/250000)),
    ((26749/250000),(7979/15625)),
    ((162507/250000),(997139/1000000)),
    ((154001/500000),(277893/500000)),
    ((110477/500000),(18219/40000)),
    ((763759/1000000),(1)),
    ((63977/500000),(360449/1000000)),
    ((595817/1000000),(1)),
    ((205201/250000),(1)),
    ((3463/8000),(808383/1000000)),
    ((327869/500000),(447929/500000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨9,10,true,(29817/50000)⟩,
    ⟨10,12,true,(54153/125000)⟩,
    ⟨10,13,true,(164083/250000)⟩,
    ⟨11,5,false,(996951/1000000)⟩,
    ⟨13,2,true,(543661/1000000)⟩,
    ⟨15,0,false,(536449/1000000)⟩,
    ⟨16,3,true,(429907/1000000)⟩,
    ⟨17,7,false,(14231/31250)⟩]

def state2 : Box := [((63977/500000),(536449/1000000)),
    ((26749/250000),(349/1000)),
    ((543661/1000000),(104227/125000)),
    ((429907/1000000),(171893/250000)),
    ((26749/250000),(7979/15625)),
    ((162507/250000),(996951/1000000)),
    ((154001/500000),(277893/500000)),
    ((110477/500000),(14231/31250)),
    ((763759/1000000),(1)),
    ((63977/500000),(360449/1000000)),
    ((29817/50000),(1)),
    ((205201/250000),(1)),
    ((54153/125000),(808383/1000000)),
    ((164083/250000),(447929/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨1,1,true,(107019/1000000)⟩,
    ⟨2,4,true,(107019/1000000)⟩,
    ⟨5,9,true,(63979/500000)⟩,
    ⟨6,6,true,(38517/125000)⟩,
    ⟨7,2,false,(166763/200000)⟩,
    ⟨7,8,true,(190961/250000)⟩,
    ⟨8,6,false,(555733/1000000)⟩,
    ⟨9,3,false,(171891/250000)⟩]

def state3 : Box := [((63977/500000),(536449/1000000)),
    ((107019/1000000),(349/1000)),
    ((543661/1000000),(166763/200000)),
    ((429907/1000000),(171891/250000)),
    ((107019/1000000),(7979/15625)),
    ((162507/250000),(996951/1000000)),
    ((38517/125000),(555733/1000000)),
    ((110477/500000),(14231/31250)),
    ((190961/250000),(1)),
    ((63979/500000),(360449/1000000)),
    ((29817/50000),(1)),
    ((205201/250000),(1)),
    ((54153/125000),(808383/1000000)),
    ((164083/250000),(447929/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,4,false,(510607/1000000)⟩,
    ⟨9,10,true,(149103/250000)⟩,
    ⟨10,12,true,(17331/40000)⟩,
    ⟨10,13,true,(656383/1000000)⟩,
    ⟨11,5,false,(996933/1000000)⟩,
    ⟨12,13,false,(179171/200000)⟩,
    ⟨13,2,true,(543671/1000000)⟩,
    ⟨13,5,true,(650029/1000000)⟩]

def state4 : Box := [((63977/500000),(536449/1000000)),
    ((107019/1000000),(349/1000)),
    ((543671/1000000),(166763/200000)),
    ((429907/1000000),(171891/250000)),
    ((107019/1000000),(510607/1000000)),
    ((650029/1000000),(996933/1000000)),
    ((38517/125000),(555733/1000000)),
    ((110477/500000),(14231/31250)),
    ((190961/250000),(1)),
    ((63979/500000),(360449/1000000)),
    ((149103/250000),(1)),
    ((205201/250000),(1)),
    ((17331/40000),(808383/1000000)),
    ((656383/1000000),(179171/200000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨14,2,false,(208453/250000)⟩,
    ⟨15,0,false,(536429/1000000)⟩,
    ⟨16,3,true,(42993/100000)⟩,
    ⟨16,9,false,(360441/1000000)⟩,
    ⟨17,7,false,(227679/500000)⟩,
    ⟨18,12,false,(404191/500000)⟩,
    ⟨0,0,true,(127959/1000000)⟩,
    ⟨1,1,true,(53511/500000)⟩]

def state5 : Box := [((127959/1000000),(536429/1000000)),
    ((53511/500000),(349/1000)),
    ((543671/1000000),(208453/250000)),
    ((42993/100000),(171891/250000)),
    ((107019/1000000),(510607/1000000)),
    ((650029/1000000),(996933/1000000)),
    ((38517/125000),(555733/1000000)),
    ((110477/500000),(227679/500000)),
    ((190961/250000),(1)),
    ((63979/500000),(360441/1000000)),
    ((149103/250000),(1)),
    ((205201/250000),(1)),
    ((17331/40000),(404191/500000)),
    ((656383/1000000),(179171/200000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨2,4,true,(53511/500000)⟩,
    ⟨3,7,true,(110479/500000)⟩,
    ⟨4,11,true,(102601/125000)⟩,
    ⟨5,9,true,(127959/1000000)⟩,
    ⟨6,6,true,(77039/250000)⟩,
    ⟨7,8,true,(47741/62500)⟩,
    ⟨8,6,false,(277861/500000)⟩,
    ⟨9,3,false,(687563/1000000)⟩]

def state6 : Box := [((127959/1000000),(536429/1000000)),
    ((53511/500000),(349/1000)),
    ((543671/1000000),(208453/250000)),
    ((42993/100000),(687563/1000000)),
    ((53511/500000),(510607/1000000)),
    ((650029/1000000),(996933/1000000)),
    ((77039/250000),(277861/500000)),
    ((110479/500000),(227679/500000)),
    ((47741/62500),(1)),
    ((127959/1000000),(360441/1000000)),
    ((149103/250000),(1)),
    ((102601/125000),(1)),
    ((17331/40000),(404191/500000)),
    ((656383/1000000),(179171/200000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨9,4,false,(510587/1000000)⟩,
    ⟨9,10,true,(119287/200000)⟩,
    ⟨10,12,true,(27081/62500)⟩,
    ⟨10,13,true,(656403/1000000)⟩,
    ⟨11,5,false,(498461/500000)⟩,
    ⟨13,2,true,(543677/1000000)⟩,
    ⟨13,5,true,(650031/1000000)⟩,
    ⟨15,0,false,(268209/500000)⟩]

def state7 : Box := [((127959/1000000),(268209/500000)),
    ((53511/500000),(349/1000)),
    ((543677/1000000),(208453/250000)),
    ((42993/100000),(687563/1000000)),
    ((53511/500000),(510587/1000000)),
    ((650031/1000000),(498461/500000)),
    ((77039/250000),(277861/500000)),
    ((110479/500000),(227679/500000)),
    ((47741/62500),(1)),
    ((127959/1000000),(360441/1000000)),
    ((119287/200000),(1)),
    ((102601/125000),(1)),
    ((27081/62500),(404191/500000)),
    ((656403/1000000),(179171/200000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨16,3,true,(429937/1000000)⟩,
    ⟨16,9,false,(9011/25000)⟩,
    ⟨17,7,false,(113837/250000)⟩,
    ⟨1,1,true,(6689/62500)⟩,
    ⟨2,4,true,(6689/62500)⟩,
    ⟨3,7,true,(220959/1000000)⟩,
    ⟨4,11,true,(820809/1000000)⟩,
    ⟨5,9,true,(3199/25000)⟩]

def state8 : Box := [((127959/1000000),(268209/500000)),
    ((6689/62500),(349/1000)),
    ((543677/1000000),(208453/250000)),
    ((429937/1000000),(687563/1000000)),
    ((6689/62500),(510587/1000000)),
    ((650031/1000000),(498461/500000)),
    ((77039/250000),(277861/500000)),
    ((220959/1000000),(113837/250000)),
    ((47741/62500),(1)),
    ((3199/25000),(9011/25000)),
    ((119287/200000),(1)),
    ((820809/1000000),(1)),
    ((27081/62500),(404191/500000)),
    ((656403/1000000),(179171/200000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨6,6,true,(308163/1000000)⟩,
    ⟨7,2,false,(833811/1000000)⟩,
    ⟨7,8,true,(381931/500000)⟩,
    ⟨8,6,false,(555717/1000000)⟩,
    ⟨9,3,false,(343781/500000)⟩,
    ⟨9,4,false,(510581/1000000)⟩,
    ⟨9,10,true,(596443/1000000)⟩,
    ⟨10,12,true,(433301/1000000)⟩]

def state9 : Box := [((127959/1000000),(268209/500000)),
    ((6689/62500),(349/1000)),
    ((543677/1000000),(833811/1000000)),
    ((429937/1000000),(343781/500000)),
    ((6689/62500),(510581/1000000)),
    ((650031/1000000),(498461/500000)),
    ((308163/1000000),(555717/1000000)),
    ((220959/1000000),(113837/250000)),
    ((381931/500000),(1)),
    ((3199/25000),(9011/25000)),
    ((596443/1000000),(1)),
    ((820809/1000000),(1)),
    ((433301/1000000),(404191/500000)),
    ((656403/1000000),(179171/200000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨10,13,true,(656409/1000000)⟩,
    ⟨11,5,false,(498459/500000)⟩,
    ⟨12,13,false,(447927/500000)⟩,
    ⟨13,2,true,(543679/1000000)⟩,
    ⟨13,5,true,(40627/62500)⟩,
    ⟨15,0,false,(268207/500000)⟩,
    ⟨16,3,true,(21497/50000)⟩,
    ⟨16,9,false,(360439/1000000)⟩]

def state10 : Box := [((127959/1000000),(268207/500000)),
    ((6689/62500),(349/1000)),
    ((543679/1000000),(833811/1000000)),
    ((21497/50000),(343781/500000)),
    ((6689/62500),(510581/1000000)),
    ((40627/62500),(498459/500000)),
    ((308163/1000000),(555717/1000000)),
    ((220959/1000000),(113837/250000)),
    ((381931/500000),(1)),
    ((3199/25000),(360439/1000000)),
    ((596443/1000000),(1)),
    ((820809/1000000),(1)),
    ((433301/1000000),(404191/500000)),
    ((656409/1000000),(447927/500000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨17,7,false,(28459/62500)⟩,
    ⟨0,0,true,(3199/25000)⟩,
    ⟨3,7,true,(1381/6250)⟩,
    ⟨4,11,true,(82081/100000)⟩,
    ⟨6,6,true,(154083/500000)⟩,
    ⟨7,8,true,(763863/1000000)⟩,
    ⟨8,6,false,(138929/250000)⟩,
    ⟨9,4,false,(255289/500000)⟩]

def state11 : Box := [((3199/25000),(268207/500000)),
    ((6689/62500),(349/1000)),
    ((543679/1000000),(833811/1000000)),
    ((21497/50000),(343781/500000)),
    ((6689/62500),(255289/500000)),
    ((40627/62500),(498459/500000)),
    ((154083/500000),(138929/250000)),
    ((1381/6250),(28459/62500)),
    ((763863/1000000),(1)),
    ((3199/25000),(360439/1000000)),
    ((596443/1000000),(1)),
    ((82081/100000),(1)),
    ((433301/1000000),(404191/500000)),
    ((656409/1000000),(447927/500000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨9,10,true,(298223/500000)⟩,
    ⟨10,12,true,(86661/200000)⟩,
    ⟨10,13,true,(656411/1000000)⟩,
    ⟨11,5,false,(249229/250000)⟩,
    ⟨13,2,true,(1699/3125)⟩,
    ⟨15,0,false,(134103/250000)⟩,
    ⟨16,3,true,(429941/1000000)⟩,
    ⟨17,7,false,(455343/1000000)⟩]

def state12 : Box := [((3199/25000),(134103/250000)),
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

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def final : Box := state12

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context54.given) : Box.Holds initial phys := by
  have hs := Context54.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context54.given := by
    have hc : Context54.given.all (Context54.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage147Coordinates.final_holds S ht hs')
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
  exact h13

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage148Coordinates
