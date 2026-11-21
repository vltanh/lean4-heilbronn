module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context9
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage25Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage25Areas

/-! The coordinate refinements of stage 26 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage26Coordinates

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

def initial : Box := [((135223/1000000),(453309/1000000)),
    ((111611/1000000),(349/1000)),
    ((271761/500000),(797659/1000000)),
    ((417991/1000000),(594839/1000000)),
    ((304653/1000000),(515939/1000000)),
    ((679493/1000000),(498603/500000)),
    ((72227/500000),(172627/500000)),
    ((16799/62500),(533031/1000000)),
    ((803363/1000000),(1)),
    ((135223/1000000),(39111/100000)),
    ((394357/500000),(1)),
    ((51447/62500),(1)),
    ((623893/1000000),(417761/500000)),
    ((344397/500000),(54141/62500))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage25Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,2)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor3.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor4.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor5.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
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
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor12 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor13 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor14 : Polynomial := [((1),[1]),
    ((-1),[0,1]),
    ((1),[0,4]),
    ((-298339/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context9.given := by
    have hn : Context9.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage25Areas.bound2267 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-83197/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context9.given := by
    have hn : Context9.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage25Areas.bound2418 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-51333/40000),[]),
    ((-1),[3,10])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context9.given := by
    have hn : Context9.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage25Areas.bound2286 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-3893/40000),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context9.given := by
    have hn : Context9.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage25Areas.bound2217 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,8,9) true hs (by decide) (by decide +kernel)] at hv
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
    factor17]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(135559/1000000)⟩,
    ⟨1,0,false,(451653/1000000)⟩,
    ⟨1,7,true,(269357/1000000)⟩,
    ⟨2,7,false,(21281/40000)⟩,
    ⟨3,9,true,(135559/1000000)⟩,
    ⟨4,6,false,(21551/62500)⟩,
    ⟨5,6,true,(5813/40000)⟩,
    ⟨6,2,false,(79751/100000)⟩]

def state0 : Box := [((135559/1000000),(451653/1000000)),
    ((111611/1000000),(349/1000)),
    ((271761/500000),(79751/100000)),
    ((417991/1000000),(594839/1000000)),
    ((304653/1000000),(515939/1000000)),
    ((679493/1000000),(498603/500000)),
    ((5813/40000),(21551/62500)),
    ((269357/1000000),(21281/40000)),
    ((803363/1000000),(1)),
    ((135559/1000000),(39111/100000)),
    ((394357/500000),(1)),
    ((51447/62500),(1)),
    ((623893/1000000),(417761/500000)),
    ((344397/500000),(54141/62500))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨6,8,true,(401947/500000)⟩,
    ⟨6,9,false,(195553/500000)⟩,
    ⟨7,12,true,(624233/1000000)⟩,
    ⟨7,13,true,(344703/500000)⟩,
    ⟨9,5,false,(99637/100000)⟩,
    ⟨10,13,false,(433127/500000)⟩,
    ⟨11,2,true,(271989/500000)⟩,
    ⟨11,5,true,(33981/50000)⟩]

def state1 : Box := [((135559/1000000),(451653/1000000)),
    ((111611/1000000),(349/1000)),
    ((271989/500000),(79751/100000)),
    ((417991/1000000),(594839/1000000)),
    ((304653/1000000),(515939/1000000)),
    ((33981/50000),(99637/100000)),
    ((5813/40000),(21551/62500)),
    ((269357/1000000),(21281/40000)),
    ((401947/500000),(1)),
    ((135559/1000000),(195553/500000)),
    ((394357/500000),(1)),
    ((51447/62500),(1)),
    ((624233/1000000),(417761/500000)),
    ((344703/500000),(433127/500000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨12,3,true,(83747/200000)⟩,
    ⟨13,9,false,(195451/500000)⟩,
    ⟨14,1,true,(119109/1000000)⟩,
    ⟨15,4,true,(65029/200000)⟩,
    ⟨16,3,false,(58017/100000)⟩,
    ⟨16,4,false,(128143/250000)⟩,
    ⟨16,10,true,(812573/1000000)⟩,
    ⟨16,11,true,(167713/200000)⟩]

def state2 : Box := [((135559/1000000),(451653/1000000)),
    ((119109/1000000),(349/1000)),
    ((271989/500000),(79751/100000)),
    ((83747/200000),(58017/100000)),
    ((65029/200000),(128143/250000)),
    ((33981/50000),(99637/100000)),
    ((5813/40000),(21551/62500)),
    ((269357/1000000),(21281/40000)),
    ((401947/500000),(1)),
    ((135559/1000000),(195451/500000)),
    ((812573/1000000),(1)),
    ((167713/200000),(1)),
    ((624233/1000000),(417761/500000)),
    ((344703/500000),(433127/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨17,12,false,(208141/250000)⟩,
    ⟨0,0,true,(137087/1000000)⟩,
    ⟨1,0,false,(56213/125000)⟩,
    ⟨1,7,true,(271017/1000000)⟩,
    ⟨2,7,false,(530817/1000000)⟩,
    ⟨3,9,true,(137087/1000000)⟩,
    ⟨4,6,false,(342827/1000000)⟩,
    ⟨5,6,true,(2328/15625)⟩]

def state3 : Box := [((137087/1000000),(56213/125000)),
    ((119109/1000000),(349/1000)),
    ((271989/500000),(79751/100000)),
    ((83747/200000),(58017/100000)),
    ((65029/200000),(128143/250000)),
    ((33981/50000),(99637/100000)),
    ((2328/15625),(342827/1000000)),
    ((271017/1000000),(530817/1000000)),
    ((401947/500000),(1)),
    ((137087/1000000),(195451/500000)),
    ((812573/1000000),(1)),
    ((167713/200000),(1)),
    ((624233/1000000),(208141/250000)),
    ((344703/500000),(433127/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,2,false,(197527/250000)⟩,
    ⟨6,8,true,(203007/250000)⟩,
    ⟨6,9,false,(376233/1000000)⟩,
    ⟨7,12,true,(640421/1000000)⟩,
    ⟨7,13,true,(350379/500000)⟩,
    ⟨8,8,false,(97629/100000)⟩,
    ⟨9,5,false,(489483/500000)⟩,
    ⟨10,13,false,(862193/1000000)⟩]

def state4 : Box := [((137087/1000000),(56213/125000)),
    ((119109/1000000),(349/1000)),
    ((271989/500000),(197527/250000)),
    ((83747/200000),(58017/100000)),
    ((65029/200000),(128143/250000)),
    ((33981/50000),(489483/500000)),
    ((2328/15625),(342827/1000000)),
    ((271017/1000000),(530817/1000000)),
    ((203007/250000),(97629/100000)),
    ((137087/1000000),(376233/1000000)),
    ((812573/1000000),(1)),
    ((167713/200000),(1)),
    ((640421/1000000),(208141/250000)),
    ((350379/500000),(862193/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨11,2,true,(553649/1000000)⟩,
    ⟨11,5,true,(685987/1000000)⟩,
    ⟨12,3,true,(422299/1000000)⟩,
    ⟨13,9,false,(185907/500000)⟩,
    ⟨14,1,true,(61633/500000)⟩,
    ⟨15,4,true,(162683/500000)⟩,
    ⟨16,3,false,(9063/15625)⟩,
    ⟨16,4,false,(101913/200000)⟩]

def state5 : Box := [((137087/1000000),(56213/125000)),
    ((61633/500000),(349/1000)),
    ((553649/1000000),(197527/250000)),
    ((422299/1000000),(9063/15625)),
    ((162683/500000),(101913/200000)),
    ((685987/1000000),(489483/500000)),
    ((2328/15625),(342827/1000000)),
    ((271017/1000000),(530817/1000000)),
    ((203007/250000),(97629/100000)),
    ((137087/1000000),(185907/500000)),
    ((812573/1000000),(1)),
    ((167713/200000),(1)),
    ((640421/1000000),(208141/250000)),
    ((350379/500000),(862193/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨16,10,true,(815801/1000000)⟩,
    ⟨16,11,true,(842267/1000000)⟩,
    ⟨17,12,false,(831531/1000000)⟩,
    ⟨0,0,true,(139463/1000000)⟩,
    ⟨1,0,false,(445913/1000000)⟩,
    ⟨1,7,true,(274603/1000000)⟩,
    ⟨2,7,false,(523537/1000000)⟩,
    ⟨3,9,true,(139463/1000000)⟩]

def state6 : Box := [((139463/1000000),(445913/1000000)),
    ((61633/500000),(349/1000)),
    ((553649/1000000),(197527/250000)),
    ((422299/1000000),(9063/15625)),
    ((162683/500000),(101913/200000)),
    ((685987/1000000),(489483/500000)),
    ((2328/15625),(342827/1000000)),
    ((274603/1000000),(523537/1000000)),
    ((203007/250000),(97629/100000)),
    ((139463/1000000),(185907/500000)),
    ((815801/1000000),(1)),
    ((842267/1000000),(1)),
    ((640421/1000000),(831531/1000000)),
    ((350379/500000),(862193/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,6,false,(170031/500000)⟩,
    ⟨5,6,true,(152343/1000000)⟩,
    ⟨6,2,false,(378847/500000)⟩,
    ⟨6,8,true,(164261/200000)⟩,
    ⟨6,9,false,(68173/200000)⟩,
    ⟨7,12,true,(323639/500000)⟩,
    ⟨7,13,true,(352207/500000)⟩,
    ⟨8,8,false,(97179/100000)⟩]

def state7 : Box := [((139463/1000000),(445913/1000000)),
    ((61633/500000),(349/1000)),
    ((553649/1000000),(378847/500000)),
    ((422299/1000000),(9063/15625)),
    ((162683/500000),(101913/200000)),
    ((685987/1000000),(489483/500000)),
    ((152343/1000000),(170031/500000)),
    ((274603/1000000),(523537/1000000)),
    ((164261/200000),(97179/100000)),
    ((139463/1000000),(68173/200000)),
    ((815801/1000000),(1)),
    ((842267/1000000),(1)),
    ((323639/500000),(831531/1000000)),
    ((352207/500000),(862193/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨9,5,false,(487129/500000)⟩,
    ⟨10,13,false,(215537/250000)⟩,
    ⟨11,2,true,(139081/250000)⟩,
    ⟨11,5,true,(715333/1000000)⟩,
    ⟨12,3,true,(212151/500000)⟩,
    ⟨14,1,true,(2567/20000)⟩,
    ⟨15,4,true,(5099/15625)⟩,
    ⟨16,3,false,(579427/1000000)⟩]

def state8 : Box := [((139463/1000000),(445913/1000000)),
    ((2567/20000),(349/1000)),
    ((139081/250000),(378847/500000)),
    ((212151/500000),(579427/1000000)),
    ((5099/15625),(101913/200000)),
    ((715333/1000000),(487129/500000)),
    ((152343/1000000),(170031/500000)),
    ((274603/1000000),(523537/1000000)),
    ((164261/200000),(97179/100000)),
    ((139463/1000000),(68173/200000)),
    ((815801/1000000),(1)),
    ((842267/1000000),(1)),
    ((323639/500000),(831531/1000000)),
    ((352207/500000),(215537/250000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨16,4,false,(507859/1000000)⟩,
    ⟨16,10,true,(818477/1000000)⟩,
    ⟨16,11,true,(6759/8000)⟩,
    ⟨17,12,false,(166189/200000)⟩,
    ⟨0,0,true,(36943/250000)⟩,
    ⟨1,0,false,(347/800)⟩,
    ⟨1,7,true,(282899/1000000)⟩,
    ⟨2,7,false,(25757/50000)⟩]

def state9 : Box := [((36943/250000),(347/800)),
    ((2567/20000),(349/1000)),
    ((139081/250000),(378847/500000)),
    ((212151/500000),(579427/1000000)),
    ((5099/15625),(507859/1000000)),
    ((715333/1000000),(487129/500000)),
    ((152343/1000000),(170031/500000)),
    ((282899/1000000),(25757/50000)),
    ((164261/200000),(97179/100000)),
    ((139463/1000000),(68173/200000)),
    ((818477/1000000),(1)),
    ((6759/8000),(1)),
    ((323639/500000),(166189/200000)),
    ((352207/500000),(215537/250000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨3,9,true,(36943/250000)⟩,
    ⟨4,6,false,(67567/200000)⟩,
    ⟨5,6,true,(77971/500000)⟩,
    ⟨6,2,false,(746683/1000000)⟩,
    ⟨6,8,true,(414989/500000)⟩,
    ⟨6,9,false,(166487/500000)⟩,
    ⟨7,12,true,(649189/1000000)⟩,
    ⟨7,13,true,(706823/1000000)⟩]

def state10 : Box := [((36943/250000),(347/800)),
    ((2567/20000),(349/1000)),
    ((139081/250000),(746683/1000000)),
    ((212151/500000),(579427/1000000)),
    ((5099/15625),(507859/1000000)),
    ((715333/1000000),(487129/500000)),
    ((77971/500000),(67567/200000)),
    ((282899/1000000),(25757/50000)),
    ((414989/500000),(97179/100000)),
    ((36943/250000),(166487/500000)),
    ((818477/1000000),(1)),
    ((6759/8000),(1)),
    ((649189/1000000),(166189/200000)),
    ((706823/1000000),(215537/250000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨8,8,false,(48259/50000)⟩,
    ⟨9,5,false,(97111/100000)⟩,
    ⟨10,13,false,(861949/1000000)⟩,
    ⟨11,2,true,(34883/62500)⟩,
    ⟨11,5,true,(362941/500000)⟩,
    ⟨12,3,true,(53347/125000)⟩,
    ⟨14,1,true,(27569/200000)⟩,
    ⟨15,4,true,(65333/200000)⟩]

def state11 : Box := [((36943/250000),(347/800)),
    ((27569/200000),(349/1000)),
    ((34883/62500),(746683/1000000)),
    ((53347/125000),(579427/1000000)),
    ((65333/200000),(507859/1000000)),
    ((362941/500000),(97111/100000)),
    ((77971/500000),(67567/200000)),
    ((282899/1000000),(25757/50000)),
    ((414989/500000),(48259/50000)),
    ((36943/250000),(166487/500000)),
    ((818477/1000000),(1)),
    ((6759/8000),(1)),
    ((649189/1000000),(166189/200000)),
    ((706823/1000000),(861949/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨16,3,false,(289611/500000)⟩,
    ⟨16,4,false,(101147/200000)⟩,
    ⟨16,10,true,(82093/100000)⟩,
    ⟨16,11,true,(423777/500000)⟩,
    ⟨17,12,false,(166043/200000)⟩,
    ⟨0,0,true,(152749/1000000)⟩,
    ⟨1,0,false,(105321/250000)⟩,
    ⟨1,7,true,(288481/1000000)⟩]

def state12 : Box := [((152749/1000000),(105321/250000)),
    ((27569/200000),(349/1000)),
    ((34883/62500),(746683/1000000)),
    ((53347/125000),(289611/500000)),
    ((65333/200000),(101147/200000)),
    ((362941/500000),(97111/100000)),
    ((77971/500000),(67567/200000)),
    ((288481/1000000),(25757/50000)),
    ((414989/500000),(48259/50000)),
    ((36943/250000),(166487/500000)),
    ((82093/100000),(1)),
    ((423777/500000),(1)),
    ((649189/1000000),(166043/200000)),
    ((706823/1000000),(861949/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨2,7,false,(507349/1000000)⟩,
    ⟨3,9,true,(152749/1000000)⟩,
    ⟨4,6,false,(2097/6250)⟩,
    ⟨5,6,true,(32319/200000)⟩,
    ⟨6,2,false,(734641/1000000)⟩,
    ⟨6,8,true,(52201/62500)⟩,
    ⟨6,9,false,(323111/1000000)⟩,
    ⟨7,12,true,(325533/500000)⟩]

def state13 : Box := [((152749/1000000),(105321/250000)),
    ((27569/200000),(349/1000)),
    ((34883/62500),(734641/1000000)),
    ((53347/125000),(289611/500000)),
    ((65333/200000),(101147/200000)),
    ((362941/500000),(97111/100000)),
    ((32319/200000),(2097/6250)),
    ((288481/1000000),(507349/1000000)),
    ((52201/62500),(48259/50000)),
    ((152749/1000000),(323111/1000000)),
    ((82093/100000),(1)),
    ((423777/500000),(1)),
    ((325533/500000),(166043/200000)),
    ((706823/1000000),(861949/1000000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,13,true,(141887/200000)⟩,
    ⟨8,8,false,(38419/40000)⟩,
    ⟨9,5,false,(483913/500000)⟩,
    ⟨10,13,false,(430941/500000)⟩,
    ⟨11,2,true,(280011/500000)⟩,
    ⟨11,5,true,(36889/50000)⟩,
    ⟨12,3,true,(107869/250000)⟩,
    ⟨14,1,true,(73681/500000)⟩]

def state14 : Box := [((152749/1000000),(105321/250000)),
    ((73681/500000),(349/1000)),
    ((280011/500000),(734641/1000000)),
    ((107869/250000),(289611/500000)),
    ((65333/200000),(101147/200000)),
    ((36889/50000),(483913/500000)),
    ((32319/200000),(2097/6250)),
    ((288481/1000000),(507349/1000000)),
    ((52201/62500),(38419/40000)),
    ((152749/1000000),(323111/1000000)),
    ((82093/100000),(1)),
    ((423777/500000),(1)),
    ((325533/500000),(166043/200000)),
    ((141887/200000),(430941/500000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨15,4,true,(13081/40000)⟩,
    ⟨16,3,false,(578997/1000000)⟩,
    ⟨16,4,false,(501649/1000000)⟩,
    ⟨16,10,true,(25793/31250)⟩,
    ⟨16,11,true,(852479/1000000)⟩,
    ⟨17,12,false,(207203/250000)⟩,
    ⟨0,0,true,(158357/1000000)⟩,
    ⟨1,0,false,(51381/125000)⟩]

def state15 : Box := [((158357/1000000),(51381/125000)),
    ((73681/500000),(349/1000)),
    ((280011/500000),(734641/1000000)),
    ((107869/250000),(578997/1000000)),
    ((13081/40000),(501649/1000000)),
    ((36889/50000),(483913/500000)),
    ((32319/200000),(2097/6250)),
    ((288481/1000000),(507349/1000000)),
    ((52201/62500),(38419/40000)),
    ((152749/1000000),(323111/1000000)),
    ((25793/31250),(1)),
    ((852479/1000000),(1)),
    ((325533/500000),(207203/250000)),
    ((141887/200000),(430941/500000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨1,7,true,(295491/1000000)⟩,
    ⟨2,7,false,(250269/500000)⟩,
    ⟨3,9,true,(158357/1000000)⟩,
    ⟨4,6,false,(332407/1000000)⟩,
    ⟨5,6,true,(167241/1000000)⟩,
    ⟨6,2,false,(90563/125000)⟩,
    ⟨6,8,true,(840979/1000000)⟩,
    ⟨6,9,false,(31561/100000)⟩]

def state16 : Box := [((158357/1000000),(51381/125000)),
    ((73681/500000),(349/1000)),
    ((280011/500000),(90563/125000)),
    ((107869/250000),(578997/1000000)),
    ((13081/40000),(501649/1000000)),
    ((36889/50000),(483913/500000)),
    ((167241/1000000),(332407/1000000)),
    ((295491/1000000),(250269/500000)),
    ((840979/1000000),(38419/40000)),
    ((158357/1000000),(31561/100000)),
    ((25793/31250),(1)),
    ((852479/1000000),(1)),
    ((325533/500000),(207203/250000)),
    ((141887/200000),(430941/500000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨7,12,true,(654099/1000000)⟩,
    ⟨7,13,true,(357143/500000)⟩,
    ⟨8,8,false,(953573/1000000)⟩,
    ⟨8,10,false,(990507/1000000)⟩,
    ⟨9,5,false,(480571/500000)⟩,
    ⟨10,13,false,(859831/1000000)⟩,
    ⟨11,2,true,(140979/250000)⟩,
    ⟨11,5,true,(748103/1000000)⟩]

def state17 : Box := [((158357/1000000),(51381/125000)),
    ((73681/500000),(349/1000)),
    ((140979/250000),(90563/125000)),
    ((107869/250000),(578997/1000000)),
    ((13081/40000),(501649/1000000)),
    ((748103/1000000),(480571/500000)),
    ((167241/1000000),(332407/1000000)),
    ((295491/1000000),(250269/500000)),
    ((840979/1000000),(953573/1000000)),
    ((158357/1000000),(31561/100000)),
    ((25793/31250),(990507/1000000)),
    ((852479/1000000),(1)),
    ((654099/1000000),(207203/250000)),
    ((357143/500000),(859831/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,3,true,(436293/1000000)⟩,
    ⟨14,1,true,(78221/500000)⟩,
    ⟨15,4,true,(327329/1000000)⟩,
    ⟨16,3,false,(572777/1000000)⟩,
    ⟨16,4,false,(487897/1000000)⟩,
    ⟨16,10,true,(829939/1000000)⟩,
    ⟨16,11,true,(432721/500000)⟩,
    ⟨17,12,false,(822667/1000000)⟩]

def state18 : Box := [((158357/1000000),(51381/125000)),
    ((78221/500000),(349/1000)),
    ((140979/250000),(90563/125000)),
    ((436293/1000000),(572777/1000000)),
    ((327329/1000000),(487897/1000000)),
    ((748103/1000000),(480571/500000)),
    ((167241/1000000),(332407/1000000)),
    ((295491/1000000),(250269/500000)),
    ((840979/1000000),(953573/1000000)),
    ((158357/1000000),(31561/100000)),
    ((829939/1000000),(990507/1000000)),
    ((432721/500000),(1)),
    ((654099/1000000),(822667/1000000)),
    ((357143/500000),(859831/1000000))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def final : Box := state18

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context9.given) : Box.Holds initial phys := by
  have hs := Context9.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context9.given := by
    have hc : Context9.given.all (Context9.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage25Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context9.given) : Box.Holds final phys := by
  have hs := Context9.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage26Coordinates
