module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context8
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage21Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage21Areas

/-! The coordinate refinements of stage 22 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Coordinates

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

def initial : Box := [((33263/250000),(284183/500000)),
    ((13409/125000),(349/1000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(306519/500000)),
    ((279/1000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((8467/62500),(37781/100000)),
    ((132239/500000),(120813/200000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((757313/1000000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage21Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor1.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[6,13]),
    ((-1),[0,6]),
    ((-1),[7,12]),
    ((1),[0,12]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[4,7]),
    ((-1),[1,7]),
    ((-1),[6]),
    ((1),[1]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,5,6)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor13 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor13.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor15 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-156669/500000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage21Areas.bound98 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hv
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
    factor15]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨5,6,false,(72063/200000)⟩,
    ⟨15,4,true,(295951/1000000)⟩,
    ⟨2,0,false,(282109/500000)⟩,
    ⟨3,7,false,(593561/1000000)⟩,
    ⟨5,6,false,(358501/1000000)⟩,
    ⟨6,6,true,(136599/1000000)⟩,
    ⟨8,3,false,(603721/1000000)⟩,
    ⟨8,10,true,(96783/125000)⟩]

def state0 : Box := [((33263/250000),(282109/500000)),
    ((13409/125000),(349/1000)),
    ((135501/250000),(161249/200000)),
    ((4167/10000),(603721/1000000)),
    ((295951/1000000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((136599/1000000),(358501/1000000)),
    ((132239/500000),(593561/1000000)),
    ((793109/1000000),(1)),
    ((33263/250000),(20499/50000)),
    ((96783/125000),(1)),
    ((401831/500000),(1)),
    ((298937/500000),(840563/1000000)),
    ((337337/500000),(871013/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨8,11,true,(812979/1000000)⟩,
    ⟨9,12,true,(611077/1000000)⟩,
    ⟨9,13,true,(136177/200000)⟩,
    ⟨11,13,false,(867907/1000000)⟩,
    ⟨14,2,false,(802409/1000000)⟩,
    ⟨14,9,false,(400663/1000000)⟩,
    ⟨0,0,true,(66893/500000)⟩,
    ⟨1,1,true,(107363/1000000)⟩]

def state1 : Box := [((66893/500000),(282109/500000)),
    ((107363/1000000),(349/1000)),
    ((135501/250000),(802409/1000000)),
    ((4167/10000),(603721/1000000)),
    ((295951/1000000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((136599/1000000),(358501/1000000)),
    ((132239/500000),(593561/1000000)),
    ((793109/1000000),(1)),
    ((33263/250000),(400663/1000000)),
    ((96783/125000),(1)),
    ((812979/1000000),(1)),
    ((611077/1000000),(840563/1000000)),
    ((136177/200000),(867907/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨2,0,false,(547427/1000000)⟩,
    ⟨2,7,true,(265431/1000000)⟩,
    ⟨3,7,false,(583253/1000000)⟩,
    ⟨4,9,true,(33451/250000)⟩,
    ⟨5,6,false,(356721/1000000)⟩,
    ⟨6,6,true,(137743/1000000)⟩,
    ⟨7,2,false,(802093/1000000)⟩,
    ⟨7,8,true,(159511/200000)⟩]

def state2 : Box := [((66893/500000),(547427/1000000)),
    ((107363/1000000),(349/1000)),
    ((135501/250000),(802093/1000000)),
    ((4167/10000),(603721/1000000)),
    ((295951/1000000),(521687/1000000)),
    ((672257/1000000),(1)),
    ((137743/1000000),(356721/1000000)),
    ((265431/1000000),(583253/1000000)),
    ((159511/200000),(1)),
    ((33451/250000),(400663/1000000)),
    ((96783/125000),(1)),
    ((812979/1000000),(1)),
    ((611077/1000000),(840563/1000000)),
    ((136177/200000),(867907/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨9,12,true,(307413/500000)⟩,
    ⟨12,5,true,(675737/1000000)⟩,
    ⟨13,3,true,(208371/500000)⟩,
    ⟨15,4,true,(11849/40000)⟩,
    ⟨0,0,true,(16733/125000)⟩,
    ⟨1,1,true,(107373/1000000)⟩,
    ⟨2,0,false,(265509/500000)⟩,
    ⟨2,7,true,(66457/250000)⟩]

def state3 : Box := [((16733/125000),(265509/500000)),
    ((107373/1000000),(349/1000)),
    ((135501/250000),(802093/1000000)),
    ((208371/500000),(603721/1000000)),
    ((11849/40000),(521687/1000000)),
    ((675737/1000000),(1)),
    ((137743/1000000),(356721/1000000)),
    ((66457/250000),(583253/1000000)),
    ((159511/200000),(1)),
    ((33451/250000),(400663/1000000)),
    ((96783/125000),(1)),
    ((812979/1000000),(1)),
    ((307413/500000),(840563/1000000)),
    ((136177/200000),(867907/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨3,7,false,(575219/1000000)⟩,
    ⟨4,9,true,(66933/500000)⟩,
    ⟨5,6,false,(355333/1000000)⟩,
    ⟨6,6,true,(13861/100000)⟩,
    ⟨7,2,false,(802067/1000000)⟩,
    ⟨7,8,true,(398801/500000)⟩,
    ⟨8,3,false,(603567/1000000)⟩,
    ⟨8,4,false,(521653/1000000)⟩]

def state4 : Box := [((16733/125000),(265509/500000)),
    ((107373/1000000),(349/1000)),
    ((135501/250000),(802067/1000000)),
    ((208371/500000),(603567/1000000)),
    ((11849/40000),(521653/1000000)),
    ((675737/1000000),(1)),
    ((13861/100000),(355333/1000000)),
    ((66457/250000),(575219/1000000)),
    ((398801/500000),(1)),
    ((66933/500000),(400663/1000000)),
    ((96783/125000),(1)),
    ((812979/1000000),(1)),
    ((307413/500000),(840563/1000000)),
    ((136177/200000),(867907/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨8,10,true,(193643/250000)⟩,
    ⟨8,11,true,(32527/40000)⟩,
    ⟨9,12,true,(615061/1000000)⟩,
    ⟨9,13,true,(34051/50000)⟩,
    ⟨10,12,false,(840551/1000000)⟩,
    ⟨11,13,false,(54241/62500)⟩,
    ⟨12,5,true,(675759/1000000)⟩,
    ⟨13,3,true,(416747/1000000)⟩]

def state5 : Box := [((16733/125000),(265509/500000)),
    ((107373/1000000),(349/1000)),
    ((135501/250000),(802067/1000000)),
    ((416747/1000000),(603567/1000000)),
    ((11849/40000),(521653/1000000)),
    ((675759/1000000),(1)),
    ((13861/100000),(355333/1000000)),
    ((66457/250000),(575219/1000000)),
    ((398801/500000),(1)),
    ((66933/500000),(400663/1000000)),
    ((193643/250000),(1)),
    ((32527/40000),(1)),
    ((615061/1000000),(840551/1000000)),
    ((34051/50000),(54241/62500))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨14,2,false,(401001/500000)⟩,
    ⟨14,9,false,(400509/1000000)⟩,
    ⟨15,4,true,(148113/500000)⟩,
    ⟨0,0,true,(33471/250000)⟩,
    ⟨1,1,true,(859/8000)⟩,
    ⟨2,0,false,(518307/1000000)⟩,
    ⟨2,7,true,(266091/1000000)⟩,
    ⟨3,7,false,(142261/250000)⟩]

def state6 : Box := [((33471/250000),(518307/1000000)),
    ((859/8000),(349/1000)),
    ((135501/250000),(401001/500000)),
    ((416747/1000000),(603567/1000000)),
    ((148113/500000),(521653/1000000)),
    ((675759/1000000),(1)),
    ((13861/100000),(355333/1000000)),
    ((266091/1000000),(142261/250000)),
    ((398801/500000),(1)),
    ((66933/500000),(400509/1000000)),
    ((193643/250000),(1)),
    ((32527/40000),(1)),
    ((615061/1000000),(840551/1000000)),
    ((34051/50000),(54241/62500))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,9,true,(33471/250000)⟩,
    ⟨5,6,false,(44281/125000)⟩,
    ⟨6,6,true,(139273/1000000)⟩,
    ⟨7,2,false,(160399/200000)⟩,
    ⟨7,8,true,(797681/1000000)⟩,
    ⟨8,3,false,(301783/500000)⟩,
    ⟨8,4,false,(521649/1000000)⟩,
    ⟨8,10,true,(774577/1000000)⟩]

def state7 : Box := [((33471/250000),(518307/1000000)),
    ((859/8000),(349/1000)),
    ((135501/250000),(160399/200000)),
    ((416747/1000000),(301783/500000)),
    ((148113/500000),(521649/1000000)),
    ((675759/1000000),(1)),
    ((139273/1000000),(44281/125000)),
    ((266091/1000000),(142261/250000)),
    ((797681/1000000),(1)),
    ((33471/250000),(400509/1000000)),
    ((774577/1000000),(1)),
    ((32527/40000),(1)),
    ((615061/1000000),(840551/1000000)),
    ((34051/50000),(54241/62500))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,11,true,(813181/1000000)⟩,
    ⟨9,12,true,(307563/500000)⟩,
    ⟨9,13,true,(136207/200000)⟩,
    ⟨10,12,false,(16811/20000)⟩,
    ⟨12,5,true,(675819/1000000)⟩,
    ⟨13,3,true,(104187/250000)⟩,
    ⟨14,2,false,(400997/500000)⟩,
    ⟨14,9,false,(100127/250000)⟩]

def state8 : Box := [((33471/250000),(518307/1000000)),
    ((859/8000),(349/1000)),
    ((135501/250000),(400997/500000)),
    ((104187/250000),(301783/500000)),
    ((148113/500000),(521649/1000000)),
    ((675819/1000000),(1)),
    ((139273/1000000),(44281/125000)),
    ((266091/1000000),(142261/250000)),
    ((797681/1000000),(1)),
    ((33471/250000),(100127/250000)),
    ((774577/1000000),(1)),
    ((813181/1000000),(1)),
    ((307563/500000),(16811/20000)),
    ((136207/200000),(54241/62500))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,true,(296231/1000000)⟩,
    ⟨0,0,true,(66943/500000)⟩,
    ⟨1,1,true,(6711/62500)⟩,
    ⟨2,0,false,(508573/1000000)⟩,
    ⟨2,7,true,(266281/1000000)⟩,
    ⟨3,7,false,(282147/500000)⟩,
    ⟨4,9,true,(66943/500000)⟩,
    ⟨5,6,false,(14137/40000)⟩]

def state9 : Box := [((66943/500000),(508573/1000000)),
    ((6711/62500),(349/1000)),
    ((135501/250000),(400997/500000)),
    ((104187/250000),(301783/500000)),
    ((296231/1000000),(521649/1000000)),
    ((675819/1000000),(1)),
    ((139273/1000000),(14137/40000)),
    ((266281/1000000),(282147/500000)),
    ((797681/1000000),(1)),
    ((66943/500000),(100127/250000)),
    ((774577/1000000),(1)),
    ((813181/1000000),(1)),
    ((307563/500000),(16811/20000)),
    ((136207/200000),(54241/62500))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨6,6,true,(17473/125000)⟩,
    ⟨7,2,false,(801993/1000000)⟩,
    ⟨7,8,true,(797683/1000000)⟩,
    ⟨8,3,false,(150891/250000)⟩,
    ⟨8,4,false,(32603/62500)⟩,
    ⟨8,10,true,(774583/1000000)⟩,
    ⟨8,11,true,(12706/15625)⟩,
    ⟨9,12,true,(61513/100000)⟩]

def state10 : Box := [((66943/500000),(508573/1000000)),
    ((6711/62500),(349/1000)),
    ((135501/250000),(801993/1000000)),
    ((104187/250000),(150891/250000)),
    ((296231/1000000),(32603/62500)),
    ((675819/1000000),(1)),
    ((17473/125000),(14137/40000)),
    ((266281/1000000),(282147/500000)),
    ((797683/1000000),(1)),
    ((66943/500000),(100127/250000)),
    ((774583/1000000),(1)),
    ((12706/15625),(1)),
    ((61513/100000),(16811/20000)),
    ((136207/200000),(54241/62500))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,13,true,(340519/500000)⟩,
    ⟨11,13,false,(173571/200000)⟩,
    ⟨12,5,true,(675821/1000000)⟩,
    ⟨14,9,false,(200253/500000)⟩]

def state11 : Box := [((66943/500000),(508573/1000000)),
    ((6711/62500),(349/1000)),
    ((135501/250000),(801993/1000000)),
    ((104187/250000),(150891/250000)),
    ((296231/1000000),(32603/62500)),
    ((675821/1000000),(1)),
    ((17473/125000),(14137/40000)),
    ((266281/1000000),(282147/500000)),
    ((797683/1000000),(1)),
    ((66943/500000),(200253/500000)),
    ((774583/1000000),(1)),
    ((12706/15625),(1)),
    ((61513/100000),(16811/20000)),
    ((340519/500000),(173571/200000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def final : Box := state11

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds initial phys := by
  have hs := Context8.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hc : Context8.given.all (Context8.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage21Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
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
  have h8 := refineBox_sound h7 hf refine7
  have h9 := refineBox_sound h8 hf refine8
  have h10 := refineBox_sound h9 hf refine9
  have h11 := refineBox_sound h10 hf refine10
  have h12 := refineBox_sound h11 hf refine11
  exact h12

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Coordinates
