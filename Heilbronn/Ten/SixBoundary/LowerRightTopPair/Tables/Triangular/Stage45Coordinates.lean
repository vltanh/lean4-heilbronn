module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage44Areas

/-! The coordinate refinements of stage 45 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Coordinates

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

def initial : Box := [((32357/250000),(12337/31250)),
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

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage44Coordinates.final = initial := by decide +kernel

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

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor12.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor14 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-1499/5000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage44Areas.bound1911 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1303631/1000000),[]),
    ((-1),[3,10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage44Areas.bound1914 S ht hs'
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
    factor15]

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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(12943/100000)⟩,
    ⟨1,1,true,(53543/500000)⟩,
    ⟨2,0,false,(197353/500000)⟩,
    ⟨2,7,true,(39401/125000)⟩,
    ⟨3,4,true,(53543/500000)⟩,
    ⟨4,9,true,(12943/100000)⟩,
    ⟨5,4,false,(186233/500000)⟩,
    ⟨5,10,true,(12499/15625)⟩]

def state0 : Box := [((12943/100000),(197353/500000)),
    ((53543/500000),(336389/1000000)),
    ((608439/1000000),(825617/1000000)),
    ((104153/250000),(331367/500000)),
    ((53543/500000),(186233/500000)),
    ((5623/8000),(997887/1000000)),
    ((40383/125000),(94329/200000)),
    ((39401/125000),(494783/1000000)),
    ((825163/1000000),(1)),
    ((12943/100000),(17009/40000)),
    ((12499/15625),(1)),
    ((376939/500000),(1)),
    ((425907/1000000),(387989/500000)),
    ((667111/1000000),(895847/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨6,1,false,(336307/1000000)⟩,
    ⟨6,6,true,(323077/1000000)⟩,
    ⟨7,2,false,(51601/62500)⟩,
    ⟨7,8,true,(825237/1000000)⟩,
    ⟨7,9,false,(53153/125000)⟩,
    ⟨8,2,true,(152119/250000)⟩,
    ⟨8,5,true,(10983/15625)⟩,
    ⟨8,6,false,(117907/250000)⟩]

def state1 : Box := [((12943/100000),(197353/500000)),
    ((53543/500000),(336307/1000000)),
    ((152119/250000),(51601/62500)),
    ((104153/250000),(331367/500000)),
    ((53543/500000),(186233/500000)),
    ((10983/15625),(997887/1000000)),
    ((323077/1000000),(117907/250000)),
    ((39401/125000),(494783/1000000)),
    ((825237/1000000),(1)),
    ((12943/100000),(53153/125000)),
    ((12499/15625),(1)),
    ((376939/500000),(1)),
    ((425907/1000000),(387989/500000)),
    ((667111/1000000),(895847/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨8,7,false,(98951/200000)⟩,
    ⟨9,12,true,(53239/125000)⟩,
    ⟨9,13,true,(66713/100000)⟩,
    ⟨10,5,false,(249471/250000)⟩,
    ⟨12,3,true,(416613/1000000)⟩,
    ⟨13,9,false,(425201/1000000)⟩,
    ⟨14,12,false,(30819/40000)⟩,
    ⟨15,3,false,(131991/200000)⟩]

def state2 : Box := [((12943/100000),(197353/500000)),
    ((53543/500000),(336307/1000000)),
    ((152119/250000),(51601/62500)),
    ((416613/1000000),(131991/200000)),
    ((53543/500000),(186233/500000)),
    ((10983/15625),(249471/250000)),
    ((323077/1000000),(117907/250000)),
    ((39401/125000),(98951/200000)),
    ((825237/1000000),(1)),
    ((12943/100000),(425201/1000000)),
    ((12499/15625),(1)),
    ((376939/500000),(1)),
    ((53239/125000),(30819/40000)),
    ((66713/100000),(895847/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨15,11,true,(378329/500000)⟩,
    ⟨2,0,false,(49333/125000)⟩,
    ⟨2,7,true,(78803/250000)⟩,
    ⟨5,4,false,(371491/1000000)⟩,
    ⟨6,1,false,(336277/1000000)⟩,
    ⟨6,6,true,(8077/25000)⟩,
    ⟨7,2,false,(412351/500000)⟩,
    ⟨7,8,true,(41309/50000)⟩]

def state3 : Box := [((12943/100000),(49333/125000)),
    ((53543/500000),(336277/1000000)),
    ((152119/250000),(412351/500000)),
    ((416613/1000000),(131991/200000)),
    ((53543/500000),(371491/1000000)),
    ((10983/15625),(249471/250000)),
    ((8077/25000),(117907/250000)),
    ((78803/250000),(98951/200000)),
    ((41309/50000),(1)),
    ((12943/100000),(425201/1000000)),
    ((12499/15625),(1)),
    ((378329/500000),(1)),
    ((53239/125000),(30819/40000)),
    ((66713/100000),(895847/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨7,9,false,(211211/500000)⟩,
    ⟨8,2,true,(304243/500000)⟩,
    ⟨8,5,true,(703629/1000000)⟩,
    ⟨8,6,false,(235499/500000)⟩,
    ⟨8,7,false,(30887/62500)⟩,
    ⟨9,12,true,(425913/1000000)⟩,
    ⟨9,13,true,(335363/500000)⟩,
    ⟨10,5,false,(995863/1000000)⟩]

def state4 : Box := [((12943/100000),(49333/125000)),
    ((53543/500000),(336277/1000000)),
    ((304243/500000),(412351/500000)),
    ((416613/1000000),(131991/200000)),
    ((53543/500000),(371491/1000000)),
    ((703629/1000000),(995863/1000000)),
    ((8077/25000),(235499/500000)),
    ((78803/250000),(30887/62500)),
    ((41309/50000),(1)),
    ((12943/100000),(211211/500000)),
    ((12499/15625),(1)),
    ((378329/500000),(1)),
    ((425913/1000000),(30819/40000)),
    ((335363/500000),(895847/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨13,9,false,(26401/62500)⟩,
    ⟨14,12,false,(384019/500000)⟩,
    ⟨0,0,true,(25919/200000)⟩,
    ⟨1,1,true,(107357/1000000)⟩,
    ⟨2,0,false,(49229/125000)⟩,
    ⟨2,7,true,(78831/250000)⟩,
    ⟨3,4,true,(107357/1000000)⟩,
    ⟨4,9,true,(32411/250000)⟩]

def state5 : Box := [((25919/200000),(49229/125000)),
    ((107357/1000000),(336277/1000000)),
    ((304243/500000),(412351/500000)),
    ((416613/1000000),(131991/200000)),
    ((107357/1000000),(371491/1000000)),
    ((703629/1000000),(995863/1000000)),
    ((8077/25000),(235499/500000)),
    ((78831/250000),(30887/62500)),
    ((41309/50000),(1)),
    ((32411/250000),(26401/62500)),
    ((12499/15625),(1)),
    ((378329/500000),(1)),
    ((425913/1000000),(384019/500000)),
    ((335363/500000),(895847/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨5,4,false,(92851/250000)⟩,
    ⟨5,10,true,(800207/1000000)⟩,
    ⟨6,1,false,(335287/1000000)⟩,
    ⟨6,6,true,(10103/31250)⟩,
    ⟨7,2,false,(103079/125000)⟩,
    ⟨7,8,true,(165263/200000)⟩,
    ⟨8,2,true,(609749/1000000)⟩,
    ⟨8,5,true,(70417/100000)⟩]

def state6 : Box := [((25919/200000),(49229/125000)),
    ((107357/1000000),(335287/1000000)),
    ((609749/1000000),(103079/125000)),
    ((416613/1000000),(131991/200000)),
    ((107357/1000000),(92851/250000)),
    ((70417/100000),(995863/1000000)),
    ((10103/31250),(235499/500000)),
    ((78831/250000),(30887/62500)),
    ((165263/200000),(1)),
    ((32411/250000),(26401/62500)),
    ((800207/1000000),(1)),
    ((378329/500000),(1)),
    ((425913/1000000),(384019/500000)),
    ((335363/500000),(895847/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨8,6,false,(23507/50000)⟩,
    ⟨8,7,false,(492659/1000000)⟩,
    ⟨9,12,true,(85227/200000)⟩,
    ⟨9,13,true,(168099/250000)⟩,
    ⟨10,5,false,(99583/100000)⟩,
    ⟨11,13,false,(111977/125000)⟩,
    ⟨12,3,true,(416739/1000000)⟩,
    ⟨13,9,false,(421647/1000000)⟩]

def state7 : Box := [((25919/200000),(49229/125000)),
    ((107357/1000000),(335287/1000000)),
    ((609749/1000000),(103079/125000)),
    ((416739/1000000),(131991/200000)),
    ((107357/1000000),(92851/250000)),
    ((70417/100000),(99583/100000)),
    ((10103/31250),(23507/50000)),
    ((78831/250000),(492659/1000000)),
    ((165263/200000),(1)),
    ((32411/250000),(421647/1000000)),
    ((800207/1000000),(1)),
    ((378329/500000),(1)),
    ((85227/200000),(384019/500000)),
    ((168099/250000),(111977/125000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨14,12,false,(47997/62500)⟩,
    ⟨15,3,false,(164963/250000)⟩,
    ⟨15,11,true,(756887/1000000)⟩,
    ⟨0,0,true,(129657/1000000)⟩,
    ⟨1,1,true,(13421/125000)⟩,
    ⟨2,0,false,(783/2000)⟩,
    ⟨2,7,true,(315469/1000000)⟩,
    ⟨3,4,true,(13421/125000)⟩]

def state8 : Box := [((129657/1000000),(783/2000)),
    ((13421/125000),(335287/1000000)),
    ((609749/1000000),(103079/125000)),
    ((416739/1000000),(164963/250000)),
    ((13421/125000),(92851/250000)),
    ((70417/100000),(99583/100000)),
    ((10103/31250),(23507/50000)),
    ((315469/1000000),(492659/1000000)),
    ((165263/200000),(1)),
    ((32411/250000),(421647/1000000)),
    ((800207/1000000),(1)),
    ((756887/1000000),(1)),
    ((85227/200000),(47997/62500)),
    ((168099/250000),(111977/125000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨4,9,true,(129659/1000000)⟩,
    ⟨5,4,false,(371321/1000000)⟩,
    ⟨5,10,true,(400109/500000)⟩,
    ⟨6,1,false,(83453/250000)⟩,
    ⟨6,6,true,(4043/12500)⟩,
    ⟨7,2,false,(824593/1000000)⟩,
    ⟨7,8,true,(206843/250000)⟩,
    ⟨7,9,false,(52693/125000)⟩]

def state9 : Box := [((129657/1000000),(783/2000)),
    ((13421/125000),(83453/250000)),
    ((609749/1000000),(824593/1000000)),
    ((416739/1000000),(164963/250000)),
    ((13421/125000),(371321/1000000)),
    ((70417/100000),(99583/100000)),
    ((4043/12500),(23507/50000)),
    ((315469/1000000),(492659/1000000)),
    ((206843/250000),(1)),
    ((129659/1000000),(52693/125000)),
    ((400109/500000),(1)),
    ((756887/1000000),(1)),
    ((85227/200000),(47997/62500)),
    ((168099/250000),(111977/125000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨8,2,true,(76263/125000)⟩,
    ⟨8,5,true,(352321/500000)⟩,
    ⟨8,6,false,(469981/1000000)⟩,
    ⟨8,7,false,(492441/1000000)⟩,
    ⟨9,12,true,(426261/1000000)⟩,
    ⟨9,13,true,(672549/1000000)⟩,
    ⟨10,5,false,(995663/1000000)⟩,
    ⟨11,13,false,(447907/500000)⟩]

def state10 : Box := [((129657/1000000),(783/2000)),
    ((13421/125000),(83453/250000)),
    ((76263/125000),(824593/1000000)),
    ((416739/1000000),(164963/250000)),
    ((13421/125000),(371321/1000000)),
    ((352321/500000),(995663/1000000)),
    ((4043/12500),(469981/1000000)),
    ((315469/1000000),(492441/1000000)),
    ((206843/250000),(1)),
    ((129659/1000000),(52693/125000)),
    ((400109/500000),(1)),
    ((756887/1000000),(1)),
    ((426261/1000000),(47997/62500)),
    ((672549/1000000),(447907/500000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨12,3,true,(83349/200000)⟩,
    ⟨13,9,false,(421327/1000000)⟩,
    ⟨14,12,false,(767747/1000000)⟩,
    ⟨15,3,false,(82481/125000)⟩,
    ⟨15,11,true,(756897/1000000)⟩,
    ⟨0,0,true,(64833/500000)⟩,
    ⟨1,1,true,(10739/100000)⟩,
    ⟨2,0,false,(391169/1000000)⟩]

def state11 : Box := [((64833/500000),(391169/1000000)),
    ((10739/100000),(83453/250000)),
    ((76263/125000),(824593/1000000)),
    ((83349/200000),(82481/125000)),
    ((13421/125000),(371321/1000000)),
    ((352321/500000),(995663/1000000)),
    ((4043/12500),(469981/1000000)),
    ((315469/1000000),(492441/1000000)),
    ((206843/250000),(1)),
    ((129659/1000000),(421327/1000000)),
    ((400109/500000),(1)),
    ((756897/1000000),(1)),
    ((426261/1000000),(767747/1000000)),
    ((672549/1000000),(447907/500000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨2,7,true,(157759/500000)⟩,
    ⟨3,4,true,(10739/100000)⟩,
    ⟨4,9,true,(12967/100000)⟩,
    ⟨5,4,false,(37131/100000)⟩,
    ⟨5,10,true,(10003/12500)⟩,
    ⟨6,1,false,(33349/100000)⟩,
    ⟨6,6,true,(80879/250000)⟩,
    ⟨7,2,false,(206147/250000)⟩]

def state12 : Box := [((64833/500000),(391169/1000000)),
    ((10739/100000),(33349/100000)),
    ((76263/125000),(206147/250000)),
    ((83349/200000),(82481/125000)),
    ((10739/100000),(37131/100000)),
    ((352321/500000),(995663/1000000)),
    ((80879/250000),(469981/1000000)),
    ((157759/500000),(492441/1000000)),
    ((206843/250000),(1)),
    ((12967/100000),(421327/1000000)),
    ((10003/12500),(1)),
    ((756897/1000000),(1)),
    ((426261/1000000),(767747/1000000)),
    ((672549/1000000),(447907/500000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨7,8,true,(165533/200000)⟩,
    ⟨7,9,false,(421323/1000000)⟩,
    ⟨8,2,true,(61033/100000)⟩,
    ⟨8,5,true,(704833/1000000)⟩,
    ⟨8,6,false,(234939/500000)⟩,
    ⟨8,7,false,(98449/200000)⟩,
    ⟨9,12,true,(85257/200000)⟩,
    ⟨9,13,true,(336347/500000)⟩]

def state13 : Box := [((64833/500000),(391169/1000000)),
    ((10739/100000),(33349/100000)),
    ((61033/100000),(206147/250000)),
    ((83349/200000),(82481/125000)),
    ((10739/100000),(37131/100000)),
    ((704833/1000000),(995663/1000000)),
    ((80879/250000),(234939/500000)),
    ((157759/500000),(98449/200000)),
    ((165533/200000),(1)),
    ((12967/100000),(421323/1000000)),
    ((10003/12500),(1)),
    ((756897/1000000),(1)),
    ((85257/200000),(767747/1000000)),
    ((336347/500000),(447907/500000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨10,5,false,(995653/1000000)⟩,
    ⟨11,13,false,(223953/250000)⟩,
    ⟨12,3,true,(83351/200000)⟩,
    ⟨13,9,false,(84237/200000)⟩,
    ⟨14,12,false,(191933/250000)⟩,
    ⟨15,3,false,(2062/3125)⟩,
    ⟨15,11,true,(151383/200000)⟩,
    ⟨0,0,true,(129671/1000000)⟩]

def state14 : Box := [((129671/1000000),(391169/1000000)),
    ((10739/100000),(33349/100000)),
    ((61033/100000),(206147/250000)),
    ((83351/200000),(2062/3125)),
    ((10739/100000),(37131/100000)),
    ((704833/1000000),(995653/1000000)),
    ((80879/250000),(234939/500000)),
    ((157759/500000),(98449/200000)),
    ((165533/200000),(1)),
    ((12967/100000),(84237/200000)),
    ((10003/12500),(1)),
    ((151383/200000),(1)),
    ((85257/200000),(191933/250000)),
    ((336347/500000),(223953/250000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨1,1,true,(1678/15625)⟩,
    ⟨2,0,false,(48859/125000)⟩,
    ⟨2,7,true,(315547/1000000)⟩,
    ⟨3,4,true,(1678/15625)⟩,
    ⟨4,9,true,(129671/1000000)⟩,
    ⟨5,4,false,(371303/1000000)⟩,
    ⟨5,10,true,(400121/500000)⟩,
    ⟨6,1,false,(333313/1000000)⟩]

def state15 : Box := [((129671/1000000),(48859/125000)),
    ((1678/15625),(333313/1000000)),
    ((61033/100000),(206147/250000)),
    ((83351/200000),(2062/3125)),
    ((1678/15625),(371303/1000000)),
    ((704833/1000000),(995653/1000000)),
    ((80879/250000),(234939/500000)),
    ((315547/1000000),(98449/200000)),
    ((165533/200000),(1)),
    ((129671/1000000),(84237/200000)),
    ((400121/500000),(1)),
    ((151383/200000),(1)),
    ((85257/200000),(191933/250000)),
    ((336347/500000),(223953/250000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨6,6,true,(323537/1000000)⟩,
    ⟨7,2,false,(164917/200000)⟩,
    ⟨7,8,true,(16557/20000)⟩,
    ⟨7,9,false,(421177/1000000)⟩,
    ⟨8,2,true,(610391/1000000)⟩,
    ⟨8,5,true,(704913/1000000)⟩,
    ⟨8,6,false,(58731/125000)⟩,
    ⟨8,7,false,(123053/250000)⟩]

def state16 : Box := [((129671/1000000),(48859/125000)),
    ((1678/15625),(333313/1000000)),
    ((610391/1000000),(164917/200000)),
    ((83351/200000),(2062/3125)),
    ((1678/15625),(371303/1000000)),
    ((704913/1000000),(995653/1000000)),
    ((323537/1000000),(58731/125000)),
    ((315547/1000000),(123053/250000)),
    ((16557/20000),(1)),
    ((129671/1000000),(421177/1000000)),
    ((400121/500000),(1)),
    ((151383/200000),(1)),
    ((85257/200000),(191933/250000)),
    ((336347/500000),(223953/250000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨9,12,true,(85259/200000)⟩,
    ⟨9,13,true,(672711/1000000)⟩,
    ⟨10,5,false,(995639/1000000)⟩,
    ⟨11,13,false,(895811/1000000)⟩,
    ⟨12,3,true,(104189/250000)⟩,
    ⟨13,9,false,(21057/50000)⟩,
    ⟨14,12,false,(153543/200000)⟩,
    ⟨15,3,false,(659839/1000000)⟩]

def state17 : Box := [((129671/1000000),(48859/125000)),
    ((1678/15625),(333313/1000000)),
    ((610391/1000000),(164917/200000)),
    ((104189/250000),(659839/1000000)),
    ((1678/15625),(371303/1000000)),
    ((704913/1000000),(995639/1000000)),
    ((323537/1000000),(58731/125000)),
    ((315547/1000000),(123053/250000)),
    ((16557/20000),(1)),
    ((129671/1000000),(21057/50000)),
    ((400121/500000),(1)),
    ((151383/200000),(1)),
    ((85259/200000),(153543/200000)),
    ((672711/1000000),(895811/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨15,11,true,(756917/1000000)⟩]

def state18 : Box := [((129671/1000000),(48859/125000)),
    ((1678/15625),(333313/1000000)),
    ((610391/1000000),(164917/200000)),
    ((104189/250000),(659839/1000000)),
    ((1678/15625),(371303/1000000)),
    ((704913/1000000),(995639/1000000)),
    ((323537/1000000),(58731/125000)),
    ((315547/1000000),(123053/250000)),
    ((16557/20000),(1)),
    ((129671/1000000),(21057/50000)),
    ((400121/500000),(1)),
    ((756917/1000000),(1)),
    ((85259/200000),(153543/200000)),
    ((672711/1000000),(895811/1000000))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def final : Box := state18

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage44Coordinates.final_holds S ht hs')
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
  have h16 := refineBox_sound h15 hf refine15
  have h17 := refineBox_sound h16 hf refine16
  have h18 := refineBox_sound h17 hf refine17
  have h19 := refineBox_sound h18 hf refine18
  exact h19

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Coordinates
