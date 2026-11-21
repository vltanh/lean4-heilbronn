module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage45Areas

/-! The coordinate refinements of stage 46 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Coordinates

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

def initial : Box := [((129671/1000000),(48859/125000)),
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

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage45Coordinates.final = initial := by decide +kernel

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
    ((-301237/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage45Areas.bound1672 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-652261/500000),[]),
    ((-1),[3,10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage45Areas.bound1675 S ht hs'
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

def cuts0 : List Cut := [⟨0,0,true,(16209/125000)⟩,
    ⟨1,1,true,(53697/500000)⟩,
    ⟨2,0,false,(195411/500000)⟩,
    ⟨2,7,true,(157777/500000)⟩,
    ⟨3,4,true,(53697/500000)⟩,
    ⟨4,9,true,(16209/125000)⟩,
    ⟨5,4,false,(185651/500000)⟩,
    ⟨5,10,true,(200061/250000)⟩]

def state0 : Box := [((16209/125000),(195411/500000)),
    ((53697/500000),(333313/1000000)),
    ((610391/1000000),(164917/200000)),
    ((104189/250000),(659839/1000000)),
    ((53697/500000),(185651/500000)),
    ((704913/1000000),(995639/1000000)),
    ((323537/1000000),(58731/125000)),
    ((157777/500000),(123053/250000)),
    ((16557/20000),(1)),
    ((16209/125000),(21057/50000)),
    ((200061/250000),(1)),
    ((756917/1000000),(1)),
    ((85259/200000),(153543/200000)),
    ((672711/1000000),(895811/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨6,1,false,(16663/50000)⟩,
    ⟨6,6,true,(64709/200000)⟩,
    ⟨7,2,false,(103073/125000)⟩,
    ⟨7,8,true,(8279/10000)⟩,
    ⟨7,9,false,(421139/1000000)⟩,
    ⟨8,2,true,(305207/500000)⟩,
    ⟨8,5,true,(88117/125000)⟩,
    ⟨8,6,false,(469837/1000000)⟩]

def state1 : Box := [((16209/125000),(195411/500000)),
    ((53697/500000),(16663/50000)),
    ((305207/500000),(103073/125000)),
    ((104189/250000),(659839/1000000)),
    ((53697/500000),(185651/500000)),
    ((88117/125000),(995639/1000000)),
    ((64709/200000),(469837/1000000)),
    ((157777/500000),(123053/250000)),
    ((8279/10000),(1)),
    ((16209/125000),(421139/1000000)),
    ((200061/250000),(1)),
    ((756917/1000000),(1)),
    ((85259/200000),(153543/200000)),
    ((672711/1000000),(895811/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨8,7,false,(492193/1000000)⟩,
    ⟨9,12,true,(426299/1000000)⟩,
    ⟨9,13,true,(168181/250000)⟩,
    ⟨10,5,false,(497819/500000)⟩,
    ⟨12,3,true,(416757/1000000)⟩,
    ⟨13,9,false,(3369/8000)⟩,
    ⟨14,12,false,(382907/500000)⟩,
    ⟨15,3,false,(16471/25000)⟩]

def state2 : Box := [((16209/125000),(195411/500000)),
    ((53697/500000),(16663/50000)),
    ((305207/500000),(103073/125000)),
    ((416757/1000000),(16471/25000)),
    ((53697/500000),(185651/500000)),
    ((88117/125000),(497819/500000)),
    ((64709/200000),(469837/1000000)),
    ((157777/500000),(492193/1000000)),
    ((8279/10000),(1)),
    ((16209/125000),(3369/8000)),
    ((200061/250000),(1)),
    ((756917/1000000),(1)),
    ((426299/1000000),(382907/500000)),
    ((168181/250000),(895811/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨15,11,true,(757917/1000000)⟩,
    ⟨2,0,false,(390793/1000000)⟩,
    ⟨2,7,true,(78889/250000)⟩,
    ⟨5,4,false,(185477/500000)⟩,
    ⟨6,1,false,(8331/25000)⟩,
    ⟨6,6,true,(323547/1000000)⟩,
    ⟨7,2,false,(824253/1000000)⟩,
    ⟨7,8,true,(103531/125000)⟩]

def state3 : Box := [((16209/125000),(390793/1000000)),
    ((53697/500000),(8331/25000)),
    ((305207/500000),(824253/1000000)),
    ((416757/1000000),(16471/25000)),
    ((53697/500000),(185477/500000)),
    ((88117/125000),(497819/500000)),
    ((323547/1000000),(469837/1000000)),
    ((78889/250000),(492193/1000000)),
    ((103531/125000),(1)),
    ((16209/125000),(3369/8000)),
    ((200061/250000),(1)),
    ((757917/1000000),(1)),
    ((426299/1000000),(382907/500000)),
    ((168181/250000),(895811/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨7,9,false,(210063/500000)⟩,
    ⟨8,2,true,(30521/50000)⟩,
    ⟨8,5,true,(1763/2500)⟩,
    ⟨8,6,false,(469609/1000000)⟩,
    ⟨8,7,false,(122997/250000)⟩,
    ⟨9,12,true,(4263/10000)⟩,
    ⟨9,13,true,(673967/1000000)⟩,
    ⟨10,5,false,(248729/250000)⟩]

def state4 : Box := [((16209/125000),(390793/1000000)),
    ((53697/500000),(8331/25000)),
    ((30521/50000),(824253/1000000)),
    ((416757/1000000),(16471/25000)),
    ((53697/500000),(185477/500000)),
    ((1763/2500),(248729/250000)),
    ((323547/1000000),(469609/1000000)),
    ((78889/250000),(122997/250000)),
    ((103531/125000),(1)),
    ((16209/125000),(210063/500000)),
    ((200061/250000),(1)),
    ((757917/1000000),(1)),
    ((4263/10000),(382907/500000)),
    ((673967/1000000),(895811/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨13,9,false,(210061/500000)⟩,
    ⟨14,12,false,(382473/500000)⟩,
    ⟨0,0,true,(32433/250000)⟩,
    ⟨1,1,true,(107491/1000000)⟩,
    ⟨2,0,false,(39049/100000)⟩,
    ⟨2,7,true,(157799/500000)⟩,
    ⟨3,4,true,(107491/1000000)⟩,
    ⟨4,9,true,(519/4000)⟩]

def state5 : Box := [((32433/250000),(39049/100000)),
    ((107491/1000000),(8331/25000)),
    ((30521/50000),(824253/1000000)),
    ((416757/1000000),(16471/25000)),
    ((107491/1000000),(185477/500000)),
    ((1763/2500),(248729/250000)),
    ((323547/1000000),(469609/1000000)),
    ((157799/500000),(122997/250000)),
    ((103531/125000),(1)),
    ((519/4000),(210061/500000)),
    ((200061/250000),(1)),
    ((757917/1000000),(1)),
    ((4263/10000),(382473/500000)),
    ((673967/1000000),(895811/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨5,4,false,(370923/1000000)⟩,
    ⟨5,10,true,(800341/1000000)⟩,
    ⟨6,1,false,(332881/1000000)⟩,
    ⟨6,6,true,(2589/8000)⟩,
    ⟨7,2,false,(824227/1000000)⟩,
    ⟨7,8,true,(828299/1000000)⟩,
    ⟨8,2,true,(152719/250000)⟩,
    ⟨8,5,true,(705399/1000000)⟩]

def state6 : Box := [((32433/250000),(39049/100000)),
    ((107491/1000000),(332881/1000000)),
    ((152719/250000),(824227/1000000)),
    ((416757/1000000),(16471/25000)),
    ((107491/1000000),(370923/1000000)),
    ((705399/1000000),(248729/250000)),
    ((2589/8000),(469609/1000000)),
    ((157799/500000),(122997/250000)),
    ((828299/1000000),(1)),
    ((519/4000),(210061/500000)),
    ((800341/1000000),(1)),
    ((757917/1000000),(1)),
    ((4263/10000),(382473/500000)),
    ((673967/1000000),(895811/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨8,6,false,(469299/1000000)⟩,
    ⟨8,7,false,(491439/1000000)⟩,
    ⟨9,12,true,(426379/1000000)⟩,
    ⟨9,13,true,(337281/500000)⟩,
    ⟨10,5,false,(124363/125000)⟩,
    ⟨11,13,false,(4479/5000)⟩,
    ⟨12,3,true,(208401/500000)⟩,
    ⟨13,9,false,(209921/500000)⟩]

def state7 : Box := [((32433/250000),(39049/100000)),
    ((107491/1000000),(332881/1000000)),
    ((152719/250000),(824227/1000000)),
    ((208401/500000),(16471/25000)),
    ((107491/1000000),(370923/1000000)),
    ((705399/1000000),(124363/125000)),
    ((2589/8000),(469299/1000000)),
    ((157799/500000),(491439/1000000)),
    ((828299/1000000),(1)),
    ((519/4000),(209921/500000)),
    ((800341/1000000),(1)),
    ((757917/1000000),(1)),
    ((426379/1000000),(382473/500000)),
    ((337281/500000),(4479/5000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨14,12,false,(152983/200000)⟩,
    ⟨15,3,false,(658803/1000000)⟩,
    ⟨15,11,true,(757999/1000000)⟩,
    ⟨0,0,true,(64877/500000)⟩,
    ⟨1,1,true,(21499/200000)⟩,
    ⟨2,0,false,(389653/1000000)⟩,
    ⟨2,7,true,(315649/1000000)⟩,
    ⟨3,4,true,(21499/200000)⟩]

def state8 : Box := [((64877/500000),(389653/1000000)),
    ((21499/200000),(332881/1000000)),
    ((152719/250000),(824227/1000000)),
    ((208401/500000),(658803/1000000)),
    ((21499/200000),(370923/1000000)),
    ((705399/1000000),(124363/125000)),
    ((2589/8000),(469299/1000000)),
    ((315649/1000000),(491439/1000000)),
    ((828299/1000000),(1)),
    ((519/4000),(209921/500000)),
    ((800341/1000000),(1)),
    ((757999/1000000),(1)),
    ((426379/1000000),(152983/200000)),
    ((337281/500000),(4479/5000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨4,9,true,(25951/200000)⟩,
    ⟨5,4,false,(370893/1000000)⟩,
    ⟨5,10,true,(160069/200000)⟩,
    ⟨6,1,false,(83087/250000)⟩,
    ⟨6,6,true,(80919/250000)⟩,
    ⟨7,2,false,(824213/1000000)⟩,
    ⟨7,8,true,(828681/1000000)⟩,
    ⟨7,9,false,(83961/200000)⟩]

def state9 : Box := [((64877/500000),(389653/1000000)),
    ((21499/200000),(83087/250000)),
    ((152719/250000),(824213/1000000)),
    ((208401/500000),(658803/1000000)),
    ((21499/200000),(370893/1000000)),
    ((705399/1000000),(124363/125000)),
    ((80919/250000),(469299/1000000)),
    ((315649/1000000),(491439/1000000)),
    ((828681/1000000),(1)),
    ((25951/200000),(83961/200000)),
    ((160069/200000),(1)),
    ((757999/1000000),(1)),
    ((426379/1000000),(152983/200000)),
    ((337281/500000),(4479/5000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨8,2,true,(305501/500000)⟩,
    ⟨8,5,true,(352783/500000)⟩,
    ⟨8,6,false,(469243/1000000)⟩,
    ⟨8,7,false,(245681/500000)⟩,
    ⟨9,12,true,(53303/125000)⟩,
    ⟨9,13,true,(84327/125000)⟩,
    ⟨10,5,false,(198969/200000)⟩,
    ⟨11,13,false,(895799/1000000)⟩]

def state10 : Box := [((64877/500000),(389653/1000000)),
    ((21499/200000),(83087/250000)),
    ((305501/500000),(824213/1000000)),
    ((208401/500000),(658803/1000000)),
    ((21499/200000),(370893/1000000)),
    ((352783/500000),(198969/200000)),
    ((80919/250000),(469243/1000000)),
    ((315649/1000000),(245681/500000)),
    ((828681/1000000),(1)),
    ((25951/200000),(83961/200000)),
    ((160069/200000),(1)),
    ((757999/1000000),(1)),
    ((53303/125000),(152983/200000)),
    ((84327/125000),(895799/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨12,3,true,(104201/250000)⟩,
    ⟨13,9,false,(26233/62500)⟩,
    ⟨14,12,false,(382421/500000)⟩,
    ⟨15,3,false,(658801/1000000)⟩,
    ⟨15,11,true,(758003/1000000)⟩,
    ⟨0,0,true,(64879/500000)⟩,
    ⟨1,1,true,(107503/1000000)⟩,
    ⟨2,0,false,(389537/1000000)⟩]

def state11 : Box := [((64879/500000),(389537/1000000)),
    ((107503/1000000),(83087/250000)),
    ((305501/500000),(824213/1000000)),
    ((104201/250000),(658801/1000000)),
    ((21499/200000),(370893/1000000)),
    ((352783/500000),(198969/200000)),
    ((80919/250000),(469243/1000000)),
    ((315649/1000000),(245681/500000)),
    ((828681/1000000),(1)),
    ((25951/200000),(26233/62500)),
    ((160069/200000),(1)),
    ((758003/1000000),(1)),
    ((53303/125000),(382421/500000)),
    ((84327/125000),(895799/1000000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨2,7,true,(315667/1000000)⟩,
    ⟨3,4,true,(107503/1000000)⟩,
    ⟨4,9,true,(129759/1000000)⟩,
    ⟨5,4,false,(370889/1000000)⟩,
    ⟨5,10,true,(800353/1000000)⟩,
    ⟨6,1,false,(166117/500000)⟩,
    ⟨6,6,true,(40463/125000)⟩,
    ⟨7,2,false,(824211/1000000)⟩]

def state12 : Box := [((64879/500000),(389537/1000000)),
    ((107503/1000000),(166117/500000)),
    ((305501/500000),(824211/1000000)),
    ((104201/250000),(658801/1000000)),
    ((107503/1000000),(370889/1000000)),
    ((352783/500000),(198969/200000)),
    ((40463/125000),(469243/1000000)),
    ((315667/1000000),(245681/500000)),
    ((828681/1000000),(1)),
    ((129759/1000000),(26233/62500)),
    ((800353/1000000),(1)),
    ((758003/1000000),(1)),
    ((53303/125000),(382421/500000)),
    ((84327/125000),(895799/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨7,8,true,(165757/200000)⟩,
    ⟨7,9,false,(209863/500000)⟩,
    ⟨8,2,true,(152771/250000)⟩,
    ⟨8,5,true,(176409/250000)⟩,
    ⟨8,6,false,(93841/200000)⟩,
    ⟨8,7,false,(491291/1000000)⟩,
    ⟨9,12,true,(426433/1000000)⟩,
    ⟨9,13,true,(168667/250000)⟩]

def state13 : Box := [((64879/500000),(389537/1000000)),
    ((107503/1000000),(166117/500000)),
    ((152771/250000),(824211/1000000)),
    ((104201/250000),(658801/1000000)),
    ((107503/1000000),(370889/1000000)),
    ((176409/250000),(198969/200000)),
    ((40463/125000),(93841/200000)),
    ((315667/1000000),(491291/1000000)),
    ((165757/200000),(1)),
    ((129759/1000000),(209863/500000)),
    ((800353/1000000),(1)),
    ((758003/1000000),(1)),
    ((426433/1000000),(382421/500000)),
    ((168667/250000),(895799/1000000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨10,5,false,(994841/1000000)⟩,
    ⟨11,13,false,(447899/500000)⟩,
    ⟨12,3,true,(52101/125000)⟩,
    ⟨13,9,false,(16787/40000)⟩,
    ⟨14,12,false,(191209/250000)⟩,
    ⟨15,3,false,(329399/500000)⟩,
    ⟨15,11,true,(75801/100000)⟩,
    ⟨0,0,true,(129759/1000000)⟩]

def state14 : Box := [((129759/1000000),(389537/1000000)),
    ((107503/1000000),(166117/500000)),
    ((152771/250000),(824211/1000000)),
    ((52101/125000),(329399/500000)),
    ((107503/1000000),(370889/1000000)),
    ((176409/250000),(994841/1000000)),
    ((40463/125000),(93841/200000)),
    ((315667/1000000),(491291/1000000)),
    ((165757/200000),(1)),
    ((129759/1000000),(16787/40000)),
    ((800353/1000000),(1)),
    ((75801/100000),(1)),
    ((426433/1000000),(191209/250000)),
    ((168667/250000),(447899/500000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨1,1,true,(6719/62500)⟩,
    ⟨2,0,false,(97357/250000)⟩,
    ⟨2,7,true,(315677/1000000)⟩,
    ⟨3,4,true,(6719/62500)⟩,
    ⟨4,9,true,(811/6250)⟩,
    ⟨5,4,false,(185443/500000)⟩,
    ⟨5,10,true,(400177/500000)⟩,
    ⟨6,1,false,(332169/1000000)⟩]

def state15 : Box := [((129759/1000000),(97357/250000)),
    ((6719/62500),(332169/1000000)),
    ((152771/250000),(824211/1000000)),
    ((52101/125000),(329399/500000)),
    ((6719/62500),(185443/500000)),
    ((176409/250000),(994841/1000000)),
    ((40463/125000),(93841/200000)),
    ((315677/1000000),(491291/1000000)),
    ((165757/200000),(1)),
    ((811/6250),(16787/40000)),
    ((400177/500000),(1)),
    ((75801/100000),(1)),
    ((426433/1000000),(191209/250000)),
    ((168667/250000),(447899/500000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨6,6,true,(323711/1000000)⟩,
    ⟨7,2,false,(82421/100000)⟩,
    ⟨7,8,true,(207213/250000)⟩,
    ⟨7,9,false,(52459/125000)⟩,
    ⟨8,2,true,(122221/200000)⟩,
    ⟨8,5,true,(11026/15625)⟩,
    ⟨8,6,false,(93839/200000)⟩,
    ⟨8,7,false,(491279/1000000)⟩]

def state16 : Box := [((129759/1000000),(97357/250000)),
    ((6719/62500),(332169/1000000)),
    ((122221/200000),(82421/100000)),
    ((52101/125000),(329399/500000)),
    ((6719/62500),(185443/500000)),
    ((11026/15625),(994841/1000000)),
    ((323711/1000000),(93839/200000)),
    ((315677/1000000),(491279/1000000)),
    ((207213/250000),(1)),
    ((811/6250),(52459/125000)),
    ((400177/500000),(1)),
    ((75801/100000),(1)),
    ((426433/1000000),(191209/250000)),
    ((168667/250000),(447899/500000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨9,12,true,(213219/500000)⟩,
    ⟨9,13,true,(26987/40000)⟩,
    ⟨10,5,false,(248709/250000)⟩,
    ⟨13,9,false,(419659/1000000)⟩,
    ⟨14,12,false,(76483/100000)⟩]

def state17 : Box := [((129759/1000000),(97357/250000)),
    ((6719/62500),(332169/1000000)),
    ((122221/200000),(82421/100000)),
    ((52101/125000),(329399/500000)),
    ((6719/62500),(185443/500000)),
    ((11026/15625),(248709/250000)),
    ((323711/1000000),(93839/200000)),
    ((315677/1000000),(491279/1000000)),
    ((207213/250000),(1)),
    ((811/6250),(419659/1000000)),
    ((400177/500000),(1)),
    ((75801/100000),(1)),
    ((213219/500000),(76483/100000)),
    ((26987/40000),(447899/500000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def final : Box := state17

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage45Coordinates.final_holds S ht hs')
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
  exact h18

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage46Coordinates
