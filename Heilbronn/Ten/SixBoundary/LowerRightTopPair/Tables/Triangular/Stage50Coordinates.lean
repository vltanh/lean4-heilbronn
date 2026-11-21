module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Areas

/-! The coordinate refinements of stage 50 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Coordinates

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

def initial : Box := [((129809/1000000),(97157/250000)),
    ((53783/500000),(331533/1000000)),
    ((611503/1000000),(824001/1000000)),
    ((416837/1000000),(658219/1000000)),
    ((53783/500000),(74131/200000)),
    ((176521/250000),(994391/1000000)),
    ((10119/31250),(468831/1000000)),
    ((1263/4000),(245381/500000)),
    ((829409/1000000),(1)),
    ((129809/1000000),(83767/200000)),
    ((25013/31250),(1)),
    ((379309/500000),(1)),
    ((85303/200000),(381617/500000)),
    ((675761/1000000),(895791/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage49Coordinates.final = initial := by decide +kernel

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

def factor11 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor12 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor13 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-302061/1000000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage49Areas.bound819 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor14 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-261007/200000),[]),
    ((-1),[3,10])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage49Areas.bound859 S ht hs'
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
    factor14]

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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨8,2,true,(38219/62500)⟩,
    ⟨8,7,false,(490761/1000000)⟩,
    ⟨13,12,false,(763197/1000000)⟩,
    ⟨14,3,false,(658199/1000000)⟩,
    ⟨14,11,true,(379319/500000)⟩,
    ⟨2,0,false,(388627/1000000)⟩,
    ⟨5,4,false,(46331/125000)⟩,
    ⟨7,2,false,(411997/500000)⟩]

def state0 : Box := [((129809/1000000),(388627/1000000)),
    ((53783/500000),(331533/1000000)),
    ((38219/62500),(411997/500000)),
    ((416837/1000000),(658199/1000000)),
    ((53783/500000),(46331/125000)),
    ((176521/250000),(994391/1000000)),
    ((10119/31250),(468831/1000000)),
    ((1263/4000),(490761/1000000)),
    ((829409/1000000),(1)),
    ((129809/1000000),(83767/200000)),
    ((25013/31250),(1)),
    ((379319/500000),(1)),
    ((85303/200000),(763197/1000000)),
    ((675761/1000000),(895791/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(829417/1000000)⟩,
    ⟨7,9,false,(83763/200000)⟩,
    ⟨8,5,true,(706089/1000000)⟩,
    ⟨8,6,false,(234413/500000)⟩,
    ⟨8,7,false,(490757/1000000)⟩,
    ⟨9,13,true,(135157/200000)⟩,
    ⟨10,5,false,(124297/125000)⟩,
    ⟨13,12,false,(38159/50000)⟩]

def state1 : Box := [((129809/1000000),(388627/1000000)),
    ((53783/500000),(331533/1000000)),
    ((38219/62500),(411997/500000)),
    ((416837/1000000),(658199/1000000)),
    ((53783/500000),(46331/125000)),
    ((706089/1000000),(124297/125000)),
    ((10119/31250),(234413/500000)),
    ((1263/4000),(490757/1000000)),
    ((829417/1000000),(1)),
    ((129809/1000000),(83763/200000)),
    ((25013/31250),(1)),
    ((379319/500000),(1)),
    ((85303/200000),(38159/50000)),
    ((135157/200000),(895791/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨0,0,true,(12981/100000)⟩,
    ⟨1,1,true,(6723/62500)⟩,
    ⟨2,0,false,(388621/1000000)⟩,
    ⟨2,7,true,(315751/1000000)⟩,
    ⟨3,4,true,(6723/62500)⟩,
    ⟨4,9,true,(129811/1000000)⟩,
    ⟨5,10,true,(400209/500000)⟩,
    ⟨6,1,false,(13261/40000)⟩]

def state2 : Box := [((12981/100000),(388621/1000000)),
    ((6723/62500),(13261/40000)),
    ((38219/62500),(411997/500000)),
    ((416837/1000000),(658199/1000000)),
    ((6723/62500),(46331/125000)),
    ((706089/1000000),(124297/125000)),
    ((10119/31250),(234413/500000)),
    ((315751/1000000),(490757/1000000)),
    ((829417/1000000),(1)),
    ((129811/1000000),(83763/200000)),
    ((400209/500000),(1)),
    ((379319/500000),(1)),
    ((85303/200000),(38159/50000)),
    ((135157/200000),(895791/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨6,6,true,(32381/100000)⟩,
    ⟨7,2,false,(823993/1000000)⟩,
    ⟨7,8,true,(414709/500000)⟩,
    ⟨8,2,true,(305757/500000)⟩,
    ⟨8,5,true,(353047/500000)⟩,
    ⟨8,6,false,(468819/1000000)⟩,
    ⟨8,7,false,(98149/200000)⟩,
    ⟨9,12,true,(426517/1000000)⟩]

def state3 : Box := [((12981/100000),(388621/1000000)),
    ((6723/62500),(13261/40000)),
    ((305757/500000),(823993/1000000)),
    ((416837/1000000),(658199/1000000)),
    ((6723/62500),(46331/125000)),
    ((353047/500000),(124297/125000)),
    ((32381/100000),(468819/1000000)),
    ((315751/1000000),(98149/200000)),
    ((414709/500000),(1)),
    ((129811/1000000),(83763/200000)),
    ((400209/500000),(1)),
    ((379319/500000),(1)),
    ((426517/1000000),(38159/50000)),
    ((135157/200000),(895791/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,13,true,(675797/1000000)⟩,
    ⟨11,3,true,(208419/500000)⟩,
    ⟨12,9,false,(418809/1000000)⟩,
    ⟨14,11,true,(758639/1000000)⟩,
    ⟨0,0,true,(129811/1000000)⟩,
    ⟨2,0,false,(194301/500000)⟩,
    ⟨2,7,true,(315753/1000000)⟩,
    ⟨6,1,false,(331513/1000000)⟩]

def state4 : Box := [((129811/1000000),(194301/500000)),
    ((6723/62500),(331513/1000000)),
    ((305757/500000),(823993/1000000)),
    ((208419/500000),(658199/1000000)),
    ((6723/62500),(46331/125000)),
    ((353047/500000),(124297/125000)),
    ((32381/100000),(468819/1000000)),
    ((315753/1000000),(98149/200000)),
    ((414709/500000),(1)),
    ((129811/1000000),(418809/1000000)),
    ((400209/500000),(1)),
    ((758639/1000000),(1)),
    ((426517/1000000),(38159/50000)),
    ((675797/1000000),(895791/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨6,6,true,(323811/1000000)⟩,
    ⟨7,8,true,(414713/500000)⟩,
    ⟨8,2,true,(611517/1000000)⟩,
    ⟨8,5,true,(706099/1000000)⟩,
    ⟨8,6,false,(234409/500000)⟩,
    ⟨8,7,false,(61343/125000)⟩,
    ⟨9,13,true,(337899/500000)⟩,
    ⟨12,9,false,(418807/1000000)⟩]

def state5 : Box := [((129811/1000000),(194301/500000)),
    ((6723/62500),(331513/1000000)),
    ((611517/1000000),(823993/1000000)),
    ((208419/500000),(658199/1000000)),
    ((6723/62500),(46331/125000)),
    ((706099/1000000),(124297/125000)),
    ((323811/1000000),(234409/500000)),
    ((315753/1000000),(61343/125000)),
    ((414713/500000),(1)),
    ((129811/1000000),(418807/1000000)),
    ((400209/500000),(1)),
    ((758639/1000000),(1)),
    ((426517/1000000),(38159/50000)),
    ((337899/500000),(895791/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨13,12,false,(763179/1000000)⟩,
    ⟨2,0,false,(388601/1000000)⟩,
    ⟨6,1,false,(331511/1000000)⟩,
    ⟨7,8,true,(207357/250000)⟩]

def state6 : Box := [((129811/1000000),(388601/1000000)),
    ((6723/62500),(331511/1000000)),
    ((611517/1000000),(823993/1000000)),
    ((208419/500000),(658199/1000000)),
    ((6723/62500),(46331/125000)),
    ((706099/1000000),(124297/125000)),
    ((323811/1000000),(234409/500000)),
    ((315753/1000000),(61343/125000)),
    ((207357/250000),(1)),
    ((129811/1000000),(418807/1000000)),
    ((400209/500000),(1)),
    ((758639/1000000),(1)),
    ((426517/1000000),(763179/1000000)),
    ((337899/500000),(895791/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def final : Box := state6

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage49Coordinates.final_holds S ht hs')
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
  exact h7

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Coordinates
