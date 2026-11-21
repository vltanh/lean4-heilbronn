module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Areas

/-! The coordinate refinements of stage 49 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Coordinates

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

def initial : Box := [((32451/250000),(194351/500000)),
    ((2689/25000),(331593/1000000)),
    ((611467/1000000),(41201/50000)),
    ((208417/500000),(20571/31250)),
    ((2689/25000),(370677/1000000)),
    ((141209/200000),(15538/15625)),
    ((323799/1000000),(7326/15625)),
    ((315743/1000000),(490809/1000000)),
    ((414679/500000),(1)),
    ((32451/250000),(418911/1000000)),
    ((80041/100000),(1)),
    ((379281/500000),(1)),
    ((426507/1000000),(38169/50000)),
    ((675661/1000000),(55987/62500))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage48Coordinates.final = initial := by decide +kernel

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
    ((-302033/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage48Areas.bound964 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1305017/1000000),[]),
    ((-1),[3,10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage48Areas.bound1016 S ht hs'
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

def cuts0 : List Cut := [⟨2,0,false,(388699/1000000)⟩,
    ⟨2,7,true,(9867/31250)⟩,
    ⟨6,1,false,(33159/100000)⟩,
    ⟨7,8,true,(10367/12500)⟩,
    ⟨8,2,true,(152867/250000)⟩,
    ⟨8,5,true,(353023/500000)⟩,
    ⟨9,13,true,(337831/500000)⟩,
    ⟨13,9,false,(41891/100000)⟩]

def state0 : Box := [((32451/250000),(388699/1000000)),
    ((2689/25000),(33159/100000)),
    ((152867/250000),(41201/50000)),
    ((208417/500000),(20571/31250)),
    ((2689/25000),(370677/1000000)),
    ((353023/500000),(15538/15625)),
    ((323799/1000000),(7326/15625)),
    ((9867/31250),(490809/1000000)),
    ((10367/12500),(1)),
    ((32451/250000),(41891/100000)),
    ((80041/100000),(1)),
    ((379281/500000),(1)),
    ((426507/1000000),(38169/50000)),
    ((337831/500000),(55987/62500))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨14,12,false,(152657/200000)⟩,
    ⟨15,3,false,(329111/500000)⟩,
    ⟨15,11,true,(189653/250000)⟩,
    ⟨5,4,false,(370659/1000000)⟩,
    ⟨7,2,false,(824003/1000000)⟩,
    ⟨7,8,true,(829377/1000000)⟩,
    ⟨7,9,false,(20943/50000)⟩,
    ⟨8,5,true,(706059/1000000)⟩]

def state1 : Box := [((32451/250000),(388699/1000000)),
    ((2689/25000),(33159/100000)),
    ((152867/250000),(824003/1000000)),
    ((208417/500000),(329111/500000)),
    ((2689/25000),(370659/1000000)),
    ((706059/1000000),(15538/15625)),
    ((323799/1000000),(7326/15625)),
    ((9867/31250),(490809/1000000)),
    ((829377/1000000),(1)),
    ((32451/250000),(20943/50000)),
    ((80041/100000),(1)),
    ((189653/250000),(1)),
    ((426507/1000000),(152657/200000)),
    ((337831/500000),(55987/62500))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨8,6,false,(117213/250000)⟩,
    ⟨8,7,false,(245399/500000)⟩,
    ⟨9,13,true,(168931/250000)⟩,
    ⟨10,5,false,(248599/250000)⟩,
    ⟨14,12,false,(381621/500000)⟩,
    ⟨0,0,true,(129807/1000000)⟩,
    ⟨1,1,true,(21513/200000)⟩,
    ⟨2,0,false,(388683/1000000)⟩]

def state2 : Box := [((129807/1000000),(388683/1000000)),
    ((21513/200000),(33159/100000)),
    ((152867/250000),(824003/1000000)),
    ((208417/500000),(329111/500000)),
    ((2689/25000),(370659/1000000)),
    ((706059/1000000),(248599/250000)),
    ((323799/1000000),(117213/250000)),
    ((9867/31250),(245399/500000)),
    ((829377/1000000),(1)),
    ((32451/250000),(20943/50000)),
    ((80041/100000),(1)),
    ((189653/250000),(1)),
    ((426507/1000000),(381621/500000)),
    ((168931/250000),(55987/62500))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨2,7,true,(157873/500000)⟩,
    ⟨3,4,true,(21513/200000)⟩,
    ⟨4,9,true,(8113/62500)⟩,
    ⟨5,4,false,(185329/500000)⟩,
    ⟨5,10,true,(160083/200000)⟩,
    ⟨6,1,false,(331571/1000000)⟩,
    ⟨6,6,true,(323803/1000000)⟩,
    ⟨7,2,false,(412001/500000)⟩]

def state3 : Box := [((129807/1000000),(388683/1000000)),
    ((21513/200000),(331571/1000000)),
    ((152867/250000),(412001/500000)),
    ((208417/500000),(329111/500000)),
    ((21513/200000),(185329/500000)),
    ((706059/1000000),(248599/250000)),
    ((323803/1000000),(117213/250000)),
    ((157873/500000),(245399/500000)),
    ((829377/1000000),(1)),
    ((8113/62500),(20943/50000)),
    ((160083/200000),(1)),
    ((189653/250000),(1)),
    ((426507/1000000),(381621/500000)),
    ((168931/250000),(55987/62500))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨7,8,true,(41469/50000)⟩,
    ⟨8,2,true,(611491/1000000)⟩,
    ⟨8,5,true,(706069/1000000)⟩,
    ⟨8,6,false,(468837/1000000)⟩,
    ⟨8,7,false,(490771/1000000)⟩,
    ⟨9,12,true,(426511/1000000)⟩,
    ⟨9,13,true,(675753/1000000)⟩,
    ⟨10,5,false,(198879/200000)⟩]

def state4 : Box := [((129807/1000000),(388683/1000000)),
    ((21513/200000),(331571/1000000)),
    ((611491/1000000),(412001/500000)),
    ((208417/500000),(329111/500000)),
    ((21513/200000),(185329/500000)),
    ((706069/1000000),(198879/200000)),
    ((323803/1000000),(468837/1000000)),
    ((157873/500000),(490771/1000000)),
    ((41469/50000),(1)),
    ((8113/62500),(20943/50000)),
    ((160083/200000),(1)),
    ((189653/250000),(1)),
    ((426511/1000000),(381621/500000)),
    ((675753/1000000),(55987/62500))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨11,13,false,(895791/1000000)⟩,
    ⟨12,3,true,(416837/1000000)⟩,
    ⟨13,9,false,(209423/500000)⟩,
    ⟨14,12,false,(19081/25000)⟩,
    ⟨15,3,false,(32911/50000)⟩,
    ⟨15,11,true,(758617/1000000)⟩,
    ⟨0,0,true,(129809/1000000)⟩,
    ⟨2,0,false,(194321/500000)⟩]

def state5 : Box := [((129809/1000000),(194321/500000)),
    ((21513/200000),(331571/1000000)),
    ((611491/1000000),(412001/500000)),
    ((416837/1000000),(32911/50000)),
    ((21513/200000),(185329/500000)),
    ((706069/1000000),(198879/200000)),
    ((323803/1000000),(468837/1000000)),
    ((157873/500000),(490771/1000000)),
    ((41469/50000),(1)),
    ((8113/62500),(209423/500000)),
    ((160083/200000),(1)),
    ((758617/1000000),(1)),
    ((426511/1000000),(19081/25000)),
    ((675753/1000000),(895791/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨2,7,true,(315749/1000000)⟩,
    ⟨4,9,true,(129809/1000000)⟩,
    ⟨5,4,false,(11583/31250)⟩,
    ⟨6,1,false,(66309/200000)⟩,
    ⟨6,6,true,(161903/500000)⟩,
    ⟨7,2,false,(824001/1000000)⟩,
    ⟨7,8,true,(829399/1000000)⟩,
    ⟨7,9,false,(104711/250000)⟩]

def state6 : Box := [((129809/1000000),(194321/500000)),
    ((21513/200000),(66309/200000)),
    ((611491/1000000),(824001/1000000)),
    ((416837/1000000),(32911/50000)),
    ((21513/200000),(11583/31250)),
    ((706069/1000000),(198879/200000)),
    ((161903/500000),(468837/1000000)),
    ((315749/1000000),(490771/1000000)),
    ((829399/1000000),(1)),
    ((129809/1000000),(104711/250000)),
    ((160083/200000),(1)),
    ((758617/1000000),(1)),
    ((426511/1000000),(19081/25000)),
    ((675753/1000000),(895791/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨8,2,true,(305749/500000)⟩,
    ⟨8,5,true,(706079/1000000)⟩,
    ⟨8,6,false,(468833/1000000)⟩,
    ⟨8,7,false,(245383/500000)⟩,
    ⟨9,12,true,(213257/500000)⟩,
    ⟨9,13,true,(675757/1000000)⟩,
    ⟨10,5,false,(124299/125000)⟩,
    ⟨13,9,false,(418839/1000000)⟩]

def state7 : Box := [((129809/1000000),(194321/500000)),
    ((21513/200000),(66309/200000)),
    ((305749/500000),(824001/1000000)),
    ((416837/1000000),(32911/50000)),
    ((21513/200000),(11583/31250)),
    ((706079/1000000),(124299/125000)),
    ((161903/500000),(468833/1000000)),
    ((315749/1000000),(245383/500000)),
    ((829399/1000000),(1)),
    ((129809/1000000),(418839/1000000)),
    ((160083/200000),(1)),
    ((758617/1000000),(1)),
    ((213257/500000),(19081/25000)),
    ((675757/1000000),(895791/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨14,12,false,(152647/200000)⟩,
    ⟨1,1,true,(53783/500000)⟩,
    ⟨2,0,false,(194317/500000)⟩,
    ⟨2,7,true,(1263/4000)⟩,
    ⟨3,4,true,(53783/500000)⟩,
    ⟨5,10,true,(25013/31250)⟩,
    ⟨6,1,false,(331537/1000000)⟩,
    ⟨6,6,true,(10119/31250)⟩]

def state8 : Box := [((129809/1000000),(194317/500000)),
    ((53783/500000),(331537/1000000)),
    ((305749/500000),(824001/1000000)),
    ((416837/1000000),(32911/50000)),
    ((53783/500000),(11583/31250)),
    ((706079/1000000),(124299/125000)),
    ((10119/31250),(468833/1000000)),
    ((1263/4000),(245383/500000)),
    ((829399/1000000),(1)),
    ((129809/1000000),(418839/1000000)),
    ((25013/31250),(1)),
    ((758617/1000000),(1)),
    ((213257/500000),(152647/200000)),
    ((675757/1000000),(895791/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨7,8,true,(165881/200000)⟩,
    ⟨8,2,true,(611503/1000000)⟩,
    ⟨8,5,true,(176521/250000)⟩,
    ⟨8,6,false,(468831/1000000)⟩,
    ⟨8,7,false,(245381/500000)⟩,
    ⟨9,12,true,(85303/200000)⟩,
    ⟨9,13,true,(675761/1000000)⟩,
    ⟨13,9,false,(104709/250000)⟩]

def state9 : Box := [((129809/1000000),(194317/500000)),
    ((53783/500000),(331537/1000000)),
    ((611503/1000000),(824001/1000000)),
    ((416837/1000000),(32911/50000)),
    ((53783/500000),(11583/31250)),
    ((176521/250000),(124299/125000)),
    ((10119/31250),(468831/1000000)),
    ((1263/4000),(245381/500000)),
    ((165881/200000),(1)),
    ((129809/1000000),(104709/250000)),
    ((25013/31250),(1)),
    ((758617/1000000),(1)),
    ((85303/200000),(152647/200000)),
    ((675761/1000000),(895791/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨15,3,false,(658219/1000000)⟩,
    ⟨15,11,true,(379309/500000)⟩,
    ⟨2,0,false,(97157/250000)⟩,
    ⟨5,4,false,(74131/200000)⟩,
    ⟨6,1,false,(331533/1000000)⟩,
    ⟨7,8,true,(829409/1000000)⟩,
    ⟨7,9,false,(83767/200000)⟩,
    ⟨10,5,false,(994391/1000000)⟩]

def state10 : Box := [((129809/1000000),(97157/250000)),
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
    ((85303/200000),(152647/200000)),
    ((675761/1000000),(895791/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨14,12,false,(381617/500000)⟩]

def state11 : Box := [((129809/1000000),(97157/250000)),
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

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def final : Box := state11

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage48Coordinates.final_holds S ht hs')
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
  exact h12

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage49Coordinates
