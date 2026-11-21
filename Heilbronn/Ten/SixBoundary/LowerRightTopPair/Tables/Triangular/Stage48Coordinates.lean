module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage47Areas

/-! The coordinate refinements of stage 48 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Coordinates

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

def initial : Box := [((2028/15625),(12153/31250)),
    ((21509/200000),(82937/250000)),
    ((61137/100000),(824071/1000000)),
    ((416827/1000000),(329207/500000)),
    ((21509/200000),(370733/1000000)),
    ((705943/1000000),(994541/1000000)),
    ((12951/40000),(468953/1000000)),
    ((157863/500000),(61367/125000)),
    ((414611/500000),(1)),
    ((2028/15625),(52389/125000)),
    ((160079/200000),(1)),
    ((758413/1000000),(1)),
    ((53311/125000),(190943/250000)),
    ((135079/200000),(447897/500000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage47Coordinates.final = initial := by decide +kernel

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
    ((-301961/1000000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage47Areas.bound1178 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-326243/250000),[]),
    ((-1),[3,10])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage47Areas.bound1236 S ht hs'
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

def cuts0 : List Cut := [⟨2,0,false,(97223/250000)⟩,
    ⟨6,1,false,(331741/1000000)⟩,
    ⟨6,6,true,(5059/15625)⟩,
    ⟨7,8,true,(207307/250000)⟩,
    ⟨8,2,true,(152843/250000)⟩,
    ⟨8,5,true,(88243/125000)⟩,
    ⟨8,6,false,(58619/125000)⟩,
    ⟨8,7,false,(245467/500000)⟩]

def state0 : Box := [((2028/15625),(97223/250000)),
    ((21509/200000),(331741/1000000)),
    ((152843/250000),(824071/1000000)),
    ((416827/1000000),(329207/500000)),
    ((21509/200000),(370733/1000000)),
    ((88243/125000),(994541/1000000)),
    ((5059/15625),(58619/125000)),
    ((157863/500000),(245467/500000)),
    ((207307/250000),(1)),
    ((2028/15625),(52389/125000)),
    ((160079/200000),(1)),
    ((758413/1000000),(1)),
    ((53311/125000),(190943/250000)),
    ((135079/200000),(447897/500000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨9,13,true,(168849/250000)⟩,
    ⟨13,9,false,(419111/1000000)⟩,
    ⟨14,12,false,(381757/500000)⟩,
    ⟨15,3,false,(329139/500000)⟩,
    ⟨15,11,true,(758549/1000000)⟩,
    ⟨2,0,false,(388889/1000000)⟩,
    ⟨2,7,true,(315727/1000000)⟩,
    ⟨5,4,false,(185343/500000)⟩]

def state1 : Box := [((2028/15625),(388889/1000000)),
    ((21509/200000),(331741/1000000)),
    ((152843/250000),(824071/1000000)),
    ((416827/1000000),(329139/500000)),
    ((21509/200000),(185343/500000)),
    ((88243/125000),(994541/1000000)),
    ((5059/15625),(58619/125000)),
    ((315727/1000000),(245467/500000)),
    ((207307/250000),(1)),
    ((2028/15625),(419111/1000000)),
    ((160079/200000),(1)),
    ((758549/1000000),(1)),
    ((53311/125000),(381757/500000)),
    ((168849/250000),(447897/500000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨6,1,false,(331739/1000000)⟩,
    ⟨7,2,false,(412013/500000)⟩,
    ⟨7,8,true,(33171/40000)⟩,
    ⟨7,9,false,(16759/40000)⟩,
    ⟨8,5,true,(705981/1000000)⟩,
    ⟨8,6,false,(468921/1000000)⟩,
    ⟨8,7,false,(245453/500000)⟩,
    ⟨9,13,true,(135113/200000)⟩]

def state2 : Box := [((2028/15625),(388889/1000000)),
    ((21509/200000),(331739/1000000)),
    ((152843/250000),(412013/500000)),
    ((416827/1000000),(329139/500000)),
    ((21509/200000),(185343/500000)),
    ((705981/1000000),(994541/1000000)),
    ((5059/15625),(468921/1000000)),
    ((315727/1000000),(245453/500000)),
    ((33171/40000),(1)),
    ((2028/15625),(16759/40000)),
    ((160079/200000),(1)),
    ((758549/1000000),(1)),
    ((53311/125000),(381757/500000)),
    ((135113/200000),(447897/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨10,5,false,(994443/1000000)⟩,
    ⟨14,12,false,(190849/250000)⟩,
    ⟨0,0,true,(129801/1000000)⟩,
    ⟨1,1,true,(53779/500000)⟩,
    ⟨2,0,false,(388847/1000000)⟩,
    ⟨2,7,true,(315733/1000000)⟩,
    ⟨3,4,true,(53779/500000)⟩,
    ⟨4,9,true,(129803/1000000)⟩]

def state3 : Box := [((129801/1000000),(388847/1000000)),
    ((53779/500000),(331739/1000000)),
    ((152843/250000),(412013/500000)),
    ((416827/1000000),(329139/500000)),
    ((53779/500000),(185343/500000)),
    ((705981/1000000),(994443/1000000)),
    ((5059/15625),(468921/1000000)),
    ((315733/1000000),(245453/500000)),
    ((33171/40000),(1)),
    ((129803/1000000),(16759/40000)),
    ((160079/200000),(1)),
    ((758549/1000000),(1)),
    ((53311/125000),(190849/250000)),
    ((135113/200000),(447897/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,4,false,(185341/500000)⟩,
    ⟨5,10,true,(100051/125000)⟩,
    ⟨6,1,false,(33169/100000)⟩,
    ⟨6,6,true,(323787/1000000)⟩,
    ⟨7,2,false,(412011/500000)⟩,
    ⟨7,8,true,(829281/1000000)⟩,
    ⟨8,2,true,(122287/200000)⟩,
    ⟨8,5,true,(70601/100000)⟩]

def state4 : Box := [((129801/1000000),(388847/1000000)),
    ((53779/500000),(33169/100000)),
    ((122287/200000),(412011/500000)),
    ((416827/1000000),(329139/500000)),
    ((53779/500000),(185341/500000)),
    ((70601/100000),(994443/1000000)),
    ((323787/1000000),(468921/1000000)),
    ((315733/1000000),(245453/500000)),
    ((829281/1000000),(1)),
    ((129803/1000000),(16759/40000)),
    ((100051/125000),(1)),
    ((758549/1000000),(1)),
    ((53311/125000),(190849/250000)),
    ((135113/200000),(447897/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨8,6,false,(234439/500000)⟩,
    ⟨8,7,false,(490831/1000000)⟩,
    ⟨9,12,true,(426499/1000000)⟩,
    ⟨9,13,true,(337823/500000)⟩,
    ⟨10,5,false,(994441/1000000)⟩,
    ⟨11,13,false,(55987/62500)⟩,
    ⟨12,3,true,(416833/1000000)⟩,
    ⟨13,9,false,(52367/125000)⟩]

def state5 : Box := [((129801/1000000),(388847/1000000)),
    ((53779/500000),(33169/100000)),
    ((122287/200000),(412011/500000)),
    ((416833/1000000),(329139/500000)),
    ((53779/500000),(185341/500000)),
    ((70601/100000),(994441/1000000)),
    ((323787/1000000),(234439/500000)),
    ((315733/1000000),(490831/1000000)),
    ((829281/1000000),(1)),
    ((129803/1000000),(52367/125000)),
    ((100051/125000),(1)),
    ((758549/1000000),(1)),
    ((426499/1000000),(190849/250000)),
    ((337823/500000),(55987/62500))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨14,12,false,(763391/1000000)⟩,
    ⟨15,3,false,(658273/1000000)⟩,
    ⟨15,11,true,(4741/6250)⟩,
    ⟨0,0,true,(32451/250000)⟩,
    ⟨1,1,true,(107559/1000000)⟩,
    ⟨2,0,false,(388733/1000000)⟩,
    ⟨2,7,true,(15787/50000)⟩,
    ⟨3,4,true,(107559/1000000)⟩]

def state6 : Box := [((32451/250000),(388733/1000000)),
    ((107559/1000000),(33169/100000)),
    ((122287/200000),(412011/500000)),
    ((416833/1000000),(658273/1000000)),
    ((107559/1000000),(185341/500000)),
    ((70601/100000),(994441/1000000)),
    ((323787/1000000),(234439/500000)),
    ((15787/50000),(490831/1000000)),
    ((829281/1000000),(1)),
    ((129803/1000000),(52367/125000)),
    ((100051/125000),(1)),
    ((4741/6250),(1)),
    ((426499/1000000),(763391/1000000)),
    ((337823/500000),(55987/62500))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,9,true,(32451/250000)⟩,
    ⟨5,4,false,(185339/500000)⟩,
    ⟨5,10,true,(800409/1000000)⟩,
    ⟨6,1,false,(10363/31250)⟩,
    ⟨6,6,true,(161897/500000)⟩,
    ⟨7,2,false,(41201/50000)⟩,
    ⟨7,8,true,(414667/500000)⟩,
    ⟨7,9,false,(418931/1000000)⟩]

def state7 : Box := [((32451/250000),(388733/1000000)),
    ((107559/1000000),(10363/31250)),
    ((122287/200000),(41201/50000)),
    ((416833/1000000),(658273/1000000)),
    ((107559/1000000),(185339/500000)),
    ((70601/100000),(994441/1000000)),
    ((161897/500000),(234439/500000)),
    ((15787/50000),(490831/1000000)),
    ((414667/500000),(1)),
    ((32451/250000),(418931/1000000)),
    ((800409/1000000),(1)),
    ((4741/6250),(1)),
    ((426499/1000000),(763391/1000000)),
    ((337823/500000),(55987/62500))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,2,true,(611453/1000000)⟩,
    ⟨8,5,true,(706033/1000000)⟩,
    ⟨8,6,false,(46887/100000)⟩,
    ⟨8,7,false,(24541/50000)⟩,
    ⟨9,12,true,(213253/500000)⟩,
    ⟨9,13,true,(337827/500000)⟩,
    ⟨10,5,false,(994433/1000000)⟩,
    ⟨12,3,true,(208417/500000)⟩]

def state8 : Box := [((32451/250000),(388733/1000000)),
    ((107559/1000000),(10363/31250)),
    ((611453/1000000),(41201/50000)),
    ((208417/500000),(658273/1000000)),
    ((107559/1000000),(185339/500000)),
    ((706033/1000000),(994433/1000000)),
    ((161897/500000),(46887/100000)),
    ((15787/50000),(24541/50000)),
    ((414667/500000),(1)),
    ((32451/250000),(418931/1000000)),
    ((800409/1000000),(1)),
    ((4741/6250),(1)),
    ((213253/500000),(763391/1000000)),
    ((337827/500000),(55987/62500))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨13,9,false,(10473/25000)⟩,
    ⟨14,12,false,(381691/500000)⟩,
    ⟨15,11,true,(758561/1000000)⟩,
    ⟨1,1,true,(2689/25000)⟩,
    ⟨2,0,false,(97179/250000)⟩,
    ⟨2,7,true,(157871/500000)⟩,
    ⟨3,4,true,(2689/25000)⟩,
    ⟨5,4,false,(370677/1000000)⟩]

def state9 : Box := [((32451/250000),(97179/250000)),
    ((2689/25000),(10363/31250)),
    ((611453/1000000),(41201/50000)),
    ((208417/500000),(658273/1000000)),
    ((2689/25000),(370677/1000000)),
    ((706033/1000000),(994433/1000000)),
    ((161897/500000),(46887/100000)),
    ((157871/500000),(24541/50000)),
    ((414667/500000),(1)),
    ((32451/250000),(10473/25000)),
    ((800409/1000000),(1)),
    ((758561/1000000),(1)),
    ((213253/500000),(381691/500000)),
    ((337827/500000),(55987/62500))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨5,10,true,(80041/100000)⟩,
    ⟨6,1,false,(829/2500)⟩,
    ⟨6,6,true,(161899/500000)⟩,
    ⟨7,8,true,(207337/250000)⟩,
    ⟨8,2,true,(76433/125000)⟩,
    ⟨8,5,true,(706041/1000000)⟩,
    ⟨8,6,false,(234433/500000)⟩,
    ⟨8,7,false,(490811/1000000)⟩]

def state10 : Box := [((32451/250000),(97179/250000)),
    ((2689/25000),(829/2500)),
    ((76433/125000),(41201/50000)),
    ((208417/500000),(658273/1000000)),
    ((2689/25000),(370677/1000000)),
    ((706041/1000000),(994433/1000000)),
    ((161899/500000),(234433/500000)),
    ((157871/500000),(490811/1000000)),
    ((207337/250000),(1)),
    ((32451/250000),(10473/25000)),
    ((80041/100000),(1)),
    ((758561/1000000),(1)),
    ((213253/500000),(381691/500000)),
    ((337827/500000),(55987/62500))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,12,true,(426507/1000000)⟩,
    ⟨9,13,true,(675661/1000000)⟩,
    ⟨10,5,false,(15538/15625)⟩,
    ⟨13,9,false,(418913/1000000)⟩,
    ⟨14,12,false,(763381/1000000)⟩,
    ⟨15,3,false,(20571/31250)⟩,
    ⟨15,11,true,(379281/500000)⟩,
    ⟨2,0,false,(194351/500000)⟩]

def state11 : Box := [((32451/250000),(194351/500000)),
    ((2689/25000),(829/2500)),
    ((76433/125000),(41201/50000)),
    ((208417/500000),(20571/31250)),
    ((2689/25000),(370677/1000000)),
    ((706041/1000000),(15538/15625)),
    ((161899/500000),(234433/500000)),
    ((157871/500000),(490811/1000000)),
    ((207337/250000),(1)),
    ((32451/250000),(418913/1000000)),
    ((80041/100000),(1)),
    ((379281/500000),(1)),
    ((426507/1000000),(763381/1000000)),
    ((675661/1000000),(55987/62500))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨2,7,true,(315743/1000000)⟩,
    ⟨6,1,false,(331593/1000000)⟩,
    ⟨6,6,true,(323799/1000000)⟩,
    ⟨7,8,true,(414679/500000)⟩,
    ⟨7,9,false,(13091/31250)⟩,
    ⟨8,2,true,(611467/1000000)⟩,
    ⟨8,5,true,(141209/200000)⟩,
    ⟨8,6,false,(7326/15625)⟩]

def state12 : Box := [((32451/250000),(194351/500000)),
    ((2689/25000),(331593/1000000)),
    ((611467/1000000),(41201/50000)),
    ((208417/500000),(20571/31250)),
    ((2689/25000),(370677/1000000)),
    ((141209/200000),(15538/15625)),
    ((323799/1000000),(7326/15625)),
    ((315743/1000000),(490811/1000000)),
    ((414679/500000),(1)),
    ((32451/250000),(13091/31250)),
    ((80041/100000),(1)),
    ((379281/500000),(1)),
    ((426507/1000000),(763381/1000000)),
    ((675661/1000000),(55987/62500))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨8,7,false,(490809/1000000)⟩,
    ⟨13,9,false,(418911/1000000)⟩,
    ⟨14,12,false,(38169/50000)⟩]

def state13 : Box := [((32451/250000),(194351/500000)),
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

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def final : Box := state13

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage47Coordinates.final_holds S ht hs')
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
  exact h14

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage48Coordinates
