module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context8
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage22Areas

/-! The coordinate refinements of stage 23 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Coordinates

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

def initial : Box := [((66943/500000),(508573/1000000)),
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

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage22Coordinates.final = initial := by decide +kernel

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

def factor8 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[10,13]),
    ((1),[10]),
    ((1),[4,13]),
    ((1),[11,12]),
    ((-1),[4,11]),
    ((-1),[12]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor11 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor12 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-158387/500000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage22Areas.bound851 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor13 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-319853/250000),[]),
    ((-1),[3,10])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage22Areas.bound1111 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor14 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-23353/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context8.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context8.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage22Areas.bound1040 S ht hs'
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
    factor14]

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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨2,0,false,(50111/100000)⟩,
    ⟨2,7,true,(10657/40000)⟩,
    ⟨3,7,false,(280319/500000)⟩,
    ⟨5,6,false,(176397/500000)⟩,
    ⟨6,6,true,(8761/62500)⟩,
    ⟨7,8,true,(199421/250000)⟩,
    ⟨8,12,true,(615131/1000000)⟩,
    ⟨12,4,true,(60263/200000)⟩]

def state0 : Box := [((66943/500000),(50111/100000)),
    ((6711/62500),(349/1000)),
    ((135501/250000),(801993/1000000)),
    ((104187/250000),(150891/250000)),
    ((60263/200000),(32603/62500)),
    ((675821/1000000),(1)),
    ((8761/62500),(176397/500000)),
    ((10657/40000),(280319/500000)),
    ((199421/250000),(1)),
    ((66943/500000),(200253/500000)),
    ((774583/1000000),(1)),
    ((12706/15625),(1)),
    ((615131/1000000),(16811/20000)),
    ((340519/500000),(173571/200000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨13,3,false,(600089/1000000)⟩,
    ⟨13,4,false,(260471/500000)⟩,
    ⟨13,10,true,(780373/1000000)⟩,
    ⟨13,11,true,(816659/1000000)⟩,
    ⟨14,12,false,(839843/1000000)⟩,
    ⟨2,0,false,(495379/1000000)⟩,
    ⟨2,7,true,(33317/125000)⟩,
    ⟨3,7,false,(557817/1000000)⟩]

def state1 : Box := [((66943/500000),(495379/1000000)),
    ((6711/62500),(349/1000)),
    ((135501/250000),(801993/1000000)),
    ((104187/250000),(600089/1000000)),
    ((60263/200000),(260471/500000)),
    ((675821/1000000),(1)),
    ((8761/62500),(176397/500000)),
    ((33317/125000),(557817/1000000)),
    ((199421/250000),(1)),
    ((66943/500000),(200253/500000)),
    ((780373/1000000),(1)),
    ((816659/1000000),(1)),
    ((615131/1000000),(839843/1000000)),
    ((340519/500000),(173571/200000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨5,6,false,(351913/1000000)⟩,
    ⟨6,6,true,(140479/1000000)⟩,
    ⟨7,2,false,(800517/1000000)⟩,
    ⟨7,8,true,(199791/250000)⟩,
    ⟨7,9,false,(397031/1000000)⟩,
    ⟨8,12,true,(619063/1000000)⟩,
    ⟨8,13,true,(683551/1000000)⟩,
    ⟨9,13,false,(866893/1000000)⟩]

def state2 : Box := [((66943/500000),(495379/1000000)),
    ((6711/62500),(349/1000)),
    ((135501/250000),(800517/1000000)),
    ((104187/250000),(600089/1000000)),
    ((60263/200000),(260471/500000)),
    ((675821/1000000),(1)),
    ((140479/1000000),(351913/1000000)),
    ((33317/125000),(557817/1000000)),
    ((199791/250000),(1)),
    ((66943/500000),(397031/1000000)),
    ((780373/1000000),(1)),
    ((816659/1000000),(1)),
    ((619063/1000000),(839843/1000000)),
    ((683551/1000000),(866893/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨10,5,true,(677067/1000000)⟩,
    ⟨12,4,true,(301403/1000000)⟩,
    ⟨13,3,false,(600039/1000000)⟩,
    ⟨13,10,true,(780461/1000000)⟩,
    ⟨13,11,true,(816709/1000000)⟩,
    ⟨0,0,true,(134171/1000000)⟩,
    ⟨1,1,true,(107411/1000000)⟩,
    ⟨2,0,false,(490919/1000000)⟩]

def state3 : Box := [((134171/1000000),(490919/1000000)),
    ((107411/1000000),(349/1000)),
    ((135501/250000),(800517/1000000)),
    ((104187/250000),(600039/1000000)),
    ((301403/1000000),(260471/500000)),
    ((677067/1000000),(1)),
    ((140479/1000000),(351913/1000000)),
    ((33317/125000),(557817/1000000)),
    ((199791/250000),(1)),
    ((66943/500000),(397031/1000000)),
    ((780461/1000000),(1)),
    ((816709/1000000),(1)),
    ((619063/1000000),(839843/1000000)),
    ((683551/1000000),(866893/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨2,7,true,(266867/1000000)⟩,
    ⟨3,7,false,(554419/1000000)⟩,
    ⟨4,9,true,(67089/500000)⟩,
    ⟨5,6,false,(10979/31250)⟩,
    ⟨6,6,true,(7043/50000)⟩,
    ⟨7,2,false,(80037/100000)⟩,
    ⟨7,8,true,(49963/62500)⟩,
    ⟨7,9,false,(396981/1000000)⟩]

def state4 : Box := [((134171/1000000),(490919/1000000)),
    ((107411/1000000),(349/1000)),
    ((135501/250000),(80037/100000)),
    ((104187/250000),(600039/1000000)),
    ((301403/1000000),(260471/500000)),
    ((677067/1000000),(1)),
    ((7043/50000),(10979/31250)),
    ((266867/1000000),(554419/1000000)),
    ((49963/62500),(1)),
    ((67089/500000),(396981/1000000)),
    ((780461/1000000),(1)),
    ((816709/1000000),(1)),
    ((619063/1000000),(839843/1000000)),
    ((683551/1000000),(866893/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨8,12,true,(155071/250000)⟩,
    ⟨8,13,true,(136717/200000)⟩,
    ⟨9,13,false,(866877/1000000)⟩,
    ⟨10,5,true,(677191/1000000)⟩,
    ⟨11,3,true,(83353/200000)⟩,
    ⟨12,4,true,(75353/250000)⟩,
    ⟨13,3,false,(300017/500000)⟩,
    ⟨13,4,false,(16279/31250)⟩]

def state5 : Box := [((134171/1000000),(490919/1000000)),
    ((107411/1000000),(349/1000)),
    ((135501/250000),(80037/100000)),
    ((83353/200000),(300017/500000)),
    ((75353/250000),(16279/31250)),
    ((677191/1000000),(1)),
    ((7043/50000),(10979/31250)),
    ((266867/1000000),(554419/1000000)),
    ((49963/62500),(1)),
    ((67089/500000),(396981/1000000)),
    ((780461/1000000),(1)),
    ((816709/1000000),(1)),
    ((155071/250000),(839843/1000000)),
    ((136717/200000),(866877/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨13,10,true,(195121/250000)⟩,
    ⟨13,11,true,(816731/1000000)⟩,
    ⟨14,12,false,(839839/1000000)⟩,
    ⟨0,0,true,(134207/1000000)⟩,
    ⟨1,1,true,(21483/200000)⟩,
    ⟨2,0,false,(97121/200000)⟩,
    ⟨2,7,true,(4172/15625)⟩,
    ⟨3,7,false,(275813/500000)⟩]

def state6 : Box := [((134207/1000000),(97121/200000)),
    ((21483/200000),(349/1000)),
    ((135501/250000),(80037/100000)),
    ((83353/200000),(300017/500000)),
    ((75353/250000),(16279/31250)),
    ((677191/1000000),(1)),
    ((7043/50000),(10979/31250)),
    ((4172/15625),(275813/500000)),
    ((49963/62500),(1)),
    ((67089/500000),(396981/1000000)),
    ((195121/250000),(1)),
    ((816731/1000000),(1)),
    ((155071/250000),(839839/1000000)),
    ((136717/200000),(866877/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,9,true,(134207/1000000)⟩,
    ⟨5,6,false,(8771/25000)⟩,
    ⟨6,6,true,(70581/500000)⟩,
    ⟨7,2,false,(200089/250000)⟩,
    ⟨7,8,true,(799433/1000000)⟩,
    ⟨7,9,false,(24811/62500)⟩,
    ⟨8,12,true,(620319/1000000)⟩,
    ⟨8,13,true,(136721/200000)⟩]

def state7 : Box := [((134207/1000000),(97121/200000)),
    ((21483/200000),(349/1000)),
    ((135501/250000),(200089/250000)),
    ((83353/200000),(300017/500000)),
    ((75353/250000),(16279/31250)),
    ((677191/1000000),(1)),
    ((70581/500000),(8771/25000)),
    ((4172/15625),(275813/500000)),
    ((799433/1000000),(1)),
    ((134207/1000000),(24811/62500)),
    ((195121/250000),(1)),
    ((816731/1000000),(1)),
    ((620319/1000000),(839839/1000000)),
    ((136721/200000),(866877/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨9,13,false,(1387/1600)⟩,
    ⟨10,5,true,(677203/1000000)⟩,
    ⟨11,3,true,(416767/1000000)⟩,
    ⟨12,4,true,(301413/1000000)⟩,
    ⟨13,3,false,(600033/1000000)⟩,
    ⟨13,4,false,(260463/500000)⟩,
    ⟨13,10,true,(780487/1000000)⟩,
    ⟨13,11,true,(408367/500000)⟩]

def state8 : Box := [((134207/1000000),(97121/200000)),
    ((21483/200000),(349/1000)),
    ((135501/250000),(200089/250000)),
    ((416767/1000000),(600033/1000000)),
    ((301413/1000000),(260463/500000)),
    ((677203/1000000),(1)),
    ((70581/500000),(8771/25000)),
    ((4172/15625),(275813/500000)),
    ((799433/1000000),(1)),
    ((134207/1000000),(24811/62500)),
    ((780487/1000000),(1)),
    ((408367/500000),(1)),
    ((620319/1000000),(839839/1000000)),
    ((136721/200000),(1387/1600))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨14,12,false,(419919/500000)⟩,
    ⟨0,0,true,(13421/100000)⟩,
    ⟨1,1,true,(13427/125000)⟩,
    ⟨2,0,false,(481249/1000000)⟩,
    ⟨2,7,true,(33387/125000)⟩,
    ⟨3,7,false,(549429/1000000)⟩,
    ⟨4,9,true,(13421/100000)⟩,
    ⟨5,6,false,(175231/500000)⟩]

def state9 : Box := [((13421/100000),(481249/1000000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(200089/250000)),
    ((416767/1000000),(600033/1000000)),
    ((301413/1000000),(260463/500000)),
    ((677203/1000000),(1)),
    ((70581/500000),(175231/500000)),
    ((33387/125000),(549429/1000000)),
    ((799433/1000000),(1)),
    ((13421/100000),(24811/62500)),
    ((780487/1000000),(1)),
    ((408367/500000),(1)),
    ((620319/1000000),(419919/500000)),
    ((136721/200000),(1387/1600))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨6,6,true,(70699/500000)⟩,
    ⟨7,2,false,(400177/500000)⟩,
    ⟨7,8,true,(159887/200000)⟩,
    ⟨7,9,false,(15879/40000)⟩,
    ⟨8,12,true,(620323/1000000)⟩,
    ⟨8,13,true,(85451/125000)⟩,
    ⟨10,5,true,(135441/200000)⟩,
    ⟨0,0,true,(134211/1000000)⟩]

def state10 : Box := [((134211/1000000),(481249/1000000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(400177/500000)),
    ((416767/1000000),(600033/1000000)),
    ((301413/1000000),(260463/500000)),
    ((135441/200000),(1)),
    ((70699/500000),(175231/500000)),
    ((33387/125000),(549429/1000000)),
    ((159887/200000),(1)),
    ((13421/100000),(15879/40000)),
    ((780487/1000000),(1)),
    ((408367/500000),(1)),
    ((620323/1000000),(419919/500000)),
    ((85451/125000),(1387/1600))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨2,0,false,(477829/1000000)⟩,
    ⟨2,7,true,(267163/1000000)⟩,
    ⟨3,7,false,(273853/500000)⟩,
    ⟨4,9,true,(134211/1000000)⟩,
    ⟨5,6,false,(70033/200000)⟩,
    ⟨6,6,true,(141583/1000000)⟩,
    ⟨7,2,false,(800353/1000000)⟩,
    ⟨7,8,true,(199859/250000)⟩]

def state11 : Box := [((134211/1000000),(477829/1000000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(800353/1000000)),
    ((416767/1000000),(600033/1000000)),
    ((301413/1000000),(260463/500000)),
    ((135441/200000),(1)),
    ((141583/1000000),(70033/200000)),
    ((267163/1000000),(273853/500000)),
    ((199859/250000),(1)),
    ((134211/1000000),(15879/40000)),
    ((780487/1000000),(1)),
    ((408367/500000),(1)),
    ((620323/1000000),(419919/500000)),
    ((85451/125000),(1387/1600))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨10,5,true,(338603/500000)⟩]

def state12 : Box := [((134211/1000000),(477829/1000000)),
    ((13427/125000),(349/1000)),
    ((135501/250000),(800353/1000000)),
    ((416767/1000000),(600033/1000000)),
    ((301413/1000000),(260463/500000)),
    ((338603/500000),(1)),
    ((141583/1000000),(70033/200000)),
    ((267163/1000000),(273853/500000)),
    ((199859/250000),(1)),
    ((134211/1000000),(15879/40000)),
    ((780487/1000000),(1)),
    ((408367/500000),(1)),
    ((620323/1000000),(419919/500000)),
    ((85451/125000),(1387/1600))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def final : Box := state12

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context8.given) : Box.Holds initial phys := by
  have hs := Context8.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hc : Context8.given.all (Context8.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage22Coordinates.final_holds S ht hs')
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
  have h13 := refineBox_sound h12 hf refine12
  exact h13

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage23Coordinates
