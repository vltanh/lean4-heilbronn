module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context9
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage24Areas

/-! The coordinate refinements of stage 25 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage25Coordinates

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

def initial : Box := [((3363/25000),(463047/1000000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(1997/2500)),
    ((83357/200000),(298373/500000)),
    ((18971/62500),(259221/500000)),
    ((339261/500000),(1)),
    ((142551/1000000),(69461/200000)),
    ((267723/1000000),(107771/200000)),
    ((801091/1000000),(1)),
    ((3363/25000),(49211/125000)),
    ((392547/500000),(1)),
    ((820039/1000000),(1)),
    ((622457/1000000),(209341/250000)),
    ((686507/1000000),(866469/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage24Coordinates.final = initial := by decide +kernel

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

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor1.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor2.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor3.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor4.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor5.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor6.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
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
    ((-147563/500000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage24Areas.bound1253 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((1),[4,5]),
    ((-1),[1,5]),
    ((1),[1]),
    ((-318867/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage24Areas.bound753 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,4,5) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-20027/15625),[]),
    ((-1),[3,10])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage24Areas.bound1166 S ht hs'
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
    ((-5983/62500),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context9.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hn : Context8.given.all (Context9.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage24Areas.bound1111 S ht hs'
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

def cuts0 : List Cut := [⟨2,0,false,(115331/250000)⟩,
    ⟨2,7,true,(267757/1000000)⟩,
    ⟨3,7,false,(537971/1000000)⟩,
    ⟨5,6,false,(69431/200000)⟩,
    ⟨6,6,true,(71323/500000)⟩,
    ⟨15,4,true,(30459/100000)⟩,
    ⟨16,3,false,(4759/8000)⟩,
    ⟨16,4,false,(25847/50000)⟩]

def state0 : Box := [((3363/25000),(115331/250000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(1997/2500)),
    ((83357/200000),(4759/8000)),
    ((30459/100000),(25847/50000)),
    ((339261/500000),(1)),
    ((71323/500000),(69431/200000)),
    ((267757/1000000),(537971/1000000)),
    ((801091/1000000),(1)),
    ((3363/25000),(49211/125000)),
    ((392547/500000),(1)),
    ((820039/1000000),(1)),
    ((622457/1000000),(209341/250000)),
    ((686507/1000000),(866469/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨16,10,true,(15753/20000)⟩,
    ⟨16,11,true,(82191/100000)⟩,
    ⟨17,12,false,(417931/500000)⟩,
    ⟨2,0,false,(11499/25000)⟩,
    ⟨2,7,true,(267783/1000000)⟩,
    ⟨3,7,false,(53727/100000)⟩,
    ⟨5,6,false,(34623/100000)⟩,
    ⟨6,6,true,(71361/500000)⟩]

def state1 : Box := [((3363/25000),(11499/25000)),
    ((53727/500000),(349/1000)),
    ((135501/250000),(1997/2500)),
    ((83357/200000),(4759/8000)),
    ((30459/100000),(25847/50000)),
    ((339261/500000),(1)),
    ((71361/500000),(34623/100000)),
    ((267783/1000000),(53727/100000)),
    ((801091/1000000),(1)),
    ((3363/25000),(49211/125000)),
    ((15753/20000),(1)),
    ((82191/100000),(1)),
    ((622457/1000000),(417931/500000)),
    ((686507/1000000),(866469/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨7,2,false,(398991/500000)⟩,
    ⟨7,8,true,(400953/500000)⟩,
    ⟨7,9,false,(391817/1000000)⟩,
    ⟨8,12,true,(623269/1000000)⟩,
    ⟨8,13,true,(27527/40000)⟩,
    ⟨9,5,false,(499029/500000)⟩,
    ⟨10,13,false,(433133/500000)⟩,
    ⟨11,2,true,(271529/500000)⟩]

def state2 : Box := [((3363/25000),(11499/25000)),
    ((53727/500000),(349/1000)),
    ((271529/500000),(398991/500000)),
    ((83357/200000),(4759/8000)),
    ((30459/100000),(25847/50000)),
    ((339261/500000),(499029/500000)),
    ((71361/500000),(34623/100000)),
    ((267783/1000000),(53727/100000)),
    ((400953/500000),(1)),
    ((3363/25000),(391817/1000000)),
    ((15753/20000),(1)),
    ((82191/100000),(1)),
    ((623269/1000000),(417931/500000)),
    ((27527/40000),(433133/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨11,5,true,(339609/500000)⟩,
    ⟨13,9,false,(391349/1000000)⟩,
    ⟨15,4,true,(60927/200000)⟩,
    ⟨16,3,false,(594849/1000000)⟩,
    ⟨16,10,true,(157539/200000)⟩,
    ⟨16,11,true,(51371/62500)⟩,
    ⟨0,0,true,(134679/1000000)⟩,
    ⟨1,1,true,(26929/250000)⟩]

def state3 : Box := [((134679/1000000),(11499/25000)),
    ((26929/250000),(349/1000)),
    ((271529/500000),(398991/500000)),
    ((83357/200000),(594849/1000000)),
    ((60927/200000),(25847/50000)),
    ((339609/500000),(499029/500000)),
    ((71361/500000),(34623/100000)),
    ((267783/1000000),(53727/100000)),
    ((400953/500000),(1)),
    ((3363/25000),(391349/1000000)),
    ((157539/200000),(1)),
    ((51371/62500),(1)),
    ((623269/1000000),(417931/500000)),
    ((27527/40000),(433133/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨2,0,false,(229413/500000)⟩,
    ⟨2,7,true,(267941/1000000)⟩,
    ⟨3,7,false,(535949/1000000)⟩,
    ⟨4,9,true,(13473/100000)⟩,
    ⟨5,6,false,(43251/125000)⟩,
    ⟨6,6,true,(71527/500000)⟩,
    ⟨7,2,false,(797879/1000000)⟩,
    ⟨7,8,true,(160579/200000)⟩]

def state4 : Box := [((134679/1000000),(229413/500000)),
    ((26929/250000),(349/1000)),
    ((271529/500000),(797879/1000000)),
    ((83357/200000),(594849/1000000)),
    ((60927/200000),(25847/50000)),
    ((339609/500000),(499029/500000)),
    ((71527/500000),(43251/125000)),
    ((267941/1000000),(535949/1000000)),
    ((160579/200000),(1)),
    ((13473/100000),(391349/1000000)),
    ((157539/200000),(1)),
    ((51371/62500),(1)),
    ((623269/1000000),(417931/500000)),
    ((27527/40000),(433133/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨7,9,false,(391323/1000000)⟩,
    ⟨8,12,true,(311773/500000)⟩,
    ⟨8,13,true,(688193/1000000)⟩,
    ⟨9,5,false,(998031/1000000)⟩,
    ⟨10,13,false,(433129/500000)⟩,
    ⟨11,2,true,(543073/1000000)⟩,
    ⟨11,5,true,(339653/500000)⟩,
    ⟨12,3,true,(416907/1000000)⟩]

def state5 : Box := [((134679/1000000),(229413/500000)),
    ((26929/250000),(349/1000)),
    ((543073/1000000),(797879/1000000)),
    ((416907/1000000),(594849/1000000)),
    ((60927/200000),(25847/50000)),
    ((339653/500000),(998031/1000000)),
    ((71527/500000),(43251/125000)),
    ((267941/1000000),(535949/1000000)),
    ((160579/200000),(1)),
    ((13473/100000),(391323/1000000)),
    ((157539/200000),(1)),
    ((51371/62500),(1)),
    ((311773/500000),(417931/500000)),
    ((688193/1000000),(433129/500000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨13,9,false,(97829/250000)⟩,
    ⟨15,4,true,(304641/1000000)⟩,
    ⟨16,3,false,(297423/500000)⟩,
    ⟨16,4,false,(516839/1000000)⟩,
    ⟨16,10,true,(393901/500000)⟩,
    ⟨16,11,true,(822061/1000000)⟩,
    ⟨17,12,false,(208957/250000)⟩,
    ⟨0,0,true,(539/4000)⟩]

def state6 : Box := [((539/4000),(229413/500000)),
    ((26929/250000),(349/1000)),
    ((543073/1000000),(797879/1000000)),
    ((416907/1000000),(297423/500000)),
    ((304641/1000000),(516839/1000000)),
    ((339653/500000),(998031/1000000)),
    ((71527/500000),(43251/125000)),
    ((267941/1000000),(535949/1000000)),
    ((160579/200000),(1)),
    ((13473/100000),(97829/250000)),
    ((393901/500000),(1)),
    ((822061/1000000),(1)),
    ((311773/500000),(208957/250000)),
    ((688193/1000000),(433129/500000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨1,1,true,(6733/62500)⟩,
    ⟨2,0,false,(57091/125000)⟩,
    ⟨2,7,true,(268113/1000000)⟩,
    ⟨3,7,false,(534831/1000000)⟩,
    ⟨4,9,true,(134753/1000000)⟩,
    ⟨5,6,false,(172883/500000)⟩,
    ⟨6,6,true,(143181/1000000)⟩,
    ⟨7,2,false,(797867/1000000)⟩]

def state7 : Box := [((539/4000),(57091/125000)),
    ((6733/62500),(349/1000)),
    ((543073/1000000),(797867/1000000)),
    ((416907/1000000),(297423/500000)),
    ((304641/1000000),(516839/1000000)),
    ((339653/500000),(998031/1000000)),
    ((143181/1000000),(172883/500000)),
    ((268113/1000000),(534831/1000000)),
    ((160579/200000),(1)),
    ((134753/1000000),(97829/250000)),
    ((393901/500000),(1)),
    ((822061/1000000),(1)),
    ((311773/500000),(208957/250000)),
    ((688193/1000000),(433129/500000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨7,8,true,(32117/40000)⟩,
    ⟨7,9,false,(391313/1000000)⟩,
    ⟨8,12,true,(623627/1000000)⟩,
    ⟨8,13,true,(688317/1000000)⟩,
    ⟨9,5,false,(49893/50000)⟩,
    ⟨10,13,false,(866257/1000000)⟩,
    ⟨11,2,true,(271583/500000)⟩,
    ⟨11,5,true,(169829/250000)⟩]

def state8 : Box := [((539/4000),(57091/125000)),
    ((6733/62500),(349/1000)),
    ((271583/500000),(797867/1000000)),
    ((416907/1000000),(297423/500000)),
    ((304641/1000000),(516839/1000000)),
    ((169829/250000),(49893/50000)),
    ((143181/1000000),(172883/500000)),
    ((268113/1000000),(534831/1000000)),
    ((32117/40000),(1)),
    ((134753/1000000),(391313/1000000)),
    ((393901/500000),(1)),
    ((822061/1000000),(1)),
    ((623627/1000000),(208957/250000)),
    ((688317/1000000),(866257/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨12,3,true,(416913/1000000)⟩,
    ⟨13,9,false,(391271/1000000)⟩,
    ⟨14,1,true,(27183/250000)⟩,
    ⟨15,4,true,(152321/500000)⟩,
    ⟨16,3,false,(118969/200000)⟩,
    ⟨16,4,false,(258417/500000)⟩,
    ⟨16,10,true,(24619/31250)⟩,
    ⟨16,11,true,(205517/250000)⟩]

def state9 : Box := [((539/4000),(57091/125000)),
    ((27183/250000),(349/1000)),
    ((271583/500000),(797867/1000000)),
    ((416913/1000000),(118969/200000)),
    ((152321/500000),(258417/500000)),
    ((169829/250000),(49893/50000)),
    ((143181/1000000),(172883/500000)),
    ((268113/1000000),(534831/1000000)),
    ((32117/40000),(1)),
    ((134753/1000000),(391271/1000000)),
    ((24619/31250),(1)),
    ((205517/250000),(1)),
    ((623627/1000000),(208957/250000)),
    ((688317/1000000),(866257/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨17,12,false,(417913/500000)⟩,
    ⟨0,0,true,(134951/1000000)⟩,
    ⟨2,0,false,(455001/1000000)⟩,
    ⟨2,7,true,(134161/500000)⟩,
    ⟨3,7,false,(133473/250000)⟩,
    ⟨4,9,true,(134951/1000000)⟩,
    ⟨5,6,false,(172803/500000)⟩,
    ⟨6,6,true,(28751/200000)⟩]

def state10 : Box := [((134951/1000000),(455001/1000000)),
    ((27183/250000),(349/1000)),
    ((271583/500000),(797867/1000000)),
    ((416913/1000000),(118969/200000)),
    ((152321/500000),(258417/500000)),
    ((169829/250000),(49893/50000)),
    ((28751/200000),(172803/500000)),
    ((134161/500000),(133473/250000)),
    ((32117/40000),(1)),
    ((134951/1000000),(391271/1000000)),
    ((24619/31250),(1)),
    ((205517/250000),(1)),
    ((623627/1000000),(417913/500000)),
    ((688317/1000000),(866257/1000000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨7,2,false,(39889/50000)⟩,
    ⟨7,8,true,(16063/20000)⟩,
    ⟨7,9,false,(39127/100000)⟩,
    ⟨8,12,true,(38977/62500)⟩,
    ⟨8,13,true,(688323/1000000)⟩,
    ⟨9,5,false,(997851/1000000)⟩,
    ⟨10,13,false,(54141/62500)⟩,
    ⟨11,2,true,(543171/1000000)⟩]

def state11 : Box := [((134951/1000000),(455001/1000000)),
    ((27183/250000),(349/1000)),
    ((543171/1000000),(39889/50000)),
    ((416913/1000000),(118969/200000)),
    ((152321/500000),(258417/500000)),
    ((169829/250000),(997851/1000000)),
    ((28751/200000),(172803/500000)),
    ((134161/500000),(133473/250000)),
    ((16063/20000),(1)),
    ((134951/1000000),(39127/100000)),
    ((24619/31250),(1)),
    ((205517/250000),(1)),
    ((38977/62500),(417913/500000)),
    ((688323/1000000),(54141/62500))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨11,5,true,(67939/100000)⟩,
    ⟨12,3,true,(208691/500000)⟩,
    ⟨13,9,false,(97817/250000)⟩,
    ⟨14,1,true,(110029/1000000)⟩,
    ⟨15,4,true,(152323/500000)⟩,
    ⟨16,3,false,(594843/1000000)⟩,
    ⟨16,4,false,(103289/200000)⟩,
    ⟨16,10,true,(788201/1000000)⟩]

def state12 : Box := [((134951/1000000),(455001/1000000)),
    ((110029/1000000),(349/1000)),
    ((543171/1000000),(39889/50000)),
    ((208691/500000),(594843/1000000)),
    ((152323/500000),(103289/200000)),
    ((67939/100000),(997851/1000000)),
    ((28751/200000),(172803/500000)),
    ((134161/500000),(133473/250000)),
    ((16063/20000),(1)),
    ((134951/1000000),(97817/250000)),
    ((788201/1000000),(1)),
    ((205517/250000),(1)),
    ((38977/62500),(417913/500000)),
    ((688323/1000000),(54141/62500))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨16,11,true,(822539/1000000)⟩,
    ⟨17,12,false,(417847/500000)⟩,
    ⟨0,0,true,(135223/1000000)⟩,
    ⟨2,0,false,(453309/1000000)⟩,
    ⟨2,7,true,(16799/62500)⟩,
    ⟨3,7,false,(533031/1000000)⟩,
    ⟨4,9,true,(135223/1000000)⟩,
    ⟨5,6,false,(172627/500000)⟩]

def state13 : Box := [((135223/1000000),(453309/1000000)),
    ((110029/1000000),(349/1000)),
    ((543171/1000000),(39889/50000)),
    ((208691/500000),(594843/1000000)),
    ((152323/500000),(103289/200000)),
    ((67939/100000),(997851/1000000)),
    ((28751/200000),(172627/500000)),
    ((16799/62500),(533031/1000000)),
    ((16063/20000),(1)),
    ((135223/1000000),(97817/250000)),
    ((788201/1000000),(1)),
    ((822539/1000000),(1)),
    ((38977/62500),(417847/500000)),
    ((688323/1000000),(54141/62500))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨6,6,true,(72227/500000)⟩,
    ⟨7,2,false,(797659/1000000)⟩,
    ⟨7,8,true,(803363/1000000)⟩,
    ⟨7,9,false,(195633/500000)⟩,
    ⟨8,12,true,(623893/1000000)⟩,
    ⟨8,13,true,(344397/500000)⟩,
    ⟨9,5,false,(498603/500000)⟩,
    ⟨11,2,true,(271761/500000)⟩]

def state14 : Box := [((135223/1000000),(453309/1000000)),
    ((110029/1000000),(349/1000)),
    ((271761/500000),(797659/1000000)),
    ((208691/500000),(594843/1000000)),
    ((152323/500000),(103289/200000)),
    ((67939/100000),(498603/500000)),
    ((72227/500000),(172627/500000)),
    ((16799/62500),(533031/1000000)),
    ((803363/1000000),(1)),
    ((135223/1000000),(195633/500000)),
    ((788201/1000000),(1)),
    ((822539/1000000),(1)),
    ((623893/1000000),(417847/500000)),
    ((344397/500000),(54141/62500))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨11,5,true,(679493/1000000)⟩,
    ⟨12,3,true,(417991/1000000)⟩,
    ⟨13,9,false,(39111/100000)⟩,
    ⟨14,1,true,(111611/1000000)⟩,
    ⟨15,4,true,(304653/1000000)⟩,
    ⟨16,3,false,(594839/1000000)⟩,
    ⟨16,4,false,(515939/1000000)⟩,
    ⟨16,10,true,(394357/500000)⟩]

def state15 : Box := [((135223/1000000),(453309/1000000)),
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
    ((822539/1000000),(1)),
    ((623893/1000000),(417847/500000)),
    ((344397/500000),(54141/62500))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨16,11,true,(51447/62500)⟩,
    ⟨17,12,false,(417761/500000)⟩]

def state16 : Box := [((135223/1000000),(453309/1000000)),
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

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def final : Box := state16

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context9.given) : Box.Holds initial phys := by
  have hs := Context9.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context8.given := by
    have hc : Context8.given.all (Context9.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage24Coordinates.final_holds S ht hs')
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
  exact h17

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage25Coordinates
