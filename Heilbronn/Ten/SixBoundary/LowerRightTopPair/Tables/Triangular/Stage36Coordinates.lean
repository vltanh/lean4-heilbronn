module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context12
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage35Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage35Areas

/-! The coordinate refinements of stage 36 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage36Coordinates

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

def initial : Box := [((13047/100000),(39283/125000)),
    ((54211/500000),(125751/500000)),
    ((136177/200000),(819071/1000000)),
    ((422021/1000000),(322301/500000)),
    ((54211/500000),(414483/1000000)),
    ((787009/1000000),(978871/1000000)),
    ((361629/1000000),(455057/1000000)),
    ((163389/500000),(109827/250000)),
    ((221127/250000),(1)),
    ((130591/1000000),(88293/250000)),
    ((602409/1000000),(893457/1000000)),
    ((800041/1000000),(1)),
    ((223681/500000),(183951/250000)),
    ((343463/500000),(440767/500000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage35Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor1.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor2.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor3.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[6,11]),
    ((-1),[1,11]),
    ((-1),[7,10]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
    (ps := []) (by decide +kernel)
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor6.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor15 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-101793/1000000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context12.given := by
    have hn : Context12.given.all (Context12.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage35Areas.bound1188 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)] at hv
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨0,0,true,(65433/500000)⟩,
    ⟨1,1,true,(109669/1000000)⟩,
    ⟨2,0,false,(151709/500000)⟩,
    ⟨2,7,true,(82289/250000)⟩,
    ⟨3,4,true,(109669/1000000)⟩,
    ⟨4,9,true,(16387/125000)⟩,
    ⟨5,1,false,(244127/1000000)⟩,
    ⟨5,6,true,(364857/1000000)⟩]

def state0 : Box := [((65433/500000),(151709/500000)),
    ((109669/1000000),(244127/1000000)),
    ((136177/200000),(819071/1000000)),
    ((422021/1000000),(322301/500000)),
    ((109669/1000000),(414483/1000000)),
    ((787009/1000000),(978871/1000000)),
    ((364857/1000000),(455057/1000000)),
    ((82289/250000),(109827/250000)),
    ((221127/250000),(1)),
    ((16387/125000),(88293/250000)),
    ((602409/1000000),(893457/1000000)),
    ((800041/1000000),(1)),
    ((223681/500000),(183951/250000)),
    ((343463/500000),(440767/500000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨5,10,false,(876443/1000000)⟩,
    ⟨7,2,false,(818893/1000000)⟩,
    ⟨7,3,true,(211263/500000)⟩,
    ⟨7,8,true,(44503/50000)⟩,
    ⟨8,2,true,(692839/1000000)⟩,
    ⟨8,5,true,(79849/100000)⟩,
    ⟨8,6,false,(112131/250000)⟩,
    ⟨8,7,false,(429169/1000000)⟩]

def state1 : Box := [((65433/500000),(151709/500000)),
    ((109669/1000000),(244127/1000000)),
    ((692839/1000000),(818893/1000000)),
    ((211263/500000),(322301/500000)),
    ((109669/1000000),(414483/1000000)),
    ((79849/100000),(978871/1000000)),
    ((364857/1000000),(112131/250000)),
    ((82289/250000),(429169/1000000)),
    ((44503/50000),(1)),
    ((16387/125000),(88293/250000)),
    ((602409/1000000),(876443/1000000)),
    ((800041/1000000),(1)),
    ((223681/500000),(183951/250000)),
    ((343463/500000),(440767/500000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨9,3,false,(318069/500000)⟩,
    ⟨9,4,false,(78661/200000)⟩,
    ⟨9,11,true,(25501/31250)⟩,
    ⟨10,12,true,(226681/500000)⟩,
    ⟨10,13,true,(34917/50000)⟩,
    ⟨11,5,false,(957271/1000000)⟩,
    ⟨12,13,false,(878713/1000000)⟩,
    ⟨13,10,true,(306247/500000)⟩]

def state2 : Box := [((65433/500000),(151709/500000)),
    ((109669/1000000),(244127/1000000)),
    ((692839/1000000),(818893/1000000)),
    ((211263/500000),(318069/500000)),
    ((109669/1000000),(78661/200000)),
    ((79849/100000),(957271/1000000)),
    ((364857/1000000),(112131/250000)),
    ((82289/250000),(429169/1000000)),
    ((44503/50000),(1)),
    ((16387/125000),(88293/250000)),
    ((306247/500000),(876443/1000000)),
    ((25501/31250),(1)),
    ((226681/500000),(183951/250000)),
    ((34917/50000),(878713/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨14,2,false,(815857/1000000)⟩,
    ⟨14,3,true,(108467/250000)⟩,
    ⟨14,9,false,(166683/500000)⟩,
    ⟨15,12,false,(35251/50000)⟩,
    ⟨0,0,true,(32923/250000)⟩,
    ⟨1,1,true,(14081/125000)⟩,
    ⟨2,0,false,(140023/500000)⟩,
    ⟨2,7,true,(334943/1000000)⟩]

def state3 : Box := [((32923/250000),(140023/500000)),
    ((14081/125000),(244127/1000000)),
    ((692839/1000000),(815857/1000000)),
    ((108467/250000),(318069/500000)),
    ((109669/1000000),(78661/200000)),
    ((79849/100000),(957271/1000000)),
    ((364857/1000000),(112131/250000)),
    ((334943/1000000),(429169/1000000)),
    ((44503/50000),(1)),
    ((16387/125000),(166683/500000)),
    ((306247/500000),(876443/1000000)),
    ((25501/31250),(1)),
    ((226681/500000),(35251/50000)),
    ((34917/50000),(878713/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨3,4,true,(14081/125000)⟩,
    ⟨4,9,true,(529/4000)⟩,
    ⟨5,1,false,(226107/1000000)⟩,
    ⟨5,6,true,(373067/1000000)⟩,
    ⟨5,10,false,(33511/40000)⟩,
    ⟨7,2,false,(203859/250000)⟩,
    ⟨7,3,true,(217511/500000)⟩,
    ⟨7,8,true,(90289/100000)⟩]

def state4 : Box := [((32923/250000),(140023/500000)),
    ((14081/125000),(226107/1000000)),
    ((692839/1000000),(203859/250000)),
    ((217511/500000),(318069/500000)),
    ((14081/125000),(78661/200000)),
    ((79849/100000),(957271/1000000)),
    ((373067/1000000),(112131/250000)),
    ((334943/1000000),(429169/1000000)),
    ((90289/100000),(1)),
    ((529/4000),(166683/500000)),
    ((306247/500000),(33511/40000)),
    ((25501/31250),(1)),
    ((226681/500000),(35251/50000)),
    ((34917/50000),(878713/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨8,2,true,(361647/500000)⟩,
    ⟨8,5,true,(165529/200000)⟩,
    ⟨8,6,false,(432969/1000000)⟩,
    ⟨8,7,false,(81053/200000)⟩,
    ⟨9,3,false,(15381/25000)⟩,
    ⟨9,4,false,(343951/1000000)⟩,
    ⟨9,11,true,(852729/1000000)⟩,
    ⟨10,12,true,(467749/1000000)⟩]

def state5 : Box := [((32923/250000),(140023/500000)),
    ((14081/125000),(226107/1000000)),
    ((361647/500000),(203859/250000)),
    ((217511/500000),(15381/25000)),
    ((14081/125000),(343951/1000000)),
    ((165529/200000),(957271/1000000)),
    ((373067/1000000),(432969/1000000)),
    ((334943/1000000),(81053/200000)),
    ((90289/100000),(1)),
    ((529/4000),(166683/500000)),
    ((306247/500000),(33511/40000)),
    ((852729/1000000),(1)),
    ((467749/1000000),(35251/50000)),
    ((34917/50000),(878713/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨10,13,true,(363821/500000)⟩,
    ⟨11,5,false,(914249/1000000)⟩,
    ⟨12,13,false,(871747/1000000)⟩,
    ⟨13,10,true,(318821/500000)⟩,
    ⟨13,12,false,(675233/1000000)⟩,
    ⟨14,2,false,(16149/20000)⟩,
    ⟨14,3,true,(234173/500000)⟩,
    ⟨14,9,false,(34893/125000)⟩]

def state6 : Box := [((32923/250000),(140023/500000)),
    ((14081/125000),(226107/1000000)),
    ((361647/500000),(16149/20000)),
    ((234173/500000),(15381/25000)),
    ((14081/125000),(343951/1000000)),
    ((165529/200000),(914249/1000000)),
    ((373067/1000000),(432969/1000000)),
    ((334943/1000000),(81053/200000)),
    ((90289/100000),(1)),
    ((529/4000),(34893/125000)),
    ((318821/500000),(33511/40000)),
    ((852729/1000000),(1)),
    ((467749/1000000),(675233/1000000)),
    ((363821/500000),(871747/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨15,1,false,(5541/25000)⟩,
    ⟨15,12,false,(160607/250000)⟩,
    ⟨0,0,true,(133851/1000000)⟩,
    ⟨1,1,true,(119169/1000000)⟩,
    ⟨2,0,false,(219387/1000000)⟩,
    ⟨2,3,false,(612087/1000000)⟩,
    ⟨2,7,true,(8791/25000)⟩,
    ⟨3,4,true,(119169/1000000)⟩]

def state7 : Box := [((133851/1000000),(219387/1000000)),
    ((119169/1000000),(5541/25000)),
    ((361647/500000),(16149/20000)),
    ((234173/500000),(612087/1000000)),
    ((119169/1000000),(343951/1000000)),
    ((165529/200000),(914249/1000000)),
    ((373067/1000000),(432969/1000000)),
    ((8791/25000),(81053/200000)),
    ((90289/100000),(1)),
    ((529/4000),(34893/125000)),
    ((318821/500000),(33511/40000)),
    ((852729/1000000),(1)),
    ((467749/1000000),(160607/250000)),
    ((363821/500000),(871747/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨4,9,true,(135119/1000000)⟩,
    ⟨5,1,false,(89263/500000)⟩,
    ⟨5,6,true,(98621/250000)⟩,
    ⟨5,10,false,(186771/250000)⟩,
    ⟨5,11,true,(10967/12500)⟩,
    ⟨6,12,false,(632633/1000000)⟩,
    ⟨7,2,false,(805019/1000000)⟩,
    ⟨7,3,true,(94243/200000)⟩]

def state8 : Box := [((133851/1000000),(219387/1000000)),
    ((119169/1000000),(89263/500000)),
    ((361647/500000),(805019/1000000)),
    ((94243/200000),(612087/1000000)),
    ((119169/1000000),(343951/1000000)),
    ((165529/200000),(914249/1000000)),
    ((98621/250000),(432969/1000000)),
    ((8791/25000),(81053/200000)),
    ((90289/100000),(1)),
    ((135119/1000000),(34893/125000)),
    ((318821/500000),(186771/250000)),
    ((10967/12500),(1)),
    ((467749/1000000),(632633/1000000)),
    ((363821/500000),(871747/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨7,8,true,(234079/250000)⟩,
    ⟨7,9,false,(275991/1000000)⟩]

def state9 : Box := [((133851/1000000),(219387/1000000)),
    ((119169/1000000),(89263/500000)),
    ((361647/500000),(805019/1000000)),
    ((94243/200000),(612087/1000000)),
    ((119169/1000000),(343951/1000000)),
    ((165529/200000),(914249/1000000)),
    ((98621/250000),(432969/1000000)),
    ((8791/25000),(81053/200000)),
    ((234079/250000),(1)),
    ((135119/1000000),(275991/1000000)),
    ((318821/500000),(186771/250000)),
    ((10967/12500),(1)),
    ((467749/1000000),(632633/1000000)),
    ((363821/500000),(871747/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def final : Box := state9

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context12.given) : Box.Holds initial phys := by
  have hs := Context12.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context12.given := by
    have hc : Context12.given.all (Context12.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage35Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context12.given) : Box.Holds final phys := by
  have hs := Context12.facts_hold S ht hgiven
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
  exact h10

theorem excluded (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context12.given) : False := by
  have hs := Context12.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hb := final_holds S ht hgiven
  exact factor8.false_of_corners (by decide +kernel) final.lower final.upper phys
    (fun i _ => hb i) (factor8_nonneg S ht h0 hs) (by decide +kernel)

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage36Coordinates
