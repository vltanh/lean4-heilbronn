module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context0

/-! The coordinate refinements of stage 0 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.RootCoordinates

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

def initial : Box := [((5740890/46993009),(6173/8963)),
    ((1037/10000),(709691/1543250)),
    ((135501/250000),(5339441/6173000)),
    ((3720/8963),(6173/8963)),
    ((1037/10000),(6173/8963)),
    ((135501/250000),(1)),
    ((4370349837/41252119000),(193285085981678/250916398967969)),
    ((5740890/46993009),(173245642676866883/220263255525479000)),
    ((1044837423/1543250000),(1)),
    ((5740890/46993009),(498412577/1026254537)),
    ((30443761/52430000),(1)),
    ((6510/8963),(1)),
    ((13772581/52430000),(4409441/5243000)),
    ((4650/8963),(8033/8963))]

theorem initial_eq : coarseBox false false false false = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[0,1]),
    ((1),[0,2]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[5,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,5,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,7]),
    ((-1),[1,7]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((1),[4,7]),
    ((-1),[2,7]),
    ((-1),[6]),
    ((1),[2]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,4,6)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor8.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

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
    factor16]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context0.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,1,true,(52971/500000)⟩,
    ⟨2,4,true,(52971/500000)⟩,
    ⟨4,7,true,(4901/40000)⟩,
    ⟨5,9,true,(4901/40000)⟩,
    ⟨6,2,false,(417873/500000)⟩,
    ⟨6,8,true,(151703/200000)⟩,
    ⟨7,6,false,(181183/250000)⟩,
    ⟨8,6,false,(640347/1000000)⟩]

def state0 : Box := [((5740890/46993009),(6173/8963)),
    ((52971/500000),(709691/1543250)),
    ((135501/250000),(417873/500000)),
    ((3720/8963),(6173/8963)),
    ((52971/500000),(6173/8963)),
    ((135501/250000),(1)),
    ((4370349837/41252119000),(640347/1000000)),
    ((4901/40000),(173245642676866883/220263255525479000)),
    ((151703/200000),(1)),
    ((4901/40000),(498412577/1026254537)),
    ((30443761/52430000),(1)),
    ((6510/8963),(1)),
    ((13772581/52430000),(4409441/5243000)),
    ((4650/8963),(8033/8963))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨8,7,false,(761959/1000000)⟩,
    ⟨9,3,false,(34397/50000)⟩,
    ⟨9,4,false,(104609/200000)⟩,
    ⟨9,10,true,(582897/1000000)⟩,
    ⟨9,11,true,(727099/1000000)⟩,
    ⟨10,12,true,(211757/500000)⟩,
    ⟨10,13,true,(623079/1000000)⟩,
    ⟨12,13,false,(44799/50000)⟩]

def state1 : Box := [((5740890/46993009),(6173/8963)),
    ((52971/500000),(709691/1543250)),
    ((135501/250000),(417873/500000)),
    ((3720/8963),(34397/50000)),
    ((52971/500000),(104609/200000)),
    ((135501/250000),(1)),
    ((4370349837/41252119000),(640347/1000000)),
    ((4901/40000),(761959/1000000)),
    ((151703/200000),(1)),
    ((4901/40000),(498412577/1026254537)),
    ((582897/1000000),(1)),
    ((727099/1000000),(1)),
    ((211757/500000),(4409441/5243000)),
    ((623079/1000000),(44799/50000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(34397/50000)⟩,
    ⟨14,5,true,(648527/1000000)⟩,
    ⟨15,1,false,(57407/125000)⟩,
    ⟨15,3,true,(5201/12500)⟩,
    ⟨16,2,false,(2611/3125)⟩,
    ⟨16,9,false,(242441/500000)⟩,
    ⟨0,0,true,(12747/100000)⟩,
    ⟨1,1,true,(53293/500000)⟩]

def state2 : Box := [((12747/100000),(34397/50000)),
    ((53293/500000),(57407/125000)),
    ((135501/250000),(2611/3125)),
    ((5201/12500),(34397/50000)),
    ((52971/500000),(104609/200000)),
    ((648527/1000000),(1)),
    ((4370349837/41252119000),(640347/1000000)),
    ((4901/40000),(761959/1000000)),
    ((151703/200000),(1)),
    ((4901/40000),(242441/500000)),
    ((582897/1000000),(1)),
    ((727099/1000000),(1)),
    ((211757/500000),(4409441/5243000)),
    ((623079/1000000),(44799/50000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨2,4,true,(53293/500000)⟩,
    ⟨3,6,true,(53293/500000)⟩,
    ⟨4,7,true,(127583/1000000)⟩,
    ⟨5,9,true,(127583/1000000)⟩,
    ⟨6,2,false,(166807/200000)⟩,
    ⟨6,8,true,(47633/62500)⟩,
    ⟨8,6,false,(634627/1000000)⟩,
    ⟨8,7,false,(760699/1000000)⟩]

def state3 : Box := [((12747/100000),(34397/50000)),
    ((53293/500000),(57407/125000)),
    ((135501/250000),(166807/200000)),
    ((5201/12500),(34397/50000)),
    ((53293/500000),(104609/200000)),
    ((648527/1000000),(1)),
    ((53293/500000),(634627/1000000)),
    ((127583/1000000),(760699/1000000)),
    ((47633/62500),(1)),
    ((127583/1000000),(242441/500000)),
    ((582897/1000000),(1)),
    ((727099/1000000),(1)),
    ((211757/500000),(4409441/5243000)),
    ((623079/1000000),(44799/50000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨9,3,false,(137543/200000)⟩,
    ⟨9,4,false,(104439/200000)⟩,
    ⟨9,10,true,(584391/1000000)⟩,
    ⟨9,11,true,(145673/200000)⟩,
    ⟨10,12,true,(425007/1000000)⟩,
    ⟨10,13,true,(124817/200000)⟩,
    ⟨11,12,false,(210183/250000)⟩,
    ⟨12,13,false,(179181/200000)⟩]

def state4 : Box := [((12747/100000),(34397/50000)),
    ((53293/500000),(57407/125000)),
    ((135501/250000),(166807/200000)),
    ((5201/12500),(137543/200000)),
    ((53293/500000),(104439/200000)),
    ((648527/1000000),(1)),
    ((53293/500000),(634627/1000000)),
    ((127583/1000000),(760699/1000000)),
    ((47633/62500),(1)),
    ((127583/1000000),(242441/500000)),
    ((584391/1000000),(1)),
    ((145673/200000),(1)),
    ((425007/1000000),(210183/250000)),
    ((124817/200000),(179181/200000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨13,0,false,(137543/200000)⟩,
    ⟨14,5,true,(649857/1000000)⟩,
    ⟨15,1,false,(459079/1000000)⟩,
    ⟨15,3,true,(20819/50000)⟩,
    ⟨16,2,false,(52123/62500)⟩,
    ⟨16,9,false,(484657/1000000)⟩,
    ⟨0,0,true,(25571/200000)⟩,
    ⟨1,1,true,(106633/1000000)⟩]

def state5 : Box := [((25571/200000),(137543/200000)),
    ((106633/1000000),(459079/1000000)),
    ((135501/250000),(52123/62500)),
    ((20819/50000),(137543/200000)),
    ((53293/500000),(104439/200000)),
    ((649857/1000000),(1)),
    ((53293/500000),(634627/1000000)),
    ((127583/1000000),(760699/1000000)),
    ((47633/62500),(1)),
    ((127583/1000000),(484657/1000000)),
    ((584391/1000000),(1)),
    ((145673/200000),(1)),
    ((425007/1000000),(210183/250000)),
    ((124817/200000),(179181/200000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨2,4,true,(106633/1000000)⟩,
    ⟨3,6,true,(106633/1000000)⟩,
    ⟨4,7,true,(15983/125000)⟩,
    ⟨5,9,true,(15983/125000)⟩,
    ⟨6,2,false,(166777/200000)⟩,
    ⟨6,8,true,(762387/1000000)⟩,
    ⟨8,6,false,(317131/500000)⟩,
    ⟨8,7,false,(760599/1000000)⟩]

def state6 : Box := [((25571/200000),(137543/200000)),
    ((106633/1000000),(459079/1000000)),
    ((135501/250000),(166777/200000)),
    ((20819/50000),(137543/200000)),
    ((106633/1000000),(104439/200000)),
    ((649857/1000000),(1)),
    ((106633/1000000),(317131/500000)),
    ((15983/125000),(760599/1000000)),
    ((762387/1000000),(1)),
    ((15983/125000),(484657/1000000)),
    ((584391/1000000),(1)),
    ((145673/200000),(1)),
    ((425007/1000000),(210183/250000)),
    ((124817/200000),(179181/200000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨9,3,false,(687699/1000000)⟩,
    ⟨9,4,false,(10439/20000)⟩,
    ⟨9,10,true,(584683/1000000)⟩,
    ⟨9,11,true,(728681/1000000)⟩,
    ⟨10,12,true,(17013/40000)⟩,
    ⟨10,13,true,(624527/1000000)⟩,
    ⟨11,12,false,(16813/20000)⟩,
    ⟨12,13,false,(8959/10000)⟩]

def state7 : Box := [((25571/200000),(137543/200000)),
    ((106633/1000000),(459079/1000000)),
    ((135501/250000),(166777/200000)),
    ((20819/50000),(687699/1000000)),
    ((106633/1000000),(10439/20000)),
    ((649857/1000000),(1)),
    ((106633/1000000),(317131/500000)),
    ((15983/125000),(760599/1000000)),
    ((762387/1000000),(1)),
    ((15983/125000),(484657/1000000)),
    ((584683/1000000),(1)),
    ((728681/1000000),(1)),
    ((17013/40000),(16813/20000)),
    ((624527/1000000),(8959/10000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨13,0,false,(687699/1000000)⟩,
    ⟨14,5,true,(324987/500000)⟩,
    ⟨15,1,false,(229533/500000)⟩,
    ⟨15,3,true,(208201/500000)⟩,
    ⟨16,2,false,(20847/25000)⟩,
    ⟨16,9,false,(484641/1000000)⟩,
    ⟨0,0,true,(127879/1000000)⟩,
    ⟨1,1,true,(26659/250000)⟩]

def state8 : Box := [((127879/1000000),(687699/1000000)),
    ((26659/250000),(229533/500000)),
    ((135501/250000),(20847/25000)),
    ((208201/500000),(687699/1000000)),
    ((106633/1000000),(10439/20000)),
    ((324987/500000),(1)),
    ((106633/1000000),(317131/500000)),
    ((15983/125000),(760599/1000000)),
    ((762387/1000000),(1)),
    ((15983/125000),(484641/1000000)),
    ((584683/1000000),(1)),
    ((728681/1000000),(1)),
    ((17013/40000),(16813/20000)),
    ((624527/1000000),(8959/10000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨2,4,true,(26659/250000)⟩,
    ⟨3,6,true,(26659/250000)⟩,
    ⟨4,7,true,(3197/25000)⟩,
    ⟨5,9,true,(3197/25000)⟩,
    ⟨6,2,false,(6671/8000)⟩,
    ⟨6,8,true,(762403/1000000)⟩,
    ⟨8,6,false,(1982/3125)⟩,
    ⟨8,7,false,(760593/1000000)⟩]

def state9 : Box := [((127879/1000000),(687699/1000000)),
    ((26659/250000),(229533/500000)),
    ((135501/250000),(6671/8000)),
    ((208201/500000),(687699/1000000)),
    ((26659/250000),(10439/20000)),
    ((324987/500000),(1)),
    ((26659/250000),(1982/3125)),
    ((3197/25000),(760593/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(484641/1000000)),
    ((584683/1000000),(1)),
    ((728681/1000000),(1)),
    ((17013/40000),(16813/20000)),
    ((624527/1000000),(8959/10000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨9,3,false,(343849/500000)⟩,
    ⟨9,4,false,(130483/250000)⟩,
    ⟨9,10,true,(9136/15625)⟩,
    ⟨9,11,true,(11386/15625)⟩,
    ⟨10,12,true,(425347/1000000)⟩,
    ⟨10,13,true,(624599/1000000)⟩,
    ⟨11,12,false,(210161/250000)⟩,
    ⟨13,0,false,(343849/500000)⟩]

def state10 : Box := [((127879/1000000),(343849/500000)),
    ((26659/250000),(229533/500000)),
    ((135501/250000),(6671/8000)),
    ((208201/500000),(343849/500000)),
    ((26659/250000),(130483/250000)),
    ((324987/500000),(1)),
    ((26659/250000),(1982/3125)),
    ((3197/25000),(760593/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(484641/1000000)),
    ((9136/15625),(1)),
    ((11386/15625),(1)),
    ((425347/1000000),(210161/250000)),
    ((624599/1000000),(8959/10000))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨14,5,true,(324991/500000)⟩,
    ⟨15,1,false,(91813/200000)⟩,
    ⟨15,3,true,(416403/1000000)⟩,
    ⟨16,9,false,(3029/6250)⟩,
    ⟨0,0,true,(3197/25000)⟩,
    ⟨9,4,false,(521931/1000000)⟩,
    ⟨9,10,true,(116941/200000)⟩,
    ⟨9,11,true,(145741/200000)⟩]

def state11 : Box := [((3197/25000),(343849/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((26659/250000),(1982/3125)),
    ((3197/25000),(760593/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((624599/1000000),(8959/10000))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨10,13,true,(156151/250000)⟩]

def state12 : Box := [((3197/25000),(343849/500000)),
    ((26659/250000),(91813/200000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((26659/250000),(1982/3125)),
    ((3197/25000),(760593/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def final : Box := state12

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context0.given) : Box.Holds initial phys := by
  have hs := Context0.facts_hold S ht hgiven
  have hstart := S.coarse_box false false false false ht (by intro h; cases h) (by intro h; cases h)
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context0.given) : Box.Holds final phys := by
  have hs := Context0.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.RootCoordinates
