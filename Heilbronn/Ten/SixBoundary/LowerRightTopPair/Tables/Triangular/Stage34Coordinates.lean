module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context12
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage33Areas

/-! The coordinate refinements of stage 34 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Coordinates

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

def initial : Box := [((5171/40000),(338793/1000000)),
    ((106807/1000000),(272501/1000000)),
    ((16561/25000),(412589/500000)),
    ((416483/1000000),(661249/1000000)),
    ((106807/1000000),(452299/1000000)),
    ((765357/1000000),(1)),
    ((70949/200000),(58167/125000)),
    ((162049/500000),(57247/125000)),
    ((867773/1000000),(1)),
    ((64641/500000),(385743/1000000)),
    ((293111/500000),(930419/1000000)),
    ((154857/200000),(1)),
    ((10941/25000),(403009/500000)),
    ((161829/250000),(887083/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage33Coordinates.final = initial := by decide +kernel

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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[7,10]),
    ((-1),[6,13]),
    ((-1),[11,12]),
    ((1),[6,11]),
    ((1),[7,12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (6,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor13.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor15 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-24481/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context12.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context11.given := by
    have hn : Context11.given.all (Context12.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage33Areas.bound970 S ht hs'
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

def cuts0 : List Cut := [⟨0,0,true,(129459/1000000)⟩,
    ⟨1,1,true,(10683/100000)⟩,
    ⟨2,0,false,(336659/1000000)⟩,
    ⟨2,7,true,(324279/1000000)⟩,
    ⟨3,4,true,(10683/100000)⟩,
    ⟨4,9,true,(129463/1000000)⟩,
    ⟨5,1,false,(67423/250000)⟩,
    ⟨5,6,true,(177643/500000)⟩]

def state0 : Box := [((129459/1000000),(336659/1000000)),
    ((10683/100000),(67423/250000)),
    ((16561/25000),(412589/500000)),
    ((416483/1000000),(661249/1000000)),
    ((10683/100000),(452299/1000000)),
    ((765357/1000000),(1)),
    ((177643/500000),(58167/125000)),
    ((324279/1000000),(57247/125000)),
    ((867773/1000000),(1)),
    ((129463/1000000),(385743/1000000)),
    ((293111/500000),(930419/1000000)),
    ((154857/200000),(1)),
    ((10941/25000),(403009/500000)),
    ((161829/250000),(887083/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨5,10,false,(231397/250000)⟩,
    ⟨6,12,false,(800753/1000000)⟩,
    ⟨7,2,false,(412559/500000)⟩,
    ⟨7,8,true,(217293/250000)⟩,
    ⟨8,2,true,(331709/500000)⟩,
    ⟨8,5,true,(767441/1000000)⟩,
    ⟨8,6,false,(9291/20000)⟩,
    ⟨8,7,false,(456701/1000000)⟩]

def state1 : Box := [((129459/1000000),(336659/1000000)),
    ((10683/100000),(67423/250000)),
    ((331709/500000),(412559/500000)),
    ((416483/1000000),(661249/1000000)),
    ((10683/100000),(452299/1000000)),
    ((767441/1000000),(1)),
    ((177643/500000),(9291/20000)),
    ((324279/1000000),(456701/1000000)),
    ((217293/250000),(1)),
    ((129463/1000000),(385743/1000000)),
    ((293111/500000),(231397/250000)),
    ((154857/200000),(1)),
    ((10941/25000),(800753/1000000)),
    ((161829/250000),(887083/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨9,3,false,(16481/25000)⟩,
    ⟨9,4,false,(447453/1000000)⟩,
    ⟨9,11,true,(777467/1000000)⟩,
    ⟨10,12,true,(219523/500000)⟩,
    ⟨10,13,true,(81347/125000)⟩,
    ⟨11,13,false,(443207/500000)⟩,
    ⟨12,10,true,(588253/1000000)⟩,
    ⟨13,3,true,(208247/500000)⟩]

def state2 : Box := [((129459/1000000),(336659/1000000)),
    ((10683/100000),(67423/250000)),
    ((331709/500000),(412559/500000)),
    ((208247/500000),(16481/25000)),
    ((10683/100000),(447453/1000000)),
    ((767441/1000000),(1)),
    ((177643/500000),(9291/20000)),
    ((324279/1000000),(456701/1000000)),
    ((217293/250000),(1)),
    ((129463/1000000),(385743/1000000)),
    ((588253/1000000),(231397/250000)),
    ((777467/1000000),(1)),
    ((219523/500000),(800753/1000000)),
    ((81347/125000),(443207/500000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨14,2,false,(164891/200000)⟩,
    ⟨14,9,false,(382933/1000000)⟩,
    ⟨15,12,false,(782681/1000000)⟩,
    ⟨0,0,true,(64797/500000)⟩,
    ⟨1,1,true,(53423/500000)⟩,
    ⟨2,0,false,(334609/1000000)⟩,
    ⟨2,7,true,(12981/40000)⟩,
    ⟨3,4,true,(53423/500000)⟩]

def state3 : Box := [((64797/500000),(334609/1000000)),
    ((53423/500000),(67423/250000)),
    ((331709/500000),(164891/200000)),
    ((208247/500000),(16481/25000)),
    ((53423/500000),(447453/1000000)),
    ((767441/1000000),(1)),
    ((177643/500000),(9291/20000)),
    ((12981/40000),(456701/1000000)),
    ((217293/250000),(1)),
    ((129463/1000000),(382933/1000000)),
    ((588253/1000000),(231397/250000)),
    ((777467/1000000),(1)),
    ((219523/500000),(782681/1000000)),
    ((81347/125000),(443207/500000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨4,9,true,(129597/1000000)⟩,
    ⟨5,1,false,(133719/500000)⟩,
    ⟨5,6,true,(178037/500000)⟩,
    ⟨5,10,false,(57657/62500)⟩,
    ⟨7,2,false,(824411/1000000)⟩,
    ⟨7,8,true,(13604/15625)⟩,
    ⟨8,2,true,(332413/500000)⟩,
    ⟨8,5,true,(384917/500000)⟩]

def state4 : Box := [((64797/500000),(334609/1000000)),
    ((53423/500000),(133719/500000)),
    ((332413/500000),(824411/1000000)),
    ((208247/500000),(16481/25000)),
    ((53423/500000),(447453/1000000)),
    ((384917/500000),(1)),
    ((178037/500000),(9291/20000)),
    ((12981/40000),(456701/1000000)),
    ((13604/15625),(1)),
    ((129597/1000000),(382933/1000000)),
    ((588253/1000000),(57657/62500)),
    ((777467/1000000),(1)),
    ((219523/500000),(782681/1000000)),
    ((81347/125000),(443207/500000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨8,6,false,(46387/100000)⟩,
    ⟨8,7,false,(455279/1000000)⟩,
    ⟨9,3,false,(657949/1000000)⟩,
    ⟨9,4,false,(27773/62500)⟩,
    ⟨9,11,true,(779493/1000000)⟩,
    ⟨10,12,true,(440089/1000000)⟩,
    ⟨10,13,true,(132519/200000)⟩,
    ⟨11,13,false,(885983/1000000)⟩]

def state5 : Box := [((64797/500000),(334609/1000000)),
    ((53423/500000),(133719/500000)),
    ((332413/500000),(824411/1000000)),
    ((208247/500000),(657949/1000000)),
    ((53423/500000),(27773/62500)),
    ((384917/500000),(1)),
    ((178037/500000),(46387/100000)),
    ((12981/40000),(455279/1000000)),
    ((13604/15625),(1)),
    ((129597/1000000),(382933/1000000)),
    ((588253/1000000),(57657/62500)),
    ((779493/1000000),(1)),
    ((440089/1000000),(782681/1000000)),
    ((132519/200000),(885983/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨12,10,true,(294897/500000)⟩,
    ⟨13,3,true,(416501/1000000)⟩,
    ⟨14,2,false,(823981/1000000)⟩,
    ⟨14,9,false,(190241/500000)⟩,
    ⟨15,12,false,(779809/1000000)⟩,
    ⟨0,0,true,(64841/500000)⟩,
    ⟨1,1,true,(106857/1000000)⟩,
    ⟨2,0,false,(41537/125000)⟩]

def state6 : Box := [((64841/500000),(41537/125000)),
    ((106857/1000000),(133719/500000)),
    ((332413/500000),(823981/1000000)),
    ((416501/1000000),(657949/1000000)),
    ((53423/500000),(27773/62500)),
    ((384917/500000),(1)),
    ((178037/500000),(46387/100000)),
    ((12981/40000),(455279/1000000)),
    ((13604/15625),(1)),
    ((129597/1000000),(190241/500000)),
    ((294897/500000),(57657/62500)),
    ((779493/1000000),(1)),
    ((440089/1000000),(779809/1000000)),
    ((132519/200000),(885983/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨2,7,true,(32481/100000)⟩,
    ⟨3,4,true,(106857/1000000)⟩,
    ⟨4,9,true,(32421/250000)⟩,
    ⟨5,1,false,(132777/500000)⟩,
    ⟨5,6,true,(356719/1000000)⟩,
    ⟨5,10,false,(2874/3125)⟩,
    ⟨7,2,false,(51497/62500)⟩,
    ⟨7,8,true,(436119/500000)⟩]

def state7 : Box := [((64841/500000),(41537/125000)),
    ((106857/1000000),(132777/500000)),
    ((332413/500000),(51497/62500)),
    ((416501/1000000),(657949/1000000)),
    ((106857/1000000),(27773/62500)),
    ((384917/500000),(1)),
    ((356719/1000000),(46387/100000)),
    ((32481/100000),(455279/1000000)),
    ((436119/500000),(1)),
    ((32421/250000),(190241/500000)),
    ((294897/500000),(2874/3125)),
    ((779493/1000000),(1)),
    ((440089/1000000),(779809/1000000)),
    ((132519/200000),(885983/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,2,true,(333031/500000)⟩,
    ⟨8,5,true,(771837/1000000)⟩,
    ⟨8,6,false,(18533/40000)⟩,
    ⟨8,7,false,(454193/1000000)⟩,
    ⟨9,3,false,(41047/62500)⟩,
    ⟨9,4,false,(441531/1000000)⟩,
    ⟨9,11,true,(390677/500000)⟩,
    ⟨10,12,true,(220381/500000)⟩]

def state8 : Box := [((64841/500000),(41537/125000)),
    ((106857/1000000),(132777/500000)),
    ((333031/500000),(51497/62500)),
    ((416501/1000000),(41047/62500)),
    ((106857/1000000),(441531/1000000)),
    ((771837/1000000),(1)),
    ((356719/1000000),(18533/40000)),
    ((32481/100000),(454193/1000000)),
    ((436119/500000),(1)),
    ((32421/250000),(190241/500000)),
    ((294897/500000),(2874/3125)),
    ((390677/500000),(1)),
    ((220381/500000),(779809/1000000)),
    ((132519/200000),(885983/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨10,13,true,(4153/6250)⟩,
    ⟨11,13,false,(55349/62500)⟩,
    ⟨12,10,true,(590983/1000000)⟩,
    ⟨13,3,true,(208253/500000)⟩,
    ⟨14,2,false,(823553/1000000)⟩,
    ⟨14,9,false,(189129/500000)⟩,
    ⟨15,12,false,(31091/40000)⟩,
    ⟨0,0,true,(64881/500000)⟩]

def state9 : Box := [((64881/500000),(41537/125000)),
    ((106857/1000000),(132777/500000)),
    ((333031/500000),(823553/1000000)),
    ((208253/500000),(41047/62500)),
    ((106857/1000000),(441531/1000000)),
    ((771837/1000000),(1)),
    ((356719/1000000),(18533/40000)),
    ((32481/100000),(454193/1000000)),
    ((436119/500000),(1)),
    ((32421/250000),(189129/500000)),
    ((590983/1000000),(2874/3125)),
    ((390677/500000),(1)),
    ((220381/500000),(31091/40000)),
    ((4153/6250),(55349/62500))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨1,1,true,(106867/1000000)⟩,
    ⟨2,0,false,(330521/1000000)⟩,
    ⟨2,7,true,(325049/1000000)⟩,
    ⟨3,4,true,(106867/1000000)⟩,
    ⟨4,9,true,(129763/1000000)⟩,
    ⟨5,1,false,(264059/1000000)⟩,
    ⟨5,6,true,(89307/250000)⟩,
    ⟨5,10,false,(183477/200000)⟩]

def state10 : Box := [((64881/500000),(330521/1000000)),
    ((106867/1000000),(264059/1000000)),
    ((333031/500000),(823553/1000000)),
    ((208253/500000),(41047/62500)),
    ((106867/1000000),(441531/1000000)),
    ((771837/1000000),(1)),
    ((89307/250000),(18533/40000)),
    ((325049/1000000),(454193/1000000)),
    ((436119/500000),(1)),
    ((129763/1000000),(189129/500000)),
    ((590983/1000000),(183477/200000)),
    ((390677/500000),(1)),
    ((220381/500000),(31091/40000)),
    ((4153/6250),(55349/62500))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨7,2,false,(411763/500000)⟩,
    ⟨7,8,true,(54603/62500)⟩,
    ⟨8,2,true,(166763/250000)⟩,
    ⟨8,5,true,(77351/100000)⟩,
    ⟨8,6,false,(11571/25000)⟩,
    ⟨8,7,false,(453293/1000000)⟩,
    ⟨9,3,false,(20493/31250)⟩,
    ⟨9,4,false,(439231/1000000)⟩]

def state11 : Box := [((64881/500000),(330521/1000000)),
    ((106867/1000000),(264059/1000000)),
    ((166763/250000),(411763/500000)),
    ((208253/500000),(20493/31250)),
    ((106867/1000000),(439231/1000000)),
    ((77351/100000),(1)),
    ((89307/250000),(11571/25000)),
    ((325049/1000000),(453293/1000000)),
    ((54603/62500),(1)),
    ((129763/1000000),(189129/500000)),
    ((590983/1000000),(183477/200000)),
    ((390677/500000),(1)),
    ((220381/500000),(31091/40000)),
    ((4153/6250),(55349/62500))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨9,11,true,(391431/500000)⟩,
    ⟨10,12,true,(55173/125000)⟩,
    ⟨10,13,true,(333071/500000)⟩,
    ⟨11,13,false,(885259/1000000)⟩,
    ⟨12,10,true,(59201/100000)⟩,
    ⟨13,3,true,(416511/1000000)⟩,
    ⟨14,2,false,(823199/1000000)⟩,
    ⟨14,9,false,(188227/500000)⟩]

def state12 : Box := [((64881/500000),(330521/1000000)),
    ((106867/1000000),(264059/1000000)),
    ((166763/250000),(823199/1000000)),
    ((416511/1000000),(20493/31250)),
    ((106867/1000000),(439231/1000000)),
    ((77351/100000),(1)),
    ((89307/250000),(11571/25000)),
    ((325049/1000000),(453293/1000000)),
    ((54603/62500),(1)),
    ((129763/1000000),(188227/500000)),
    ((59201/100000),(183477/200000)),
    ((391431/500000),(1)),
    ((55173/125000),(31091/40000)),
    ((333071/500000),(885259/1000000))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨15,12,false,(48443/62500)⟩,
    ⟨0,0,true,(32457/250000)⟩,
    ⟨1,1,true,(171/1600)⟩,
    ⟨2,0,false,(6581/20000)⟩,
    ⟨2,7,true,(325239/1000000)⟩,
    ⟨3,4,true,(171/1600)⟩,
    ⟨4,9,true,(129829/1000000)⟩,
    ⟨5,1,false,(262753/1000000)⟩]

def state13 : Box := [((32457/250000),(6581/20000)),
    ((171/1600),(262753/1000000)),
    ((166763/250000),(823199/1000000)),
    ((416511/1000000),(20493/31250)),
    ((171/1600),(439231/1000000)),
    ((77351/100000),(1)),
    ((89307/250000),(11571/25000)),
    ((325239/1000000),(453293/1000000)),
    ((54603/62500),(1)),
    ((129829/1000000),(188227/500000)),
    ((59201/100000),(183477/200000)),
    ((391431/500000),(1)),
    ((55173/125000),(48443/62500)),
    ((333071/500000),(885259/1000000))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨5,6,true,(357659/1000000)⟩,
    ⟨5,10,false,(228851/250000)⟩,
    ⟨7,2,false,(823177/1000000)⟩,
    ⟨7,8,true,(27337/31250)⟩,
    ⟨8,2,true,(667879/1000000)⟩,
    ⟨8,5,true,(387449/500000)⟩,
    ⟨8,6,false,(28903/62500)⟩,
    ⟨8,7,false,(452537/1000000)⟩]

def state14 : Box := [((32457/250000),(6581/20000)),
    ((171/1600),(262753/1000000)),
    ((667879/1000000),(823177/1000000)),
    ((416511/1000000),(20493/31250)),
    ((171/1600),(439231/1000000)),
    ((387449/500000),(1)),
    ((357659/1000000),(28903/62500)),
    ((325239/1000000),(452537/1000000)),
    ((27337/31250),(1)),
    ((129829/1000000),(188227/500000)),
    ((59201/100000),(228851/250000)),
    ((391431/500000),(1)),
    ((55173/125000),(48443/62500)),
    ((333071/500000),(885259/1000000))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨9,3,false,(654929/1000000)⟩,
    ⟨9,4,false,(218623/500000)⟩,
    ⟨9,11,true,(196041/250000)⟩,
    ⟨10,12,true,(44189/100000)⟩,
    ⟨10,13,true,(667577/1000000)⟩,
    ⟨11,13,false,(884977/1000000)⟩,
    ⟨12,10,true,(148217/250000)⟩,
    ⟨13,3,true,(83303/200000)⟩]

def state15 : Box := [((32457/250000),(6581/20000)),
    ((171/1600),(262753/1000000)),
    ((667879/1000000),(823177/1000000)),
    ((83303/200000),(654929/1000000)),
    ((171/1600),(218623/500000)),
    ((387449/500000),(1)),
    ((357659/1000000),(28903/62500)),
    ((325239/1000000),(452537/1000000)),
    ((27337/31250),(1)),
    ((129829/1000000),(188227/500000)),
    ((148217/250000),(228851/250000)),
    ((196041/250000),(1)),
    ((44189/100000),(48443/62500)),
    ((667577/1000000),(884977/1000000))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨14,2,false,(822891/1000000)⟩,
    ⟨14,9,false,(374911/1000000)⟩,
    ⟨15,12,false,(193327/250000)⟩,
    ⟨0,0,true,(25977/200000)⟩,
    ⟨1,1,true,(53441/500000)⟩,
    ⟨2,0,false,(81953/250000)⟩,
    ⟨2,7,true,(1627/5000)⟩,
    ⟨3,4,true,(53441/500000)⟩]

def state16 : Box := [((25977/200000),(81953/250000)),
    ((53441/500000),(262753/1000000)),
    ((667879/1000000),(822891/1000000)),
    ((83303/200000),(654929/1000000)),
    ((53441/500000),(218623/500000)),
    ((387449/500000),(1)),
    ((357659/1000000),(28903/62500)),
    ((1627/5000),(452537/1000000)),
    ((27337/31250),(1)),
    ((129829/1000000),(374911/1000000)),
    ((148217/250000),(228851/250000)),
    ((196041/250000),(1)),
    ((44189/100000),(193327/250000)),
    ((667577/1000000),(884977/1000000))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨4,9,true,(64943/500000)⟩,
    ⟨5,1,false,(3271/12500)⟩,
    ⟨5,6,true,(358021/1000000)⟩,
    ⟨5,10,false,(182757/200000)⟩,
    ⟨7,2,false,(102859/125000)⟩,
    ⟨7,8,true,(175149/200000)⟩,
    ⟨8,2,true,(26743/40000)⟩,
    ⟨8,5,true,(388041/500000)⟩]

def state17 : Box := [((25977/200000),(81953/250000)),
    ((53441/500000),(3271/12500)),
    ((26743/40000),(102859/125000)),
    ((83303/200000),(654929/1000000)),
    ((53441/500000),(218623/500000)),
    ((388041/500000),(1)),
    ((358021/1000000),(28903/62500)),
    ((1627/5000),(452537/1000000)),
    ((175149/200000),(1)),
    ((64943/500000),(374911/1000000)),
    ((148217/250000),(182757/200000)),
    ((196041/250000),(1)),
    ((44189/100000),(193327/250000)),
    ((667577/1000000),(884977/1000000))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨8,6,false,(46211/100000)⟩,
    ⟨8,7,false,(90379/200000)⟩,
    ⟨9,3,false,(327117/500000)⟩,
    ⟨9,4,false,(54453/125000)⟩,
    ⟨9,11,true,(785229/1000000)⟩,
    ⟨10,12,true,(44233/100000)⟩,
    ⟨10,13,true,(133749/200000)⟩,
    ⟨11,13,false,(176949/200000)⟩]

def state18 : Box := [((25977/200000),(81953/250000)),
    ((53441/500000),(3271/12500)),
    ((26743/40000),(102859/125000)),
    ((83303/200000),(327117/500000)),
    ((53441/500000),(54453/125000)),
    ((388041/500000),(1)),
    ((358021/1000000),(46211/100000)),
    ((1627/5000),(90379/200000)),
    ((175149/200000),(1)),
    ((64943/500000),(374911/1000000)),
    ((148217/250000),(182757/200000)),
    ((785229/1000000),(1)),
    ((44233/100000),(193327/250000)),
    ((133749/200000),(176949/200000))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨12,10,true,(148399/250000)⟩,
    ⟨13,3,true,(208259/500000)⟩,
    ⟨14,2,false,(822637/1000000)⟩,
    ⟨14,9,false,(93407/250000)⟩,
    ⟨15,12,false,(385897/500000)⟩]

def state19 : Box := [((25977/200000),(81953/250000)),
    ((53441/500000),(3271/12500)),
    ((26743/40000),(822637/1000000)),
    ((208259/500000),(327117/500000)),
    ((53441/500000),(54453/125000)),
    ((388041/500000),(1)),
    ((358021/1000000),(46211/100000)),
    ((1627/5000),(90379/200000)),
    ((175149/200000),(1)),
    ((64943/500000),(93407/250000)),
    ((148399/250000),(182757/200000)),
    ((785229/1000000),(1)),
    ((44233/100000),(385897/500000)),
    ((133749/200000),(176949/200000))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context12.given) : Box.Holds initial phys := by
  have hs := Context12.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context11.given := by
    have hc : Context11.given.all (Context12.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage33Coordinates.final_holds S ht hs')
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
  have h11 := refineBox_sound h10 hf refine10
  have h12 := refineBox_sound h11 hf refine11
  have h13 := refineBox_sound h12 hf refine12
  have h14 := refineBox_sound h13 hf refine13
  have h15 := refineBox_sound h14 hf refine14
  have h16 := refineBox_sound h15 hf refine15
  have h17 := refineBox_sound h16 hf refine16
  have h18 := refineBox_sound h17 hf refine17
  have h19 := refineBox_sound h18 hf refine18
  have h20 := refineBox_sound h19 hf refine19
  exact h20

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage34Coordinates
