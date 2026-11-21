module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context38
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage104Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage104Areas

/-! The coordinate refinements of stage 105 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage105Coordinates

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

def initial : Box := [((3197/25000),(79089/125000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(521931/1000000)),
    ((324991/500000),(1)),
    ((268589/1000000),(310301/500000)),
    ((72117/500000),(249971/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((116941/200000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage104Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,9]),
    ((-1),[0,1]),
    ((1),[0,8]),
    ((-279/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor4.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,8)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1279/1000),[]),
    ((-1),[3,10])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := [9]) (by decide +kernel)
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
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor13 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor13.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor15 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor16 : Polynomial := [((1),[2,5]),
    ((-1),[0,2]),
    ((-306273/1000000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context38.given := by
    have hn : Context38.given.all (Context38.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage104Areas.bound20 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)] at hv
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
    factor16]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context38.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨1,0,true,(42189/250000)⟩,
    ⟨2,4,true,(2797/25000)⟩,
    ⟨8,3,false,(342927/500000)⟩,
    ⟨8,10,true,(589949/1000000)⟩,
    ⟨8,11,true,(730549/1000000)⟩,
    ⟨9,12,true,(53707/125000)⟩,
    ⟨9,13,true,(625833/1000000)⟩,
    ⟨11,13,false,(179057/200000)⟩]

def state0 : Box := [((42189/250000),(79089/125000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(342927/500000)),
    ((2797/25000),(521931/1000000)),
    ((324991/500000),(1)),
    ((268589/1000000),(310301/500000)),
    ((72117/500000),(249971/500000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((589949/1000000),(1)),
    ((730549/1000000),(1)),
    ((53707/125000),(210161/250000)),
    ((625833/1000000),(179057/200000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨14,2,false,(416663/500000)⟩,
    ⟨14,9,false,(120699/250000)⟩,
    ⟨15,7,true,(78457/500000)⟩,
    ⟨16,0,false,(63247/100000)⟩,
    ⟨0,1,true,(2797/25000)⟩,
    ⟨1,0,true,(33949/200000)⟩,
    ⟨2,4,true,(112013/1000000)⟩,
    ⟨3,7,false,(49927/100000)⟩]

def state1 : Box := [((33949/200000),(63247/100000)),
    ((2797/25000),(349/1000)),
    ((135501/250000),(416663/500000)),
    ((416403/1000000),(342927/500000)),
    ((112013/1000000),(521931/1000000)),
    ((324991/500000),(1)),
    ((268589/1000000),(310301/500000)),
    ((78457/500000),(49927/100000)),
    ((762403/1000000),(1)),
    ((3197/25000),(120699/250000)),
    ((589949/1000000),(1)),
    ((730549/1000000),(1)),
    ((53707/125000),(210161/250000)),
    ((625833/1000000),(179057/200000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨4,9,true,(128907/1000000)⟩,
    ⟨5,6,true,(55979/200000)⟩,
    ⟨6,2,false,(833019/1000000)⟩,
    ⟨6,8,true,(381841/500000)⟩,
    ⟨7,6,false,(609307/1000000)⟩,
    ⟨8,3,false,(685807/1000000)⟩,
    ⟨8,10,true,(295041/500000)⟩,
    ⟨8,11,true,(182649/250000)⟩]

def state2 : Box := [((33949/200000),(63247/100000)),
    ((2797/25000),(349/1000)),
    ((135501/250000),(833019/1000000)),
    ((416403/1000000),(685807/1000000)),
    ((112013/1000000),(521931/1000000)),
    ((324991/500000),(1)),
    ((55979/200000),(609307/1000000)),
    ((78457/500000),(49927/100000)),
    ((381841/500000),(1)),
    ((128907/1000000),(120699/250000)),
    ((295041/500000),(1)),
    ((182649/250000),(1)),
    ((53707/125000),(210161/250000)),
    ((625833/1000000),(179057/200000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨9,12,true,(430701/1000000)⟩,
    ⟨9,13,true,(125173/200000)⟩,
    ⟨11,13,false,(895269/1000000)⟩,
    ⟨12,5,true,(13013/20000)⟩,
    ⟨13,3,true,(209431/500000)⟩,
    ⟨14,2,false,(166601/200000)⟩,
    ⟨14,9,false,(482749/1000000)⟩,
    ⟨15,7,true,(31459/200000)⟩]

def state3 : Box := [((33949/200000),(63247/100000)),
    ((2797/25000),(349/1000)),
    ((135501/250000),(166601/200000)),
    ((209431/500000),(685807/1000000)),
    ((112013/1000000),(521931/1000000)),
    ((13013/20000),(1)),
    ((55979/200000),(609307/1000000)),
    ((31459/200000),(49927/100000)),
    ((381841/500000),(1)),
    ((128907/1000000),(482749/1000000)),
    ((295041/500000),(1)),
    ((182649/250000),(1)),
    ((430701/1000000),(210161/250000)),
    ((125173/200000),(895269/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨16,0,false,(79041/125000)⟩,
    ⟨0,1,true,(112013/1000000)⟩,
    ⟨1,0,true,(16977/100000)⟩,
    ⟨2,4,true,(112017/1000000)⟩,
    ⟨3,7,false,(248731/500000)⟩,
    ⟨4,9,true,(32247/250000)⟩,
    ⟨5,6,true,(28021/100000)⟩,
    ⟨6,2,false,(41649/50000)⟩]

def state4 : Box := [((16977/100000),(79041/125000)),
    ((112013/1000000),(349/1000)),
    ((135501/250000),(41649/50000)),
    ((209431/500000),(685807/1000000)),
    ((112017/1000000),(521931/1000000)),
    ((13013/20000),(1)),
    ((28021/100000),(609307/1000000)),
    ((31459/200000),(248731/500000)),
    ((381841/500000),(1)),
    ((32247/250000),(482749/1000000)),
    ((295041/500000),(1)),
    ((182649/250000),(1)),
    ((430701/1000000),(210161/250000)),
    ((125173/200000),(895269/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨6,8,true,(763751/1000000)⟩,
    ⟨7,6,false,(608957/1000000)⟩,
    ⟨8,3,false,(137161/200000)⟩,
    ⟨8,4,false,(129977/250000)⟩,
    ⟨8,10,true,(592109/1000000)⟩,
    ⟨8,11,true,(733057/1000000)⟩,
    ⟨9,12,true,(432077/1000000)⟩,
    ⟨9,13,true,(627883/1000000)⟩]

def state5 : Box := [((16977/100000),(79041/125000)),
    ((112013/1000000),(349/1000)),
    ((135501/250000),(41649/50000)),
    ((209431/500000),(137161/200000)),
    ((112017/1000000),(129977/250000)),
    ((13013/20000),(1)),
    ((28021/100000),(608957/1000000)),
    ((31459/200000),(248731/500000)),
    ((763751/1000000),(1)),
    ((32247/250000),(482749/1000000)),
    ((592109/1000000),(1)),
    ((733057/1000000),(1)),
    ((432077/1000000),(210161/250000)),
    ((627883/1000000),(895269/1000000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨10,12,false,(83997/100000)⟩,
    ⟨12,5,true,(16267/25000)⟩,
    ⟨13,3,true,(16757/40000)⟩,
    ⟨14,9,false,(482747/1000000)⟩,
    ⟨15,7,true,(157307/1000000)⟩,
    ⟨16,0,false,(632317/1000000)⟩,
    ⟨0,1,true,(112017/1000000)⟩,
    ⟨1,0,true,(169771/1000000)⟩]

def state6 : Box := [((169771/1000000),(632317/1000000)),
    ((112017/1000000),(349/1000)),
    ((135501/250000),(41649/50000)),
    ((16757/40000),(137161/200000)),
    ((112017/1000000),(129977/250000)),
    ((16267/25000),(1)),
    ((28021/100000),(608957/1000000)),
    ((157307/1000000),(248731/500000)),
    ((763751/1000000),(1)),
    ((32247/250000),(482747/1000000)),
    ((592109/1000000),(1)),
    ((733057/1000000),(1)),
    ((432077/1000000),(83997/100000)),
    ((627883/1000000),(895269/1000000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨3,7,false,(248703/500000)⟩,
    ⟨4,9,true,(64497/500000)⟩,
    ⟨5,6,true,(140269/500000)⟩,
    ⟨6,2,false,(416489/500000)⟩,
    ⟨6,8,true,(190939/250000)⟩,
    ⟨7,6,false,(121789/200000)⟩,
    ⟨8,4,false,(32491/62500)⟩,
    ⟨8,10,true,(592161/1000000)⟩]

def state7 : Box := [((169771/1000000),(632317/1000000)),
    ((112017/1000000),(349/1000)),
    ((135501/250000),(416489/500000)),
    ((16757/40000),(137161/200000)),
    ((112017/1000000),(32491/62500)),
    ((16267/25000),(1)),
    ((140269/500000),(121789/200000)),
    ((157307/1000000),(248703/500000)),
    ((190939/250000),(1)),
    ((64497/500000),(482747/1000000)),
    ((592161/1000000),(1)),
    ((733057/1000000),(1)),
    ((432077/1000000),(83997/100000)),
    ((627883/1000000),(895269/1000000))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨8,11,true,(2291/3125)⟩,
    ⟨9,12,true,(27007/62500)⟩,
    ⟨9,13,true,(78547/125000)⟩,
    ⟨10,12,false,(52497/62500)⟩,
    ⟨12,5,true,(325341/500000)⟩,
    ⟨13,3,true,(209463/500000)⟩,
    ⟨15,7,true,(39327/250000)⟩,
    ⟨16,0,false,(158079/250000)⟩]

def state8 : Box := [((169771/1000000),(158079/250000)),
    ((112017/1000000),(349/1000)),
    ((135501/250000),(416489/500000)),
    ((209463/500000),(137161/200000)),
    ((112017/1000000),(32491/62500)),
    ((325341/500000),(1)),
    ((140269/500000),(121789/200000)),
    ((39327/250000),(248703/500000)),
    ((190939/250000),(1)),
    ((64497/500000),(482747/1000000)),
    ((592161/1000000),(1)),
    ((2291/3125),(1)),
    ((27007/62500),(52497/62500)),
    ((78547/125000),(895269/1000000))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨3,7,false,(497357/1000000)⟩,
    ⟨5,6,true,(280547/1000000)⟩,
    ⟨7,6,false,(38059/62500)⟩,
    ⟨8,4,false,(103971/200000)⟩,
    ⟨8,10,true,(296081/500000)⟩,
    ⟨8,11,true,(733121/1000000)⟩,
    ⟨9,13,true,(628389/1000000)⟩,
    ⟨3,7,false,(99471/200000)⟩]

def state9 : Box := [((169771/1000000),(158079/250000)),
    ((112017/1000000),(349/1000)),
    ((135501/250000),(416489/500000)),
    ((209463/500000),(137161/200000)),
    ((112017/1000000),(103971/200000)),
    ((325341/500000),(1)),
    ((280547/1000000),(38059/62500)),
    ((39327/250000),(99471/200000)),
    ((190939/250000),(1)),
    ((64497/500000),(482747/1000000)),
    ((296081/500000),(1)),
    ((733121/1000000),(1)),
    ((27007/62500),(52497/62500)),
    ((628389/1000000),(895269/1000000))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def final : Box := state9

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context38.given) : Box.Holds initial phys := by
  have hs := Context38.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context38.given := by
    have hc : Context38.given.all (Context38.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage104Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context38.given) : Box.Holds final phys := by
  have hs := Context38.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage105Coordinates
