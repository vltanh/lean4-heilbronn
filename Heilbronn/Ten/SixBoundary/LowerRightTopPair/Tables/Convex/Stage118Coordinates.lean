module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context34
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage117Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage117Areas

/-! The coordinate refinements of stage 118 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage118Coordinates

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

def initial : Box := [((35093/200000),(289949/500000)),
    ((14319/125000),(32/125)),
    ((54913/100000),(15793/20000)),
    ((423263/1000000),(289937/500000)),
    ((14319/125000),(355053/1000000)),
    ((343187/500000),(493511/500000)),
    ((3243/15625),(495711/1000000)),
    ((249759/1000000),(243457/500000)),
    ((816479/1000000),(1)),
    ((68877/500000),(33203/125000)),
    ((51273/100000),(118789/125000)),
    ((589061/1000000),(852573/1000000)),
    ((170431/500000),(745369/1000000)),
    ((150517/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage117Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,3]),
    ((-1),[0,1]),
    ((1),[0]),
    ((-279/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,3)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((-1),[7]),
    ((1),[0]),
    ((1),[3,6]),
    ((-1),[0,6]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[6,9]),
    ((1),[0,6]),
    ((1),[7,8]),
    ((-1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[4,7]),
    ((1),[1,7]),
    ((1),[6]),
    ((-1),[1]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,6)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor7.eval phys := by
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[4,13]),
    ((-1),[5,12]),
    ((1),[4,5]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor14 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor15 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((-175717620793/250000000000),[4,13]),
    ((-80032379207/250000000000),[2,13]),
    ((175717620793/250000000000),[12]),
    ((80032379207/250000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (175717620793/250000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (175717620793/250000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 8) (d := 9) (e := 4) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea false (Bracket.eval W (2,4,9)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,4,9)) (sg := false) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor18 : Polynomial := [((-61749299789/100000000000),[]),
    ((-40550700211/100000000000),[2]),
    ((61749299789/100000000000),[3,4]),
    ((-61749299789/100000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (40550700211/100000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (40550700211/100000000000)
      (fun i _ => hbox i) (by decide +kernel)
    norm_num [p,IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea] at hb ⊢
    nlinarith only [hb]
  have hbase := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 9) (d := 4) (e := 2) (sg := true) (by decide) (by decide +kernel)
  have hy' : 0 ≤ sgArea true (Bracket.eval W (2,3,4)) := by
    rw [sgArea_eq_abs (Bracket.read_sound hs (b := (2,3,4)) (sg := true) (by decide +kernel))]
    exact abs_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hbound hy'
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hbase hmul
  nlinarith only [hbase,hmul]

def factor19 : Polynomial := [((-1),[9]),
    ((1),[0]),
    ((1),[3,8]),
    ((-1),[0,8]),
    ((-157201/500000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hn : Context34.given.all (Context34.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage117Areas.bound457 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,3,7) false hs (by decide) (by decide +kernel)] at hv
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
    factor17,
    factor18,
    factor19]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context34.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor18_nonneg S ht hbox hs,
    factor19_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,0,true,(175473/1000000)⟩,
    ⟨1,1,true,(22919/200000)⟩,
    ⟨2,7,false,(243447/500000)⟩,
    ⟨3,4,true,(22919/200000)⟩,
    ⟨4,7,true,(9991/40000)⟩,
    ⟨5,9,true,(68883/500000)⟩,
    ⟨6,6,true,(41519/200000)⟩,
    ⟨7,2,false,(157929/200000)⟩]

def state0 : Box := [((175473/1000000),(289949/500000)),
    ((22919/200000),(32/125)),
    ((54913/100000),(157929/200000)),
    ((423263/1000000),(289937/500000)),
    ((22919/200000),(355053/1000000)),
    ((343187/500000),(493511/500000)),
    ((41519/200000),(495711/1000000)),
    ((9991/40000),(243447/500000)),
    ((816479/1000000),(1)),
    ((68883/500000),(33203/125000)),
    ((51273/100000),(118789/125000)),
    ((589061/1000000),(852573/1000000)),
    ((170431/500000),(745369/1000000)),
    ((150517/200000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨7,8,true,(816627/1000000)⟩,
    ⟨8,6,false,(123899/250000)⟩,
    ⟨9,10,false,(237499/250000)⟩,
    ⟨10,11,true,(589339/1000000)⟩,
    ⟨10,12,false,(93127/125000)⟩,
    ⟨11,5,false,(493391/500000)⟩,
    ⟨12,11,false,(2664/3125)⟩,
    ⟨12,12,true,(341059/1000000)⟩]

def state1 : Box := [((175473/1000000),(289949/500000)),
    ((22919/200000),(32/125)),
    ((54913/100000),(157929/200000)),
    ((423263/1000000),(289937/500000)),
    ((22919/200000),(355053/1000000)),
    ((343187/500000),(493391/500000)),
    ((41519/200000),(123899/250000)),
    ((9991/40000),(243447/500000)),
    ((816627/1000000),(1)),
    ((68883/500000),(33203/125000)),
    ((51273/100000),(237499/250000)),
    ((589339/1000000),(2664/3125)),
    ((341059/1000000),(93127/125000)),
    ((150517/200000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨13,0,false,(289937/500000)⟩,
    ⟨14,2,true,(34329/62500)⟩,
    ⟨14,5,true,(686389/1000000)⟩,
    ⟨15,3,false,(289927/500000)⟩,
    ⟨15,4,false,(22187/62500)⟩,
    ⟨16,2,false,(157927/200000)⟩,
    ⟨17,13,true,(753311/1000000)⟩,
    ⟨18,10,true,(256809/500000)⟩]

def state2 : Box := [((175473/1000000),(289937/500000)),
    ((22919/200000),(32/125)),
    ((34329/62500),(157927/200000)),
    ((423263/1000000),(289927/500000)),
    ((22919/200000),(22187/62500)),
    ((686389/1000000),(493391/500000)),
    ((41519/200000),(123899/250000)),
    ((9991/40000),(243447/500000)),
    ((816627/1000000),(1)),
    ((68883/500000),(33203/125000)),
    ((256809/500000),(237499/250000)),
    ((589339/1000000),(2664/3125)),
    ((341059/1000000),(93127/125000)),
    ((753311/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨19,3,true,(423491/1000000)⟩,
    ⟨19,9,false,(16591/62500)⟩,
    ⟨0,0,true,(4387/25000)⟩,
    ⟨1,1,true,(11463/100000)⟩,
    ⟨2,7,false,(48687/100000)⟩,
    ⟨3,4,true,(11463/100000)⟩,
    ⟨4,7,true,(249789/1000000)⟩,
    ⟨5,9,true,(8611/62500)⟩]

def state3 : Box := [((4387/25000),(289937/500000)),
    ((11463/100000),(32/125)),
    ((34329/62500),(157927/200000)),
    ((423491/1000000),(289927/500000)),
    ((11463/100000),(22187/62500)),
    ((686389/1000000),(493391/500000)),
    ((41519/200000),(123899/250000)),
    ((249789/1000000),(48687/100000)),
    ((816627/1000000),(1)),
    ((8611/62500),(16591/62500)),
    ((256809/500000),(237499/250000)),
    ((589339/1000000),(2664/3125)),
    ((341059/1000000),(93127/125000)),
    ((753311/1000000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨6,6,true,(20763/100000)⟩,
    ⟨7,2,false,(78963/100000)⟩,
    ⟨7,8,true,(408373/500000)⟩,
    ⟨8,6,false,(247751/500000)⟩,
    ⟨9,10,false,(949649/1000000)⟩,
    ⟨10,11,true,(147457/250000)⟩,
    ⟨10,12,false,(1489/2000)⟩,
    ⟨11,5,false,(986067/1000000)⟩]

def state4 : Box := [((4387/25000),(289937/500000)),
    ((11463/100000),(32/125)),
    ((34329/62500),(78963/100000)),
    ((423491/1000000),(289927/500000)),
    ((11463/100000),(22187/62500)),
    ((686389/1000000),(986067/1000000)),
    ((20763/100000),(247751/500000)),
    ((249789/1000000),(48687/100000)),
    ((408373/500000),(1)),
    ((8611/62500),(16591/62500)),
    ((256809/500000),(949649/1000000)),
    ((147457/250000),(2664/3125)),
    ((341059/1000000),(1489/2000)),
    ((753311/1000000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨12,11,false,(852351/1000000)⟩,
    ⟨12,12,true,(85341/250000)⟩,
    ⟨13,0,false,(289927/500000)⟩,
    ⟨14,2,true,(274831/500000)⟩,
    ⟨14,5,true,(343201/500000)⟩,
    ⟨15,3,false,(579837/1000000)⟩,
    ⟨15,4,false,(354737/1000000)⟩,
    ⟨16,2,false,(394811/500000)⟩]

def state5 : Box := [((4387/25000),(289927/500000)),
    ((11463/100000),(32/125)),
    ((274831/500000),(394811/500000)),
    ((423491/1000000),(579837/1000000)),
    ((11463/100000),(354737/1000000)),
    ((343201/500000),(986067/1000000)),
    ((20763/100000),(247751/500000)),
    ((249789/1000000),(48687/100000)),
    ((408373/500000),(1)),
    ((8611/62500),(16591/62500)),
    ((256809/500000),(949649/1000000)),
    ((147457/250000),(852351/1000000)),
    ((85341/250000),(1489/2000)),
    ((753311/1000000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨17,13,true,(753733/1000000)⟩,
    ⟨18,10,true,(513821/1000000)⟩,
    ⟨19,3,true,(423531/1000000)⟩,
    ⟨19,9,false,(265439/1000000)⟩,
    ⟨0,0,true,(87743/500000)⟩,
    ⟨1,1,true,(28683/250000)⟩,
    ⟨2,7,false,(486851/1000000)⟩,
    ⟨3,4,true,(28683/250000)⟩]

def state6 : Box := [((87743/500000),(289927/500000)),
    ((28683/250000),(32/125)),
    ((274831/500000),(394811/500000)),
    ((423531/1000000),(579837/1000000)),
    ((28683/250000),(354737/1000000)),
    ((343201/500000),(986067/1000000)),
    ((20763/100000),(247751/500000)),
    ((249789/1000000),(486851/1000000)),
    ((408373/500000),(1)),
    ((8611/62500),(265439/1000000)),
    ((513821/1000000),(949649/1000000)),
    ((147457/250000),(852351/1000000)),
    ((85341/250000),(1489/2000)),
    ((753733/1000000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨4,7,true,(1249/5000)⟩,
    ⟨5,9,true,(689/5000)⟩,
    ⟨6,6,true,(51933/250000)⟩,
    ⟨7,2,false,(789611/1000000)⟩,
    ⟨7,8,true,(204269/250000)⟩,
    ⟨8,6,false,(247633/500000)⟩,
    ⟨9,10,false,(949049/1000000)⟩,
    ⟨10,11,true,(23611/40000)⟩]

def state7 : Box := [((87743/500000),(289927/500000)),
    ((28683/250000),(32/125)),
    ((274831/500000),(789611/1000000)),
    ((423531/1000000),(579837/1000000)),
    ((28683/250000),(354737/1000000)),
    ((343201/500000),(986067/1000000)),
    ((51933/250000),(247633/500000)),
    ((1249/5000),(486851/1000000)),
    ((204269/250000),(1)),
    ((689/5000),(265439/1000000)),
    ((513821/1000000),(949049/1000000)),
    ((23611/40000),(852351/1000000)),
    ((85341/250000),(1489/2000)),
    ((753733/1000000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨10,12,false,(743893/1000000)⟩,
    ⟨11,5,false,(246377/250000)⟩,
    ⟨12,11,false,(170437/200000)⟩,
    ⟨12,12,true,(341713/1000000)⟩,
    ⟨13,0,false,(579837/1000000)⟩,
    ⟨14,2,true,(274987/500000)⟩,
    ⟨14,5,true,(686419/1000000)⟩,
    ⟨15,3,false,(579789/1000000)⟩]

def state8 : Box := [((87743/500000),(579837/1000000)),
    ((28683/250000),(32/125)),
    ((274987/500000),(789611/1000000)),
    ((423531/1000000),(579789/1000000)),
    ((28683/250000),(354737/1000000)),
    ((686419/1000000),(246377/250000)),
    ((51933/250000),(247633/500000)),
    ((1249/5000),(486851/1000000)),
    ((204269/250000),(1)),
    ((689/5000),(265439/1000000)),
    ((513821/1000000),(949049/1000000)),
    ((23611/40000),(170437/200000)),
    ((341713/1000000),(743893/1000000)),
    ((753733/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨15,4,false,(354693/1000000)⟩,
    ⟨16,2,false,(197397/250000)⟩,
    ⟨17,13,true,(30161/40000)⟩,
    ⟨18,10,true,(514017/1000000)⟩,
    ⟨19,3,true,(423627/1000000)⟩,
    ⟨19,9,false,(66349/250000)⟩,
    ⟨0,0,true,(87751/500000)⟩,
    ⟨1,1,true,(114813/1000000)⟩]

def state9 : Box := [((87751/500000),(579837/1000000)),
    ((114813/1000000),(32/125)),
    ((274987/500000),(197397/250000)),
    ((423627/1000000),(579789/1000000)),
    ((28683/250000),(354693/1000000)),
    ((686419/1000000),(246377/250000)),
    ((51933/250000),(247633/500000)),
    ((1249/5000),(486851/1000000)),
    ((204269/250000),(1)),
    ((689/5000),(66349/250000)),
    ((514017/1000000),(949049/1000000)),
    ((23611/40000),(170437/200000)),
    ((341713/1000000),(743893/1000000)),
    ((30161/40000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨2,7,false,(121707/250000)⟩,
    ⟨3,4,true,(114813/1000000)⟩,
    ⟨4,7,true,(249829/1000000)⟩,
    ⟨5,9,true,(137823/1000000)⟩,
    ⟨6,6,true,(207813/1000000)⟩,
    ⟨7,2,false,(789577/1000000)⟩,
    ⟨7,8,true,(817353/1000000)⟩,
    ⟨8,6,false,(9901/20000)⟩]

def state10 : Box := [((87751/500000),(579837/1000000)),
    ((114813/1000000),(32/125)),
    ((274987/500000),(789577/1000000)),
    ((423627/1000000),(579789/1000000)),
    ((114813/1000000),(354693/1000000)),
    ((686419/1000000),(246377/250000)),
    ((207813/1000000),(9901/20000)),
    ((249829/1000000),(121707/250000)),
    ((817353/1000000),(1)),
    ((137823/1000000),(66349/250000)),
    ((514017/1000000),(949049/1000000)),
    ((23611/40000),(170437/200000)),
    ((341713/1000000),(743893/1000000)),
    ((30161/40000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨9,10,false,(948479/1000000)⟩,
    ⟨10,11,true,(590761/1000000)⟩,
    ⟨10,12,false,(743273/1000000)⟩,
    ⟨11,5,false,(123149/125000)⟩,
    ⟨12,11,false,(42601/50000)⟩,
    ⟨12,12,true,(21379/62500)⟩,
    ⟨13,0,false,(579789/1000000)⟩,
    ⟨14,2,true,(11003/20000)⟩]

def state11 : Box := [((87751/500000),(579789/1000000)),
    ((114813/1000000),(32/125)),
    ((11003/20000),(789577/1000000)),
    ((423627/1000000),(579789/1000000)),
    ((114813/1000000),(354693/1000000)),
    ((686419/1000000),(123149/125000)),
    ((207813/1000000),(9901/20000)),
    ((249829/1000000),(121707/250000)),
    ((817353/1000000),(1)),
    ((137823/1000000),(66349/250000)),
    ((514017/1000000),(948479/1000000)),
    ((590761/1000000),(42601/50000)),
    ((21379/62500),(743273/1000000)),
    ((30161/40000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨14,5,true,(42903/62500)⟩,
    ⟨15,3,false,(2319/4000)⟩,
    ⟨15,4,false,(70917/200000)⟩,
    ⟨16,2,false,(789559/1000000)⟩,
    ⟨17,13,true,(188593/250000)⟩,
    ⟨18,10,true,(257111/500000)⟩,
    ⟨19,3,true,(423719/1000000)⟩,
    ⟨19,9,false,(66339/250000)⟩]

def state12 : Box := [((87751/500000),(579789/1000000)),
    ((114813/1000000),(32/125)),
    ((11003/20000),(789559/1000000)),
    ((423719/1000000),(2319/4000)),
    ((114813/1000000),(70917/200000)),
    ((42903/62500),(123149/125000)),
    ((207813/1000000),(9901/20000)),
    ((249829/1000000),(121707/250000)),
    ((817353/1000000),(1)),
    ((137823/1000000),(66339/250000)),
    ((257111/500000),(948479/1000000)),
    ((590761/1000000),(42601/50000)),
    ((21379/62500),(743273/1000000)),
    ((188593/250000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨0,0,true,(43879/250000)⟩,
    ⟨1,1,true,(5743/50000)⟩,
    ⟨2,7,false,(486781/1000000)⟩,
    ⟨3,4,true,(5743/50000)⟩,
    ⟨4,7,true,(3904/15625)⟩,
    ⟨5,9,true,(137839/1000000)⟩,
    ⟨6,6,true,(10393/50000)⟩,
    ⟨7,2,false,(789551/1000000)⟩]

def state13 : Box := [((43879/250000),(579789/1000000)),
    ((5743/50000),(32/125)),
    ((11003/20000),(789551/1000000)),
    ((423719/1000000),(2319/4000)),
    ((5743/50000),(70917/200000)),
    ((42903/62500),(123149/125000)),
    ((10393/50000),(9901/20000)),
    ((3904/15625),(486781/1000000)),
    ((817353/1000000),(1)),
    ((137839/1000000),(66339/250000)),
    ((257111/500000),(948479/1000000)),
    ((590761/1000000),(42601/50000)),
    ((21379/62500),(743273/1000000)),
    ((188593/250000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨7,8,true,(408759/500000)⟩,
    ⟨8,6,false,(247457/500000)⟩,
    ⟨9,10,false,(948081/1000000)⟩,
    ⟨10,11,true,(295581/500000)⟩,
    ⟨10,12,false,(742781/1000000)⟩,
    ⟨11,5,false,(123099/125000)⟩,
    ⟨12,11,false,(851893/1000000)⟩,
    ⟨12,12,true,(342333/1000000)⟩]

def state14 : Box := [((43879/250000),(579789/1000000)),
    ((5743/50000),(32/125)),
    ((11003/20000),(789551/1000000)),
    ((423719/1000000),(2319/4000)),
    ((5743/50000),(70917/200000)),
    ((42903/62500),(123099/125000)),
    ((10393/50000),(247457/500000)),
    ((3904/15625),(486781/1000000)),
    ((408759/500000),(1)),
    ((137839/1000000),(66339/250000)),
    ((257111/500000),(948081/1000000)),
    ((295581/500000),(851893/1000000)),
    ((342333/1000000),(742781/1000000)),
    ((188593/250000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨13,0,false,(2319/4000)⟩,
    ⟨14,2,true,(275187/500000)⟩,
    ⟨14,5,true,(686471/1000000)⟩,
    ⟨15,3,false,(36233/62500)⟩,
    ⟨15,4,false,(177241/500000)⟩,
    ⟨16,2,false,(39477/50000)⟩,
    ⟨17,13,true,(754659/1000000)⟩,
    ⟨18,10,true,(514377/1000000)⟩]

def state15 : Box := [((43879/250000),(2319/4000)),
    ((5743/50000),(32/125)),
    ((275187/500000),(39477/50000)),
    ((423719/1000000),(36233/62500)),
    ((5743/50000),(177241/500000)),
    ((686471/1000000),(123099/125000)),
    ((10393/50000),(247457/500000)),
    ((3904/15625),(486781/1000000)),
    ((408759/500000),(1)),
    ((137839/1000000),(66339/250000)),
    ((514377/1000000),(948081/1000000)),
    ((295581/500000),(851893/1000000)),
    ((342333/1000000),(742781/1000000)),
    ((754659/1000000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨19,3,true,(423779/1000000)⟩,
    ⟨19,9,false,(265331/1000000)⟩,
    ⟨0,0,true,(175523/1000000)⟩,
    ⟨1,1,true,(57459/500000)⟩,
    ⟨2,7,false,(243373/500000)⟩,
    ⟨3,4,true,(57459/500000)⟩,
    ⟨4,7,true,(15617/62500)⟩,
    ⟨5,9,true,(68927/500000)⟩]

def state16 : Box := [((175523/1000000),(2319/4000)),
    ((57459/500000),(32/125)),
    ((275187/500000),(39477/50000)),
    ((423779/1000000),(36233/62500)),
    ((57459/500000),(177241/500000)),
    ((686471/1000000),(123099/125000)),
    ((10393/50000),(247457/500000)),
    ((15617/62500),(243373/500000)),
    ((408759/500000),(1)),
    ((68927/500000),(265331/1000000)),
    ((514377/1000000),(948081/1000000)),
    ((295581/500000),(851893/1000000)),
    ((342333/1000000),(742781/1000000)),
    ((754659/1000000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨6,6,true,(103959/500000)⟩,
    ⟨7,2,false,(789533/1000000)⟩,
    ⟨7,8,true,(81771/100000)⟩,
    ⟨8,6,false,(494769/1000000)⟩,
    ⟨9,10,false,(473841/500000)⟩,
    ⟨10,11,true,(591509/1000000)⟩,
    ⟨10,12,false,(742333/1000000)⟩,
    ⟨11,5,false,(984451/1000000)⟩]

def state17 : Box := [((175523/1000000),(2319/4000)),
    ((57459/500000),(32/125)),
    ((275187/500000),(789533/1000000)),
    ((423779/1000000),(36233/62500)),
    ((57459/500000),(177241/500000)),
    ((686471/1000000),(984451/1000000)),
    ((103959/500000),(494769/1000000)),
    ((15617/62500),(243373/500000)),
    ((81771/100000),(1)),
    ((68927/500000),(265331/1000000)),
    ((514377/1000000),(473841/500000)),
    ((591509/1000000),(851893/1000000)),
    ((342333/1000000),(742333/1000000)),
    ((754659/1000000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def cuts18 : List Cut := [⟨12,11,false,(851773/1000000)⟩,
    ⟨12,12,true,(68517/200000)⟩,
    ⟨13,0,false,(36233/62500)⟩,
    ⟨14,2,true,(137641/250000)⟩,
    ⟨14,5,true,(343243/500000)⟩,
    ⟨15,3,false,(5797/10000)⟩,
    ⟨15,4,false,(70883/200000)⟩,
    ⟨16,2,false,(9869/12500)⟩]

def state18 : Box := [((175523/1000000),(36233/62500)),
    ((57459/500000),(32/125)),
    ((137641/250000),(9869/12500)),
    ((423779/1000000),(5797/10000)),
    ((57459/500000),(70883/200000)),
    ((343243/500000),(984451/1000000)),
    ((103959/500000),(494769/1000000)),
    ((15617/62500),(243373/500000)),
    ((81771/100000),(1)),
    ((68927/500000),(265331/1000000)),
    ((514377/1000000),(473841/500000)),
    ((591509/1000000),(851773/1000000)),
    ((68517/200000),(742333/1000000)),
    ((754659/1000000),(1))]

theorem refine18 : refineBox factors state17 cuts18 = some state18 := by decide +kernel

def cuts19 : List Cut := [⟨17,13,true,(7549/10000)⟩,
    ⟨18,10,true,(514521/1000000)⟩,
    ⟨19,3,true,(211919/500000)⟩,
    ⟨19,9,false,(33163/125000)⟩]

def state19 : Box := [((175523/1000000),(36233/62500)),
    ((57459/500000),(32/125)),
    ((137641/250000),(9869/12500)),
    ((211919/500000),(5797/10000)),
    ((57459/500000),(70883/200000)),
    ((343243/500000),(984451/1000000)),
    ((103959/500000),(494769/1000000)),
    ((15617/62500),(243373/500000)),
    ((81771/100000),(1)),
    ((68927/500000),(33163/125000)),
    ((514521/1000000),(473841/500000)),
    ((591509/1000000),(851773/1000000)),
    ((68517/200000),(742333/1000000)),
    ((7549/10000),(1))]

theorem refine19 : refineBox factors state18 cuts19 = some state19 := by decide +kernel

def final : Box := state19

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds initial phys := by
  have hs := Context34.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context34.given := by
    have hc : Context34.given.all (Context34.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage117Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context34.given) : Box.Holds final phys := by
  have hs := Context34.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage118Coordinates
