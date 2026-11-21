module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context10
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage28Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage28Areas

/-! The coordinate refinements of stage 29 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage29Coordinates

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

def initial : Box := [((28319/125000),(112393/200000)),
    ((1503/12500),(32/125)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((344097/500000),(1)),
    ((254953/1000000),(547093/1000000)),
    ((9363/50000),(421069/1000000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((573577/1000000),(23879/25000)),
    ((116501/200000),(853863/1000000)),
    ((342997/1000000),(378313/500000)),
    ((137643/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage28Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor0.eval phys := by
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor2.eval phys := by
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor6.eval phys := by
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor9.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor10.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor11.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor14 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor15 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor16 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor17 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

def factor18 : Polynomial := [((-87677558339/125000000000),[4,13]),
    ((-40197441661/125000000000),[2,13]),
    ((87677558339/125000000000),[12]),
    ((40197441661/125000000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (87677558339/125000000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (87677558339/125000000000)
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

def factor19 : Polynomial := [((1),[2,9]),
    ((-1),[0,2]),
    ((1),[0,8]),
    ((-63093/200000),[])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hn : Context10.given.all (Context10.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage28Areas.bound24 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor20 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-16179/50000),[])]

theorem factor20_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : 0 ≤ factor20.eval phys := by
  norm_num [factor20,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hn : Context10.given.all (Context10.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage28Areas.bound126 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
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
    factor19,
    factor20]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context10.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    factor20_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,0,true,(246277/1000000)⟩,
    ⟨2,4,true,(123387/1000000)⟩,
    ⟨8,13,true,(43073/62500)⟩,
    ⟨10,11,true,(58257/100000)⟩,
    ⟨10,12,false,(756527/1000000)⟩,
    ⟨12,11,false,(426557/500000)⟩,
    ⟨12,12,true,(173089/500000)⟩,
    ⟨14,3,false,(14391/25000)⟩]

def state0 : Box := [((246277/1000000),(112393/200000)),
    ((1503/12500),(32/125)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(14391/25000)),
    ((123387/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((254953/1000000),(547093/1000000)),
    ((9363/50000),(421069/1000000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((573577/1000000),(23879/25000)),
    ((58257/100000),(426557/500000)),
    ((173089/500000),(756527/1000000)),
    ((43073/62500),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨16,2,false,(157367/200000)⟩,
    ⟨16,9,false,(186291/500000)⟩,
    ⟨17,0,false,(140411/250000)⟩,
    ⟨17,7,true,(97717/500000)⟩,
    ⟨18,13,true,(46933/62500)⟩,
    ⟨20,10,true,(143861/250000)⟩,
    ⟨0,1,true,(123387/1000000)⟩,
    ⟨1,0,true,(246799/1000000)⟩]

def state1 : Box := [((246799/1000000),(140411/250000)),
    ((123387/1000000),(32/125)),
    ((135501/250000),(157367/200000)),
    ((211421/500000),(14391/25000)),
    ((123387/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((254953/1000000),(547093/1000000)),
    ((97717/500000),(421069/1000000)),
    ((32549/40000),(1)),
    ((871/6250),(186291/500000)),
    ((143861/250000),(23879/25000)),
    ((58257/100000),(426557/500000)),
    ((173089/500000),(756527/1000000)),
    ((46933/62500),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨2,4,true,(123473/1000000)⟩,
    ⟨3,7,false,(420443/1000000)⟩,
    ⟨4,9,true,(8761/62500)⟩,
    ⟨5,6,true,(259927/1000000)⟩,
    ⟨6,2,false,(157287/200000)⟩,
    ⟨6,8,true,(815091/1000000)⟩,
    ⟨7,6,false,(539739/1000000)⟩,
    ⟨9,10,false,(952457/1000000)⟩]

def state2 : Box := [((246799/1000000),(140411/250000)),
    ((123387/1000000),(32/125)),
    ((135501/250000),(157287/200000)),
    ((211421/500000),(14391/25000)),
    ((123473/1000000),(355463/1000000)),
    ((344097/500000),(1)),
    ((259927/1000000),(539739/1000000)),
    ((97717/500000),(420443/1000000)),
    ((815091/1000000),(1)),
    ((8761/62500),(186291/500000)),
    ((143861/250000),(952457/1000000)),
    ((58257/100000),(426557/500000)),
    ((173089/500000),(756527/1000000)),
    ((46933/62500),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨10,11,true,(588939/1000000)⟩,
    ⟨10,12,false,(373803/500000)⟩,
    ⟨11,5,false,(988617/1000000)⟩,
    ⟨12,11,false,(425497/500000)⟩,
    ⟨12,12,true,(87429/250000)⟩,
    ⟨13,2,true,(137061/250000)⟩,
    ⟨13,5,true,(689191/1000000)⟩,
    ⟨14,3,false,(287799/500000)⟩]

def state3 : Box := [((246799/1000000),(140411/250000)),
    ((123387/1000000),(32/125)),
    ((137061/250000),(157287/200000)),
    ((211421/500000),(287799/500000)),
    ((123473/1000000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((259927/1000000),(539739/1000000)),
    ((97717/500000),(420443/1000000)),
    ((815091/1000000),(1)),
    ((8761/62500),(186291/500000)),
    ((143861/250000),(952457/1000000)),
    ((588939/1000000),(425497/500000)),
    ((87429/250000),(373803/500000)),
    ((46933/62500),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨15,3,true,(10609/25000)⟩,
    ⟨16,2,false,(157283/200000)⟩,
    ⟨16,9,false,(73947/200000)⟩,
    ⟨17,0,false,(277283/500000)⟩,
    ⟨17,7,true,(39389/200000)⟩,
    ⟨18,13,true,(188979/250000)⟩,
    ⟨20,10,true,(29013/50000)⟩,
    ⟨0,1,true,(125367/1000000)⟩]

def state4 : Box := [((246799/1000000),(277283/500000)),
    ((125367/1000000),(32/125)),
    ((137061/250000),(157283/200000)),
    ((10609/25000),(287799/500000)),
    ((123473/1000000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((259927/1000000),(539739/1000000)),
    ((39389/200000),(420443/1000000)),
    ((815091/1000000),(1)),
    ((8761/62500),(73947/200000)),
    ((29013/50000),(952457/1000000)),
    ((588939/1000000),(425497/500000)),
    ((87429/250000),(373803/500000)),
    ((188979/250000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨1,0,true,(247779/1000000)⟩,
    ⟨2,4,true,(125533/1000000)⟩,
    ⟨3,7,false,(103381/250000)⟩,
    ⟨4,9,true,(28137/200000)⟩,
    ⟨5,6,true,(262551/1000000)⟩,
    ⟨6,2,false,(157233/200000)⟩,
    ⟨6,8,true,(820231/1000000)⟩,
    ⟨7,6,false,(535481/1000000)⟩]

def state5 : Box := [((247779/1000000),(277283/500000)),
    ((125367/1000000),(32/125)),
    ((137061/250000),(157233/200000)),
    ((10609/25000),(287799/500000)),
    ((125533/1000000),(355463/1000000)),
    ((689191/1000000),(988617/1000000)),
    ((262551/1000000),(535481/1000000)),
    ((39389/200000),(103381/250000)),
    ((820231/1000000),(1)),
    ((28137/200000),(73947/200000)),
    ((29013/50000),(952457/1000000)),
    ((588939/1000000),(425497/500000)),
    ((87429/250000),(373803/500000)),
    ((188979/250000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨9,10,false,(37701/40000)⟩,
    ⟨10,11,true,(298339/500000)⟩,
    ⟨10,12,false,(737349/1000000)⟩,
    ⟨11,5,false,(245917/250000)⟩,
    ⟨12,11,false,(423997/500000)⟩,
    ⟨12,12,true,(356117/1000000)⟩,
    ⟨13,2,true,(275501/500000)⟩,
    ⟨13,5,true,(689427/1000000)⟩]

def state6 : Box := [((247779/1000000),(277283/500000)),
    ((125367/1000000),(32/125)),
    ((275501/500000),(157233/200000)),
    ((10609/25000),(287799/500000)),
    ((125533/1000000),(355463/1000000)),
    ((689427/1000000),(245917/250000)),
    ((262551/1000000),(535481/1000000)),
    ((39389/200000),(103381/250000)),
    ((820231/1000000),(1)),
    ((28137/200000),(73947/200000)),
    ((29013/50000),(37701/40000)),
    ((298339/500000),(423997/500000)),
    ((356117/1000000),(737349/1000000)),
    ((188979/250000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨14,3,false,(574599/1000000)⟩,
    ⟨14,4,false,(353763/1000000)⟩,
    ⟨15,3,true,(425321/1000000)⟩,
    ⟨16,2,false,(98209/125000)⟩,
    ⟨16,9,false,(22967/62500)⟩,
    ⟨17,0,false,(545849/1000000)⟩,
    ⟨17,7,true,(99041/500000)⟩,
    ⟨18,13,true,(761191/1000000)⟩]

def state7 : Box := [((247779/1000000),(545849/1000000)),
    ((125367/1000000),(32/125)),
    ((275501/500000),(98209/125000)),
    ((425321/1000000),(574599/1000000)),
    ((125533/1000000),(353763/1000000)),
    ((689427/1000000),(245917/250000)),
    ((262551/1000000),(535481/1000000)),
    ((99041/500000),(103381/250000)),
    ((820231/1000000),(1)),
    ((28137/200000),(22967/62500)),
    ((29013/50000),(37701/40000)),
    ((298339/500000),(423997/500000)),
    ((356117/1000000),(737349/1000000)),
    ((761191/1000000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨20,10,true,(58663/100000)⟩,
    ⟨0,1,true,(126377/1000000)⟩,
    ⟨1,0,true,(124279/500000)⟩,
    ⟨2,4,true,(126511/1000000)⟩,
    ⟨3,7,false,(6344/15625)⟩,
    ⟨4,9,true,(141059/1000000)⟩,
    ⟨5,6,true,(66221/250000)⟩,
    ⟨6,2,false,(785487/1000000)⟩]

def state8 : Box := [((124279/500000),(545849/1000000)),
    ((126377/1000000),(32/125)),
    ((275501/500000),(785487/1000000)),
    ((425321/1000000),(574599/1000000)),
    ((126511/1000000),(353763/1000000)),
    ((689427/1000000),(245917/250000)),
    ((66221/250000),(535481/1000000)),
    ((99041/500000),(6344/15625)),
    ((820231/1000000),(1)),
    ((141059/1000000),(22967/62500)),
    ((58663/100000),(37701/40000)),
    ((298339/500000),(423997/500000)),
    ((356117/1000000),(737349/1000000)),
    ((761191/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨6,8,true,(823079/1000000)⟩,
    ⟨7,6,false,(532769/1000000)⟩,
    ⟨9,10,false,(29247/31250)⟩,
    ⟨10,11,true,(603191/1000000)⟩,
    ⟨10,12,false,(729039/1000000)⟩,
    ⟨11,5,false,(488651/500000)⟩,
    ⟨12,11,false,(845651/1000000)⟩,
    ⟨12,12,true,(4511/12500)⟩]

def state9 : Box := [((124279/500000),(545849/1000000)),
    ((126377/1000000),(32/125)),
    ((275501/500000),(785487/1000000)),
    ((425321/1000000),(574599/1000000)),
    ((126511/1000000),(353763/1000000)),
    ((689427/1000000),(488651/500000)),
    ((66221/250000),(532769/1000000)),
    ((99041/500000),(6344/15625)),
    ((823079/1000000),(1)),
    ((141059/1000000),(22967/62500)),
    ((58663/100000),(29247/31250)),
    ((603191/1000000),(845651/1000000)),
    ((4511/12500),(729039/1000000)),
    ((761191/1000000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨13,2,true,(17331/31250)⟩,
    ⟨13,5,true,(345011/500000)⟩,
    ⟨14,3,false,(287061/500000)⟩,
    ⟨14,4,false,(352683/1000000)⟩,
    ⟨15,3,true,(106453/250000)⟩,
    ⟨16,2,false,(785251/1000000)⟩,
    ⟨16,9,false,(14613/40000)⟩,
    ⟨17,0,false,(107181/200000)⟩]

def state10 : Box := [((124279/500000),(107181/200000)),
    ((126377/1000000),(32/125)),
    ((17331/31250),(785251/1000000)),
    ((106453/250000),(287061/500000)),
    ((126511/1000000),(352683/1000000)),
    ((345011/500000),(488651/500000)),
    ((66221/250000),(532769/1000000)),
    ((99041/500000),(6344/15625)),
    ((823079/1000000),(1)),
    ((141059/1000000),(14613/40000)),
    ((58663/100000),(29247/31250)),
    ((603191/1000000),(845651/1000000)),
    ((4511/12500),(729039/1000000)),
    ((761191/1000000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨17,7,true,(199223/1000000)⟩,
    ⟨18,13,true,(765071/1000000)⟩,
    ⟨20,10,true,(591407/1000000)⟩,
    ⟨0,1,true,(1994/15625)⟩,
    ⟨1,0,true,(15581/62500)⟩,
    ⟨2,4,true,(63873/500000)⟩,
    ⟨3,7,false,(198861/500000)⟩,
    ⟨4,9,true,(28283/200000)⟩]

def state11 : Box := [((15581/62500),(107181/200000)),
    ((1994/15625),(32/125)),
    ((17331/31250),(785251/1000000)),
    ((106453/250000),(287061/500000)),
    ((63873/500000),(352683/1000000)),
    ((345011/500000),(488651/500000)),
    ((66221/250000),(532769/1000000)),
    ((199223/1000000),(198861/500000)),
    ((823079/1000000),(1)),
    ((28283/200000),(14613/40000)),
    ((591407/1000000),(29247/31250)),
    ((603191/1000000),(845651/1000000)),
    ((4511/12500),(729039/1000000)),
    ((765071/1000000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨5,6,true,(267087/1000000)⟩,
    ⟨6,2,false,(392537/500000)⟩,
    ⟨6,8,true,(826289/1000000)⟩,
    ⟨7,6,false,(529877/1000000)⟩,
    ⟨9,10,false,(116179/125000)⟩,
    ⟨10,11,true,(608783/1000000)⟩,
    ⟨10,12,false,(721463/1000000)⟩,
    ⟨11,5,false,(243123/250000)⟩]

def state12 : Box := [((15581/62500),(107181/200000)),
    ((1994/15625),(32/125)),
    ((17331/31250),(392537/500000)),
    ((106453/250000),(287061/500000)),
    ((63873/500000),(352683/1000000)),
    ((345011/500000),(243123/250000)),
    ((267087/1000000),(529877/1000000)),
    ((199223/1000000),(198861/500000)),
    ((826289/1000000),(1)),
    ((28283/200000),(14613/40000)),
    ((591407/1000000),(116179/125000)),
    ((608783/1000000),(845651/1000000)),
    ((4511/12500),(721463/1000000)),
    ((765071/1000000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨12,11,false,(5271/6250)⟩,
    ⟨12,12,true,(73093/200000)⟩,
    ⟨13,2,true,(111467/200000)⟩,
    ⟨13,5,true,(138077/200000)⟩,
    ⟨14,3,false,(573519/1000000)⟩,
    ⟨14,4,false,(352129/1000000)⟩,
    ⟨15,3,true,(426417/1000000)⟩,
    ⟨16,2,false,(31391/40000)⟩]

def state13 : Box := [((15581/62500),(107181/200000)),
    ((1994/15625),(32/125)),
    ((111467/200000),(31391/40000)),
    ((426417/1000000),(573519/1000000)),
    ((63873/500000),(352129/1000000)),
    ((138077/200000),(243123/250000)),
    ((267087/1000000),(529877/1000000)),
    ((199223/1000000),(198861/500000)),
    ((826289/1000000),(1)),
    ((28283/200000),(14613/40000)),
    ((591407/1000000),(116179/125000)),
    ((608783/1000000),(5271/6250)),
    ((73093/200000),(721463/1000000)),
    ((765071/1000000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨16,9,false,(90857/250000)⟩,
    ⟨17,0,false,(526001/1000000)⟩,
    ⟨17,7,true,(100103/500000)⟩,
    ⟨18,13,true,(768803/1000000)⟩,
    ⟨19,9,true,(74123/500000)⟩,
    ⟨20,10,true,(297997/500000)⟩,
    ⟨0,1,true,(25719/200000)⟩,
    ⟨1,0,true,(249949/1000000)⟩]

def state14 : Box := [((249949/1000000),(526001/1000000)),
    ((25719/200000),(32/125)),
    ((111467/200000),(31391/40000)),
    ((426417/1000000),(573519/1000000)),
    ((63873/500000),(352129/1000000)),
    ((138077/200000),(243123/250000)),
    ((267087/1000000),(529877/1000000)),
    ((100103/500000),(198861/500000)),
    ((826289/1000000),(1)),
    ((74123/500000),(90857/250000)),
    ((297997/500000),(116179/125000)),
    ((608783/1000000),(5271/6250)),
    ((73093/200000),(721463/1000000)),
    ((768803/1000000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨2,4,true,(16089/125000)⟩,
    ⟨3,7,false,(19479/50000)⟩,
    ⟨5,6,true,(269017/1000000)⟩,
    ⟨6,2,false,(781317/1000000)⟩,
    ⟨6,8,true,(416957/500000)⟩,
    ⟨7,6,false,(262419/500000)⟩,
    ⟨9,10,false,(114327/125000)⟩,
    ⟨10,11,true,(619053/1000000)⟩]

def state15 : Box := [((249949/1000000),(526001/1000000)),
    ((25719/200000),(32/125)),
    ((111467/200000),(781317/1000000)),
    ((426417/1000000),(573519/1000000)),
    ((16089/125000),(352129/1000000)),
    ((138077/200000),(243123/250000)),
    ((269017/1000000),(262419/500000)),
    ((100103/500000),(19479/50000)),
    ((416957/500000),(1)),
    ((74123/500000),(90857/250000)),
    ((297997/500000),(114327/125000)),
    ((619053/1000000),(5271/6250)),
    ((73093/200000),(721463/1000000)),
    ((768803/1000000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def cuts16 : List Cut := [⟨10,12,false,(706833/1000000)⟩,
    ⟨11,5,false,(967329/1000000)⟩,
    ⟨12,11,false,(167827/200000)⟩,
    ⟨12,12,true,(9321/25000)⟩,
    ⟨13,2,true,(560309/1000000)⟩,
    ⟨13,5,true,(138741/200000)⟩,
    ⟨14,3,false,(286523/500000)⟩,
    ⟨14,4,false,(175723/500000)⟩]

def state16 : Box := [((249949/1000000),(526001/1000000)),
    ((25719/200000),(32/125)),
    ((560309/1000000),(781317/1000000)),
    ((426417/1000000),(286523/500000)),
    ((16089/125000),(175723/500000)),
    ((138741/200000),(967329/1000000)),
    ((269017/1000000),(262419/500000)),
    ((100103/500000),(19479/50000)),
    ((416957/500000),(1)),
    ((74123/500000),(90857/250000)),
    ((297997/500000),(114327/125000)),
    ((619053/1000000),(167827/200000)),
    ((9321/25000),(706833/1000000)),
    ((768803/1000000),(1))]

theorem refine16 : refineBox factors state15 cuts16 = some state16 := by decide +kernel

def cuts17 : List Cut := [⟨15,3,true,(26681/62500)⟩,
    ⟨16,2,false,(390537/500000)⟩,
    ⟨16,9,false,(180767/500000)⟩,
    ⟨17,0,false,(257227/500000)⟩,
    ⟨17,7,true,(202037/1000000)⟩,
    ⟨18,13,true,(775461/1000000)⟩,
    ⟨19,9,true,(9957/62500)⟩,
    ⟨20,10,true,(4827/8000)⟩]

def state17 : Box := [((249949/1000000),(257227/500000)),
    ((25719/200000),(32/125)),
    ((560309/1000000),(390537/500000)),
    ((26681/62500),(286523/500000)),
    ((16089/125000),(175723/500000)),
    ((138741/200000),(967329/1000000)),
    ((269017/1000000),(262419/500000)),
    ((202037/1000000),(19479/50000)),
    ((416957/500000),(1)),
    ((9957/62500),(180767/500000)),
    ((4827/8000),(114327/125000)),
    ((619053/1000000),(167827/200000)),
    ((9321/25000),(706833/1000000)),
    ((775461/1000000),(1))]

theorem refine17 : refineBox factors state16 cuts17 = some state17 := by decide +kernel

def final : Box := state17

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context10.given) : Box.Holds initial phys := by
  have hs := Context10.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context10.given := by
    have hc : Context10.given.all (Context10.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage28Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context10.given) : Box.Holds final phys := by
  have hs := Context10.facts_hold S ht hgiven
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
  exact h18

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage29Coordinates
