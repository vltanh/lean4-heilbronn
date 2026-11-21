module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context4
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage6Coordinates

/-! The coordinate refinements of stage 7 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage7Coordinates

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

def initial : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(288411/500000)),
    ((77169/500000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((240269/500000),(971863/1000000)),
    ((564269/1000000),(860529/1000000)),
    ((321057/1000000),(30977/40000)),
    ((133697/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true false false true) Stage6Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor0.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,7)) (sg := true)
    (ps := [6]) (by decide +kernel)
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
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor2.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[6,9]),
    ((-1),[0,6]),
    ((-1),[7,8]),
    ((1),[0,8]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[2,9]),
    ((-1),[1,9]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,2,7)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[1,7]),
    ((1),[5,6]),
    ((-1),[1,5]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor6.eval phys := by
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
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor7.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor10 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor11 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor12 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor12_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor12.eval phys := by
  norm_num [factor12,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor13 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor13_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor13.eval phys := by
  norm_num [factor13,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor14 : Polynomial := [((1),[3]),
    ((-1),[0])]

theorem factor14_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor14.eval phys := by
  norm_num [factor14,IntervalCertificate.Polynomial.eval,physical]
  obtain ⟨_,hah,_,_,_,_,hae,heh,hbf,hfc⟩ := S.anchors
  linarith only [hae]

def factor15 : Polynomial := [((1),[2,5]),
    ((-135501/250000),[])]

theorem factor15_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor15.eval phys := by
  norm_num [factor15,IntervalCertificate.Polynomial.eval,physical]
  linarith only [S.lower_cost]

def factor16 : Polynomial := [((157/250),[]),
    ((-1),[4]),
    ((-1),[3]),
    ((1),[3,4])]

theorem factor16_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor16.eval phys := by
  norm_num [factor16,IntervalCertificate.Polynomial.eval,physical]
  have hv := S.top_cost true ht
  norm_num [topCost] at hv
  nlinarith only [hv]

def factor17 : Polynomial := [((1),[3]),
    ((-1),[1,3]),
    ((-93/250),[])]

theorem factor17_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor17.eval phys := by
  norm_num [factor17,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_cost]

def factor18 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor18_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor18.eval phys := by
  norm_num [factor18,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor19 : Polynomial := [((1),[2,5,7]),
    ((-1),[0,2,7]),
    ((-93/1000),[5]),
    ((-93/1000),[0])]

theorem factor19_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context4.facts) : 0 ≤ factor19.eval phys := by
  norm_num [factor19,IntervalCertificate.Polynomial.eval,physical]
  have ha := Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel)
  have hb := Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)
  nlinarith only [(S.central_strip ha hb).2.1]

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
    (hs : AllHold (SFact.Holds W) Context4.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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

def cuts0 : List Cut := [⟨1,0,true,(221631/1000000)⟩,
    ⟨2,7,false,(61267/125000)⟩,
    ⟨3,4,true,(2987/25000)⟩,
    ⟨4,7,false,(465313/1000000)⟩,
    ⟨6,6,true,(9409/62500)⟩,
    ⟨9,10,true,(12239/25000)⟩,
    ⟨10,13,true,(671873/1000000)⟩,
    ⟨12,11,true,(564409/1000000)⟩]

def state0 : Box := [((221631/1000000),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((2987/25000),(36207/100000)),
    ((684289/1000000),(1)),
    ((9409/62500),(288411/500000)),
    ((77169/500000),(465313/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((12239/25000),(971863/1000000)),
    ((564409/1000000),(860529/1000000)),
    ((321057/1000000),(30977/40000)),
    ((671873/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨12,12,false,(77421/100000)⟩,
    ⟨13,11,false,(857957/1000000)⟩,
    ⟨13,12,true,(332983/1000000)⟩,
    ⟨16,3,false,(577523/1000000)⟩,
    ⟨17,1,false,(35587/100000)⟩,
    ⟨18,2,false,(31577/40000)⟩,
    ⟨18,9,false,(74893/200000)⟩,
    ⟨19,7,true,(36979/200000)⟩]

def state1 : Box := [((221631/1000000),(18223/31250)),
    ((107623/1000000),(35587/100000)),
    ((135501/250000),(31577/40000)),
    ((13027/31250),(577523/1000000)),
    ((2987/25000),(36207/100000)),
    ((684289/1000000),(1)),
    ((9409/62500),(288411/500000)),
    ((36979/200000),(465313/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(74893/200000)),
    ((12239/25000),(971863/1000000)),
    ((564409/1000000),(857957/1000000)),
    ((332983/1000000),(77421/100000)),
    ((671873/1000000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨0,1,true,(2987/25000)⟩,
    ⟨1,0,true,(226257/1000000)⟩,
    ⟨3,4,true,(60097/500000)⟩,
    ⟨4,7,false,(229361/500000)⟩,
    ⟨5,9,true,(138817/1000000)⟩,
    ⟨6,6,true,(157671/1000000)⟩,
    ⟨7,2,false,(788013/1000000)⟩,
    ⟨7,8,true,(813123/1000000)⟩]

def state2 : Box := [((226257/1000000),(18223/31250)),
    ((2987/25000),(35587/100000)),
    ((135501/250000),(788013/1000000)),
    ((13027/31250),(577523/1000000)),
    ((60097/500000),(36207/100000)),
    ((684289/1000000),(1)),
    ((157671/1000000),(288411/500000)),
    ((36979/200000),(229361/500000)),
    ((813123/1000000),(1)),
    ((138817/1000000),(74893/200000)),
    ((12239/25000),(971863/1000000)),
    ((564409/1000000),(857957/1000000)),
    ((332983/1000000),(77421/100000)),
    ((671873/1000000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨8,6,false,(274657/500000)⟩,
    ⟨9,10,true,(493983/1000000)⟩,
    ⟨10,13,true,(336111/500000)⟩,
    ⟨11,10,false,(480993/500000)⟩,
    ⟨12,11,true,(570843/1000000)⟩,
    ⟨12,12,false,(383577/500000)⟩,
    ⟨13,11,false,(856251/1000000)⟩,
    ⟨13,12,true,(336897/1000000)⟩]

def state3 : Box := [((226257/1000000),(18223/31250)),
    ((2987/25000),(35587/100000)),
    ((135501/250000),(788013/1000000)),
    ((13027/31250),(577523/1000000)),
    ((60097/500000),(36207/100000)),
    ((684289/1000000),(1)),
    ((157671/1000000),(274657/500000)),
    ((36979/200000),(229361/500000)),
    ((813123/1000000),(1)),
    ((138817/1000000),(74893/200000)),
    ((493983/1000000),(480993/500000)),
    ((570843/1000000),(856251/1000000)),
    ((336897/1000000),(383577/500000)),
    ((336111/500000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨14,0,false,(577523/1000000)⟩,
    ⟨15,5,true,(68781/100000)⟩,
    ⟨16,3,false,(28859/50000)⟩,
    ⟨17,1,false,(11109/31250)⟩,
    ⟨17,3,true,(422477/1000000)⟩,
    ⟨18,2,false,(98481/125000)⟩,
    ⟨18,9,false,(187061/500000)⟩,
    ⟨19,7,true,(187079/1000000)⟩]

def state4 : Box := [((226257/1000000),(577523/1000000)),
    ((2987/25000),(11109/31250)),
    ((135501/250000),(98481/125000)),
    ((422477/1000000),(28859/50000)),
    ((60097/500000),(36207/100000)),
    ((68781/100000),(1)),
    ((157671/1000000),(274657/500000)),
    ((187079/1000000),(229361/500000)),
    ((813123/1000000),(1)),
    ((138817/1000000),(187061/500000)),
    ((493983/1000000),(480993/500000)),
    ((570843/1000000),(856251/1000000)),
    ((336897/1000000),(383577/500000)),
    ((336111/500000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨0,1,true,(60097/500000)⟩,
    ⟨1,0,true,(113267/500000)⟩,
    ⟨3,4,true,(120237/1000000)⟩,
    ⟨4,7,false,(452453/1000000)⟩,
    ⟨5,9,true,(139293/1000000)⟩,
    ⟨6,6,true,(158811/1000000)⟩,
    ⟨7,2,false,(787617/1000000)⟩,
    ⟨7,8,true,(406831/500000)⟩]

def state5 : Box := [((113267/500000),(577523/1000000)),
    ((60097/500000),(11109/31250)),
    ((135501/250000),(787617/1000000)),
    ((422477/1000000),(28859/50000)),
    ((120237/1000000),(36207/100000)),
    ((68781/100000),(1)),
    ((158811/1000000),(274657/500000)),
    ((187079/1000000),(452453/1000000)),
    ((406831/500000),(1)),
    ((139293/1000000),(187061/500000)),
    ((493983/1000000),(480993/500000)),
    ((570843/1000000),(856251/1000000)),
    ((336897/1000000),(383577/500000)),
    ((336111/500000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨8,6,false,(547271/1000000)⟩,
    ⟨9,10,true,(500247/1000000)⟩,
    ⟨10,13,true,(681039/1000000)⟩,
    ⟨11,10,false,(47851/50000)⟩,
    ⟨12,11,true,(115897/200000)⟩,
    ⟨12,12,false,(47499/62500)⟩,
    ⟨13,11,false,(854631/1000000)⟩,
    ⟨13,12,true,(170697/500000)⟩]

def state6 : Box := [((113267/500000),(577523/1000000)),
    ((60097/500000),(11109/31250)),
    ((135501/250000),(787617/1000000)),
    ((422477/1000000),(28859/50000)),
    ((120237/1000000),(36207/100000)),
    ((68781/100000),(1)),
    ((158811/1000000),(547271/1000000)),
    ((187079/1000000),(452453/1000000)),
    ((406831/500000),(1)),
    ((139293/1000000),(187061/500000)),
    ((500247/1000000),(47851/50000)),
    ((115897/200000),(854631/1000000)),
    ((170697/500000),(47499/62500)),
    ((681039/1000000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def cuts7 : List Cut := [⟨14,0,false,(28859/50000)⟩,
    ⟨15,5,true,(172039/250000)⟩,
    ⟨16,3,false,(577159/1000000)⟩,
    ⟨16,4,false,(35587/100000)⟩,
    ⟨17,1,false,(44433/125000)⟩,
    ⟨17,3,true,(21141/50000)⟩,
    ⟨18,2,false,(787607/1000000)⟩,
    ⟨18,9,false,(374101/1000000)⟩]

def state7 : Box := [((113267/500000),(28859/50000)),
    ((60097/500000),(44433/125000)),
    ((135501/250000),(787607/1000000)),
    ((21141/50000),(577159/1000000)),
    ((120237/1000000),(35587/100000)),
    ((172039/250000),(1)),
    ((158811/1000000),(547271/1000000)),
    ((187079/1000000),(452453/1000000)),
    ((406831/500000),(1)),
    ((139293/1000000),(374101/1000000)),
    ((500247/1000000),(47851/50000)),
    ((115897/200000),(854631/1000000)),
    ((170697/500000),(47499/62500)),
    ((681039/1000000),(1))]

theorem refine7 : refineBox factors state6 cuts7 = some state7 := by decide +kernel

def cuts8 : List Cut := [⟨19,7,true,(37449/200000)⟩,
    ⟨0,1,true,(120237/1000000)⟩,
    ⟨1,0,true,(226551/1000000)⟩,
    ⟨3,4,true,(1503/12500)⟩,
    ⟨4,7,false,(451929/1000000)⟩,
    ⟨5,9,true,(17419/125000)⟩,
    ⟨6,6,true,(79449/500000)⟩,
    ⟨7,2,false,(393789/500000)⟩]

def state8 : Box := [((226551/1000000),(28859/50000)),
    ((120237/1000000),(44433/125000)),
    ((135501/250000),(393789/500000)),
    ((21141/50000),(577159/1000000)),
    ((1503/12500),(35587/100000)),
    ((172039/250000),(1)),
    ((79449/500000),(547271/1000000)),
    ((37449/200000),(451929/1000000)),
    ((406831/500000),(1)),
    ((17419/125000),(374101/1000000)),
    ((500247/1000000),(47851/50000)),
    ((115897/200000),(854631/1000000)),
    ((170697/500000),(47499/62500)),
    ((681039/1000000),(1))]

theorem refine8 : refineBox factors state7 cuts8 = some state8 := by decide +kernel

def cuts9 : List Cut := [⟨7,8,true,(406859/500000)⟩,
    ⟨8,6,false,(136777/250000)⟩,
    ⟨9,10,true,(100589/200000)⟩,
    ⟨10,13,true,(171499/250000)⟩,
    ⟨11,10,false,(955687/1000000)⟩,
    ⟨12,11,true,(290867/500000)⟩,
    ⟨12,12,false,(757621/1000000)⟩,
    ⟨13,11,false,(854091/1000000)⟩]

def state9 : Box := [((226551/1000000),(28859/50000)),
    ((120237/1000000),(44433/125000)),
    ((135501/250000),(393789/500000)),
    ((21141/50000),(577159/1000000)),
    ((1503/12500),(35587/100000)),
    ((172039/250000),(1)),
    ((79449/500000),(136777/250000)),
    ((37449/200000),(451929/1000000)),
    ((406859/500000),(1)),
    ((17419/125000),(374101/1000000)),
    ((100589/200000),(955687/1000000)),
    ((290867/500000),(854091/1000000)),
    ((170697/500000),(757621/1000000)),
    ((171499/250000),(1))]

theorem refine9 : refineBox factors state8 cuts9 = some state9 := by decide +kernel

def cuts10 : List Cut := [⟨13,12,true,(171293/500000)⟩,
    ⟨14,0,false,(577159/1000000)⟩,
    ⟨15,5,true,(68819/100000)⟩,
    ⟨16,3,false,(288579/500000)⟩,
    ⟨16,4,false,(11109/31250)⟩,
    ⟨17,1,false,(355463/1000000)⟩,
    ⟨17,3,true,(422841/1000000)⟩,
    ⟨18,9,false,(3741/10000)⟩]

def state10 : Box := [((226551/1000000),(577159/1000000)),
    ((120237/1000000),(355463/1000000)),
    ((135501/250000),(393789/500000)),
    ((422841/1000000),(288579/500000)),
    ((1503/12500),(11109/31250)),
    ((68819/100000),(1)),
    ((79449/500000),(136777/250000)),
    ((37449/200000),(451929/1000000)),
    ((406859/500000),(1)),
    ((17419/125000),(3741/10000)),
    ((100589/200000),(955687/1000000)),
    ((290867/500000),(854091/1000000)),
    ((171293/500000),(757621/1000000)),
    ((171499/250000),(1))]

theorem refine10 : refineBox factors state9 cuts10 = some state10 := by decide +kernel

def cuts11 : List Cut := [⟨19,7,true,(187259/1000000)⟩,
    ⟨0,1,true,(1503/12500)⟩,
    ⟨1,0,true,(28319/125000)⟩,
    ⟨4,7,false,(225947/500000)⟩,
    ⟨5,9,true,(139359/1000000)⟩,
    ⟨6,6,true,(19863/125000)⟩,
    ⟨7,2,false,(393787/500000)⟩,
    ⟨7,8,true,(203431/250000)⟩]

def state11 : Box := [((28319/125000),(577159/1000000)),
    ((1503/12500),(355463/1000000)),
    ((135501/250000),(393787/500000)),
    ((422841/1000000),(288579/500000)),
    ((1503/12500),(11109/31250)),
    ((68819/100000),(1)),
    ((19863/125000),(136777/250000)),
    ((187259/1000000),(225947/500000)),
    ((203431/250000),(1)),
    ((139359/1000000),(3741/10000)),
    ((100589/200000),(955687/1000000)),
    ((290867/500000),(854091/1000000)),
    ((171293/500000),(757621/1000000)),
    ((171499/250000),(1))]

theorem refine11 : refineBox factors state10 cuts11 = some state11 := by decide +kernel

def cuts12 : List Cut := [⟨8,6,false,(273547/500000)⟩,
    ⟨9,10,true,(251891/500000)⟩,
    ⟨10,13,true,(343781/500000)⟩,
    ⟨11,10,false,(59707/62500)⟩,
    ⟨12,11,true,(291149/500000)⟩,
    ⟨12,12,false,(756917/1000000)⟩,
    ⟨13,11,false,(85393/100000)⟩,
    ⟨13,12,true,(171443/500000)⟩]

def state12 : Box := [((28319/125000),(577159/1000000)),
    ((1503/12500),(355463/1000000)),
    ((135501/250000),(393787/500000)),
    ((422841/1000000),(288579/500000)),
    ((1503/12500),(11109/31250)),
    ((68819/100000),(1)),
    ((19863/125000),(273547/500000)),
    ((187259/1000000),(225947/500000)),
    ((203431/250000),(1)),
    ((139359/1000000),(3741/10000)),
    ((251891/500000),(59707/62500)),
    ((291149/500000),(85393/100000)),
    ((171443/500000),(756917/1000000)),
    ((343781/500000),(1))]

theorem refine12 : refineBox factors state11 cuts12 = some state12 := by decide +kernel

def cuts13 : List Cut := [⟨14,0,false,(288579/500000)⟩,
    ⟨15,5,true,(344097/500000)⟩,
    ⟨16,4,false,(44433/125000)⟩,
    ⟨17,3,true,(211421/500000)⟩,
    ⟨19,7,true,(9363/50000)⟩,
    ⟨4,7,false,(112973/250000)⟩,
    ⟨5,9,true,(871/6250)⟩,
    ⟨7,8,true,(32549/40000)⟩]

def state13 : Box := [((28319/125000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((1503/12500),(44433/125000)),
    ((344097/500000),(1)),
    ((19863/125000),(273547/500000)),
    ((9363/50000),(112973/250000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((251891/500000),(59707/62500)),
    ((291149/500000),(85393/100000)),
    ((171443/500000),(756917/1000000)),
    ((343781/500000),(1))]

theorem refine13 : refineBox factors state12 cuts13 = some state13 := by decide +kernel

def cuts14 : List Cut := [⟨8,6,false,(547093/1000000)⟩,
    ⟨9,10,true,(126007/250000)⟩,
    ⟨10,13,true,(86003/125000)⟩,
    ⟨11,10,false,(238801/250000)⟩,
    ⟨12,11,true,(582447/1000000)⟩,
    ⟨12,12,false,(756711/1000000)⟩,
    ⟨13,11,false,(426941/500000)⟩,
    ⟨13,12,true,(171483/500000)⟩]

def state14 : Box := [((28319/125000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((1503/12500),(44433/125000)),
    ((344097/500000),(1)),
    ((19863/125000),(547093/1000000)),
    ((9363/50000),(112973/250000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((126007/250000),(238801/250000)),
    ((582447/1000000),(426941/500000)),
    ((171483/500000),(756711/1000000)),
    ((86003/125000),(1))]

theorem refine14 : refineBox factors state13 cuts14 = some state14 := by decide +kernel

def cuts15 : List Cut := [⟨16,4,false,(355463/1000000)⟩]

def state15 : Box := [((28319/125000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((135501/250000),(393787/500000)),
    ((211421/500000),(288579/500000)),
    ((1503/12500),(355463/1000000)),
    ((344097/500000),(1)),
    ((19863/125000),(547093/1000000)),
    ((9363/50000),(112973/250000)),
    ((32549/40000),(1)),
    ((871/6250),(3741/10000)),
    ((126007/250000),(238801/250000)),
    ((582447/1000000),(426941/500000)),
    ((171483/500000),(756711/1000000)),
    ((86003/125000),(1))]

theorem refine15 : refineBox factors state14 cuts15 = some state15 := by decide +kernel

def final : Box := state15

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context4.given) : Box.Holds initial phys := by
  have hs := Context4.facts_hold S ht hgiven
  have hstart := S.coarse_box true false false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context3.given := by
    have hc : Context3.given.all (Context4.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage6Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context4.given) : Box.Holds final phys := by
  have hs := Context4.facts_hold S ht hgiven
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
  exact h16

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage7Coordinates
