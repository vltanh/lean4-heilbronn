module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context1
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.RootCoordinates

/-! The coordinate refinements of stage 1 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage1Coordinates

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
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(74671/100000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((480329/1000000),(242989/250000)),
    ((564173/1000000),(10757/12500)),
    ((32101/100000),(30983/40000)),
    ((133611/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true false false false) RootCoordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1093/1000),[]),
    ((-1),[3,10])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context1.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context1.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context1.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context1.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context1.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context1.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨0,10,true,(480491/1000000)⟩,
    ⟨1,13,true,(668387/1000000)⟩,
    ⟨2,10,false,(242971/250000)⟩,
    ⟨3,11,true,(564247/1000000)⟩,
    ⟨3,12,false,(774459/1000000)⟩,
    ⟨4,11,false,(107567/125000)⟩,
    ⟨4,12,true,(160523/500000)⟩,
    ⟨0,10,true,(30033/62500)⟩]

def state0 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(74671/100000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((30033/62500),(242971/250000)),
    ((564247/1000000),(107567/125000)),
    ((160523/500000),(774459/1000000)),
    ((668387/1000000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨1,13,true,(334231/500000)⟩,
    ⟨2,10,false,(971867/1000000)⟩,
    ⟨3,11,true,(70533/125000)⟩,
    ⟨3,12,false,(24201/31250)⟩,
    ⟨4,11,false,(86053/100000)⟩,
    ⟨4,12,true,(160527/500000)⟩,
    ⟨0,10,true,(480537/1000000)⟩,
    ⟨1,13,true,(2089/3125)⟩]

def state1 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(74671/100000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((480537/1000000),(971867/1000000)),
    ((70533/125000),(86053/100000)),
    ((160527/500000),(24201/31250)),
    ((2089/3125),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨2,10,false,(971863/1000000)⟩,
    ⟨3,11,true,(141067/250000)⟩,
    ⟨3,12,false,(387213/500000)⟩,
    ⟨4,11,false,(860529/1000000)⟩,
    ⟨4,12,true,(10033/31250)⟩,
    ⟨0,10,true,(240269/500000)⟩,
    ⟨1,13,true,(167121/250000)⟩,
    ⟨3,11,true,(564269/1000000)⟩]

def state2 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(74671/100000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((240269/500000),(971863/1000000)),
    ((564269/1000000),(860529/1000000)),
    ((10033/31250),(387213/500000)),
    ((167121/250000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨3,12,false,(30977/40000)⟩,
    ⟨4,12,true,(321057/1000000)⟩,
    ⟨1,13,true,(133697/200000)⟩]

def state3 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((107623/1000000),(118289/200000)),
    ((33969/250000),(74671/100000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((240269/500000),(971863/1000000)),
    ((564269/1000000),(860529/1000000)),
    ((321057/1000000),(30977/40000)),
    ((133697/200000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def final : Box := state3

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context1.given) : Box.Holds initial phys := by
  have hs := Context1.facts_hold S ht hgiven
  have hstart := S.coarse_box true false false false ht (by intro h; cases h) (by intro h; cases h)
  have hs' : AllHold (SFact.Holds W) Context0.given := by
    have hc : Context0.given.all (Context1.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (RootCoordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context1.given) : Box.Holds final phys := by
  have hs := Context1.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  exact h4

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage1Coordinates
