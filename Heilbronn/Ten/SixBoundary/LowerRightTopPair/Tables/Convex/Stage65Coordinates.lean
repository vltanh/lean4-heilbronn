module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context21
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage64Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage64Areas

/-! The coordinate refinements of stage 65 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage65Coordinates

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
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(47297/100000)),
    ((142727/500000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((51901/100000),(971863/1000000)),
    ((564269/1000000),(860529/1000000)),
    ((321057/1000000),(30977/40000)),
    ((133697/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage64Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[6,11]),
    ((1),[0,6]),
    ((1),[7,10]),
    ((-1),[0,10]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context21.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context21.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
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
    (hs : AllHold (SFact.Holds W) Context21.facts) : 0 ≤ factor2.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context21.facts) : 0 ≤ factor3.eval phys := by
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
    (hs : AllHold (SFact.Holds W) Context21.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-22228099963/31250000000),[4,13]),
    ((-9740650037/31250000000),[2,13]),
    ((22228099963/31250000000),[12]),
    ((9740650037/31250000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context21.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,4)) ≤ (22228099963/31250000000) := by
    let p : Polynomial := [((1),[]),
    ((-1),[2]),
    ((-1),[3,4]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (22228099963/31250000000)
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

def factor6 : Polynomial := [((1),[10,13]),
    ((-1),[0,10]),
    ((-1),[11,12]),
    ((1),[0,12]),
    ((-310951/1000000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context21.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context21.given := by
    have hn : Context21.given.all (Context21.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage64Areas.bound70 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context21.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨5,13,true,(72849/100000)⟩,
    ⟨3,11,true,(141689/250000)⟩,
    ⟨3,12,false,(38531/50000)⟩,
    ⟨4,11,false,(53733/62500)⟩,
    ⟨4,12,true,(161141/500000)⟩,
    ⟨5,13,true,(18251/25000)⟩,
    ⟨6,10,true,(104109/200000)⟩,
    ⟨0,7,true,(142883/500000)⟩]

def state0 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(47297/100000)),
    ((142883/500000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((104109/200000),(971863/1000000)),
    ((141689/250000),(53733/62500)),
    ((161141/500000),(38531/50000)),
    ((18251/25000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨1,6,false,(236361/500000)⟩,
    ⟨2,10,false,(242829/250000)⟩,
    ⟨3,11,true,(35459/62500)⟩,
    ⟨3,12,false,(19243/25000)⟩,
    ⟨4,11,false,(429769/500000)⟩,
    ⟨4,12,true,(161287/500000)⟩,
    ⟨5,13,true,(365203/500000)⟩,
    ⟨6,10,true,(52091/100000)⟩]

def state1 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(236361/500000)),
    ((142883/500000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((52091/100000),(242829/250000)),
    ((35459/62500),(429769/500000)),
    ((161287/500000),(19243/25000)),
    ((365203/500000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨0,7,true,(11437/40000)⟩,
    ⟨1,6,false,(118149/250000)⟩,
    ⟨2,10,false,(485593/500000)⟩,
    ⟨3,11,true,(141871/250000)⟩,
    ⟨3,12,false,(153901/200000)⟩,
    ⟨4,11,false,(214873/250000)⟩,
    ⟨4,12,true,(322643/1000000)⟩,
    ⟨5,13,true,(365247/500000)⟩]

def state2 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(118149/250000)),
    ((11437/40000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((52091/100000),(485593/500000)),
    ((141871/250000),(214873/250000)),
    ((322643/1000000),(153901/200000)),
    ((365247/500000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨6,10,true,(520997/1000000)⟩,
    ⟨0,7,true,(142981/500000)⟩,
    ⟨1,6,false,(472567/1000000)⟩,
    ⟨2,10,false,(194231/200000)⟩,
    ⟨3,11,true,(283759/500000)⟩,
    ⟨3,12,false,(769453/1000000)⟩,
    ⟨4,11,false,(859481/1000000)⟩,
    ⟨4,12,true,(16133/50000)⟩]

def state3 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(472567/1000000)),
    ((142981/500000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((520997/1000000),(194231/200000)),
    ((283759/500000),(859481/1000000)),
    ((16133/50000),(769453/1000000)),
    ((365247/500000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,13,true,(146103/200000)⟩,
    ⟨6,10,true,(260509/500000)⟩,
    ⟨0,7,true,(71493/250000)⟩,
    ⟨1,6,false,(472559/1000000)⟩,
    ⟨2,10,false,(971147/1000000)⟩,
    ⟨3,11,true,(283763/500000)⟩,
    ⟨3,12,false,(769441/1000000)⟩,
    ⟨4,11,false,(429739/500000)⟩]

def state4 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(472559/1000000)),
    ((71493/250000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((260509/500000),(971147/1000000)),
    ((283763/500000),(429739/500000)),
    ((16133/50000),(769441/1000000)),
    ((146103/200000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨4,12,true,(40333/125000)⟩,
    ⟨5,13,true,(18263/25000)⟩,
    ⟨6,10,true,(521023/1000000)⟩]

def state5 : Box := [((33969/250000),(18223/31250)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(472559/1000000)),
    ((71493/250000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((521023/1000000),(971147/1000000)),
    ((283763/500000),(429739/500000)),
    ((40333/125000),(769441/1000000)),
    ((18263/25000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def final : Box := state5

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context21.given) : Box.Holds initial phys := by
  have hs := Context21.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context21.given := by
    have hc : Context21.given.all (Context21.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage64Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context21.given) : Box.Holds final phys := by
  have hs := Context21.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  exact h6

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage65Coordinates
