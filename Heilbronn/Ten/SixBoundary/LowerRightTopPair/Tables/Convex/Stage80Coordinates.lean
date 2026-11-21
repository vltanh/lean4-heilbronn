module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Context26
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage79Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage79Areas

/-! The coordinate refinements of stage 80 in the convex BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage80Coordinates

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
    ((61123/500000),(214867/500000)),
    ((340039/1000000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((240269/500000),(971863/1000000)),
    ((590327/1000000),(860529/1000000)),
    ((423049/1000000),(30977/40000)),
    ((133697/200000),(1))]

theorem initial_eq : intersectBoxes (coarseBox true true false true) Stage79Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((-1),[6,13]),
    ((1),[0,6]),
    ((1),[7,12]),
    ((-1),[0,12]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,6,9)) (sg := false)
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
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[10,13]),
    ((-1),[2,13]),
    ((-1),[11,12]),
    ((1),[2,11]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[8,11]),
    ((1),[3,8]),
    ((1),[11]),
    ((1),[9,10]),
    ((-1),[9]),
    ((-1),[3,10]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,7,8)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[10,13]),
    ((-1),[3,10]),
    ((-1),[13]),
    ((-1),[11,12]),
    ((1),[11]),
    ((1),[3,12]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((1),[10,13]),
    ((-1),[10]),
    ((-1),[4,13]),
    ((-1),[11,12]),
    ((1),[4,11]),
    ((1),[12]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,8,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-22228099963/31250000000),[4,13]),
    ((-9740650037/31250000000),[2,13]),
    ((22228099963/31250000000),[12]),
    ((9740650037/31250000000),[2]),
    ((-1023/1000),[]),
    ((1023/1000),[3,4]),
    ((1023/1000),[13]),
    ((-1023/1000),[3,12])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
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

def factor7 : Polynomial := [((-29651906137/50000000000),[]),
    ((-21498093863/50000000000),[2]),
    ((29651906137/50000000000),[3,4]),
    ((-29651906137/50000000000),[2,3]),
    ((1023/1000),[2,11]),
    ((-1023/1000),[4,11]),
    ((1023/1000),[10])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have hbound : sgArea true (Bracket.eval W (2,3,8)) ≤ (21498093863/50000000000) := by
    let p : Polynomial := [((1),[11]),
    ((-1),[2,11]),
    ((-1),[3,10]),
    ((1),[2,3])]
    have hb := p.le_of_corners (by decide +kernel) initial.lower initial.upper phys (21498093863/50000000000)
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

def factor8 : Polynomial := [((-1),[4,13]),
    ((1),[0,4]),
    ((1),[12]),
    ((-1),[0,12]),
    ((-154123/500000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context26.given := by
    have hn : Context26.given.all (Context26.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage79Areas.bound50 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (0,4,9) false hs (by decide) (by decide +kernel)] at hv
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
    factor8]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context26.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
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
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨6,13,true,(72849/100000)⟩,
    ⟨7,10,true,(7641/15625)⟩,
    ⟨8,0,false,(145387/250000)⟩,
    ⟨8,12,true,(215261/500000)⟩,
    ⟨0,7,true,(349511/1000000)⟩,
    ⟨1,6,false,(52779/125000)⟩,
    ⟨2,10,true,(492653/1000000)⟩,
    ⟨4,11,true,(37223/62500)⟩]

def state0 : Box := [((33969/250000),(145387/250000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(52779/125000)),
    ((349511/1000000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((492653/1000000),(971863/1000000)),
    ((37223/62500),(860529/1000000)),
    ((215261/500000),(30977/40000)),
    ((72849/100000),(1))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨4,12,false,(38531/50000)⟩,
    ⟨5,11,false,(53733/62500)⟩,
    ⟨6,13,true,(18251/25000)⟩,
    ⟨8,0,false,(289447/500000)⟩,
    ⟨8,12,true,(86143/200000)⟩,
    ⟨0,7,true,(87703/250000)⟩,
    ⟨1,6,false,(210601/500000)⟩,
    ⟨2,10,true,(61739/125000)⟩]

def state1 : Box := [((33969/250000),(289447/500000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(210601/500000)),
    ((87703/250000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((61739/125000),(971863/1000000)),
    ((37223/62500),(53733/62500)),
    ((86143/200000),(38531/50000)),
    ((18251/25000),(1))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨3,10,false,(242829/250000)⟩,
    ⟨4,11,true,(298003/500000)⟩,
    ⟨4,12,false,(19243/25000)⟩,
    ⟨5,11,false,(429769/500000)⟩,
    ⟨6,13,true,(365203/500000)⟩,
    ⟨8,0,false,(289131/500000)⟩,
    ⟨8,12,true,(430761/1000000)⟩,
    ⟨0,7,true,(351121/1000000)⟩]

def state2 : Box := [((33969/250000),(289131/500000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(210601/500000)),
    ((351121/1000000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((61739/125000),(242829/250000)),
    ((298003/500000),(429769/500000)),
    ((430761/1000000),(19243/25000)),
    ((365203/500000),(1))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨1,6,false,(420957/1000000)⟩,
    ⟨2,10,true,(49421/100000)⟩,
    ⟨3,10,false,(485593/500000)⟩,
    ⟨4,11,true,(596111/1000000)⟩,
    ⟨4,12,false,(153901/200000)⟩,
    ⟨5,11,false,(214873/250000)⟩,
    ⟨6,13,true,(365247/500000)⟩,
    ⟨8,0,false,(578111/1000000)⟩]

def state3 : Box := [((33969/250000),(578111/1000000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(420957/1000000)),
    ((351121/1000000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((49421/100000),(485593/500000)),
    ((596111/1000000),(214873/250000)),
    ((430761/1000000),(153901/200000)),
    ((365247/500000),(1))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨8,12,true,(107693/250000)⟩,
    ⟨0,7,true,(70239/200000)⟩,
    ⟨1,6,false,(210449/500000)⟩,
    ⟨2,10,true,(494281/1000000)⟩,
    ⟨3,10,false,(194231/200000)⟩,
    ⟨4,11,true,(74517/125000)⟩,
    ⟨4,12,false,(769453/1000000)⟩,
    ⟨5,11,false,(859481/1000000)⟩]

def state4 : Box := [((33969/250000),(578111/1000000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(210449/500000)),
    ((70239/200000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((494281/1000000),(194231/200000)),
    ((74517/125000),(859481/1000000)),
    ((107693/250000),(769453/1000000)),
    ((365247/500000),(1))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨6,13,true,(146103/200000)⟩,
    ⟨8,0,false,(23123/40000)⟩,
    ⟨8,12,true,(215387/500000)⟩,
    ⟨0,7,true,(351213/1000000)⟩,
    ⟨1,6,false,(105221/250000)⟩,
    ⟨2,10,true,(247149/500000)⟩,
    ⟨3,10,false,(971147/1000000)⟩,
    ⟨4,11,true,(298071/500000)⟩]

def state5 : Box := [((33969/250000),(23123/40000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(105221/250000)),
    ((351213/1000000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((247149/500000),(971147/1000000)),
    ((298071/500000),(859481/1000000)),
    ((215387/500000),(769453/1000000)),
    ((146103/200000),(1))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨4,12,false,(769441/1000000)⟩,
    ⟨5,11,false,(429739/500000)⟩,
    ⟨6,13,true,(18263/25000)⟩,
    ⟨8,0,false,(289033/500000)⟩,
    ⟨8,12,true,(17231/40000)⟩]

def state6 : Box := [((33969/250000),(289033/500000)),
    ((107623/1000000),(32/125)),
    ((135501/250000),(198017/250000)),
    ((13027/31250),(18223/31250)),
    ((107623/1000000),(36207/100000)),
    ((684289/1000000),(1)),
    ((61123/500000),(105221/250000)),
    ((351213/1000000),(728249/1000000)),
    ((808203/1000000),(1)),
    ((33969/250000),(190039/500000)),
    ((247149/500000),(971147/1000000)),
    ((298071/500000),(429739/500000)),
    ((17231/40000),(769441/1000000)),
    ((18263/25000),(1))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def final : Box := state6

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context26.given) : Box.Holds initial phys := by
  have hs := Context26.facts_hold S ht hgiven
  have hstart := S.coarse_box true true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context26.given := by
    have hc : Context26.given.all (Context26.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage79Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds true (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context26.given) : Box.Holds final phys := by
  have hs := Context26.facts_hold S ht hgiven
  have h0 := initial_holds S ht hgiven
  have hf := factors_nonneg S ht h0 hs

  have h1 := refineBox_sound h0 hf refine0
  have h2 := refineBox_sound h1 hf refine1
  have h3 := refineBox_sound h2 hf refine2
  have h4 := refineBox_sound h3 hf refine3
  have h5 := refineBox_sound h4 hf refine4
  have h6 := refineBox_sound h5 hf refine5
  have h7 := refineBox_sound h6 hf refine6
  exact h7

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Convex.Stage80Coordinates
