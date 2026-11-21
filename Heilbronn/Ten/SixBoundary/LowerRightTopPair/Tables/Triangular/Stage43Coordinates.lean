module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage42Coordinates

/-! The coordinate refinements of stage 43 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Coordinates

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

def initial : Box := [((3197/25000),(311623/500000)),
    ((26659/250000),(349/1000)),
    ((135501/250000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((324991/500000),(1)),
    ((49909/250000),(508659/1000000)),
    ((278479/1000000),(129813/200000)),
    ((762403/1000000),(1)),
    ((3197/25000),(3029/6250)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(210161/250000)),
    ((156151/250000),(8959/10000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage42Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-279/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,8,9)) (sg := true)
    (ps := [6]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factors : List Polynomial := [factor0,
    factor1,
    factor2,
    factor3,
    factor4,
    factor5,
    factor6]

theorem factors_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : ∀ p ∈ factors, 0 ≤ p.eval phys := by
  simp only [factors,List.forall_mem_cons]
  exact ⟨factor0_nonneg S ht hbox hs,
    factor1_nonneg S ht hbox hs,
    factor2_nonneg S ht hbox hs,
    factor3_nonneg S ht hbox hs,
    factor4_nonneg S ht hbox hs,
    factor5_nonneg S ht hbox hs,
    factor6_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨1,6,true,(309509/1000000)⟩,
    ⟨2,12,false,(102763/125000)⟩,
    ⟨4,2,true,(557861/1000000)⟩,
    ⟨4,7,false,(517303/1000000)⟩,
    ⟨5,13,true,(127343/200000)⟩,
    ⟨6,9,false,(477357/1000000)⟩,
    ⟨0,0,false,(216241/500000)⟩,
    ⟨0,7,true,(15509/50000)⟩]

def state0 : Box := [((3197/25000),(216241/500000)),
    ((26659/250000),(349/1000)),
    ((557861/1000000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((324991/500000),(1)),
    ((309509/1000000),(508659/1000000)),
    ((15509/50000),(517303/1000000)),
    ((762403/1000000),(1)),
    ((3197/25000),(477357/1000000)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨1,6,true,(160393/500000)⟩,
    ⟨3,8,true,(48457/62500)⟩,
    ⟨4,2,true,(299923/500000)⟩,
    ⟨4,5,true,(685361/1000000)⟩,
    ⟨4,6,false,(30139/62500)⟩,
    ⟨4,7,false,(25189/50000)⟩,
    ⟨6,9,false,(56911/125000)⟩,
    ⟨0,0,false,(653/1600)⟩]

def state1 : Box := [((3197/25000),(653/1600)),
    ((26659/250000),(349/1000)),
    ((299923/500000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((685361/1000000),(1)),
    ((160393/500000),(30139/62500)),
    ((15509/50000),(25189/50000)),
    ((48457/62500),(1)),
    ((3197/25000),(56911/125000)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨0,7,true,(156717/500000)⟩,
    ⟨1,6,true,(40243/125000)⟩,
    ⟨3,8,true,(809489/1000000)⟩,
    ⟨4,2,true,(967/1600)⟩,
    ⟨4,5,true,(692211/1000000)⟩,
    ⟨4,6,false,(479511/1000000)⟩,
    ⟨4,7,false,(502391/1000000)⟩,
    ⟨6,9,false,(452627/1000000)⟩]

def state2 : Box := [((3197/25000),(653/1600)),
    ((26659/250000),(349/1000)),
    ((967/1600),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((692211/1000000),(1)),
    ((40243/125000),(479511/1000000)),
    ((156717/500000),(502391/1000000)),
    ((809489/1000000),(1)),
    ((3197/25000),(452627/1000000)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨0,0,false,(203031/500000)⟩,
    ⟨0,7,true,(39221/125000)⟩,
    ⟨1,1,false,(87237/250000)⟩,
    ⟨1,6,true,(322063/1000000)⟩,
    ⟨3,8,true,(101647/125000)⟩,
    ⟨4,2,true,(604843/1000000)⟩,
    ⟨4,5,true,(692917/1000000)⟩,
    ⟨4,6,false,(7488/15625)⟩]

def state3 : Box := [((3197/25000),(203031/500000)),
    ((26659/250000),(87237/250000)),
    ((604843/1000000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((692917/1000000),(1)),
    ((322063/1000000),(7488/15625)),
    ((39221/125000),(502391/1000000)),
    ((101647/125000),(1)),
    ((3197/25000),(452627/1000000)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨4,7,false,(62781/125000)⟩,
    ⟨6,9,false,(452349/1000000)⟩,
    ⟨0,0,false,(405849/1000000)⟩,
    ⟨0,7,true,(156901/500000)⟩,
    ⟨1,1,false,(174257/500000)⟩,
    ⟨1,6,true,(12883/40000)⟩,
    ⟨3,8,true,(813557/1000000)⟩,
    ⟨4,2,true,(604891/1000000)⟩]

def state4 : Box := [((3197/25000),(405849/1000000)),
    ((26659/250000),(174257/500000)),
    ((604891/1000000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((692917/1000000),(1)),
    ((12883/40000),(7488/15625)),
    ((156901/500000),(62781/125000)),
    ((813557/1000000),(1)),
    ((3197/25000),(452349/1000000)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def cuts5 : List Cut := [⟨4,5,true,(173247/250000)⟩,
    ⟨4,6,false,(119801/250000)⟩,
    ⟨4,7,false,(251117/500000)⟩,
    ⟨6,9,false,(2827/6250)⟩,
    ⟨0,0,false,(405829/1000000)⟩,
    ⟨0,7,true,(156903/500000)⟩,
    ⟨1,1,false,(348471/1000000)⟩,
    ⟨1,6,true,(80519/250000)⟩]

def state5 : Box := [((3197/25000),(405829/1000000)),
    ((26659/250000),(348471/1000000)),
    ((604891/1000000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((173247/250000),(1)),
    ((80519/250000),(119801/250000)),
    ((156903/500000),(251117/500000)),
    ((813557/1000000),(1)),
    ((3197/25000),(2827/6250)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem refine5 : refineBox factors state4 cuts5 = some state5 := by decide +kernel

def cuts6 : List Cut := [⟨3,8,true,(203399/250000)⟩,
    ⟨4,2,true,(120979/200000)⟩,
    ⟨4,5,true,(173249/250000)⟩,
    ⟨4,6,false,(479201/1000000)⟩,
    ⟨4,7,false,(502233/1000000)⟩,
    ⟨6,9,false,(226159/500000)⟩]

def state6 : Box := [((3197/25000),(405829/1000000)),
    ((26659/250000),(348471/1000000)),
    ((120979/200000),(6671/8000)),
    ((416403/1000000),(343849/500000)),
    ((26659/250000),(381801/1000000)),
    ((173249/250000),(1)),
    ((80519/250000),(479201/1000000)),
    ((156903/500000),(502233/1000000)),
    ((203399/250000),(1)),
    ((3197/25000),(226159/500000)),
    ((399743/500000),(1)),
    ((145741/200000),(1)),
    ((425347/1000000),(102763/125000)),
    ((127343/200000),(8959/10000))]

theorem refine6 : refineBox factors state5 cuts6 = some state6 := by decide +kernel

def final : Box := state6

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context15.given := by
    have hc : Context15.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage42Coordinates.final_holds S ht hs')
  exact initial_eq ▸ hstart

theorem final_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds final phys := by
  have hs := Context16.facts_hold S ht hgiven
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

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage43Coordinates
