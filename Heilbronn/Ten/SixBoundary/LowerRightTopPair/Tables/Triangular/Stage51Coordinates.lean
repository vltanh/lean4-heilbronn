module

public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.TopWeights
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.EndpointSupport
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.QuadRelations
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Context16
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Coordinates
public import Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage50Areas

/-! The coordinate refinements of stage 51 in the triangular BRTT table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage51Coordinates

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

def initial : Box := [((129811/1000000),(388601/1000000)),
    ((6723/62500),(331511/1000000)),
    ((611517/1000000),(823993/1000000)),
    ((208419/500000),(658199/1000000)),
    ((6723/62500),(46331/125000)),
    ((706099/1000000),(124297/125000)),
    ((323811/1000000),(234409/500000)),
    ((315753/1000000),(61343/125000)),
    ((207357/250000),(1)),
    ((129811/1000000),(418807/1000000)),
    ((400209/500000),(1)),
    ((758639/1000000),(1)),
    ((426517/1000000),(763179/1000000)),
    ((337899/500000),(895791/1000000))]

theorem initial_eq : intersectBoxes (coarseBox false true false true) Stage50Coordinates.final = initial := by decide +kernel

def factor0 : Polynomial := [((1),[1,5]),
    ((-1),[0,1]),
    ((-93/1000),[])]

theorem factor0_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor0.eval phys := by
  norm_num [factor0,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,1,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor1 : Polynomial := [((1),[7]),
    ((-1),[0]),
    ((-1),[3,6]),
    ((1),[0,6]),
    ((-93/1000),[])]

theorem factor1_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor1.eval phys := by
  norm_num [factor1,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,3,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor2 : Polynomial := [((1),[4,5]),
    ((-1),[0,4]),
    ((-93/1000),[])]

theorem factor2_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor2.eval phys := by
  norm_num [factor2,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (0,4,5)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor3 : Polynomial := [((-1),[4,11]),
    ((1),[1,11]),
    ((1),[10]),
    ((-1),[1]),
    ((-13857/20000),[])]

theorem factor3_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor3.eval phys := by
  norm_num [factor3,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,4,8)) (sg := false)
    (ps := [6,
    9]) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor4 : Polynomial := [((1),[6,13]),
    ((-1),[1,13]),
    ((-1),[7,12]),
    ((1),[1,7]),
    ((-93/1000),[])]

theorem factor4_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor4.eval phys := by
  norm_num [factor4,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (1,6,9)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor5 : Polynomial := [((-1),[9]),
    ((1),[2,9]),
    ((1),[3,8]),
    ((-1),[2,3]),
    ((-93/1000),[])]

theorem factor5_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor5.eval phys := by
  norm_num [factor5,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,3,7)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor6 : Polynomial := [((-1),[2,7]),
    ((-1),[5,6]),
    ((1),[2,5]),
    ((-93/1000),[])]

theorem factor6_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor6.eval phys := by
  norm_num [factor6,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (2,5,6)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor7 : Polynomial := [((-1),[4,13]),
    ((1),[3,4]),
    ((1),[13]),
    ((1),[12]),
    ((-1093/1000),[]),
    ((-1),[3,12])]

theorem factor7_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor7.eval phys := by
  norm_num [factor7,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (3,4,9)) (sg := false)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor8 : Polynomial := [((-1),[4,11]),
    ((-1),[5,10]),
    ((1),[4,5]),
    ((1),[10]),
    ((-93/1000),[])]

theorem factor8_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor8.eval phys := by
  norm_num [factor8,IntervalCertificate.Polynomial.eval,physical]
  have ht' := S.domain.triangle_checked hs (t := (4,5,8)) (sg := true)
    (ps := []) (by decide +kernel)
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea,triangleCost,σ] at ht'
  nlinarith only [ht']

def factor9 : Polynomial := [((1),[3]),
    ((-1),[9]),
    ((-1),[2,3]),
    ((1),[2,9]),
    ((-93/1000),[])]

theorem factor9_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor9.eval phys := by
  norm_num [factor9,IntervalCertificate.Polynomial.eval,physical]
  nlinarith only [S.right_factors.2.2.2]

def factor10 : Polynomial := [((1),[10,13]),
    ((-1),[1,13]),
    ((-1),[11,12]),
    ((1),[1,11]),
    ((-302071/1000000),[])]

theorem factor10_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor10.eval phys := by
  norm_num [factor10,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage50Areas.bound518 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)] at hv
  norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hv
  nlinarith only [hv]

def factor11 : Polynomial := [((-1),[4,11]),
    ((1),[3,4]),
    ((1),[11]),
    ((1),[10]),
    ((-1305041/1000000),[]),
    ((-1),[3,10])]

theorem factor11_nonneg (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hbox : Box.Holds initial phys)
    (hs : AllHold (SFact.Holds W) Context16.facts) : 0 ≤ factor11.eval phys := by
  norm_num [factor11,IntervalCertificate.Polynomial.eval,physical]
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hn : Context16.given.all (Context16.facts.contains) = true := by decide +kernel
    exact fun fact hf => hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hn _ hf))
  have hv := Stage50Areas.bound570 S ht hs'
  simp [Endpoint.Holds] at hv
  rw [← signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)] at hv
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
    factor11]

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
    factor7_nonneg S ht hbox hs,
    factor8_nonneg S ht hbox hs,
    factor9_nonneg S ht hbox hs,
    factor10_nonneg S ht hbox hs,
    factor11_nonneg S ht hbox hs,
    List.forall_mem_nil _⟩

def cuts0 : List Cut := [⟨10,12,false,(381583/500000)⟩,
    ⟨11,3,false,(41137/62500)⟩,
    ⟨11,11,true,(379323/500000)⟩,
    ⟨3,4,false,(74129/200000)⟩,
    ⟨5,2,false,(823991/1000000)⟩,
    ⟨5,8,true,(829431/1000000)⟩,
    ⟨5,9,false,(1047/2500)⟩,
    ⟨6,5,true,(706101/1000000)⟩]

def state0 : Box := [((129811/1000000),(388601/1000000)),
    ((6723/62500),(331511/1000000)),
    ((611517/1000000),(823991/1000000)),
    ((208419/500000),(41137/62500)),
    ((6723/62500),(74129/200000)),
    ((706101/1000000),(124297/125000)),
    ((323811/1000000),(234409/500000)),
    ((315753/1000000),(61343/125000)),
    ((829431/1000000),(1)),
    ((129811/1000000),(1047/2500)),
    ((400209/500000),(1)),
    ((379323/500000),(1)),
    ((426517/1000000),(381583/500000)),
    ((337899/500000),(895791/1000000))]

theorem refine0 : refineBox factors initial cuts0 = some state0 := by decide +kernel

def cuts1 : List Cut := [⟨6,6,false,(29301/62500)⟩,
    ⟨6,7,false,(245371/500000)⟩,
    ⟨7,13,true,(675807/1000000)⟩,
    ⟨8,5,false,(99437/100000)⟩,
    ⟨10,12,false,(19079/25000)⟩,
    ⟨0,1,true,(107569/1000000)⟩,
    ⟨1,0,false,(194299/500000)⟩,
    ⟨2,4,true,(107569/1000000)⟩]

def state1 : Box := [((129811/1000000),(194299/500000)),
    ((107569/1000000),(331511/1000000)),
    ((611517/1000000),(823991/1000000)),
    ((208419/500000),(41137/62500)),
    ((107569/1000000),(74129/200000)),
    ((706101/1000000),(99437/100000)),
    ((323811/1000000),(29301/62500)),
    ((315753/1000000),(245371/500000)),
    ((829431/1000000),(1)),
    ((129811/1000000),(1047/2500)),
    ((400209/500000),(1)),
    ((379323/500000),(1)),
    ((426517/1000000),(19079/25000)),
    ((675807/1000000),(895791/1000000))]

theorem refine1 : refineBox factors state0 cuts1 = some state1 := by decide +kernel

def cuts2 : List Cut := [⟨3,10,true,(800419/1000000)⟩,
    ⟨4,1,false,(82877/250000)⟩,
    ⟨4,6,true,(80953/250000)⟩,
    ⟨6,2,true,(611521/1000000)⟩,
    ⟨6,5,true,(353051/500000)⟩,
    ⟨6,6,false,(234407/500000)⟩,
    ⟨6,7,false,(245369/500000)⟩,
    ⟨7,12,true,(213259/500000)⟩]

def state2 : Box := [((129811/1000000),(194299/500000)),
    ((107569/1000000),(82877/250000)),
    ((611521/1000000),(823991/1000000)),
    ((208419/500000),(41137/62500)),
    ((107569/1000000),(74129/200000)),
    ((353051/500000),(99437/100000)),
    ((80953/250000),(234407/500000)),
    ((315753/1000000),(245369/500000)),
    ((829431/1000000),(1)),
    ((129811/1000000),(1047/2500)),
    ((800419/1000000),(1)),
    ((379323/500000),(1)),
    ((213259/500000),(19079/25000)),
    ((675807/1000000),(895791/1000000))]

theorem refine2 : refineBox factors state1 cuts2 = some state2 := by decide +kernel

def cuts3 : List Cut := [⟨7,13,true,(675811/1000000)⟩,
    ⟨9,9,false,(418797/1000000)⟩,
    ⟨10,12,false,(763159/1000000)⟩,
    ⟨11,3,false,(658191/1000000)⟩,
    ⟨11,11,true,(758647/1000000)⟩,
    ⟨1,0,false,(24287/62500)⟩,
    ⟨3,4,false,(92661/250000)⟩,
    ⟨4,1,false,(66301/200000)⟩]

def state3 : Box := [((129811/1000000),(24287/62500)),
    ((107569/1000000),(66301/200000)),
    ((611521/1000000),(823991/1000000)),
    ((208419/500000),(658191/1000000)),
    ((107569/1000000),(92661/250000)),
    ((353051/500000),(99437/100000)),
    ((80953/250000),(234407/500000)),
    ((315753/1000000),(245369/500000)),
    ((829431/1000000),(1)),
    ((129811/1000000),(418797/1000000)),
    ((800419/1000000),(1)),
    ((758647/1000000),(1)),
    ((213259/500000),(763159/1000000)),
    ((675811/1000000),(895791/1000000))]

theorem refine3 : refineBox factors state2 cuts3 = some state3 := by decide +kernel

def cuts4 : List Cut := [⟨5,8,true,(414717/500000)⟩,
    ⟨5,9,false,(104699/250000)⟩,
    ⟨7,13,true,(168953/250000)⟩,
    ⟨8,5,false,(994369/1000000)⟩,
    ⟨6,2,true,(305761/500000)⟩,
    ⟨6,7,false,(490737/1000000)⟩,
    ⟨1,0,false,(38859/100000)⟩,
    ⟨5,8,true,(165887/200000)⟩]

def state4 : Box := [((129811/1000000),(38859/100000)),
    ((107569/1000000),(66301/200000)),
    ((305761/500000),(823991/1000000)),
    ((208419/500000),(658191/1000000)),
    ((107569/1000000),(92661/250000)),
    ((353051/500000),(994369/1000000)),
    ((80953/250000),(234407/500000)),
    ((315753/1000000),(490737/1000000)),
    ((165887/200000),(1)),
    ((129811/1000000),(104699/250000)),
    ((800419/1000000),(1)),
    ((758647/1000000),(1)),
    ((213259/500000),(763159/1000000)),
    ((168953/250000),(895791/1000000))]

theorem refine4 : refineBox factors state3 cuts4 = some state4 := by decide +kernel

def final : Box := state4

theorem initial_holds (S : Setting a h b c e f X)
    (ht : OrientHolds false (sarea (f,1) (X 2) (X 3)))
    (hgiven : AllHold (SFact.Holds W) Context16.given) : Box.Holds initial phys := by
  have hs := Context16.facts_hold S ht hgiven
  have hstart := S.coarse_box false true false true ht (by intro h; cases h) (fun _ => ⟨Bracket.read_sound hs (b := (0,2,6)) (sg := true) (by decide +kernel),
      Bracket.read_sound hs (b := (5,1,6)) (sg := true) (by decide +kernel)⟩)
  have hs' : AllHold (SFact.Holds W) Context16.given := by
    have hc : Context16.given.all (Context16.given.contains) = true := by decide +kernel
    exact fun sf hsf => hgiven sf (List.contains_iff_mem.mp (List.all_eq_true.mp hc sf hsf))
  have hstart := intersectBoxes_sound hstart (Stage50Coordinates.final_holds S ht hs')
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
  exact h5

end Heilbronn.Ten.SixBoundary.LowerRightTopPair.Tables.Triangular.Stage51Coordinates
