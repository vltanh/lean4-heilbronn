module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFS
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRFSBoundsRpmmpp

/-! The scalar contradiction of the CR/FS route Rpmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmppmm

open Cover SignTrace IntervalCertificate
open Heilbronn.Ten.SixBoundary.UpperPairSidePair (cost_seed cap_seed equation_clause signed_clause quad_cost_clause)
open Heilbronn.Ten.SixBoundary.UpperPairSidePair.ScalarTrace
open Heilbronn.Ten.SixBoundary.UpperSidePairTop (coords unsigned_le_of_corners)
open Heilbronn.Ten.OneCorner.LowerCentralSidePair (Relation SignedPoly Endpoint areaIndex areaVars signed_areaVars_index polarity
  BaryTest scalarBox scalarBox_sound)
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open Nine.QuadrilateralHull (quadArea)
open OneCorner.CentralPairThreeCaps (Combination)
open TwoLowerSide (vertices physical vertexTest_sound triangleTests_sound)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

open UpperSigns.CR_FS (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (8,9,6) true, Bracket.fact (8,9,7) false, Bracket.fact (6,9,4) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,0) false, Bracket.fact (7,2,9) false, Bracket.fact (6,2,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (3,7,5) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (2,7,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (3,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (3,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,6) false hCFP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-44769114599/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-81705190163/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((4476194037/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((15683419879/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-39248556243/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,7) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((876730309/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,6) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-20411481839/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-28511831401/1100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  let tb16 := (Bracket.fact (6,8,0) false) :: (Bracket.fact (7,2,9) false) :: (Bracket.fact (6,2,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 3, false, false⟩, ⟨6, .central true, .hull 2, .hull 4, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central false, .hull 3, .hull 4, false, false⟩, ⟨6, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,2) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (8,9,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 6) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 6)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,7) false
    exact h
  let tb20 := (Bracket.fact (8,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (8,9,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 6) (V 3) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 6 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,9,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (8,9,6) true
    change 0 < sarea (W 8) (W 9) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (8,9,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨569, false, (64111543979837/125500000000000)⟩, ⟨156, false, (74663236358377/125500000000000)⟩, ⟨459, false, (233646000967/500000000000)⟩, ⟨145, false, (69936079879/125000000000)⟩, ⟨389, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (4699/6250)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨128, false, (9230738727537/11000000000000)⟩, ⟨258, false, (826210686357/1000000000000)⟩, ⟨249, false, (876463/1000000)⟩, ⟨235, false, (4699/6250)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨78, false, (150524372077/200000000000)⟩, ⟨19, false, (342426154671/1000000000000)⟩, ⟨18, false, (752623/1000000)⟩, ⟨59, false, (2058899743/3125000000)⟩, ⟨58, false, (17526227019/20000000000)⟩, ⟨15, false, (658828863871/1000000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨47, false, (684075841519/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨36, false, (27680149058413/50200000000000)⟩, ⟨13, false, (658828863871/1000000000000)⟩, ⟨35, false, (875377/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨358, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (55063920121/125000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (12587474799/62500000000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (86893641139/500000000000)⟩, ⟨24, true, (160839382139/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (64111543979837/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((64111543979837/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (74663236358377/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((74663236358377/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (233646000967/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((233646000967/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (69936079879/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((69936079879/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (4699/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((4699/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (47019/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((47019/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (47019/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((47019/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (876463/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((876463/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9230738727537/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9230738727537/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (826210686357/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((826210686357/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876463/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876463/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (4699/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((4699/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (175262676463/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((175262676463/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (150524372077/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((150524372077/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,9) false (342426154671/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((342426154671/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (752623/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((752623/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,9) true (2058899743/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((2058899743/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (17526227019/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((17526227019/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (658828863871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((658828863871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (839160617861/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((839160617861/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) true (684075841519/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 7 true
              [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((684075841519/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (752623/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((752623/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,6) true (27680149058413/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 6 true
              [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6])] ((27680149058413/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (658828863871/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((658828863871/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (875377/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((875377/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (52981/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-52981/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (55063920121/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-55063920121/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (12587474799/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-12587474799/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (52981/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-52981/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (28302476807/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-28302476807/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (86893641139/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-86893641139/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (160839382139/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-160839382139/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 6
def clause : Clause := [[(1,[45]), (-1,[46]), (-1,[456]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,5) 6
def clause : Clause := [[(1,[345]), (-1,[346]), (-1,[456]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (3,5,8) 6
def clause : Clause := [[(1,[358]), (-1,[356]), (-1,[568]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,6⟩
def clause : Clause := [[(-1,[34, 356]), (-1,[35, 346]), (1,[36, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [[(-1,[34, 468]), (-1,[46, 348]), (1,[48, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (1,[15, 357]), (-1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,6,9⟩
def clause : Clause := [[(-1,[35, 569]), (1,[56, 359]), (-1,[59, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,4,5,6,9⟩
def clause : Clause := [[(-1,[458, 689]), (-1,[468, 589]), (1,[489, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 3 5 1 6
def clause : Clause := [[(-1,[135, 46]), (-1,[156, 34]), (1,[136, 45]), (-1,[356, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 5 6 9
def clause : Clause := [[(-1,[356, 49]), (-1,[569, 34]), (1,[369, 45]), (-1,[359, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 3 6 7 8
def clause : Clause := [[(-1,[367, 48]), (-1,[678, 34]), (-1,[378, 46]), (1,[368, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 5 6 8 9
def clause : Clause := [[(1,[568, 49]), (-1,[689, 45]), (-1,[589, 46]), (-1,[569, 48])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 5 0 4 1 6
def clause : Clause := [[(-1,[14, 356]), (-1,[146, 35]), (1,[16, 345]), (-1,[46, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(-1,[46, 358]), (-1,[468, 35]), (1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(1,[67, 358]), (-1,[678, 35]), (-1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 5 0 6 8 9
def clause : Clause := [[(-1,[68, 359]), (-1,[689, 35]), (-1,[89, 356]), (1,[69, 358])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 5 1 7 8 9
def clause : Clause := [[(1,[178, 359]), (-1,[789, 135]), (-1,[189, 357]), (-1,[179, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 6 0 3 5 8
def clause : Clause := [[(-1,[35, 468]), (-1,[358, 46]), (1,[58, 346]), (-1,[38, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 1 0 6 7 9
def clause : Clause := [[(-1,[67, 159]), (-1,[679, 15]), (1,[79, 156]), (-1,[69, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 9 0 5 1 7
def clause : Clause := [[(-1,[15, 679]), (-1,[157, 69]), (1,[17, 569]), (-1,[57, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 3 4 5 8
def clause : Clause := [[(-1,[345, 689]), (-1,[458, 369]), (1,[358, 469]), (-1,[348, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 7 9 0 3 5 6
def clause : Clause := [[(-1,[35, 679]), (-1,[356, 79]), (1,[56, 379]), (-1,[36, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 8 9 3 4 5 6
def clause : Clause := [[(-1,[345, 689]), (1,[456, 389]), (-1,[356, 489]), (-1,[346, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,6)
def clause : Clause := [[(1,[45]), (-1,[56]), (-1,[46]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,5,7,9)
def clause : Clause := [[(-1,[57]), (-1,[79]), (1,[59]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (3,4,5,6)
def clause : Clause := [[(1,[345]), (-1,[356]), (-1,[346]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,6,8,9)
def clause : Clause := [[(-1,[368]), (1,[389]), (-1,[369]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.supportPent (6,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,1,9,7,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (8,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (9,6,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,7,8) 6
def clause : Clause := [[(1,[378]), (-1,[367]), (-1,[678]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,8,9) 7
def clause : Clause := [[(1,[589]), (-1,[578]), (-1,[789]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(-1,[35, 156]), (-1,[15, 356]), (1,[56, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,4,1,7⟩
def clause : Clause := [[(-1,[45, 157]), (1,[15, 457]), (-1,[57, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨7,0,5,1,8⟩
def clause : Clause := [[(-1,[57, 178]), (1,[17, 578]), (-1,[78, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 5 1 7 8 9
def clause : Clause := [[(1,[178, 59]), (-1,[789, 15]), (-1,[189, 57]), (-1,[179, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(1,[467, 358]), (-1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 3 5 4 6 8 9
def clause : Clause := [[(-1,[468, 359]), (-1,[689, 345]), (-1,[489, 356]), (1,[469, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 5 1 3 6 7 9
def clause : Clause := [[(-1,[367, 159]), (-1,[679, 135]), (1,[379, 156]), (-1,[369, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 6 9 0 2 3 8
def clause : Clause := [[(-1,[23, 689]), (-1,[238, 69]), (1,[38, 269]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.affine (3,5,6,8)
def clause : Clause := [[(-1,[356]), (-1,[368]), (1,[358]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (3,8,4,6,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨0,2,3,7,8⟩
def clause : Clause := [[(-1,[23, 78]), (-1,[27, 38]), (1,[28, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,3,4,1,6⟩
def clause : Clause := [[(-1,[34, 16]), (-1,[13, 46]), (1,[36, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨4,0,3,6,9⟩
def clause : Clause := [[(-1,[34, 469]), (-1,[46, 349]), (1,[49, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(-1,[345, 157]), (1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,0,5,8,9⟩
def clause : Clause := [[(-1,[56, 689]), (-1,[68, 569]), (1,[69, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 0 4 1 7 8 9
def clause : Clause := [[(1,[178, 49]), (-1,[789, 14]), (-1,[189, 47]), (-1,[179, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 1 7 0 3 5 6
def clause : Clause := [[(-1,[35, 167]), (-1,[356, 17]), (1,[56, 137]), (-1,[36, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def terms : SignedPoly := earSupportTerms (0,9,5,6,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C84

namespace C85
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,8,9) 6
def clause : Clause := [[(1,[389]), (-1,[368]), (-1,[689]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨0,2,3,8,9⟩
def clause : Clause := [[(-1,[23, 89]), (1,[28, 39]), (-1,[29, 38])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨1,0,3,6,9⟩
def clause : Clause := [[(-1,[13, 169]), (1,[16, 139]), (-1,[19, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,1,7,9⟩
def clause : Clause := [[(-1,[16, 679]), (-1,[67, 169]), (1,[69, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨8,0,2,3,9⟩
def clause : Clause := [[(-1,[28, 389]), (1,[38, 289]), (-1,[89, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 0 6 1 7 8 9
def clause : Clause := [[(1,[178, 69]), (-1,[789, 16]), (-1,[189, 67]), (-1,[179, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 6 0 3 8 9
def clause : Clause := [[(-1,[38, 469]), (-1,[389, 46]), (1,[89, 346]), (-1,[39, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 5 1 0 3 6 9
def clause : Clause := [[(-1,[36, 159]), (-1,[369, 15]), (1,[69, 135]), (-1,[39, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 6 0 3 4 1
def clause : Clause := [[(-1,[34, 156]), (1,[134, 56]), (-1,[14, 356]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(-1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,1,6,9)
def clause : Clause := [[(1,[16]), (-1,[69]), (-1,[19]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.fan (5,6,9) 7
def clause : Clause := [[(1,[569]), (-1,[567]), (-1,[679]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,3,5,1⟩
def clause : Clause := [[(-1,[36, 156]), (1,[56, 136]), (-1,[16, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,0,3,5,9⟩
def clause : Clause := [[(-1,[36, 569]), (1,[56, 369]), (-1,[69, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,0,4,8,9⟩
def clause : Clause := [[(-1,[46, 689]), (1,[68, 469]), (-1,[69, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨9,0,3,5,6⟩
def clause : Clause := [[(-1,[39, 569]), (-1,[59, 369]), (1,[69, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨9,0,4,1,8⟩
def clause : Clause := [[(1,[49, 189]), (-1,[19, 489]), (-1,[89, 149])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 5 3 1 7 9
def clause : Clause := [[(1,[137, 59]), (-1,[179, 35]), (-1,[379, 15]), (-1,[139, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 5 0 4 6 9
def clause : Clause := [[(-1,[46, 359]), (-1,[469, 35]), (1,[69, 345]), (-1,[49, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 1 0 5 6 9
def clause : Clause := [[(-1,[56, 139]), (-1,[569, 13]), (1,[69, 135]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 3 8 0 4 6 9
def clause : Clause := [[(-1,[46, 389]), (-1,[469, 38]), (-1,[69, 348]), (1,[49, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 1 9 3 5 6 8
def clause : Clause := [[(-1,[356, 189]), (-1,[568, 139]), (-1,[368, 159]), (1,[358, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by simpa [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C46.terms (by
      have h := p.upper_area.2
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,6,0) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C72.terms (by
      have h := p.upper_area.1
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 9 5 6 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,9,5) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,9,5) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,6,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,6,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 68, 47], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 1, [24, 69, 46], ⟨16, false, (566623/1000000)⟩⟩, ⟨.polynomial 2, [22, 66, 43], ⟨17, false, (472829/1000000)⟩⟩, ⟨.polynomial 3, [11, 56, 50], ⟨346, false, (28419/100000)⟩⟩, ⟨.polynomial 4, [11, 57, 54], ⟨568, false, (28419/100000)⟩⟩, ⟨.polynomial 5, [84, 57, 77, 64, 18], ⟨38, true, (50023/500000)⟩⟩, ⟨.polynomial 6, [79, 59, 78, 62, 14], ⟨36, true, (40193/250000)⟩⟩, ⟨.polynomial 7, [80, 50, 75, 62, 3], ⟨48, true, (30763/250000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (30763/250000)⟩, ⟨36, true, (40193/250000)⟩, ⟨38, true, (50023/500000)⟩, ⟨568, false, (28419/100000)⟩, ⟨346, false, (28419/100000)⟩, ⟨17, false, (472829/1000000)⟩, ⟨16, false, (566623/1000000)⟩, ⟨56, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 54, 63, 56, 16], ⟨148, true, (142313/1000000)⟩⟩, ⟨.polynomial 9, [81, 50, 73, 63, 29], ⟨357, true, (5983/40000)⟩⟩, ⟨.polynomial 10, [82, 48, 73, 63, 16], ⟨56, true, (115559/500000)⟩⟩, ⟨.polynomial 10, [83, 49, 74, 64, 10], ⟨359, true, (344769/1000000)⟩⟩, ⟨.polynomial 11, [69, 53, 66, 56, 15], ⟨137, true, (161289/1000000)⟩⟩, ⟨.polynomial 12, [59, 42, 56, 48, 8], ⟨489, true, (24347/200000)⟩⟩, ⟨.polynomial 13, [68, 82, 56, 87, 67, 83, 38], ⟨136, true, (223453/1000000)⟩⟩, ⟨.polynomial 14, [68, 82, 54, 88, 5, 83, 39], ⟨367, true, (95911/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (95911/1000000)⟩, ⟨136, true, (223453/1000000)⟩, ⟨489, true, (24347/200000)⟩, ⟨137, true, (161289/1000000)⟩, ⟨359, true, (344769/1000000)⟩, ⟨56, true, (115559/500000)⟩, ⟨357, true, (5983/40000)⟩, ⟨148, true, (142313/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [69, 82, 54, 89, 4, 84, 40], ⟨369, true, (198513/1000000)⟩⟩, ⟨.polynomial 16, [1, 9, 48, 90, 66, 85, 39], ⟨368, true, (93659/1000000)⟩⟩, ⟨.polynomial 17, [47, 88, 53, 86, 56, 10, 39], ⟨568, true, (3211/31250)⟩⟩, ⟨.polynomial 18, [88, 72, 64, 91, 87, 73, 27], ⟨16, true, (4137/15625)⟩⟩, ⟨.polynomial 19, [88, 72, 63, 92, 12, 73, 28], ⟨68, true, (36863/200000)⟩⟩, ⟨.polynomial 20, [52, 93, 82, 74, 0, 11, 28], ⟨67, true, (21861/100000)⟩⟩, ⟨.polynomial 21, [1, 10, 51, 94, 82, 75, 29], ⟨69, true, (147563/500000)⟩⟩, ⟨.polynomial 22, [51, 77, 55, 13, 56, 75, 29], ⟨178, true, (29637/250000)⟩⟩]
def state2 : List Endpoint := [⟨178, true, (29637/250000)⟩, ⟨69, true, (147563/500000)⟩, ⟨67, true, (21861/100000)⟩, ⟨68, true, (36863/200000)⟩, ⟨16, true, (4137/15625)⟩, ⟨568, true, (3211/31250)⟩, ⟨368, true, (93659/1000000)⟩, ⟨369, true, (198513/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [96, 67, 76, 92, 18, 71, 43], ⟨346, true, (96453/1000000)⟩⟩, ⟨.polynomial 24, [3, 65, 55, 90, 2, 66, 26], ⟨79, true, (61961/500000)⟩⟩, ⟨.polynomial 25, [91, 56, 67, 3, 90, 60, 26], ⟨17, true, (2429/20000)⟩⟩, ⟨.polynomial 26, [85, 56, 73, 10, 82, 65, 34], ⟨469, true, (2338/15625)⟩⟩, ⟨.polynomial 27, [100, 58, 81, 2, 21, 64, 27], ⟨379, true, (30059/200000)⟩⟩, ⟨.polynomial 28, [87, 58, 82, 15, 4, 64, 33], ⟨456, true, (23253/250000)⟩⟩, ⟨.polynomial 29, [98, 19, 0], ⟨45, true, (41713/100000)⟩⟩, ⟨.polynomial 30, [99, 11, 76], ⟨14, true, (28173/62500)⟩⟩]
def state3 : List Endpoint := [⟨14, true, (28173/62500)⟩, ⟨45, true, (41713/100000)⟩, ⟨456, true, (23253/250000)⟩, ⟨379, true, (30059/200000)⟩, ⟨469, true, (2338/15625)⟩, ⟨17, true, (2429/20000)⟩, ⟨79, true, (61961/500000)⟩, ⟨346, true, (96453/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [96, 5, 73], ⟨15, true, (6149/20000)⟩⟩, ⟨.polynomial 32, [22, 12, 14], ⟨58, true, (103637/200000)⟩⟩, ⟨.polynomial 33, [98, 8, 70], ⟨59, true, (154961/500000)⟩⟩, ⟨.polynomial 34, [14, 50, 66], ⟨67, false, (475307/1000000)⟩⟩, ⟨.polynomial 34, [14, 15, 67], ⟨78, true, (19837/40000)⟩⟩, ⟨.polynomial 35, [16, 14, 66], ⟨89, true, (572441/1000000)⟩⟩, ⟨.polynomial 36, [13, 91, 8], ⟨345, true, (56493/200000)⟩⟩, ⟨.polynomial 37, [14, 22, 11], ⟨349, true, (222299/500000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (222299/500000)⟩, ⟨345, true, (56493/200000)⟩, ⟨89, true, (572441/1000000)⟩, ⟨78, true, (19837/40000)⟩, ⟨67, false, (475307/1000000)⟩, ⟨59, true, (154961/500000)⟩, ⟨58, true, (103637/200000)⟩, ⟨15, true, (6149/20000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨349, true, (222299/500000)⟩, ⟨345, true, (56493/200000)⟩, ⟨89, true, (572441/1000000)⟩, ⟨78, true, (19837/40000)⟩, ⟨67, false, (475307/1000000)⟩, ⟨59, true, (154961/500000)⟩, ⟨58, true, (103637/200000)⟩, ⟨15, true, (6149/20000)⟩, ⟨14, true, (28173/62500)⟩, ⟨45, true, (41713/100000)⟩, ⟨456, true, (23253/250000)⟩, ⟨379, true, (30059/200000)⟩, ⟨178, true, (29637/250000)⟩, ⟨69, true, (147563/500000)⟩, ⟨67, true, (21861/100000)⟩, ⟨68, true, (36863/200000)⟩, ⟨16, true, (4137/15625)⟩, ⟨368, true, (93659/1000000)⟩, ⟨369, true, (198513/1000000)⟩, ⟨136, true, (223453/1000000)⟩, ⟨137, true, (161289/1000000)⟩, ⟨56, true, (115559/500000)⟩, ⟨357, true, (5983/40000)⟩, ⟨148, true, (142313/1000000)⟩, ⟨48, true, (30763/250000)⟩, ⟨38, true, (50023/500000)⟩, ⟨17, false, (472829/1000000)⟩, ⟨16, false, (566623/1000000)⟩, ⟨459, false, (233646000967/500000000000)⟩, ⟨145, false, (69936079879/125000000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨128, false, (9230738727537/11000000000000)⟩, ⟨258, false, (826210686357/1000000000000)⟩, ⟨249, false, (876463/1000000)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨19, false, (342426154671/1000000000000)⟩, ⟨18, false, (752623/1000000)⟩, ⟨59, false, (2058899743/3125000000)⟩, ⟨58, false, (17526227019/20000000000)⟩, ⟨15, false, (658828863871/1000000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨36, false, (27680149058413/50200000000000)⟩, ⟨13, false, (658828863871/1000000000000)⟩, ⟨35, false, (875377/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (12587474799/62500000000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (86893641139/500000000000)⟩, ⟨24, true, (160839382139/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 22, 23, 25, 27, 29, 30, 31, 32, 34, 37, 38, 42, 43, 45, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 91, 93, 94, 95, 99, 102, 104, 108, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [22, 11, 55], ⟨359, true, (39287/100000)⟩⟩, ⟨.polynomial 39, [18, 19, 51], ⟨389, true, (96293/250000)⟩⟩, ⟨.polynomial 40, [62, 58, 14], ⟨158, true, (76137/250000)⟩⟩, ⟨.polynomial 41, [17, 30], ⟨167, true, (3901/40000)⟩⟩, ⟨.polynomial 42, [20, 8], ⟨17, true, (141751/1000000)⟩⟩, ⟨.polynomial 43, [8, 44], ⟨178, true, (2048/15625)⟩⟩, ⟨.polynomial 44, [63, 34], ⟨469, true, (37889/250000)⟩⟩, ⟨.polynomial 45, [14], ⟨13, true, (6149/20000)⟩⟩]
def state5 : List Endpoint := [⟨13, true, (6149/20000)⟩, ⟨469, true, (37889/250000)⟩, ⟨178, true, (2048/15625)⟩, ⟨17, true, (141751/1000000)⟩, ⟨167, true, (3901/40000)⟩, ⟨158, true, (76137/250000)⟩, ⟨389, true, (96293/250000)⟩, ⟨359, true, (39287/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [9], ⟨135, false, (143507/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [54, 19, 30, 82, 85, 84], ⟨36, true, (166209/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 5,9, true⟩, [55, 20, 31, 83, 50, 38], ⟨569, false, (101177/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,5, false⟩, [54, 4, 24, 84, 56, 16], ⟨56, false, (454567/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [55, 5, 25, 85, 88, 12], ⟨346, true, (25097/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [56, 6, 26, 86, 38, 82, 11], ⟨368, true, (31663/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,8, true⟩, [56, 74, 9, 86, 55, 53], ⟨78, false, (45947/62500)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 0,9, false⟩, [57, 75, 10, 87, 55, 86], ⟨79, false, (91943/200000)⟩⟩]
def state6 : List Endpoint := [⟨79, false, (91943/200000)⟩, ⟨78, false, (45947/62500)⟩, ⟨368, true, (31663/250000)⟩, ⟨346, true, (25097/250000)⟩, ⟨56, false, (454567/1000000)⟩, ⟨569, false, (101177/200000)⟩, ⟨36, true, (166209/1000000)⟩, ⟨135, false, (143507/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [58, 76, 11, 88, 6, 83, 35], ⟨367, true, (30437/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [59, 77, 12, 89, 26, 82], ⟨457, true, (19653/200000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,8, true⟩, [60, 78, 13, 90, 42, 82, 41], ⟨478, true, (104203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [61, 79, 14, 91, 25, 16], ⟨578, true, (14517/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [5, 72, 35, 34, 29, 2, 84], ⟨456, true, (135323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [58, 71, 34, 36, 98, 54], ⟨269, false, (589231/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [59, 72, 35, 37, 28, 76], ⟨568, true, (4547/40000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,3, false⟩, [55, 2, 90, 10, 99, 98], ⟨36, true, (169097/1000000)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (169097/1000000)⟩, ⟨568, true, (4547/40000)⟩, ⟨269, false, (589231/1000000)⟩, ⟨456, true, (135323/1000000)⟩, ⟨578, true, (14517/125000)⟩, ⟨478, true, (104203/1000000)⟩, ⟨457, true, (19653/200000)⟩, ⟨367, true, (30437/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 0,5, true⟩, [56, 3, 91, 11, 99, 33], ⟨56, true, (234987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [57, 4, 92, 12, 17, 33, 32], ⟨16, true, (335797/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [58, 5, 93, 13, 17, 55], ⟨156, false, (266539/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [18, 87, 47, 49, 103, 72, 71], ⟨47, false, (151079/250000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [19, 88, 48, 50, 53, 69, 67], ⟨78, false, (361991/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,8, true⟩, [20, 89, 49, 51, 99, 64, 63], ⟨278, false, (715431/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [61, 7, 16, 97, 104, 35, 32], ⟨69, true, (15201/50000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [62, 8, 17, 98, 62], ⟨568, false, (125269/500000)⟩⟩]
def state8 : List Endpoint := [⟨568, false, (125269/500000)⟩, ⟨69, true, (15201/50000)⟩, ⟨278, false, (715431/1000000)⟩, ⟨78, false, (361991/500000)⟩, ⟨47, false, (151079/250000)⟩, ⟨156, false, (266539/500000)⟩, ⟨16, true, (335797/1000000)⟩, ⟨56, true, (234987/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨568, false, (125269/500000)⟩, ⟨69, true, (15201/50000)⟩, ⟨278, false, (715431/1000000)⟩, ⟨78, false, (361991/500000)⟩, ⟨47, false, (151079/250000)⟩, ⟨156, false, (266539/500000)⟩, ⟨16, true, (335797/1000000)⟩, ⟨56, true, (234987/1000000)⟩, ⟨36, true, (169097/1000000)⟩, ⟨568, true, (4547/40000)⟩, ⟨269, false, (589231/1000000)⟩, ⟨456, true, (135323/1000000)⟩, ⟨578, true, (14517/125000)⟩, ⟨478, true, (104203/1000000)⟩, ⟨457, true, (19653/200000)⟩, ⟨367, true, (30437/250000)⟩, ⟨79, false, (91943/200000)⟩, ⟨368, true, (31663/250000)⟩, ⟨346, true, (25097/250000)⟩, ⟨56, false, (454567/1000000)⟩, ⟨569, false, (101177/200000)⟩, ⟨135, false, (143507/200000)⟩, ⟨13, true, (6149/20000)⟩, ⟨469, true, (37889/250000)⟩, ⟨178, true, (2048/15625)⟩, ⟨167, true, (3901/40000)⟩, ⟨359, true, (39287/100000)⟩, ⟨78, true, (19837/40000)⟩, ⟨15, true, (6149/20000)⟩, ⟨68, true, (36863/200000)⟩, ⟨136, true, (223453/1000000)⟩, ⟨357, true, (5983/40000)⟩, ⟨17, false, (472829/1000000)⟩, ⟨16, false, (566623/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨249, false, (876463/1000000)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨19, false, (342426154671/1000000000000)⟩, ⟨18, false, (752623/1000000)⟩, ⟨59, false, (2058899743/3125000000)⟩, ⟨58, false, (17526227019/20000000000)⟩, ⟨15, false, (658828863871/1000000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨36, false, (27680149058413/50200000000000)⟩, ⟨13, false, (658828863871/1000000000000)⟩, ⟨35, false, (875377/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (86893641139/500000000000)⟩, ⟨24, true, (160839382139/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 26, 28, 31, 35, 39, 47, 51, 54, 58, 59, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(5,9,6), 7, 0,1, true⟩, [20, 53, 56, 58, 28, 6, 70], ⟨17, true, (88529/500000)⟩⟩, ⟨.barycentric ⟨(5,9,6), 7, 3,1, true⟩, [21, 54, 57, 59, 68, 31, 66], ⟨137, true, (197283/1000000)⟩⟩, ⟨.polynomial 0, [74, 9, 13], ⟨45, true, (46331/100000)⟩⟩, ⟨.polynomial 1, [75, 9, 66], ⟨14, true, (521797/1000000)⟩⟩, ⟨.polynomial 47, [76, 5, 27], ⟨49, true, (17143/31250)⟩⟩, ⟨.polynomial 2, [76, 4, 65], ⟨15, true, (181529/500000)⟩⟩, ⟨.polynomial 48, [13, 35, 15], ⟨58, true, (532977/1000000)⟩⟩, ⟨.polynomial 49, [36, 8, 59], ⟨89, true, (116267/200000)⟩⟩]
def state9 : List Endpoint := [⟨89, true, (116267/200000)⟩, ⟨58, true, (532977/1000000)⟩, ⟨15, true, (181529/500000)⟩, ⟨49, true, (17143/31250)⟩, ⟨14, true, (521797/1000000)⟩, ⟨45, true, (46331/100000)⟩, ⟨137, true, (197283/1000000)⟩, ⟨17, true, (88529/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [26, 74, 19], ⟨345, true, (328711/1000000)⟩⟩, ⟨.polynomial 4, [75, 26, 18], ⟨358, true, (333327/1000000)⟩⟩, ⟨.polynomial 50, [25, 27, 64], ⟨378, true, (1707/5000)⟩⟩, ⟨.polynomial 51, [25, 73, 71], ⟨145, true, (56853/200000)⟩⟩, ⟨.polynomial 52, [72, 70, 37], ⟨156, true, (11341/40000)⟩⟩, ⟨.polynomial 53, [25, 69, 64], ⟨589, true, (37767/125000)⟩⟩, ⟨.polynomial 54, [88, 78, 11, 82, 50], ⟨48, true, (147619/1000000)⟩⟩, ⟨.polynomial 55, [88, 2, 9, 81, 36], ⟨56, true, (256403/1000000)⟩⟩]
def state10 : List Endpoint := [⟨56, true, (256403/1000000)⟩, ⟨48, true, (147619/1000000)⟩, ⟨589, true, (37767/125000)⟩, ⟨156, true, (11341/40000)⟩, ⟨145, true, (56853/200000)⟩, ⟨378, true, (1707/5000)⟩, ⟨358, true, (333327/1000000)⟩, ⟨345, true, (328711/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 56, [13, 76, 87, 4, 60], ⟨457, true, (105527/1000000)⟩⟩, ⟨.polynomial 57, [88, 41, 44, 77, 49], ⟨578, true, (123323/1000000)⟩⟩, ⟨.polynomial 58, [94, 7, 45, 87, 20], ⟨38, true, (21769/200000)⟩⟩, ⟨.polynomial 12, [83, 71, 80, 5, 19], ⟨489, true, (73337/500000)⟩⟩, ⟨.polynomial 59, [90, 71, 12, 75, 36], ⟨189, true, (136417/1000000)⟩⟩, ⟨.polynomial 13, [88, 93, 8, 95, 87, 17, 68], ⟨136, true, (129017/500000)⟩⟩, ⟨.polynomial 15, [88, 17, 79, 96, 48, 94, 69], ⟨369, true, (24133/100000)⟩⟩, ⟨.polynomial 17, [75, 20, 9, 95, 80, 8, 68], ⟨568, true, (13391/100000)⟩⟩]
def state11 : List Endpoint := [⟨568, true, (13391/100000)⟩, ⟨369, true, (24133/100000)⟩, ⟨136, true, (129017/500000)⟩, ⟨189, true, (136417/1000000)⟩, ⟨489, true, (73337/500000)⟩, ⟨38, true, (21769/200000)⟩, ⟨578, true, (123323/1000000)⟩, ⟨457, true, (105527/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 60, [75, 18, 3, 95, 79, 17, 66], ⟨178, true, (18217/125000)⟩⟩, ⟨.polynomial 19, [97, 15, 86, 98, 10, 91, 61], ⟨68, true, (199919/1000000)⟩⟩, ⟨.polynomial 20, [80, 99, 53, 92, 0, 57, 61], ⟨67, true, (3331/12500)⟩⟩, ⟨.polynomial 21, [1, 53, 79, 100, 19, 93, 62], ⟨69, true, (386819/1000000)⟩⟩, ⟨.polynomial 61, [82, 19, 41, 94, 89, 59, 63], ⟨467, true, (115211/1000000)⟩⟩, ⟨.polynomial 62, [90, 55, 81, 20, 9, 95, 64], ⟨469, true, (85867/500000)⟩⟩, ⟨.polynomial 23, [103, 91, 20, 102, 11, 41, 73], ⟨346, true, (10841/100000)⟩⟩, ⟨.polynomial 63, [46, 90, 84, 98, 8, 91, 36], ⟨379, true, (155771/1000000)⟩⟩]
def state12 : List Endpoint := [⟨379, true, (155771/1000000)⟩, ⟨346, true, (10841/100000)⟩, ⟨469, true, (85867/500000)⟩, ⟨467, true, (115211/1000000)⟩, ⟨69, true, (386819/1000000)⟩, ⟨67, true, (3331/12500)⟩, ⟨68, true, (199919/1000000)⟩, ⟨178, true, (18217/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨379, true, (155771/1000000)⟩, ⟨346, true, (10841/100000)⟩, ⟨469, true, (85867/500000)⟩, ⟨467, true, (115211/1000000)⟩, ⟨69, true, (386819/1000000)⟩, ⟨67, true, (3331/12500)⟩, ⟨68, true, (199919/1000000)⟩, ⟨178, true, (18217/125000)⟩, ⟨568, true, (13391/100000)⟩, ⟨369, true, (24133/100000)⟩, ⟨136, true, (129017/500000)⟩, ⟨489, true, (73337/500000)⟩, ⟨578, true, (123323/1000000)⟩, ⟨457, true, (105527/1000000)⟩, ⟨56, true, (256403/1000000)⟩, ⟨48, true, (147619/1000000)⟩, ⟨15, true, (181529/500000)⟩, ⟨14, true, (521797/1000000)⟩, ⟨137, true, (197283/1000000)⟩, ⟨78, false, (361991/500000)⟩, ⟨47, false, (151079/250000)⟩, ⟨16, true, (335797/1000000)⟩, ⟨36, true, (169097/1000000)⟩, ⟨269, false, (589231/1000000)⟩, ⟨456, true, (135323/1000000)⟩, ⟨79, false, (91943/200000)⟩, ⟨368, true, (31663/250000)⟩, ⟨56, false, (454567/1000000)⟩, ⟨135, false, (143507/200000)⟩, ⟨13, true, (6149/20000)⟩, ⟨357, true, (5983/40000)⟩, ⟨17, false, (472829/1000000)⟩, ⟨16, false, (566623/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨249, false, (876463/1000000)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨19, false, (342426154671/1000000000000)⟩, ⟨18, false, (752623/1000000)⟩, ⟨59, false, (2058899743/3125000000)⟩, ⟨58, false, (17526227019/20000000000)⟩, ⟨15, false, (658828863871/1000000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨36, false, (27680149058413/50200000000000)⟩, ⟨13, false, (658828863871/1000000000000)⟩, ⟨35, false, (875377/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨29, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (86893641139/500000000000)⟩, ⟨24, true, (160839382139/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 26, 28, 30, 35, 36, 38, 40, 42, 43, 48, 49, 51, 53, 54, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [78, 51, 67, 4, 74, 9, 23], ⟨38, true, (5691/50000)⟩⟩, ⟨.polynomial 65, [72, 55, 17, 1, 30, 56, 29], ⟨79, true, (93667/500000)⟩⟩, ⟨.polynomial 27, [73, 54, 66, 0, 24, 57, 29], ⟨379, true, (45329/250000)⟩⟩, ⟨.polynomial 29, [73, 17, 27], ⟨45, true, (242363/500000)⟩⟩, ⟨.polynomial 66, [74, 24, 7], ⟨67, false, (79221/200000)⟩⟩, ⟨.polynomial 66, [75, 10, 8], ⟨47, true, (474691/1000000)⟩⟩, ⟨.polynomial 67, [76, 50, 8], ⟨69, false, (574427/1000000)⟩⟩, ⟨.polynomial 67, [77, 11, 9], ⟨49, true, (651553/1000000)⟩⟩]
def state13 : List Endpoint := [⟨49, true, (651553/1000000)⟩, ⟨69, false, (574427/1000000)⟩, ⟨47, true, (474691/1000000)⟩, ⟨67, false, (79221/200000)⟩, ⟨45, true, (242363/500000)⟩, ⟨379, true, (45329/250000)⟩, ⟨79, true, (93667/500000)⟩, ⟨38, true, (5691/50000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [22, 14, 16], ⟨58, true, (73779/125000)⟩⟩, ⟨.polynomial 33, [78, 7, 64], ⟨59, true, (186667/500000)⟩⟩, ⟨.polynomial 34, [15, 16, 63], ⟨78, true, (559399/1000000)⟩⟩, ⟨.polynomial 35, [17, 15, 62], ⟨89, true, (339869/500000)⟩⟩, ⟨.polynomial 36, [13, 76, 36], ⟨345, true, (336733/1000000)⟩⟩, ⟨.polynomial 68, [14, 23, 75], ⟨134, true, (114861/250000)⟩⟩, ⟨.polynomial 37, [15, 23, 16], ⟨349, true, (260737/500000)⟩⟩, ⟨.polynomial 69, [79, 49, 23], ⟨368, false, (3041/12500)⟩⟩]
def state14 : List Endpoint := [⟨368, false, (3041/12500)⟩, ⟨349, true, (260737/500000)⟩, ⟨134, true, (114861/250000)⟩, ⟨345, true, (336733/1000000)⟩, ⟨89, true, (339869/500000)⟩, ⟨78, true, (559399/1000000)⟩, ⟨59, true, (186667/500000)⟩, ⟨58, true, (73779/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 38, [46, 13, 71], ⟨359, true, (423891/1000000)⟩⟩, ⟨.polynomial 39, [43, 26, 68], ⟨389, true, (230491/500000)⟩⟩, ⟨.polynomial 70, [31, 79, 77], ⟨145, true, (291527/1000000)⟩⟩, ⟨.polynomial 40, [78, 31, 26], ⟨158, true, (362059/1000000)⟩⟩, ⟨.polynomial 71, [4, 67], ⟨38, false, (527723/1000000)⟩⟩, ⟨.polynomial 41, [26, 53], ⟨167, true, (118881/1000000)⟩⟩, ⟨.polynomial 42, [43, 17], ⟨17, true, (12861/62500)⟩⟩, ⟨.polynomial 43, [12, 63], ⟨178, true, (18481/125000)⟩⟩]
def state15 : List Endpoint := [⟨178, true, (18481/125000)⟩, ⟨17, true, (12861/62500)⟩, ⟨167, true, (118881/1000000)⟩, ⟨38, false, (527723/1000000)⟩, ⟨158, true, (362059/1000000)⟩, ⟨145, true, (291527/1000000)⟩, ⟨389, true, (230491/500000)⟩, ⟨359, true, (423891/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [40], ⟨13, true, (181529/500000)⟩⟩, ⟨.polynomial 72, [11], ⟨145, false, (135139/250000)⟩⟩, ⟨.polynomial 46, [13], ⟨135, false, (663267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 0,3, false⟩, [73, 51, 41, 97, 99, 98], ⟨36, true, (8829/50000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,5, false⟩, [72, 30, 32, 98, 74, 18], ⟨56, false, (107737/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, false⟩, [73, 31, 33, 99, 74, 68], ⟨16, false, (553139/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [74, 32, 34, 100, 102, 15], ⟨346, true, (115713/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [75, 33, 35, 101, 30, 97, 13], ⟨368, true, (69021/500000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (69021/500000)⟩, ⟨346, true, (115713/1000000)⟩, ⟨16, false, (553139/1000000)⟩, ⟨56, false, (107737/250000)⟩, ⟨36, true, (8829/50000)⟩, ⟨135, false, (663267/1000000)⟩, ⟨145, false, (135139/250000)⟩, ⟨13, true, (181529/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [75, 91, 9, 101, 4, 96, 42], ⟨367, true, (64047/500000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [76, 92, 10, 102, 29, 14], ⟨457, true, (4383/40000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [77, 93, 11, 103, 25, 14], ⟨578, true, (16803/125000)⟩⟩, ⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [76, 90, 33, 104, 50, 98, 46], ⟨478, true, (54143/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [55, 89, 42, 41, 32, 2, 99], ⟨456, true, (18487/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 2,9, false⟩, [75, 88, 41, 43, 110, 73], ⟨269, false, (4589/8000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,2, false⟩, [73, 1, 102, 7, 116, 115, 114], ⟨26, true, (126299/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [74, 2, 103, 8, 14, 56, 55], ⟨16, true, (78891/200000)⟩⟩]
def state17 : List Endpoint := [⟨16, true, (78891/200000)⟩, ⟨26, true, (126299/1000000)⟩, ⟨269, false, (4589/8000)⟩, ⟨456, true, (18487/125000)⟩, ⟨478, true, (54143/500000)⟩, ⟨578, true, (16803/125000)⟩, ⟨457, true, (4383/40000)⟩, ⟨367, true, (64047/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨16, true, (78891/200000)⟩, ⟨26, true, (126299/1000000)⟩, ⟨269, false, (4589/8000)⟩, ⟨456, true, (18487/125000)⟩, ⟨478, true, (54143/500000)⟩, ⟨578, true, (16803/125000)⟩, ⟨367, true, (64047/500000)⟩, ⟨368, true, (69021/500000)⟩, ⟨346, true, (115713/1000000)⟩, ⟨16, false, (553139/1000000)⟩, ⟨56, false, (107737/250000)⟩, ⟨135, false, (663267/1000000)⟩, ⟨145, false, (135139/250000)⟩, ⟨13, true, (181529/500000)⟩, ⟨178, true, (18481/125000)⟩, ⟨17, true, (12861/62500)⟩, ⟨167, true, (118881/1000000)⟩, ⟨38, false, (527723/1000000)⟩, ⟨145, true, (291527/1000000)⟩, ⟨359, true, (423891/1000000)⟩, ⟨345, true, (336733/1000000)⟩, ⟨89, true, (339869/500000)⟩, ⟨78, true, (559399/1000000)⟩, ⟨58, true, (73779/125000)⟩, ⟨49, true, (651553/1000000)⟩, ⟨69, false, (574427/1000000)⟩, ⟨47, true, (474691/1000000)⟩, ⟨379, true, (45329/250000)⟩, ⟨38, true, (5691/50000)⟩, ⟨469, true, (85867/500000)⟩, ⟨68, true, (199919/1000000)⟩, ⟨568, true, (13391/100000)⟩, ⟨369, true, (24133/100000)⟩, ⟨137, true, (197283/1000000)⟩, ⟨79, false, (91943/200000)⟩, ⟨357, true, (5983/40000)⟩, ⟨17, false, (472829/1000000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨249, false, (876463/1000000)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨19, false, (342426154671/1000000000000)⟩, ⟨18, false, (752623/1000000)⟩, ⟨59, false, (2058899743/3125000000)⟩, ⟨58, false, (17526227019/20000000000)⟩, ⟨15, false, (658828863871/1000000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (658828863871/1000000000000)⟩, ⟨35, false, (875377/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (86893641139/500000000000)⟩, ⟨24, true, (160839382139/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 27, 28, 29, 31, 32, 33, 34, 37, 39, 42, 46, 48, 49, 58, 65, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 115, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,5), 6, 5,1, true⟩, [39, 3, 67, 8, 11, 12], ⟨156, false, (475767/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, true⟩, [12, 63, 34, 36, 53, 52], ⟨37, false, (351901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [13, 64, 35, 37, 77, 52, 51], ⟨47, false, (588783/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [14, 65, 36, 38, 31, 49, 47], ⟨78, false, (709587/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [15, 66, 37, 39, 42, 41], ⟨378, false, (8248/15625)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [16, 67, 38, 40, 25, 23], ⟨457, true, (56479/500000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,5, true⟩, [44, 37, 13, 73, 80, 29], ⟨56, true, (267633/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [45, 38, 14, 74, 45], ⟨568, false, (59787/250000)⟩⟩]
def state18 : List Endpoint := [⟨568, false, (59787/250000)⟩, ⟨56, true, (267633/1000000)⟩, ⟨457, true, (56479/500000)⟩, ⟨378, false, (8248/15625)⟩, ⟨78, false, (709587/1000000)⟩, ⟨47, false, (588783/1000000)⟩, ⟨37, false, (351901/500000)⟩, ⟨156, false, (475767/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [3, 64, 15, 14, 6, 25], ⟨36, false, (13427/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,2, false⟩, [8, 25, 69, 71, 86, 85, 10], ⟨27, true, (23939/200000)⟩⟩, ⟨.polynomial 0, [83, 3, 13], ⟨45, true, (508529/1000000)⟩⟩, ⟨.polynomial 1, [84, 11, 76], ⟨14, true, (116091/200000)⟩⟩, ⟨.polynomial 2, [84, 27, 74], ⟨15, true, (12243/31250)⟩⟩, ⟨.polynomial 3, [21, 80, 16], ⟨345, true, (356609/1000000)⟩⟩, ⟨.polynomial 73, [22, 46, 43], ⟨349, true, (528777/1000000)⟩⟩, ⟨.polynomial 4, [82, 22, 46], ⟨358, true, (45619/125000)⟩⟩]
def state19 : List Endpoint := [⟨358, true, (45619/125000)⟩, ⟨349, true, (528777/1000000)⟩, ⟨345, true, (356609/1000000)⟩, ⟨15, true, (12243/31250)⟩, ⟨14, true, (116091/200000)⟩, ⟨45, true, (508529/1000000)⟩, ⟨27, true, (23939/200000)⟩, ⟨36, false, (13427/25000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 51, [10, 80, 78], ⟨145, true, (149479/500000)⟩⟩, ⟨.polynomial 52, [79, 77, 33], ⟨156, true, (304881/1000000)⟩⟩, ⟨.polynomial 53, [23, 76, 71], ⟨589, true, (40053/125000)⟩⟩, ⟨.polynomial 74, [98, 41, 9, 47, 17], ⟨28, true, (3731/40000)⟩⟩, ⟨.polynomial 75, [98, 91, 96, 44, 69], ⟨29, true, (20077/200000)⟩⟩, ⟨.polynomial 76, [96, 21, 34, 94, 70], ⟨36, true, (193197/1000000)⟩⟩, ⟨.polynomial 77, [97, 93, 35, 46, 71], ⟨39, true, (13971/40000)⟩⟩, ⟨.polynomial 54, [98, 89, 12, 92, 62], ⟨48, true, (156563/1000000)⟩⟩]
def state20 : List Endpoint := [⟨48, true, (156563/1000000)⟩, ⟨39, true, (13971/40000)⟩, ⟨36, true, (193197/1000000)⟩, ⟨29, true, (20077/200000)⟩, ⟨28, true, (3731/40000)⟩, ⟨589, true, (40053/125000)⟩, ⟨156, true, (304881/1000000)⟩, ⟨145, true, (149479/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 78, [99, 53, 97, 9, 72], ⟨346, true, (58261/500000)⟩⟩, ⟨.polynomial 55, [99, 7, 12, 92, 36], ⟨56, true, (74617/250000)⟩⟩, ⟨.polynomial 55, [36, 37, 13, 93, 8], ⟨35, false, (818019/1000000)⟩⟩, ⟨.polynomial 79, [13, 89, 62, 10, 38], ⟨457, true, (5871/50000)⟩⟩, ⟨.polynomial 80, [2, 82, 58, 87, 53], ⟨568, true, (145423/1000000)⟩⟩, ⟨.polynomial 57, [101, 43, 51, 91, 65], ⟨578, true, (139107/1000000)⟩⟩, ⟨.polynomial 12, [96, 84, 93, 11, 22], ⟨489, true, (40193/250000)⟩⟩, ⟨.polynomial 59, [102, 84, 52, 88, 65], ⟨189, true, (39081/250000)⟩⟩]
def state21 : List Endpoint := [⟨189, true, (39081/250000)⟩, ⟨489, true, (40193/250000)⟩, ⟨578, true, (139107/1000000)⟩, ⟨568, true, (145423/1000000)⟩, ⟨457, true, (5871/50000)⟩, ⟨35, false, (818019/1000000)⟩, ⟨56, true, (74617/250000)⟩, ⟨346, true, (58261/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 13, [100, 105, 14, 107, 99, 20, 82], ⟨136, true, (2747/10000)⟩⟩, ⟨.polynomial 15, [100, 57, 92, 108, 52, 106, 83], ⟨369, true, (259391/1000000)⟩⟩, ⟨.polynomial 81, [87, 22, 2, 60, 91, 10, 82], ⟨178, true, (42527/250000)⟩⟩, ⟨.polynomial 19, [108, 19, 98, 109, 11, 102, 74], ⟨68, true, (25993/125000)⟩⟩, ⟨.polynomial 20, [92, 110, 58, 103, 0, 71, 74], ⟨67, true, (281587/1000000)⟩⟩, ⟨.polynomial 21, [1, 56, 91, 111, 58, 104, 75], ⟨69, true, (426707/1000000)⟩⟩, ⟨.polynomial 61, [94, 24, 42, 105, 101, 73, 76], ⟨467, true, (121537/1000000)⟩⟩, ⟨.polynomial 62, [102, 58, 93, 25, 8, 106, 77], ⟨469, true, (2909/15625)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (2909/15625)⟩, ⟨467, true, (121537/1000000)⟩, ⟨69, true, (426707/1000000)⟩, ⟨67, true, (281587/1000000)⟩, ⟨68, true, (25993/125000)⟩, ⟨178, true, (42527/250000)⟩, ⟨369, true, (259391/1000000)⟩, ⟨136, true, (2747/10000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨469, true, (2909/15625)⟩, ⟨467, true, (121537/1000000)⟩, ⟨69, true, (426707/1000000)⟩, ⟨67, true, (281587/1000000)⟩, ⟨68, true, (25993/125000)⟩, ⟨178, true, (42527/250000)⟩, ⟨369, true, (259391/1000000)⟩, ⟨136, true, (2747/10000)⟩, ⟨189, true, (39081/250000)⟩, ⟨489, true, (40193/250000)⟩, ⟨578, true, (139107/1000000)⟩, ⟨568, true, (145423/1000000)⟩, ⟨457, true, (5871/50000)⟩, ⟨35, false, (818019/1000000)⟩, ⟨56, true, (74617/250000)⟩, ⟨346, true, (58261/500000)⟩, ⟨48, true, (156563/1000000)⟩, ⟨39, true, (13971/40000)⟩, ⟨36, true, (193197/1000000)⟩, ⟨29, true, (20077/200000)⟩, ⟨28, true, (3731/40000)⟩, ⟨15, true, (12243/31250)⟩, ⟨14, true, (116091/200000)⟩, ⟨36, false, (13427/25000)⟩, ⟨78, false, (709587/1000000)⟩, ⟨47, false, (588783/1000000)⟩, ⟨16, true, (78891/200000)⟩, ⟨269, false, (4589/8000)⟩, ⟨456, true, (18487/125000)⟩, ⟨368, true, (69021/500000)⟩, ⟨16, false, (553139/1000000)⟩, ⟨56, false, (107737/250000)⟩, ⟨135, false, (663267/1000000)⟩, ⟨13, true, (181529/500000)⟩, ⟨17, true, (12861/62500)⟩, ⟨167, true, (118881/1000000)⟩, ⟨379, true, (45329/250000)⟩, ⟨79, false, (91943/200000)⟩, ⟨357, true, (5983/40000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨249, false, (876463/1000000)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨19, false, (342426154671/1000000000000)⟩, ⟨18, false, (752623/1000000)⟩, ⟨59, false, (2058899743/3125000000)⟩, ⟨58, false, (17526227019/20000000000)⟩, ⟨15, false, (658828863871/1000000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (658828863871/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (160839382139/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 27, 28, 31, 36, 37, 40, 42, 43, 47, 49, 50, 51, 53, 55, 56, 67, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 82, [75, 35, 68, 34, 18, 63, 31], ⟨137, true, (58063/250000)⟩⟩, ⟨.polynomial 64, [80, 56, 72, 3, 21, 7, 28], ⟨38, true, (126437/1000000)⟩⟩, ⟨.polynomial 65, [77, 60, 23, 38, 35, 61, 34], ⟨79, true, (58073/250000)⟩⟩, ⟨.polynomial 27, [78, 59, 71, 0, 21, 62, 34], ⟨379, true, (51539/250000)⟩⟩, ⟨.polynomial 29, [78, 18, 32], ⟨45, true, (134841/250000)⟩⟩, ⟨.polynomial 66, [79, 30, 6], ⟨67, false, (187123/500000)⟩⟩, ⟨.polynomial 67, [80, 56, 6], ⟨69, false, (111997/200000)⟩⟩, ⟨.polynomial 32, [21, 11, 18], ⟨58, true, (130367/200000)⟩⟩]
def state23 : List Endpoint := [⟨58, true, (130367/200000)⟩, ⟨69, false, (111997/200000)⟩, ⟨67, false, (187123/500000)⟩, ⟨45, true, (134841/250000)⟩, ⟨379, true, (51539/250000)⟩, ⟨79, true, (58073/250000)⟩, ⟨38, true, (126437/1000000)⟩, ⟨137, true, (58063/250000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 33, [81, 5, 67], ⟨59, true, (104573/250000)⟩⟩, ⟨.polynomial 34, [12, 13, 66], ⟨78, true, (582531/1000000)⟩⟩, ⟨.polynomial 35, [14, 12, 65], ⟨89, true, (727651/1000000)⟩⟩, ⟨.polynomial 36, [26, 79, 39], ⟨345, true, (178709/500000)⟩⟩, ⟨.polynomial 37, [27, 18, 12], ⟨349, true, (562089/1000000)⟩⟩, ⟨.polynomial 69, [81, 53, 24], ⟨368, false, (231767/1000000)⟩⟩, ⟨.polynomial 39, [43, 20, 69], ⟨389, true, (490433/1000000)⟩⟩, ⟨.polynomial 70, [27, 80, 78], ⟨145, true, (15171/50000)⟩⟩]
def state24 : List Endpoint := [⟨145, true, (15171/50000)⟩, ⟨389, true, (490433/1000000)⟩, ⟨368, false, (231767/1000000)⟩, ⟨349, true, (562089/1000000)⟩, ⟨345, true, (178709/500000)⟩, ⟨89, true, (727651/1000000)⟩, ⟨78, true, (582531/1000000)⟩, ⟨59, true, (104573/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [79, 26, 21], ⟨158, true, (80443/200000)⟩⟩, ⟨.polynomial 83, [27, 76, 71], ⟨589, true, (325107/1000000)⟩⟩, ⟨.polynomial 71, [4, 41], ⟨38, false, (7624/15625)⟩⟩, ⟨.polynomial 41, [22, 49], ⟨167, true, (32333/250000)⟩⟩, ⟨.polynomial 42, [46, 14], ⟨17, true, (5003/20000)⟩⟩, ⟨.polynomial 45, [42], ⟨13, true, (12243/31250)⟩⟩, ⟨.polynomial 46, [10], ⟨135, false, (321291/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 0,3, false⟩, [74, 89, 49, 97, 99, 1], ⟨36, true, (98373/500000)⟩⟩]
def state25 : List Endpoint := [⟨36, true, (98373/500000)⟩, ⟨135, false, (321291/500000)⟩, ⟨13, true, (12243/31250)⟩, ⟨17, true, (5003/20000)⟩, ⟨167, true, (32333/250000)⟩, ⟨38, false, (7624/15625)⟩, ⟨589, true, (325107/1000000)⟩, ⟨158, true, (80443/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 0,5, false⟩, [74, 24, 26, 98, 76, 15], ⟨56, false, (414091/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, false⟩, [75, 25, 27, 99, 76, 70], ⟨16, false, (540187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,9, false⟩, [76, 26, 28, 100, 45, 69], ⟨269, false, (281303/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [77, 27, 29, 101, 103, 14], ⟨346, true, (25017/200000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [78, 28, 30, 102, 26, 98, 13], ⟨368, true, (144463/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 3,6, false⟩, [78, 92, 8, 102, 5, 97, 36], ⟨367, true, (133293/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [79, 93, 9, 103, 25, 14], ⟨457, true, (118967/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 5,8, true⟩, [80, 94, 10, 104, 23, 14], ⟨578, true, (148789/1000000)⟩⟩]
def state26 : List Endpoint := [⟨578, true, (148789/1000000)⟩, ⟨457, true, (118967/1000000)⟩, ⟨367, true, (133293/1000000)⟩, ⟨368, true, (144463/1000000)⟩, ⟨346, true, (25017/200000)⟩, ⟨269, false, (281303/500000)⟩, ⟨16, false, (540187/1000000)⟩, ⟨56, false, (414091/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,5,9), 7, 4,8, true⟩, [79, 91, 29, 105, 48, 99, 41], ⟨478, true, (55769/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [57, 90, 37, 36, 28, 2, 100], ⟨456, true, (159111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [58, 91, 38, 37, 106, 92, 42], ⟨169, true, (118129/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 5,8, true⟩, [79, 90, 37, 39, 27, 17], ⟨568, true, (73161/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [77, 2, 104, 8, 14, 58, 57], ⟨16, true, (85819/200000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,3, true⟩, [14, 100, 36, 75, 50, 90], ⟨37, false, (331287/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,4, true⟩, [15, 101, 37, 76, 114, 90, 89], ⟨47, false, (580101/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 0,8, true⟩, [16, 102, 38, 77, 37, 87, 85], ⟨78, false, (351197/500000)⟩⟩]
def state27 : List Endpoint := [⟨78, false, (351197/500000)⟩, ⟨47, false, (580101/1000000)⟩, ⟨37, false, (331287/500000)⟩, ⟨16, true, (85819/200000)⟩, ⟨568, true, (73161/500000)⟩, ⟨169, true, (118129/1000000)⟩, ⟨456, true, (159111/1000000)⟩, ⟨478, true, (55769/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨78, false, (351197/500000)⟩, ⟨47, false, (580101/1000000)⟩, ⟨37, false, (331287/500000)⟩, ⟨16, true, (85819/200000)⟩, ⟨568, true, (73161/500000)⟩, ⟨169, true, (118129/1000000)⟩, ⟨456, true, (159111/1000000)⟩, ⟨478, true, (55769/500000)⟩, ⟨578, true, (148789/1000000)⟩, ⟨367, true, (133293/1000000)⟩, ⟨368, true, (144463/1000000)⟩, ⟨346, true, (25017/200000)⟩, ⟨269, false, (281303/500000)⟩, ⟨16, false, (540187/1000000)⟩, ⟨56, false, (414091/1000000)⟩, ⟨135, false, (321291/500000)⟩, ⟨13, true, (12243/31250)⟩, ⟨17, true, (5003/20000)⟩, ⟨167, true, (32333/250000)⟩, ⟨38, false, (7624/15625)⟩, ⟨145, true, (15171/50000)⟩, ⟨345, true, (178709/500000)⟩, ⟨89, true, (727651/1000000)⟩, ⟨78, true, (582531/1000000)⟩, ⟨59, true, (104573/250000)⟩, ⟨69, false, (111997/200000)⟩, ⟨379, true, (51539/250000)⟩, ⟨38, true, (126437/1000000)⟩, ⟨137, true, (58063/250000)⟩, ⟨469, true, (2909/15625)⟩, ⟨67, true, (281587/1000000)⟩, ⟨68, true, (25993/125000)⟩, ⟨178, true, (42527/250000)⟩, ⟨369, true, (259391/1000000)⟩, ⟨136, true, (2747/10000)⟩, ⟨56, true, (74617/250000)⟩, ⟨39, true, (13971/40000)⟩, ⟨29, true, (20077/200000)⟩, ⟨79, false, (91943/200000)⟩, ⟨357, true, (5983/40000)⟩, ⟨138, false, (69/100)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (160839382139/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 24, 28, 29, 30, 31, 33, 36, 38, 39, 40, 43, 44, 45, 46, 47, 54, 57, 59, 77, 78, 79, 80, 81, 82, 84, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [15, 57, 28, 39, 15], ⟨137, false, (400007/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,8, true⟩, [16, 58, 29, 40, 42, 41], ⟨378, false, (510691/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 4,5, false⟩, [17, 59, 30, 41, 23, 22], ⟨457, true, (30589/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [44, 7, 13, 65, 39, 27, 25], ⟨69, true, (445319/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 5,8, false⟩, [45, 8, 14, 66, 45], ⟨568, false, (232727/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,7), 6, 0,3, true⟩, [3, 56, 15, 14, 7, 24], ⟨36, false, (248167/500000)⟩⟩, ⟨.polynomial 84, [31, 0], ⟨39, false, (76537/100000)⟩⟩, ⟨.polynomial 0, [75, 42, 13], ⟨45, true, (550579/1000000)⟩⟩]
def state28 : List Endpoint := [⟨45, true, (550579/1000000)⟩, ⟨39, false, (76537/100000)⟩, ⟨36, false, (248167/500000)⟩, ⟨568, false, (232727/1000000)⟩, ⟨69, true, (445319/1000000)⟩, ⟨457, true, (30589/250000)⟩, ⟨378, false, (510691/1000000)⟩, ⟨137, false, (400007/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 1, [76, 11, 68], ⟨14, true, (123019/200000)⟩⟩, ⟨.polynomial 47, [77, 5, 38], ⟨49, true, (144899/200000)⟩⟩, ⟨.polynomial 2, [77, 27, 67], ⟨15, true, (8723/20000)⟩⟩, ⟨.polynomial 49, [42, 7, 60], ⟨89, true, (746263/1000000)⟩⟩, ⟨.polynomial 3, [23, 74, 18], ⟨345, true, (94299/250000)⟩⟩, ⟨.polynomial 85, [24, 47, 73], ⟨134, true, (98557/200000)⟩⟩, ⟨.polynomial 4, [76, 24, 18], ⟨358, true, (76757/200000)⟩⟩, ⟨.polynomial 86, [25, 48, 64], ⟨389, true, (248427/500000)⟩⟩]
def state29 : List Endpoint := [⟨389, true, (248427/500000)⟩, ⟨358, true, (76757/200000)⟩, ⟨134, true, (98557/200000)⟩, ⟨345, true, (94299/250000)⟩, ⟨89, true, (746263/1000000)⟩, ⟨15, true, (8723/20000)⟩, ⟨49, true, (144899/200000)⟩, ⟨14, true, (123019/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [13, 75, 73], ⟨145, true, (77089/250000)⟩⟩, ⟨.polynomial 52, [74, 72, 35], ⟨156, true, (78833/250000)⟩⟩, ⟨.polynomial 87, [75, 26, 50], ⟨158, true, (411897/1000000)⟩⟩, ⟨.polynomial 53, [27, 72, 67], ⟨589, true, (334789/1000000)⟩⟩, ⟨.polynomial 88, [93, 8, 57, 47, 13], ⟨28, true, (107261/1000000)⟩⟩, ⟨.polynomial 75, [93, 87, 92, 11, 67], ⟨29, true, (54699/500000)⟩⟩, ⟨.polynomial 76, [92, 25, 38, 90, 68], ⟨36, true, (52443/250000)⟩⟩, ⟨.polynomial 77, [93, 89, 39, 13, 69], ⟨39, true, (206053/500000)⟩⟩]
def state30 : List Endpoint := [⟨39, true, (206053/500000)⟩, ⟨36, true, (52443/250000)⟩, ⟨29, true, (54699/500000)⟩, ⟨28, true, (107261/1000000)⟩, ⟨589, true, (334789/1000000)⟩, ⟨158, true, (411897/1000000)⟩, ⟨156, true, (78833/250000)⟩, ⟨145, true, (77089/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 54, [94, 85, 16, 88, 66], ⟨48, true, (2061/12500)⟩⟩, ⟨.polynomial 55, [94, 7, 14, 87, 40], ⟨56, true, (64623/200000)⟩⟩, ⟨.polynomial 10, [95, 80, 50, 88, 40], ⟨359, true, (45091/100000)⟩⟩, ⟨.polynomial 79, [14, 84, 66, 10, 42], ⟨457, true, (126367/1000000)⟩⟩, ⟨.polynomial 89, [67, 9, 13, 85, 43], ⟨578, true, (75711/500000)⟩⟩, ⟨.polynomial 90, [45, 34, 95, 63, 42], ⟨139, true, (132967/1000000)⟩⟩, ⟨.polynomial 91, [16, 82, 0, 89, 29], ⟨149, true, (36371/250000)⟩⟩, ⟨.polynomial 80, [5, 80, 62, 85, 56], ⟨568, true, (31453/200000)⟩⟩]
def state31 : List Endpoint := [⟨568, true, (31453/200000)⟩, ⟨149, true, (36371/250000)⟩, ⟨139, true, (132967/1000000)⟩, ⟨578, true, (75711/500000)⟩, ⟨457, true, (126367/1000000)⟩, ⟨359, true, (45091/100000)⟩, ⟨56, true, (64623/200000)⟩, ⟨48, true, (2061/12500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨568, true, (31453/200000)⟩, ⟨149, true, (36371/250000)⟩, ⟨578, true, (75711/500000)⟩, ⟨457, true, (126367/1000000)⟩, ⟨359, true, (45091/100000)⟩, ⟨56, true, (64623/200000)⟩, ⟨48, true, (2061/12500)⟩, ⟨39, true, (206053/500000)⟩, ⟨36, true, (52443/250000)⟩, ⟨29, true, (54699/500000)⟩, ⟨28, true, (107261/1000000)⟩, ⟨589, true, (334789/1000000)⟩, ⟨156, true, (78833/250000)⟩, ⟨389, true, (248427/500000)⟩, ⟨358, true, (76757/200000)⟩, ⟨345, true, (94299/250000)⟩, ⟨89, true, (746263/1000000)⟩, ⟨15, true, (8723/20000)⟩, ⟨49, true, (144899/200000)⟩, ⟨14, true, (123019/200000)⟩, ⟨568, false, (232727/1000000)⟩, ⟨78, false, (351197/500000)⟩, ⟨47, false, (580101/1000000)⟩, ⟨16, true, (85819/200000)⟩, ⟨169, true, (118129/1000000)⟩, ⟨456, true, (159111/1000000)⟩, ⟨478, true, (55769/500000)⟩, ⟨368, true, (144463/1000000)⟩, ⟨269, false, (281303/500000)⟩, ⟨16, false, (540187/1000000)⟩, ⟨56, false, (414091/1000000)⟩, ⟨135, false, (321291/500000)⟩, ⟨13, true, (12243/31250)⟩, ⟨17, true, (5003/20000)⟩, ⟨78, true, (582531/1000000)⟩, ⟨69, false, (111997/200000)⟩, ⟨379, true, (51539/250000)⟩, ⟨67, true, (281587/1000000)⟩, ⟨68, true, (25993/125000)⟩, ⟨79, false, (91943/200000)⟩, ⟨357, true, (5983/40000)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨89, false, (175262676463/200000000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (52981/100000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 27, 32, 33, 35, 37, 38, 39, 42, 44, 45, 46, 47, 48, 49, 55, 57, 58, 62, 63, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 105] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 92, [23, 50, 37, 24, 35], ⟨167, true, (130663/1000000)⟩⟩, ⟨.polynomial 93, [11, 14, 17, 66, 44], ⟨38, true, (139989/1000000)⟩⟩, ⟨.polynomial 12, [63, 51, 60, 13, 22], ⟨489, true, (42737/250000)⟩⟩, ⟨.polynomial 59, [69, 51, 19, 55, 42], ⟨189, true, (84891/500000)⟩⟩, ⟨.polynomial 13, [67, 72, 16, 74, 66, 23, 51], ⟨136, true, (35457/125000)⟩⟩, ⟨.polynomial 15, [67, 23, 59, 75, 9, 73, 52], ⟨369, true, (8527/31250)⟩⟩, ⟨.polynomial 94, [54, 29, 2, 43, 58, 44, 41], ⟨178, true, (191171/1000000)⟩⟩, ⟨.polynomial 19, [75, 21, 65, 76, 13, 69, 49], ⟨68, true, (106657/500000)⟩⟩]
def state32 : List Endpoint := [⟨68, true, (106657/500000)⟩, ⟨178, true, (191171/1000000)⟩, ⟨369, true, (8527/31250)⟩, ⟨136, true, (35457/125000)⟩, ⟨189, true, (84891/500000)⟩, ⟨489, true, (42737/250000)⟩, ⟨38, true, (139989/1000000)⟩, ⟨167, true, (130663/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 20, [59, 77, 42, 70, 0, 48, 49], ⟨67, true, (287871/1000000)⟩⟩, ⟨.polynomial 21, [1, 13, 58, 78, 25, 71, 50], ⟨69, true, (114241/250000)⟩⟩, ⟨.polynomial 61, [61, 25, 36, 72, 68, 50, 51], ⟨467, true, (31563/250000)⟩⟩, ⟨.polynomial 62, [69, 15, 60, 26, 8, 73, 52], ⟨469, true, (39521/200000)⟩⟩, ⟨.polynomial 95, [10, 0, 25, 80, 19, 70, 56], ⟨346, true, (128031/1000000)⟩⟩, ⟨.polynomial 96, [48, 44, 21, 69, 7, 30, 25], ⟨39, false, (701857/1000000)⟩⟩, ⟨.polynomial 97, [84, 26, 33, 76, 46, 39, 44], ⟨134, true, (126051/250000)⟩⟩, ⟨.polynomial 98, [85, 72, 0, 82, 47, 18, 61], ⟨357, true, (10191/62500)⟩⟩]
def state33 : List Endpoint := [⟨357, true, (10191/62500)⟩, ⟨134, true, (126051/250000)⟩, ⟨39, false, (701857/1000000)⟩, ⟨346, true, (128031/1000000)⟩, ⟨469, true, (39521/200000)⟩, ⟨467, true, (31563/250000)⟩, ⟨69, true, (114241/250000)⟩, ⟨67, true, (287871/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 82, [85, 15, 78, 49, 24, 73, 46], ⟨137, true, (27047/100000)⟩⟩, ⟨.polynomial 99, [36, 67, 18, 8, 83, 6, 62], ⟨167, true, (132067/1000000)⟩⟩, ⟨.polynomial 64, [89, 67, 83, 8, 28, 12, 46], ⟨38, true, (142931/1000000)⟩⟩, ⟨.polynomial 100, [50, 54, 36, 13, 51, 73, 88], ⟨169, false, (248243/1000000)⟩⟩, ⟨.polynomial 100, [51, 55, 89, 44, 37, 14, 74], ⟨13, false, (79857/125000)⟩⟩, ⟨.polynomial 65, [90, 73, 38, 57, 53, 74, 52], ⟨79, true, (273307/1000000)⟩⟩, ⟨.polynomial 27, [91, 72, 84, 0, 30, 75, 52], ⟨379, true, (227483/1000000)⟩⟩, ⟨.polynomial 29, [91, 28, 48], ⟨45, true, (287613/500000)⟩⟩]
def state34 : List Endpoint := [⟨45, true, (287613/500000)⟩, ⟨379, true, (227483/1000000)⟩, ⟨79, true, (273307/1000000)⟩, ⟨13, false, (79857/125000)⟩, ⟨169, false, (248243/1000000)⟩, ⟨38, true, (142931/1000000)⟩, ⟨167, true, (132067/1000000)⟩, ⟨137, true, (27047/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨45, true, (287613/500000)⟩, ⟨379, true, (227483/1000000)⟩, ⟨79, true, (273307/1000000)⟩, ⟨13, false, (79857/125000)⟩, ⟨169, false, (248243/1000000)⟩, ⟨38, true, (142931/1000000)⟩, ⟨167, true, (132067/1000000)⟩, ⟨137, true, (27047/100000)⟩, ⟨357, true, (10191/62500)⟩, ⟨39, false, (701857/1000000)⟩, ⟨346, true, (128031/1000000)⟩, ⟨469, true, (39521/200000)⟩, ⟨467, true, (31563/250000)⟩, ⟨69, true, (114241/250000)⟩, ⟨67, true, (287871/1000000)⟩, ⟨68, true, (106657/500000)⟩, ⟨178, true, (191171/1000000)⟩, ⟨369, true, (8527/31250)⟩, ⟨136, true, (35457/125000)⟩, ⟨189, true, (84891/500000)⟩, ⟨568, true, (31453/200000)⟩, ⟨149, true, (36371/250000)⟩, ⟨578, true, (75711/500000)⟩, ⟨457, true, (126367/1000000)⟩, ⟨39, true, (206053/500000)⟩, ⟨29, true, (54699/500000)⟩, ⟨15, true, (8723/20000)⟩, ⟨14, true, (123019/200000)⟩, ⟨78, false, (351197/500000)⟩, ⟨47, false, (580101/1000000)⟩, ⟨16, true, (85819/200000)⟩, ⟨456, true, (159111/1000000)⟩, ⟨368, true, (144463/1000000)⟩, ⟨16, false, (540187/1000000)⟩, ⟨358, false, (47019/100000)⟩, ⟨345, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 31, 33, 41, 43, 45, 46, 47, 49, 51, 53, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 66, [58, 29, 12], ⟨67, false, (360849/1000000)⟩⟩, ⟨.polynomial 67, [59, 38, 12], ⟨69, false, (137139/250000)⟩⟩, ⟨.polynomial 33, [59, 4, 47], ⟨59, true, (459307/1000000)⟩⟩, ⟨.polynomial 101, [36, 16, 7], ⟨19, false, (165733/500000)⟩⟩, ⟨.polynomial 35, [19, 17, 45], ⟨89, true, (381639/500000)⟩⟩, ⟨.polynomial 36, [15, 58, 36], ⟨345, true, (190071/500000)⟩⟩, ⟨.polynomial 37, [16, 23, 17], ⟨349, true, (1197/2000)⟩⟩, ⟨.polynomial 69, [60, 39, 27], ⟨358, true, (49341/125000)⟩⟩]
def state35 : List Endpoint := [⟨358, true, (49341/125000)⟩, ⟨349, true, (1197/2000)⟩, ⟨345, true, (190071/500000)⟩, ⟨89, true, (381639/500000)⟩, ⟨19, false, (165733/500000)⟩, ⟨59, true, (459307/1000000)⟩, ⟨69, false, (137139/250000)⟩, ⟨67, false, (360849/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [16, 9, 53], ⟨359, true, (483539/1000000)⟩⟩, ⟨.polynomial 39, [41, 26, 50], ⟨389, true, (510327/1000000)⟩⟩, ⟨.polynomial 70, [33, 60, 58], ⟨145, true, (312367/1000000)⟩⟩, ⟨.polynomial 102, [59, 57, 17], ⟨156, true, (318067/1000000)⟩⟩, ⟨.polynomial 40, [60, 34, 28], ⟨158, true, (435593/1000000)⟩⟩, ⟨.polynomial 41, [27, 46], ⟨167, true, (135863/1000000)⟩⟩, ⟨.polynomial 42, [44, 13], ⟨17, true, (277737/1000000)⟩⟩, ⟨.polynomial 45, [41], ⟨13, true, (8723/20000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (8723/20000)⟩, ⟨17, true, (277737/1000000)⟩, ⟨167, true, (135863/1000000)⟩, ⟨158, true, (435593/1000000)⟩, ⟨156, true, (318067/1000000)⟩, ⟨145, true, (312367/1000000)⟩, ⟨389, true, (510327/1000000)⟩, ⟨359, true, (483539/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 45, [19], ⟨15, false, (79857/125000)⟩⟩, ⟨.polynomial 46, [11], ⟨135, false, (309929/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,5, false⟩, [55, 29, 31, 76, 57, 15], ⟨56, false, (100037/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 0,1, false⟩, [56, 30, 32, 77, 57, 15], ⟨16, false, (264361/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,4, false⟩, [57, 31, 33, 78, 80, 13], ⟨346, true, (5319/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [58, 32, 34, 79, 26, 75, 11], ⟨368, true, (151007/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,5, false⟩, [5, 70, 7, 79, 22, 11], ⟨457, true, (129209/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 4,5, false⟩, [51, 66, 38, 37, 23, 0, 75], ⟨456, true, (33569/200000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (33569/200000)⟩, ⟨457, true, (129209/1000000)⟩, ⟨368, true, (151007/1000000)⟩, ⟨346, true, (5319/40000)⟩, ⟨16, false, (264361/500000)⟩, ⟨56, false, (100037/250000)⟩, ⟨135, false, (309929/500000)⟩, ⟨15, false, (79857/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 1,9, true⟩, [52, 67, 39, 38, 80, 68, 43], ⟨169, true, (31117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 0,1, true⟩, [60, 1, 78, 4, 9, 52, 51], ⟨16, true, (471543/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 6, 5,8, false⟩, [61, 2, 79, 5, 60, 78], ⟨568, false, (225821/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 3,1, false⟩, [9, 75, 34, 35, 9], ⟨137, false, (181901/500000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,6, true⟩, [10, 76, 35, 36, 81, 16], ⟨567, true, (97621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,8, true⟩, [11, 77, 36, 37, 21, 16], ⟨578, true, (173807/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 5,9, false⟩, [12, 78, 37, 38, 21, 77], ⟨579, true, (97011/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 6, 0,9, true⟩, [65, 51, 9, 84, 55, 28, 26], ⟨69, true, (124181/250000)⟩⟩]
def state38 : List Endpoint := [⟨69, true, (124181/250000)⟩, ⟨579, true, (97011/1000000)⟩, ⟨578, true, (173807/1000000)⟩, ⟨567, true, (97621/1000000)⟩, ⟨137, false, (181901/500000)⟩, ⟨568, false, (225821/1000000)⟩, ⟨16, true, (471543/1000000)⟩, ⟨169, true, (31117/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨69, true, (124181/250000)⟩, ⟨579, true, (97011/1000000)⟩, ⟨578, true, (173807/1000000)⟩, ⟨567, true, (97621/1000000)⟩, ⟨137, false, (181901/500000)⟩, ⟨568, false, (225821/1000000)⟩, ⟨16, true, (471543/1000000)⟩, ⟨169, true, (31117/250000)⟩, ⟨368, true, (151007/1000000)⟩, ⟨346, true, (5319/40000)⟩, ⟨16, false, (264361/500000)⟩, ⟨56, false, (100037/250000)⟩, ⟨135, false, (309929/500000)⟩, ⟨13, true, (8723/20000)⟩, ⟨17, true, (277737/1000000)⟩, ⟨167, true, (135863/1000000)⟩, ⟨69, false, (137139/250000)⟩, ⟨379, true, (227483/1000000)⟩, ⟨79, true, (273307/1000000)⟩, ⟨38, true, (142931/1000000)⟩, ⟨39, false, (701857/1000000)⟩, ⟨469, true, (39521/200000)⟩, ⟨68, true, (106657/500000)⟩, ⟨369, true, (8527/31250)⟩, ⟨136, true, (35457/125000)⟩, ⟨149, true, (36371/250000)⟩, ⟨29, true, (54699/500000)⟩, ⟨358, false, (47019/100000)⟩, ⟨289, false, (876463/1000000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨14, false, (752623/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 16, 17, 18, 30, 33, 34, 37, 41, 43, 47, 49, 50, 53, 57, 66, 68, 69, 70, 71, 72, 73, 74, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 1, [47, 6, 40], ⟨14, true, (657543/1000000)⟩⟩, ⟨.polynomial 47, [48, 1, 22], ⟨49, true, (787329/1000000)⟩⟩, ⟨.polynomial 47, [31, 49, 2], ⟨469, false, (249437/1000000)⟩⟩, ⟨.polynomial 2, [49, 17, 40], ⟨15, true, (463737/1000000)⟩⟩, ⟨.polynomial 103, [50, 22, 5], ⟨59, true, (231659/500000)⟩⟩, ⟨.polynomial 49, [27, 5, 38], ⟨89, true, (401519/500000)⟩⟩, ⟨.polynomial 73, [15, 29, 27], ⟨349, true, (150861/250000)⟩⟩, ⟨.polynomial 86, [15, 30, 40], ⟨389, true, (516871/1000000)⟩⟩]
def state39 : List Endpoint := [⟨389, true, (516871/1000000)⟩, ⟨349, true, (150861/250000)⟩, ⟨89, true, (401519/500000)⟩, ⟨59, true, (231659/500000)⟩, ⟨15, true, (463737/1000000)⟩, ⟨469, false, (249437/1000000)⟩, ⟨49, true, (787329/1000000)⟩, ⟨14, true, (657543/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 52, [45, 11, 23], ⟨156, true, (81621/250000)⟩⟩, ⟨.polynomial 104, [12, 10, 43], ⟨569, true, (17977/62500)⟩⟩, ⟨.polynomial 53, [12, 11, 42], ⟨589, true, (181909/500000)⟩⟩, ⟨.polynomial 88, [61, 5, 37, 30, 31], ⟨28, true, (25737/200000)⟩⟩, ⟨.polynomial 76, [61, 18, 25, 59, 42], ⟨36, true, (115609/500000)⟩⟩, ⟨.polynomial 77, [62, 58, 26, 11, 43], ⟨39, true, (98247/200000)⟩⟩, ⟨.polynomial 105, [63, 39, 13, 7, 43], ⟨134, true, (521909/1000000)⟩⟩, ⟨.polynomial 55, [63, 6, 11, 57, 27], ⟨56, true, (348631/1000000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (348631/1000000)⟩, ⟨134, true, (521909/1000000)⟩, ⟨39, true, (98247/200000)⟩, ⟨36, true, (115609/500000)⟩, ⟨28, true, (25737/200000)⟩, ⟨589, true, (181909/500000)⟩, ⟨569, true, (17977/62500)⟩, ⟨156, true, (81621/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 90, [29, 23, 61, 40, 26], ⟨139, true, (152569/1000000)⟩⟩, ⟨.polynomial 91, [2, 52, 0, 56, 21], ⟨149, true, (172419/1000000)⟩⟩, ⟨.polynomial 106, [5, 9, 24, 60, 29], ⟨136, true, (59649/200000)⟩⟩, ⟨.polynomial 107, [6, 9, 19, 61, 30], ⟨369, true, (17603/62500)⟩⟩, ⟨.polynomial 108, [67, 53, 20, 58, 17], ⟨68, true, (6871/31250)⟩⟩, ⟨.polynomial 80, [5, 54, 0, 11, 37], ⟨568, true, (87197/500000)⟩⟩, ⟨.polynomial 93, [10, 14, 16, 66, 50], ⟨38, true, (161097/1000000)⟩⟩, ⟨.polynomial 12, [64, 56, 61, 12, 28], ⟨489, true, (188131/1000000)⟩⟩]
def state41 : List Endpoint := [⟨489, true, (188131/1000000)⟩, ⟨38, true, (161097/1000000)⟩, ⟨568, true, (87197/500000)⟩, ⟨68, true, (6871/31250)⟩, ⟨369, true, (17603/62500)⟩, ⟨136, true, (59649/200000)⟩, ⟨149, true, (172419/1000000)⟩, ⟨139, true, (152569/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨489, true, (188131/1000000)⟩, ⟨38, true, (161097/1000000)⟩, ⟨568, true, (87197/500000)⟩, ⟨369, true, (17603/62500)⟩, ⟨136, true, (59649/200000)⟩, ⟨149, true, (172419/1000000)⟩, ⟨56, true, (348631/1000000)⟩, ⟨39, true, (98247/200000)⟩, ⟨569, true, (17977/62500)⟩, ⟨389, true, (516871/1000000)⟩, ⟨349, true, (150861/250000)⟩, ⟨89, true, (401519/500000)⟩, ⟨59, true, (231659/500000)⟩, ⟨15, true, (463737/1000000)⟩, ⟨49, true, (787329/1000000)⟩, ⟨137, false, (181901/500000)⟩, ⟨135, false, (309929/500000)⟩, ⟨13, true, (8723/20000)⟩, ⟨69, false, (137139/250000)⟩, ⟨379, true, (227483/1000000)⟩, ⟨469, true, (39521/200000)⟩, ⟨358, false, (47019/100000)⟩, ⟨49, false, (839160617861/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (52981/100000)⟩, ⟨34, true, (28302476807/100000000000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 4, 5, 6, 8, 10, 14, 16, 17, 18, 19, 20, 22, 28, 36, 37, 40, 41, 45, 51, 53, 55, 57, 59, 60, 62, 66, 67, 69, 70, 71, 72, 73] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 109, [7, 5, 30, 10, 22], ⟨139, true, (2622/15625)⟩⟩, ⟨.polynomial 110, [8, 9, 13, 4, 19], ⟨359, true, (495459/1000000)⟩⟩, ⟨.polynomial 111, [32, 2, 13, 7, 24], ⟨189, true, (92923/500000)⟩⟩, ⟨.polynomial 15, [31, 17, 11, 37, 1, 35, 26], ⟨369, true, (145439/500000)⟩⟩, ⟨.polynomial 112, [29, 37, 23, 17, 3, 35, 19], ⟨59, true, (234153/500000)⟩⟩, ⟨.polynomial 113, [37, 3, 25, 38, 19, 33, 23], ⟨345, true, (40833/100000)⟩⟩, ⟨.polynomial 62, [33, 4, 30, 0, 6, 34, 27], ⟨469, true, (215973/1000000)⟩⟩, ⟨.polynomial 114, [13, 6, 15, 24, 2, 11, 23], ⟨69, true, (522093/1000000)⟩⟩]
def state42 : List Endpoint := [⟨69, true, (522093/1000000)⟩, ⟨469, true, (215973/1000000)⟩, ⟨345, true, (40833/100000)⟩, ⟨59, true, (234153/500000)⟩, ⟨369, true, (145439/500000)⟩, ⟨189, true, (92923/500000)⟩, ⟨359, true, (495459/1000000)⟩, ⟨139, true, (2622/15625)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 115, [40, 17, 1, 9, 0, 37, 30], ⟨368, true, (39151/250000)⟩⟩, ⟨.polynomial 116, [37, 6, 11, 8, 0, 35, 30], ⟨169, true, (64987/500000)⟩⟩, ⟨.polynomial 100, [43, 0, 23, 6, 27, 18, 26], ⟨69, true, (265547/500000)⟩⟩, ⟨.polynomial 67, [33, 0, 4], ⟨46, false, (46047/500000)⟩⟩]
def state43 : List Endpoint := [⟨46, false, (46047/500000)⟩, ⟨69, true, (265547/500000)⟩, ⟨169, true, (64987/500000)⟩, ⟨368, true, (39151/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hbox : BoundsRpmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hkept5 := retain_endpoints hstate4 retainChecked5
  have hstate5 := replayWithCorners_sound hs hx hr hkept5 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hkept18 := retain_endpoints hstate17 retainChecked18
  have hstate18 := replayWithCorners_sound hs hx hr hkept18 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  exact false_of_endpoints (index := areaIndex (0,4,6))
    (l := 44) (u := 0) (low := (93/1000)) (high := (46047/500000))
    hstate43 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 5)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hCFP : OrientHolds false (Bracket.eval W (3,5,6))) : False := by
  have hbox := BoundsRpmmpp.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hBFP hCFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_FS.Rpmmppmm
