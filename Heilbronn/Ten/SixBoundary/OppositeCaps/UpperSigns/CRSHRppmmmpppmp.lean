module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CRSHBoundsRppmmmpppm

/-! The scalar contradiction of the CR/SH route Rppmmmpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpppmp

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

open UpperSigns.CR_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (5,2,7) false, Bracket.fact (8,1,7) false, Bracket.fact (3,9,6) false, Bracket.fact (3,9,7) true, Bracket.fact (6,9,2) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,4,9) true, Bracket.fact (7,2,1) false, Bracket.fact (1,6,8) true, Bracket.fact (6,0,3) true, Bracket.fact (7,0,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false, Bracket.fact (2,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,6) true :: Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: Bracket.fact (2,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,6) true hEHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,7,9) true hBQS, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((19225636707/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-46710488127/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-2550048757/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((8391828843/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,6) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-9581614193/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((923385267/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-44648453239/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((277423953/4000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-2025714183/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,7,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb17 := (Bracket.fact (6,9,2) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,4,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (7,0,9) false) :: tb9
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .central false, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩]) ht9 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (3,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 2) (V 3) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 6) (j := 2) (k := 3) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.1
      rw [← sarea_cycle (V 6) (V 2) (V 3)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (3,8,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (8,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (3,9,7) true
    change 0 < sarea (W 3) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (3,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 2) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (3,9,6) false
    exact h
  let tb19 := (Bracket.fact (3,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,1,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 3) (V 7) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 3 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 7) (k := 2) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.1
      rw [sarea_cycle (V 2) (V 3) (V 7)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (3,8,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,1,7) false
    exact h
  let tb20 := (Bracket.fact (8,1,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    apply Bracket.fact_intro (5,2,7) false
    change sarea (W 5) (W 2) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (5,2,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (5,2,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,2,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,4,5)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 5 true
          [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((128906139471/200000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (5,2,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (5263270401/8000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨148, false, (697621248019/1000000000000)⟩, ⟨389, false, (669914659813/1000000000000)⟩, ⟨139, false, (68870488849/100000000000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨134, false, (869484381587/1000000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨128, false, (206477637563/250000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨245, false, (128906139471/200000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨49, false, (193913963453/250000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨39, false, (101120976477/125000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨34, false, (826877527287/1000000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (26103763867/200000000000)⟩, ⟨389, true, (279/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (133607/1000000)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨39, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (67788016739/125000000000)⟩, ⟨34, true, (374549568847/1000000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : BoundsRppmmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (5263270401/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 1 8 9 true
              [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12])] ((5263270401/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (91461/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((91461/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (697621248019/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((697621248019/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,8,9) true (669914659813/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 8 9 true
              [(1,[10, 13]), (-1,[2, 13]), (-1,[11, 12]), (1,[2, 11])] ((669914659813/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (68870488849/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((68870488849/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (680984504263/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((680984504263/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (457698183/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((457698183/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (869484381587/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((869484381587/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (216679/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((216679/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (110690563799/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((110690563799/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (206477637563/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((206477637563/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (216679/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((216679/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (218061483287/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((218061483287/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (128906139471/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((128906139471/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (103605866123/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((103605866123/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (193913963453/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((193913963453/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (125055265527/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((125055265527/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (101120976477/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((101120976477/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (108500172683/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((108500172683/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (826877527287/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((826877527287/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (28185927983/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((28185927983/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (26103763867/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-26103763867/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (133607/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-133607/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (67788016739/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-67788016739/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (374549568847/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmpppm.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-374549568847/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(-1,[34, 57]), (-1,[35, 47]), (1,[37, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,6,8,9⟩
def clause : Clause := [[(-1,[246, 289]), (-1,[248, 269]), (1,[249, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,1,6,9⟩
def clause : Clause := [[(1,[124, 469]), (-1,[246, 149]), (-1,[249, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (1,[137, 148]), (-1,[138, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,6,9⟩
def clause : Clause := [[(1,[28, 689]), (-1,[68, 289]), (-1,[89, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,9⟩
def clause : Clause := [[(-1,[238, 489]), (1,[248, 389]), (-1,[289, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,5,8⟩
def clause : Clause := [[(1,[249, 589]), (-1,[259, 489]), (-1,[289, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,2,6,7,8⟩
def clause : Clause := [[(1,[269, 789]), (-1,[279, 689]), (-1,[289, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 1 2 4 6 9
def clause : Clause := [[(-1,[246, 19]), (-1,[469, 12]), (-1,[269, 14]), (1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(1,[36, 249]), (-1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 4 0 1 6 8
def clause : Clause := [[(-1,[16, 248]), (1,[168, 24]), (-1,[68, 124]), (-1,[18, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(1,[136, 249]), (-1,[169, 234]), (-1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 9 0 2 6 8
def clause : Clause := [[(1,[26, 389]), (-1,[268, 39]), (-1,[68, 239]), (-1,[28, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 9 2 4 1 6
def clause : Clause := [[(-1,[124, 369]), (-1,[146, 239]), (1,[126, 349]), (-1,[246, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 9 4 1 7 8
def clause : Clause := [[(-1,[147, 389]), (-1,[178, 349]), (1,[478, 139]), (-1,[148, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 1 7 2 4 6 9
def clause : Clause := [[(-1,[246, 179]), (1,[469, 127]), (-1,[269, 147]), (-1,[249, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 1 8 2 3 7 9
def clause : Clause := [[(1,[237, 189]), (-1,[379, 128]), (-1,[279, 138]), (-1,[239, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 8 2 4 6 9
def clause : Clause := [[(-1,[246, 189]), (1,[469, 128]), (-1,[269, 148]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 1 8 2 6 7 9
def clause : Clause := [[(1,[267, 189]), (-1,[679, 128]), (-1,[279, 168]), (-1,[269, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 1 8 3 4 6 7
def clause : Clause := [[(-1,[346, 178]), (1,[467, 138]), (-1,[367, 148]), (-1,[347, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 8 0 2 4 1
def clause : Clause := [[(1,[24, 168]), (-1,[124, 68]), (-1,[14, 268]), (-1,[12, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 7 8 2 4 5 9
def clause : Clause := [[(-1,[245, 789]), (-1,[459, 278]), (-1,[259, 478]), (1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 9 2 4 1 6
def clause : Clause := [[(-1,[124, 679]), (-1,[146, 279]), (1,[126, 479]), (-1,[246, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,3,7,9)
def clause : Clause := [[(-1,[237]), (-1,[279]), (1,[239]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (-1,[368]), (1,[138]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,9) 7
def clause : Clause := [[(1,[239]), (-1,[237]), (-1,[379]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,1,8) 6
def clause : Clause := [[(1,[128]), (-1,[126]), (-1,[168]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨2,3,4,8,9⟩
def clause : Clause := [[(1,[234, 289]), (-1,[238, 249]), (-1,[239, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨1,0,2,4,8⟩
def clause : Clause := [[(-1,[12, 148]), (-1,[14, 128]), (1,[18, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [[(1,[36, 467]), (-1,[46, 367]), (-1,[67, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(-1,[27, 679]), (-1,[67, 279]), (1,[79, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(-1,[127, 679]), (1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(-1,[68, 249]), (1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 9 4 1 7 8
def clause : Clause := [[(-1,[147, 689]), (-1,[178, 469]), (1,[478, 169]), (-1,[148, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 7 9 0 2 4 6
def clause : Clause := [[(-1,[24, 679]), (-1,[246, 79]), (-1,[46, 279]), (1,[26, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(-1,[246, 167]), (1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(-1,[246, 679]), (1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C52.terms (by simpa [C52.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C53.terms (by
      have h := p.upper_area.1
      norm_num [C53.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 59, 35], ⟨126, false, (250123/500000)⟩⟩, ⟨.polynomial 1, [12, 60, 55], ⟨469, false, (123679/250000)⟩⟩, ⟨.polynomial 2, [85, 76, 84, 78, 24], ⟨18, true, (125347/1000000)⟩⟩, ⟨.polynomial 3, [84, 76, 83, 78, 19], ⟨37, true, (136367/1000000)⟩⟩, ⟨.polynomial 4, [89, 64, 87, 69, 26], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [88, 63, 87, 65, 27], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 6, [66, 60, 65, 61, 17], ⟨126, true, (11669/50000)⟩⟩, ⟨.polynomial 6, [18, 6, 66, 62, 67], ⟨269, false, (15307/25000)⟩⟩]
def state0 : List Endpoint := [⟨269, false, (15307/25000)⟩, ⟨126, true, (11669/50000)⟩, ⟨128, true, (9161/31250)⟩, ⟨123, true, (106073/1000000)⟩, ⟨37, true, (136367/1000000)⟩, ⟨18, true, (125347/1000000)⟩, ⟨469, false, (123679/250000)⟩, ⟨126, false, (250123/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [67, 59, 66, 62, 19], ⟨268, true, (26101/250000)⟩⟩, ⟨.polynomial 8, [89, 56, 87, 59, 28], ⟨358, true, (53037/500000)⟩⟩, ⟨.polynomial 9, [5, 57, 73, 59, 15], ⟨234, true, (109263/1000000)⟩⟩, ⟨.polynomial 10, [0, 46, 70, 60, 23], ⟨346, true, (6809/62500)⟩⟩, ⟨.polynomial 11, [1, 45, 72, 59, 19], ⟨248, true, (10929/100000)⟩⟩, ⟨.polynomial 12, [0, 49, 70, 50, 26], ⟨489, true, (115907/1000000)⟩⟩, ⟨.polynomial 13, [73, 46, 71, 49, 26], ⟨469, true, (231901/1000000)⟩⟩, ⟨.polynomial 14, [98, 64, 91, 10, 27], ⟨13, true, (26981/250000)⟩⟩]
def state1 : List Endpoint := [⟨13, true, (26981/250000)⟩, ⟨469, true, (231901/1000000)⟩, ⟨489, true, (115907/1000000)⟩, ⟨248, true, (10929/100000)⟩, ⟨346, true, (6809/62500)⟩, ⟨234, true, (109263/1000000)⟩, ⟨358, true, (53037/500000)⟩, ⟨268, true, (26101/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 42, 62, 50, 18], ⟨137, true, (12971/100000)⟩⟩, ⟨.polynomial 16, [86, 68, 83, 8, 37], ⟨689, true, (33233/200000)⟩⟩, ⟨.polynomial 17, [81, 4, 69, 65, 21], ⟨248, true, (56217/500000)⟩⟩, ⟨.polynomial 18, [75, 5, 70, 55, 30], ⟨589, true, (55889/500000)⟩⟩, ⟨.polynomial 19, [72, 2, 71, 43, 12], ⟨789, true, (130651/1000000)⟩⟩, ⟨.polynomial 20, [80, 92, 6, 104, 75, 97, 32], ⟨16, true, (124673/1000000)⟩⟩, ⟨.polynomial 21, [71, 91, 55, 101, 69, 0, 27], ⟨46, true, (29981/200000)⟩⟩, ⟨.polynomial 22, [65, 107, 91, 12, 100, 82, 34], ⟨36, true, (47523/500000)⟩⟩]
def state2 : List Endpoint := [⟨36, true, (47523/500000)⟩, ⟨46, true, (29981/200000)⟩, ⟨16, true, (124673/1000000)⟩, ⟨789, true, (130651/1000000)⟩, ⟨589, true, (55889/500000)⟩, ⟨248, true, (56217/500000)⟩, ⟨689, true, (33233/200000)⟩, ⟨137, true, (12971/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [2, 5, 93, 84, 21, 83, 46], ⟨168, true, (32687/250000)⟩⟩, ⟨.polynomial 24, [52, 14, 67, 85, 70, 84, 36], ⟨136, true, (17447/125000)⟩⟩, ⟨.polynomial 25, [17, 103, 95, 88, 108, 68, 29], ⟨26, true, (7559/62500)⟩⟩, ⟨.polynomial 26, [87, 69, 62, 89, 86, 72, 26], ⟨349, true, (168247/500000)⟩⟩, ⟨.polynomial 27, [62, 67, 54, 0, 61, 68, 32], ⟨478, true, (30197/250000)⟩⟩, ⟨.polynomial 28, [88, 54, 83, 63, 86, 57, 27], ⟨127, true, (200393/1000000)⟩⟩, ⟨.polynomial 29, [70, 24, 82, 76, 92, 56, 30], ⟨237, true, (30079/250000)⟩⟩, ⟨.polynomial 30, [90, 55, 85, 64, 88, 6, 41], ⟨469, true, (23553/100000)⟩⟩]
def state3 : List Endpoint := [⟨469, true, (23553/100000)⟩, ⟨237, true, (30079/250000)⟩, ⟨127, true, (200393/1000000)⟩, ⟨478, true, (30197/250000)⟩, ⟨349, true, (168247/500000)⟩, ⟨26, true, (7559/62500)⟩, ⟨136, true, (17447/125000)⟩, ⟨168, true, (32687/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨469, true, (23553/100000)⟩, ⟨237, true, (30079/250000)⟩, ⟨127, true, (200393/1000000)⟩, ⟨478, true, (30197/250000)⟩, ⟨26, true, (7559/62500)⟩, ⟨136, true, (17447/125000)⟩, ⟨168, true, (32687/250000)⟩, ⟨36, true, (47523/500000)⟩, ⟨46, true, (29981/200000)⟩, ⟨789, true, (130651/1000000)⟩, ⟨589, true, (55889/500000)⟩, ⟨248, true, (56217/500000)⟩, ⟨137, true, (12971/100000)⟩, ⟨13, true, (26981/250000)⟩, ⟨489, true, (115907/1000000)⟩, ⟨346, true, (6809/62500)⟩, ⟨234, true, (109263/1000000)⟩, ⟨358, true, (53037/500000)⟩, ⟨268, true, (26101/250000)⟩, ⟨126, true, (11669/50000)⟩, ⟨37, true, (136367/1000000)⟩, ⟨469, false, (123679/250000)⟩, ⟨126, false, (250123/500000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨134, false, (869484381587/1000000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨49, false, (193913963453/250000000000)⟩, ⟨45, false, (125055265527/200000000000)⟩, ⟨39, false, (101120976477/125000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (26103763867/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨278, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨34, true, (374549568847/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 20, 21, 22, 23, 25, 28, 30, 31, 32, 33, 37, 38, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 70, 72, 73, 75, 76, 79, 80, 81, 83, 84, 85, 86, 88, 89, 91, 92, 93, 95, 96, 99, 100, 101, 102, 103, 104, 105, 107, 108, 113, 115, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [66, 41, 63, 48, 65, 6, 21], ⟨128, true, (393209/1000000)⟩⟩, ⟨.polynomial 31, [41, 0, 62, 7, 64, 44, 24], ⟨267, true, (113503/1000000)⟩⟩, ⟨.polynomial 32, [17, 45, 58, 50, 60, 8, 27], ⟨467, true, (106547/1000000)⟩⟩, ⟨.polynomial 33, [70, 76, 82, 21, 84, 50, 42], ⟨168, true, (148289/1000000)⟩⟩, ⟨.polynomial 34, [84, 47, 83, 58, 17, 7, 31], ⟨78, true, (144579/1000000)⟩⟩, ⟨.polynomial 35, [73, 14, 56, 67, 69, 8, 35], ⟨578, true, (27719/250000)⟩⟩, ⟨.polynomial 36, [73, 46, 56, 67, 72, 48, 28], ⟨479, true, (99089/500000)⟩⟩, ⟨.polynomial 37, [11, 15, 73], ⟨24, true, (363849/1000000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (363849/1000000)⟩, ⟨479, true, (99089/500000)⟩, ⟨578, true, (27719/250000)⟩, ⟨78, true, (144579/1000000)⟩, ⟨168, true, (148289/1000000)⟩, ⟨467, true, (106547/1000000)⟩, ⟨267, true, (113503/1000000)⟩, ⟨128, true, (393209/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [12, 81, 26], ⟨28, true, (79587/250000)⟩⟩, ⟨.polynomial 39, [16, 82, 64], ⟨38, true, (140523/500000)⟩⟩, ⟨.polynomial 40, [87, 5, 4], ⟨58, true, (69691/200000)⟩⟩, ⟨.polynomial 41, [6, 82, 20], ⟨89, true, (36823/100000)⟩⟩, ⟨.polynomial 42, [13, 73, 65], ⟨239, true, (76579/250000)⟩⟩, ⟨.polynomial 43, [44, 79, 32], ⟨146, false, (272933/500000)⟩⟩, ⟨.polynomial 44, [80, 12, 11], ⟨247, true, (6261/20000)⟩⟩, ⟨.polynomial 45, [81, 45, 15], ⟨269, false, (269093/500000)⟩⟩]
def state5 : List Endpoint := [⟨269, false, (269093/500000)⟩, ⟨247, true, (6261/20000)⟩, ⟨146, false, (272933/500000)⟩, ⟨239, true, (76579/250000)⟩, ⟨89, true, (36823/100000)⟩, ⟨58, true, (69691/200000)⟩, ⟨38, true, (140523/500000)⟩, ⟨28, true, (79587/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [14, 77, 56], ⟨269, true, (299503/1000000)⟩⟩, ⟨.polynomial 47, [32, 73, 14], ⟨347, true, (308491/1000000)⟩⟩, ⟨.polynomial 48, [23, 73, 14], ⟨138, true, (76173/200000)⟩⟩, ⟨.polynomial 49, [68, 22, 62], ⟨148, true, (76697/250000)⟩⟩, ⟨.polynomial 50, [64, 4], ⟨129, true, (66111/500000)⟩⟩, ⟨.polynomial 51, [65, 7], ⟨149, true, (130127/1000000)⟩⟩, ⟨.polynomial 52, [38], ⟨123, true, (109263/1000000)⟩⟩, ⟨.polynomial 53, [75], ⟨134, false, (434741/500000)⟩⟩]
def state6 : List Endpoint := [⟨134, false, (434741/500000)⟩, ⟨123, true, (109263/1000000)⟩, ⟨149, true, (130127/1000000)⟩, ⟨129, true, (66111/500000)⟩, ⟨148, true, (76697/250000)⟩, ⟨138, true, (76173/200000)⟩, ⟨347, true, (308491/1000000)⟩, ⟨269, true, (299503/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [63, 90, 32, 28, 62, 58], ⟨56, false, (73207/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 91, 33, 29, 15, 94, 82], ⟨368, true, (23669/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 44, 99, 30, 104, 11, 29], ⟨467, true, (4227/31250)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [64, 45, 100, 31, 103, 29, 70], ⟨167, true, (110717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 8,9, false⟩, [65, 46, 101, 32, 16, 88], ⟨689, true, (182691/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [65, 3, 102, 36, 108, 88, 9], ⟨146, true, (355011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [65, 83, 101, 50, 19, 47, 40], ⟨578, true, (134899/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 7, 6,8, false⟩, [64, 24, 102, 109, 104, 78, 2], ⟨678, true, (103753/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (103753/1000000)⟩, ⟨578, true, (134899/1000000)⟩, ⟨146, true, (355011/1000000)⟩, ⟨689, true, (182691/1000000)⟩, ⟨167, true, (110717/1000000)⟩, ⟨467, true, (4227/31250)⟩, ⟨368, true, (23669/200000)⟩, ⟨56, false, (73207/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨678, true, (103753/1000000)⟩, ⟨578, true, (134899/1000000)⟩, ⟨146, true, (355011/1000000)⟩, ⟨689, true, (182691/1000000)⟩, ⟨167, true, (110717/1000000)⟩, ⟨467, true, (4227/31250)⟩, ⟨56, false, (73207/125000)⟩, ⟨134, false, (434741/500000)⟩, ⟨123, true, (109263/1000000)⟩, ⟨149, true, (130127/1000000)⟩, ⟨129, true, (66111/500000)⟩, ⟨148, true, (76697/250000)⟩, ⟨138, true, (76173/200000)⟩, ⟨347, true, (308491/1000000)⟩, ⟨269, true, (299503/1000000)⟩, ⟨247, true, (6261/20000)⟩, ⟨239, true, (76579/250000)⟩, ⟨28, true, (79587/250000)⟩, ⟨24, true, (363849/1000000)⟩, ⟨479, true, (99089/500000)⟩, ⟨78, true, (144579/1000000)⟩, ⟨168, true, (148289/1000000)⟩, ⟨267, true, (113503/1000000)⟩, ⟨46, true, (29981/200000)⟩, ⟨248, true, (56217/500000)⟩, ⟨137, true, (12971/100000)⟩, ⟨489, true, (115907/1000000)⟩, ⟨126, true, (11669/50000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨358, false, (457698183/1000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨58, false, (103605866123/125000000000)⟩, ⟨38, false, (108500172683/200000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 23, 24, 25, 27, 28, 30, 40, 43, 44, 46, 51, 55, 56, 57, 58, 60, 61, 62, 63, 64, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 85, 88, 89, 91, 92, 93, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 113, 114] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 43, 61, 63, 62, 44, 42], ⟨179, true, (15317/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, true⟩, [37, 2, 21, 64, 38, 32], ⟨378, false, (233419/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [37, 4, 29, 56, 37], ⟨126, false, (84847/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [38, 5, 30, 57, 37, 13], ⟨269, false, (50931/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [39, 6, 31, 58, 60, 53, 16], ⟨368, true, (30923/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [40, 7, 32, 59, 58, 14], ⟨469, true, (296337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [40, 0, 20, 60, 72, 71, 68], ⟨16, true, (78637/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [41, 1, 21, 61, 62, 17], ⟨126, true, (127003/500000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (127003/500000)⟩, ⟨16, true, (78637/500000)⟩, ⟨469, true, (296337/1000000)⟩, ⟨368, true, (30923/250000)⟩, ⟨269, false, (50931/125000)⟩, ⟨126, false, (84847/200000)⟩, ⟨378, false, (233419/500000)⟩, ⟨179, true, (15317/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,8, false⟩, [42, 2, 22, 62, 32, 59], ⟨268, true, (2833/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,1, true⟩, [43, 3, 23, 63, 44, 18], ⟨146, false, (115819/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [44, 4, 24, 64, 44], ⟨469, false, (474213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [45, 5, 25, 65, 44, 40], ⟨169, false, (230421/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [46, 31, 64, 27, 78, 77, 74], ⟨17, true, (56479/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [9, 53, 65, 35, 67, 2], ⟨467, false, (59127/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 8,9, false⟩, [10, 54, 66, 36, 65, 17], ⟨789, true, (25013/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [22, 61, 40, 28, 82, 33, 81], ⟨27, true, (26681/200000)⟩⟩]
def state9 : List Endpoint := [⟨27, true, (26681/200000)⟩, ⟨789, true, (25013/125000)⟩, ⟨467, false, (59127/250000)⟩, ⟨17, true, (56479/500000)⟩, ⟨169, false, (230421/500000)⟩, ⟨469, false, (474213/1000000)⟩, ⟨146, false, (115819/250000)⟩, ⟨268, true, (2833/25000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,8,7), 6, 0,2, false⟩, [14, 16, 11, 64, 83, 0, 33], ⟨26, true, (148597/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, false⟩, [7, 21, 22, 63, 35, 83, 0], ⟨27, true, (16889/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,6, true⟩, [8, 22, 23, 64, 72, 15], ⟨267, false, (10773/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 4,9, true⟩, [9, 23, 24, 65, 48, 8], ⟨479, false, (177973/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,3, false⟩, [8, 60, 19, 24, 28, 77, 36], ⟨237, true, (14753/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [9, 61, 20, 25, 13, 35], ⟨267, true, (61607/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,8, true⟩, [10, 62, 21, 26, 33, 67, 48], ⟨478, true, (70823/500000)⟩⟩, ⟨.barycentric ⟨(1,8,9), 7, 0,6, false⟩, [51, 8, 22, 64, 16, 83, 82], ⟨67, true, (138841/1000000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (138841/1000000)⟩, ⟨478, true, (70823/500000)⟩, ⟨267, true, (61607/500000)⟩, ⟨237, true, (14753/100000)⟩, ⟨479, false, (177973/500000)⟩, ⟨267, false, (10773/50000)⟩, ⟨27, true, (16889/100000)⟩, ⟨26, true, (148597/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨67, true, (138841/1000000)⟩, ⟨478, true, (70823/500000)⟩, ⟨267, true, (61607/500000)⟩, ⟨237, true, (14753/100000)⟩, ⟨479, false, (177973/500000)⟩, ⟨267, false, (10773/50000)⟩, ⟨27, true, (16889/100000)⟩, ⟨26, true, (148597/1000000)⟩, ⟨789, true, (25013/125000)⟩, ⟨467, false, (59127/250000)⟩, ⟨17, true, (56479/500000)⟩, ⟨169, false, (230421/500000)⟩, ⟨469, false, (474213/1000000)⟩, ⟨146, false, (115819/250000)⟩, ⟨268, true, (2833/25000)⟩, ⟨126, true, (127003/500000)⟩, ⟨16, true, (78637/500000)⟩, ⟨269, false, (50931/125000)⟩, ⟨126, false, (84847/200000)⟩, ⟨179, true, (15317/125000)⟩, ⟨146, true, (355011/1000000)⟩, ⟨167, true, (110717/1000000)⟩, ⟨134, false, (434741/500000)⟩, ⟨129, true, (66111/500000)⟩, ⟨78, true, (144579/1000000)⟩, ⟨168, true, (148289/1000000)⟩, ⟨46, true, (29981/200000)⟩, ⟨248, true, (56217/500000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨138, false, (680984504263/1000000000000)⟩, ⟨289, false, (216679/250000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨289, true, (347/500)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 23, 26, 28, 31, 34, 44, 45, 47, 48, 52, 53, 54, 56, 57, 58, 59, 62, 63, 64, 65, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 84, 88, 90] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 54, [7, 26, 47], ⟨24, true, (195751/500000)⟩⟩, ⟨.polynomial 55, [52, 11, 40], ⟨14, true, (149479/500000)⟩⟩, ⟨.polynomial 56, [2, 51, 39], ⟨69, true, (324841/1000000)⟩⟩, ⟨.polynomial 57, [27, 52, 11], ⟨89, true, (437683/1000000)⟩⟩, ⟨.polynomial 58, [7, 49, 44], ⟨239, true, (33353/100000)⟩⟩, ⟨.polynomial 0, [52, 20, 25], ⟨124, true, (702017/1000000)⟩⟩, ⟨.polynomial 59, [21, 20, 31], ⟨128, true, (103123/200000)⟩⟩, ⟨.polynomial 60, [9, 52, 44], ⟨269, true, (154607/500000)⟩⟩]
def state11 : List Endpoint := [⟨269, true, (154607/500000)⟩, ⟨128, true, (103123/200000)⟩, ⟨124, true, (702017/1000000)⟩, ⟨239, true, (33353/100000)⟩, ⟨89, true, (437683/1000000)⟩, ⟨69, true, (324841/1000000)⟩, ⟨14, true, (149479/500000)⟩, ⟨24, true, (195751/500000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 61, [47, 9, 46], ⟨148, true, (163823/500000)⟩⟩, ⟨.polynomial 62, [30, 28, 46], ⟨169, true, (326253/1000000)⟩⟩, ⟨.polynomial 63, [58, 56, 5, 37, 41], ⟨234, true, (58867/500000)⟩⟩, ⟨.polynomial 6, [5, 3, 58, 34, 44], ⟨126, true, (132321/500000)⟩⟩, ⟨.polynomial 7, [59, 56, 39, 4, 45], ⟨268, true, (114579/1000000)⟩⟩, ⟨.polynomial 10, [2, 33, 60, 56, 47], ⟨346, true, (121913/1000000)⟩⟩, ⟨.polynomial 11, [3, 5, 8, 56, 36], ⟨248, true, (119453/1000000)⟩⟩, ⟨.polynomial 64, [67, 6, 13, 8, 49], ⟨18, true, (105829/500000)⟩⟩]
def state12 : List Endpoint := [⟨18, true, (105829/500000)⟩, ⟨248, true, (119453/1000000)⟩, ⟨346, true, (121913/1000000)⟩, ⟨268, true, (114579/1000000)⟩, ⟨126, true, (132321/500000)⟩, ⟨234, true, (58867/500000)⟩, ⟨169, true, (326253/1000000)⟩, ⟨148, true, (163823/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 65, [10, 37, 4, 55, 29], ⟨127, true, (110449/500000)⟩⟩, ⟨.polynomial 66, [43, 58, 17, 3, 26], ⟨36, true, (65257/500000)⟩⟩, ⟨.polynomial 67, [65, 8, 10, 38, 36], ⟨469, true, (165139/500000)⟩⟩, ⟨.polynomial 68, [39, 56, 0, 40, 30], ⟨467, true, (150991/1000000)⟩⟩, ⟨.polynomial 69, [26, 57, 20, 65, 25], ⟨79, true, (132827/1000000)⟩⟩, ⟨.polynomial 70, [4, 58, 66, 42, 26], ⟨179, true, (4473/31250)⟩⟩, ⟨.polynomial 21, [65, 72, 13, 4, 64, 38, 52], ⟨46, true, (3581/20000)⟩⟩, ⟨.polynomial 23, [39, 8, 73, 17, 7, 70, 59], ⟨168, true, (75187/500000)⟩⟩]
def state13 : List Endpoint := [⟨168, true, (75187/500000)⟩, ⟨46, true, (3581/20000)⟩, ⟨179, true, (4473/31250)⟩, ⟨79, true, (132827/1000000)⟩, ⟨467, true, (150991/1000000)⟩, ⟨469, true, (165139/500000)⟩, ⟨36, true, (65257/500000)⟩, ⟨127, true, (110449/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨168, true, (75187/500000)⟩, ⟨46, true, (3581/20000)⟩, ⟨179, true, (4473/31250)⟩, ⟨79, true, (132827/1000000)⟩, ⟨467, true, (150991/1000000)⟩, ⟨469, true, (165139/500000)⟩, ⟨248, true, (119453/1000000)⟩, ⟨268, true, (114579/1000000)⟩, ⟨169, true, (326253/1000000)⟩, ⟨148, true, (163823/500000)⟩, ⟨269, true, (154607/500000)⟩, ⟨128, true, (103123/200000)⟩, ⟨124, true, (702017/1000000)⟩, ⟨89, true, (437683/1000000)⟩, ⟨69, true, (324841/1000000)⟩, ⟨14, true, (149479/500000)⟩, ⟨24, true, (195751/500000)⟩, ⟨479, false, (177973/500000)⟩, ⟨17, true, (56479/500000)⟩, ⟨169, false, (230421/500000)⟩, ⟨469, false, (474213/1000000)⟩, ⟨146, false, (115819/250000)⟩, ⟨269, false, (50931/125000)⟩, ⟨126, false, (84847/200000)⟩, ⟨146, true, (355011/1000000)⟩, ⟨167, true, (110717/1000000)⟩, ⟨189, false, (5263270401/8000000000)⟩, ⟨149, false, (91461/200000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 9, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23, 28, 34, 35, 36, 37, 41, 42, 44, 45, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 69, 70, 71, 74] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [39, 37, 13, 38, 14, 6, 32], ⟨689, true, (208767/1000000)⟩⟩, ⟨.polynomial 28, [39, 3, 11, 36, 38, 26, 21], ⟨127, true, (31343/125000)⟩⟩, ⟨.polynomial 31, [35, 13, 38, 2, 12, 36, 28], ⟨267, true, (137851/1000000)⟩⟩, ⟨.polynomial 72, [38, 2, 37, 8, 12, 36, 22], ⟨478, true, (87451/500000)⟩⟩, ⟨.polynomial 73, [20, 37, 42, 7, 5, 40, 21], ⟨26, true, (7351/40000)⟩⟩, ⟨.polynomial 36, [17, 38, 29, 41, 43, 7, 22], ⟨126, true, (313573/1000000)⟩⟩, ⟨.polynomial 36, [18, 39, 30, 42, 44, 8, 29], ⟨479, true, (263097/1000000)⟩⟩, ⟨.polynomial 43, [45, 1, 31], ⟨124, true, (47599/62500)⟩⟩]
def state14 : List Endpoint := [⟨124, true, (47599/62500)⟩, ⟨479, true, (263097/1000000)⟩, ⟨126, true, (313573/1000000)⟩, ⟨26, true, (7351/40000)⟩, ⟨478, true, (87451/500000)⟩, ⟨267, true, (137851/1000000)⟩, ⟨127, true, (31343/125000)⟩, ⟨689, true, (208767/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 44, [46, 5, 12], ⟨247, true, (190921/500000)⟩⟩, ⟨.polynomial 74, [0, 45, 2], ⟨249, true, (737939/1000000)⟩⟩, ⟨.polynomial 75, [4, 32, 18], ⟨129, true, (116189/500000)⟩⟩, ⟨.polynomial 46, [8, 47, 44], ⟨269, true, (323851/1000000)⟩⟩, ⟨.polynomial 76, [33, 16, 37], ⟨147, false, (6299/31250)⟩⟩, ⟨.polynomial 49, [48, 9, 47], ⟨148, true, (180451/500000)⟩⟩, ⟨.polynomial 77, [1, 7, 16], ⟨149, true, (40933/200000)⟩⟩, ⟨.polynomial 78, [40, 17, 48], ⟨169, true, (346853/1000000)⟩⟩]
def state15 : List Endpoint := [⟨169, true, (346853/1000000)⟩, ⟨149, true, (40933/200000)⟩, ⟨148, true, (180451/500000)⟩, ⟨147, false, (6299/31250)⟩, ⟨269, true, (323851/1000000)⟩, ⟨129, true, (116189/500000)⟩, ⟨249, true, (737939/1000000)⟩, ⟨247, true, (190921/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨169, true, (346853/1000000)⟩, ⟨149, true, (40933/200000)⟩, ⟨148, true, (180451/500000)⟩, ⟨269, true, (323851/1000000)⟩, ⟨129, true, (116189/500000)⟩, ⟨249, true, (737939/1000000)⟩, ⟨124, true, (47599/62500)⟩, ⟨126, true, (313573/1000000)⟩, ⟨26, true, (7351/40000)⟩, ⟨267, true, (137851/1000000)⟩, ⟨127, true, (31343/125000)⟩, ⟨268, true, (114579/1000000)⟩, ⟨14, true, (149479/500000)⟩, ⟨17, true, (56479/500000)⟩, ⟨149, false, (91461/200000)⟩, ⟨129, false, (110690563799/200000000000)⟩, ⟨249, false, (216679/250000)⟩, ⟨124, false, (218061483287/250000000000)⟩, ⟨28, false, (28185927983/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 4, 5, 6, 8, 10, 11, 13, 14, 23, 31, 34, 43, 44, 45, 46, 47, 49, 50, 52, 54, 55] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,1, false⟩, [18, 11, 23, 8, 12, 6, 2], ⟨146, true, (197737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [19, 12, 24, 9, 14, 11, 21], ⟨167, true, (3077/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,1, false⟩, [19, 1, 9, 24, 19], ⟨126, false, (95943/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 2,9, false⟩, [20, 2, 10, 25, 19, 7], ⟨269, false, (356563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [21, 3, 11, 26, 9, 5], ⟨469, true, (356401/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 4,9, true⟩, [21, 0, 8, 27, 21], ⟨469, false, (89973/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 1,9, false⟩, [22, 1, 9, 28, 21, 20], ⟨169, false, (458141/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,6, false⟩, [3, 26, 28, 16, 29, 1], ⟨467, false, (95469/500000)⟩⟩]
def state16 : List Endpoint := [⟨467, false, (95469/500000)⟩, ⟨169, false, (458141/1000000)⟩, ⟨469, false, (89973/200000)⟩, ⟨469, true, (356401/1000000)⟩, ⟨269, false, (356563/1000000)⟩, ⟨126, false, (95943/250000)⟩, ⟨167, true, (3077/25000)⟩, ⟨146, true, (197737/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 1,9, true⟩, [4, 27, 29, 17, 12, 8], ⟨179, true, (151077/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 2,6, false⟩, [2, 28, 0, 7, 16, 12], ⟨267, true, (2354/15625)⟩⟩, ⟨.polynomial 60, [0, 31, 29], ⟨269, true, (21041/62500)⟩⟩, ⟨.polynomial 79, [33, 9, 1, 10, 8], ⟨467, true, (7403/40000)⟩⟩, ⟨.polynomial 79, [9, 4, 34, 10, 11], ⟨267, false, (31269/200000)⟩⟩, ⟨.polynomial 80, [35, 32, 2, 1, 7], ⟨267, true, (78863/500000)⟩⟩]
def state17 : List Endpoint := [⟨267, true, (78863/500000)⟩, ⟨267, false, (31269/200000)⟩, ⟨467, true, (7403/40000)⟩, ⟨269, true, (21041/62500)⟩, ⟨267, true, (2354/15625)⟩, ⟨179, true, (151077/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hbox : BoundsRppmmmpppm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  exact false_of_endpoints (index := areaIndex (2,6,7))
    (l := 0) (u := 1) (low := (78863/500000)) (high := (31269/200000))
    hstate17 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 2 6)
    (hEHP : OrientHolds true (Bracket.eval W (4,1,6)))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6)))
    (hBQS : OrientHolds true (Bracket.eval W (2,7,9))) : False := by
  have hbox := BoundsRppmmmpppm.bounds_hold p hc  hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP
  exact Stage0.excluded p hc hbox hEHP hEHQ hAFP hAFQ hAEP hAEQ hAPR hBEP hBFP hBQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.CR_SH.Rppmmmpppmp
